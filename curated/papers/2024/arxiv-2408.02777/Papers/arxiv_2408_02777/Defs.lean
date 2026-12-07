module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Joshua Pilipovsky, Panagiotis Tsiotras,
"DUST: A Framework for Data-Driven Density Steering", arXiv:2408.02777 (v1),
https://arxiv.org/abs/2408.02777v1. Original paper copyright (c) 2026 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Core System, Cost, Behavioral, and Ambiguity-Set Definitions (`arXiv:2408.02777`)

This module defines the discrete-time stochastic LTI system, affine
feedback policy, decoupled mean and covariance dynamics, quadratic cost
functionals, admissibility predicates, Hankel data matrices,
persistency-of-excitation predicates, and Frobenius/spectral ambiguity
balls for Joshua Pilipovsky and Panagiotis Tsiotras,
*"DUST: A Framework for Data-Driven Density Steering"*
(`arXiv:2408.02777v1`).

## Main declarations

- **LTI system, feedback, moments, and costs** (`Section 2`):
  `Papers.arxiv_2408_02777.noiseCovariance`, `Papers.arxiv_2408_02777.ltiNextState`,
  `Papers.arxiv_2408_02777.ltiNextStateNoise`, `Papers.arxiv_2408_02777.affineControlLaw`,
  `Papers.arxiv_2408_02777.closedLoopMatrix`, `Papers.arxiv_2408_02777.IsHorizonControllable`,
  `Papers.arxiv_2408_02777.meanStep`, `Papers.arxiv_2408_02777.meanTrajectory`,
  `Papers.arxiv_2408_02777.covStep`, `Papers.arxiv_2408_02777.covTrajectory`,
  `Papers.arxiv_2408_02777.meanStageCost`, `Papers.arxiv_2408_02777.meanCost`,
  `Papers.arxiv_2408_02777.covStageCost`, `Papers.arxiv_2408_02777.covCost`,
  `Papers.arxiv_2408_02777.totalSeparatedCost`, `Papers.arxiv_2408_02777.IsDDMSAdmissible`,
  `Papers.arxiv_2408_02777.IsDDCSAdmissible`, `Papers.arxiv_2408_02777.IsDDDSAdmissible`.
- **Behavioral data matrices and persistency of excitation** (`Section 3`):
  `Papers.arxiv_2408_02777.hankelMatrix`, `Papers.arxiv_2408_02777.hankelMatrix1`,
  `Papers.arxiv_2408_02777.IsPersistentlyExciting`.
- **Ambiguity sets** (`Section 5.2`):
  `Papers.arxiv_2408_02777.vecEllipsoidSet`, `Papers.arxiv_2408_02777.frobeniusBall`,
  `Papers.arxiv_2408_02777.spectralBall`, `Papers.arxiv_2408_02777.mleUncertaintyRadius`.
-/

@[expose] public section

namespace Papers.arxiv_2408_02777

open Matrix
open scoped Matrix.Norms.Frobenius

/-! ### 1. Discrete-time LTI system, affine feedback, moments, and costs -/

/-- The disturbance covariance matrix $\Sigma_\xi = D D^\top \in \mathbb{R}^{n \times n}$
associated with the disturbance input matrix $D \in \mathbb{R}^{n \times d}$. -/
def noiseCovariance {n d : ℕ} (D : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  D * Dᵀ

/-- Definitional expansion of `noiseCovariance` as $D D^\top$. -/
theorem noiseCovariance_def {n d : ℕ} (D : Matrix (Fin n) (Fin d) ℝ) :
    noiseCovariance D = D * Dᵀ := rfl

@[simp, grind =]
lemma noiseCovariance_apply {n d : ℕ} (D : Matrix (Fin n) (Fin d) ℝ) (i j : Fin n) :
    noiseCovariance D i j = (D * Dᵀ) i j := rfl

/-- The disturbance covariance matrix $\Sigma_\xi = D D^\top$ is Hermitian. -/
theorem isHermitian_noiseCovariance {n d : ℕ} (D : Matrix (Fin n) (Fin d) ℝ) :
    (noiseCovariance D).IsHermitian := by
  simpa [noiseCovariance] using Matrix.isHermitian_mul_conjTranspose_self D

/-- The disturbance covariance matrix $\Sigma_\xi = D D^\top$ is symmetric. -/
@[simp]
theorem isSymm_noiseCovariance {n d : ℕ} (D : Matrix (Fin n) (Fin d) ℝ) :
    (noiseCovariance D).IsSymm :=
  isHermitian_noiseCovariance D

/-- The disturbance covariance matrix $\Sigma_\xi = D D^\top$ is positive semidefinite. -/
theorem posSemidef_noiseCovariance {n d : ℕ} (D : Matrix (Fin n) (Fin d) ℝ) :
    (noiseCovariance D).PosSemidef := by
  simpa [noiseCovariance] using Matrix.posSemidef_self_mul_conjTranspose D

/-- One-step state transition $x_{k+1} = A x_k + B u_k + \xi_k$. -/
def ltiNextState {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (ξ : Fin n → ℝ) : Fin n → ℝ :=
  A *ᵥ x + B *ᵥ u + ξ

/-- Definitional expansion of `ltiNextState`. -/
theorem ltiNextState_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (ξ : Fin n → ℝ) :
    ltiNextState A B x u ξ = A *ᵥ x + B *ᵥ u + ξ := rfl

@[simp, grind =]
lemma ltiNextState_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (x : Fin n → ℝ) (u : Fin m → ℝ) (ξ : Fin n → ℝ) (i : Fin n) :
    ltiNextState A B x u ξ i = (A *ᵥ x) i + (B *ᵥ u) i + ξ i := rfl

/-- One-step state transition $x_{k+1} = A x_k + B u_k + D w_k$ with channel noise $w_k$. -/
def ltiNextStateNoise {n m d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (D : Matrix (Fin n) (Fin d) ℝ) (x : Fin n → ℝ) (u : Fin m → ℝ) (w : Fin d → ℝ) :
    Fin n → ℝ :=
  A *ᵥ x + B *ᵥ u + D *ᵥ w

/-- Definitional expansion of `ltiNextStateNoise`. -/
theorem ltiNextStateNoise_def {n m d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ) (x : Fin n → ℝ)
    (u : Fin m → ℝ) (w : Fin d → ℝ) :
    ltiNextStateNoise A B D x u w = A *ᵥ x + B *ᵥ u + D *ᵥ w := rfl

@[simp, grind =]
lemma ltiNextStateNoise_apply {n m d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ) (x : Fin n → ℝ)
    (u : Fin m → ℝ) (w : Fin d → ℝ) (i : Fin n) :
    ltiNextStateNoise A B D x u w i = (A *ᵥ x) i + (B *ᵥ u) i + (D *ᵥ w) i := rfl

/-- Setting $\xi_k = D w_k$ identifies `ltiNextStateNoise` with `ltiNextState`. -/
theorem ltiNextStateNoise_eq_ltiNextState {n m d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (D : Matrix (Fin n) (Fin d) ℝ) (x : Fin n → ℝ)
    (u : Fin m → ℝ) (w : Fin d → ℝ) :
    ltiNextStateNoise A B D x u w = ltiNextState A B x u (D *ᵥ w) := rfl

/-- Affine state-feedback control policy $u_k = K_k (x_k - \mu_k) + v_k$. -/
def affineControlLaw {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (μ : Fin n → ℝ) (v : Fin m → ℝ)
    (x : Fin n → ℝ) : Fin m → ℝ :=
  K *ᵥ (x - μ) + v

/-- Definitional expansion of `affineControlLaw`. -/
theorem affineControlLaw_def {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (μ : Fin n → ℝ)
    (v : Fin m → ℝ) (x : Fin n → ℝ) :
    affineControlLaw K μ v x = K *ᵥ (x - μ) + v := rfl

@[simp, grind =]
lemma affineControlLaw_apply {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (μ : Fin n → ℝ)
    (v : Fin m → ℝ) (x : Fin n → ℝ) (i : Fin m) :
    affineControlLaw K μ v x i = (K *ᵥ (x - μ)) i + v i := rfl

@[simp]
lemma affineControlLaw_self {n m : ℕ} (K : Matrix (Fin m) (Fin n) ℝ) (μ : Fin n → ℝ)
    (v : Fin m → ℝ) :
    affineControlLaw K μ v μ = v := by
  simp [affineControlLaw]

/-- Closed-loop state transition matrix $A + B K$ under state-feedback gain $K$. -/
def closedLoopMatrix {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  A + B * K

/-- Definitional expansion of `closedLoopMatrix`. -/
theorem closedLoopMatrix_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) :
    closedLoopMatrix A B K = A + B * K := rfl

@[simp, grind =]
lemma closedLoopMatrix_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) (i j : Fin n) :
    closedLoopMatrix A B K i j = A i j + (B * K) i j := rfl

/-- Fixed-horizon controllability of the noiseless system $(A, B)$ over horizon $N$. -/
def IsHorizonControllable {n m : ℕ} (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) : Prop :=
  ∀ x₀ xf : Fin n → ℝ, ∃ u : ℕ → Fin m → ℝ, Matrix.controlTrajectory A B x₀ u N = xf

/-- Definitional equivalence for `IsHorizonControllable`. -/
theorem isHorizonControllable_def {n m : ℕ} (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) :
    IsHorizonControllable N A B ↔
      ∀ x₀ xf : Fin n → ℝ, ∃ u : ℕ → Fin m → ℝ, Matrix.controlTrajectory A B x₀ u N = xf :=
  Iff.rfl

@[simp, grind =]
lemma isHorizonControllable_iff {n m : ℕ} {N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} :
    IsHorizonControllable N A B ↔
      ∀ x₀ xf : Fin n → ℝ, ∃ u : ℕ → Fin m → ℝ, Matrix.controlTrajectory A B x₀ u N = xf :=
  Iff.rfl

/-- Fixed-horizon controllability implies Kalman controllability `Matrix.IsControllable A B`. -/
theorem IsHorizonControllable.isControllable {n m : ℕ} {N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} (h : IsHorizonControllable N A B) :
    Matrix.IsControllable A B :=
  Matrix.isControllable_iff_forall_exists_control.mpr fun x₀ xf ↦ ⟨N, h x₀ xf⟩

/-- One-step decoupled mean state update $\mu_{k+1} = A \mu_k + B v_k$. -/
def meanStep {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (μ : Fin n → ℝ) (v : Fin m → ℝ) : Fin n → ℝ :=
  A *ᵥ μ + B *ᵥ v

/-- Definitional expansion of `meanStep`. -/
theorem meanStep_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (μ : Fin n → ℝ) (v : Fin m → ℝ) :
    meanStep A B μ v = A *ᵥ μ + B *ᵥ v := rfl

@[simp, grind =]
lemma meanStep_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (μ : Fin n → ℝ) (v : Fin m → ℝ) (i : Fin n) :
    meanStep A B μ v i = (A *ᵥ μ) i + (B *ᵥ v) i := rfl

/-- Mean state trajectory $\mu_k$ starting at $\mu_0$ under feedforward sequence $v$. -/
def meanTrajectory {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (μ₀ : Fin n → ℝ) (v : ℕ → Fin m → ℝ) : ℕ → Fin n → ℝ :=
  Matrix.controlTrajectory A B μ₀ v

/-- Definitional identification of `meanTrajectory` with `Matrix.controlTrajectory`. -/
theorem meanTrajectory_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (μ₀ : Fin n → ℝ) (v : ℕ → Fin m → ℝ) :
    meanTrajectory A B μ₀ v = Matrix.controlTrajectory A B μ₀ v := rfl

@[simp, grind =]
lemma meanTrajectory_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (μ₀ : Fin n → ℝ) (v : ℕ → Fin m → ℝ) :
    meanTrajectory A B μ₀ v 0 = μ₀ :=
  Matrix.controlTrajectory_zero A B μ₀ v

@[simp, grind =]
lemma meanTrajectory_succ {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (μ₀ : Fin n → ℝ) (v : ℕ → Fin m → ℝ) (k : ℕ) :
    meanTrajectory A B μ₀ v (k + 1) = meanStep A B (meanTrajectory A B μ₀ v k) (v k) := by
  rw [meanTrajectory_def, meanStep_def, Matrix.controlTrajectory_succ]

/-- One-step decoupled covariance update
$\Sigma_{k+1} = (A + B K_k) \Sigma_k (A + B K_k)^\top + \Sigma_\xi$. -/
def covStep {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Pξ : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (Pk : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (A + B * K) * Pk * (A + B * K)ᵀ + Pξ

/-- Definitional expansion of `covStep`. -/
theorem covStep_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Pξ : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (Pk : Matrix (Fin n) (Fin n) ℝ) :
    covStep A B Pξ K Pk = (A + B * K) * Pk * (A + B * K)ᵀ + Pξ := rfl

@[simp, grind =]
lemma covStep_apply {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Pξ : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ)
    (Pk : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    covStep A B Pξ K Pk i j = ((A + B * K) * Pk * (A + B * K)ᵀ) i j + Pξ i j := rfl

/-- State covariance trajectory $\Sigma_k$ starting at $\Sigma_0$ under gains $K$. -/
def covTrajectory {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (Pξ : Matrix (Fin n) (Fin n) ℝ) (P₀ : Matrix (Fin n) (Fin n) ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) : ℕ → Matrix (Fin n) (Fin n) ℝ
  | 0 => P₀
  | k + 1 => covStep A B Pξ (K k) (covTrajectory A B Pξ P₀ K k)

/-- Structural recursion characterization of `covTrajectory`. -/
theorem covTrajectory_def {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Pξ : Matrix (Fin n) (Fin n) ℝ)
    (P₀ : Matrix (Fin n) (Fin n) ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    covTrajectory A B Pξ P₀ K =
      Nat.rec P₀ (fun k Pk ↦ covStep A B Pξ (K k) Pk) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => simp only [covTrajectory, ih]

@[simp, grind =]
lemma covTrajectory_zero {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Pξ : Matrix (Fin n) (Fin n) ℝ)
    (P₀ : Matrix (Fin n) (Fin n) ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    covTrajectory A B Pξ P₀ K 0 = P₀ := rfl

@[simp, grind =]
lemma covTrajectory_succ {n m : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Pξ : Matrix (Fin n) (Fin n) ℝ)
    (P₀ : Matrix (Fin n) (Fin n) ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) (k : ℕ) :
    covTrajectory A B Pξ P₀ K (k + 1) =
      covStep A B Pξ (K k) (covTrajectory A B Pξ P₀ K k) := rfl

/-- Single-stage mean steering cost $(\mu - x^r)^\top Q (\mu - x^r) + v^\top R v$. -/
def meanStageCost {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (xr μ : Fin n → ℝ) (v : Fin m → ℝ) : ℝ :=
  (μ - xr) ⬝ᵥ Q *ᵥ (μ - xr) + v ⬝ᵥ R *ᵥ v

/-- Definitional expansion of `meanStageCost`. -/
theorem meanStageCost_def {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (xr μ : Fin n → ℝ) (v : Fin m → ℝ) :
    meanStageCost Q R xr μ v = (μ - xr) ⬝ᵥ Q *ᵥ (μ - xr) + v ⬝ᵥ R *ᵥ v := rfl

/-- Finite-horizon mean steering objective $J_\mu$. -/
def meanCost {n m : ℕ} (N : ℕ) (Q : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (xr μ : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, meanStageCost (Q k) (R k) (xr k) (μ k) (v k)

/-- Definitional expansion of `meanCost`. -/
theorem meanCost_def {n m : ℕ} (N : ℕ) (Q : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (xr μ : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ) :
    meanCost N Q R xr μ v =
      ∑ k ∈ Finset.range N, meanStageCost (Q k) (R k) (xr k) (μ k) (v k) := rfl

@[simp, grind =]
lemma meanCost_zero {n m : ℕ} (Q : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (xr μ : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ) :
    meanCost 0 Q R xr μ v = 0 := by
  simp [meanCost]

lemma meanCost_succ {n m : ℕ} (N : ℕ) (Q : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (xr μ : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ) :
    meanCost (N + 1) Q R xr μ v =
      meanCost N Q R xr μ v + meanStageCost (Q N) (R N) (xr N) (μ N) (v N) :=
  Finset.sum_range_succ _ N

/-- Single-stage covariance steering cost
$\mathrm{tr}(Q \Sigma) + \mathrm{tr}(R K \Sigma K^\top)$. -/
def covStageCost {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
    (Pk : Matrix (Fin n) (Fin n) ℝ) (K : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  (Q * Pk).trace + (R * K * Pk * Kᵀ).trace

/-- Definitional expansion of `covStageCost`. -/
theorem covStageCost_def {n m : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin m) (Fin m) ℝ) (Pk : Matrix (Fin n) (Fin n) ℝ)
    (K : Matrix (Fin m) (Fin n) ℝ) :
    covStageCost Q R Pk K = (Q * Pk).trace + (R * K * Pk * Kᵀ).trace := rfl

/-- Finite-horizon covariance steering objective $J_\Sigma$. -/
def covCost {n m : ℕ} (N : ℕ) (Q : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ k ∈ Finset.range N, covStageCost (Q k) (R k) (Pseq k) (K k)

/-- Definitional expansion of `covCost`. -/
theorem covCost_def {n m : ℕ} (N : ℕ) (Q : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    covCost N Q R Pseq K =
      ∑ k ∈ Finset.range N, covStageCost (Q k) (R k) (Pseq k) (K k) := rfl

@[simp, grind =]
lemma covCost_zero {n m : ℕ} (Q : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    covCost 0 Q R Pseq K = 0 := by
  simp [covCost]

lemma covCost_succ {n m : ℕ} (N : ℕ) (Q : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (K : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    covCost (N + 1) Q R Pseq K =
      covCost N Q R Pseq K + covStageCost (Q N) (R N) (Pseq N) (K N) :=
  Finset.sum_range_succ _ N

/-- Decoupled total distribution steering cost $J = J_\mu(\mu, v) + J_\Sigma(\Sigma, K)$. -/
def totalSeparatedCost {n m : ℕ} (N : ℕ) (Q : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (xr μ : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ)
    (Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  meanCost N Q R xr μ v + covCost N Q R Pseq K

/-- Definitional expansion of `totalSeparatedCost`. -/
theorem totalSeparatedCost_def {n m : ℕ} (N : ℕ) (Q : ℕ → Matrix (Fin n) (Fin n) ℝ)
    (R : ℕ → Matrix (Fin m) (Fin m) ℝ) (xr μ : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ)
    (Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    totalSeparatedCost N Q R xr μ v Pseq K =
      meanCost N Q R xr μ v + covCost N Q R Pseq K := rfl

/-- Boundary condition predicate $\mu_0 = \mu_i \land \mu_N = \mu_f$ over horizon $N$. -/
def IsMeanBoundaryValid {n : ℕ} (N : ℕ) (μi μf : Fin n → ℝ) (μ : ℕ → Fin n → ℝ) : Prop :=
  μ 0 = μi ∧ μ N = μf

/-- Definitional equivalence for `IsMeanBoundaryValid`. -/
theorem isMeanBoundaryValid_def {n : ℕ} (N : ℕ) (μi μf : Fin n → ℝ) (μ : ℕ → Fin n → ℝ) :
    IsMeanBoundaryValid N μi μf μ ↔ μ 0 = μi ∧ μ N = μf := Iff.rfl

@[simp, grind =]
lemma isMeanBoundaryValid_iff {n : ℕ} {N : ℕ} {μi μf : Fin n → ℝ} {μ : ℕ → Fin n → ℝ} :
    IsMeanBoundaryValid N μi μf μ ↔ μ 0 = μi ∧ μ N = μf := Iff.rfl

/-- Boundary condition predicate $\Sigma_0 = \Sigma_i \land \Sigma_N = \Sigma_f$ over
horizon $N$. -/
def IsCovBoundaryValid {n : ℕ} (N : ℕ) (Pi Pf : Matrix (Fin n) (Fin n) ℝ)
    (Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ) : Prop :=
  Pseq 0 = Pi ∧ Pseq N = Pf

/-- Definitional equivalence for `IsCovBoundaryValid`. -/
theorem isCovBoundaryValid_def {n : ℕ} (N : ℕ) (Pi Pf : Matrix (Fin n) (Fin n) ℝ)
    (Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ) :
    IsCovBoundaryValid N Pi Pf Pseq ↔ Pseq 0 = Pi ∧ Pseq N = Pf := Iff.rfl

@[simp, grind =]
lemma isCovBoundaryValid_iff {n : ℕ} {N : ℕ} {Pi Pf : Matrix (Fin n) (Fin n) ℝ}
    {Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} :
    IsCovBoundaryValid N Pi Pf Pseq ↔ Pseq 0 = Pi ∧ Pseq N = Pf := Iff.rfl

/-- Admissibility predicate for the mean steering subproblem (DD-MS). -/
def IsDDMSAdmissible {n m : ℕ} (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (μi μf : Fin n → ℝ) (μ : ℕ → Fin n → ℝ)
    (v : ℕ → Fin m → ℝ) : Prop :=
  (∀ k < N, μ (k + 1) = meanStep A B (μ k) (v k)) ∧ IsMeanBoundaryValid N μi μf μ

/-- Definitional equivalence for `IsDDMSAdmissible`. -/
theorem isDDMSAdmissible_def {n m : ℕ} (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (μi μf : Fin n → ℝ) (μ : ℕ → Fin n → ℝ)
    (v : ℕ → Fin m → ℝ) :
    IsDDMSAdmissible N A B μi μf μ v ↔
      (∀ k < N, μ (k + 1) = meanStep A B (μ k) (v k)) ∧ IsMeanBoundaryValid N μi μf μ :=
  Iff.rfl

@[simp, grind =]
lemma isDDMSAdmissible_iff {n m : ℕ} {N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {μi μf : Fin n → ℝ} {μ : ℕ → Fin n → ℝ}
    {v : ℕ → Fin m → ℝ} :
    IsDDMSAdmissible N A B μi μf μ v ↔
      (∀ k < N, μ (k + 1) = meanStep A B (μ k) (v k)) ∧ IsMeanBoundaryValid N μi μf μ :=
  Iff.rfl

/-- Admissibility predicate for the covariance steering subproblem (DD-CS). -/
def IsDDCSAdmissible {n m : ℕ} (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Pξ Pi Pf : Matrix (Fin n) (Fin n) ℝ)
    (Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  (∀ k < N, Pseq (k + 1) = covStep A B Pξ (K k) (Pseq k)) ∧ IsCovBoundaryValid N Pi Pf Pseq

/-- Definitional equivalence for `IsDDCSAdmissible`. -/
theorem isDDCSAdmissible_def {n m : ℕ} (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Pξ Pi Pf : Matrix (Fin n) (Fin n) ℝ)
    (Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    IsDDCSAdmissible N A B Pξ Pi Pf Pseq K ↔
      (∀ k < N, Pseq (k + 1) = covStep A B Pξ (K k) (Pseq k)) ∧
        IsCovBoundaryValid N Pi Pf Pseq :=
  Iff.rfl

@[simp, grind =]
lemma isDDCSAdmissible_iff {n m : ℕ} {N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Pξ Pi Pf : Matrix (Fin n) (Fin n) ℝ}
    {Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} {K : ℕ → Matrix (Fin m) (Fin n) ℝ} :
    IsDDCSAdmissible N A B Pξ Pi Pf Pseq K ↔
      (∀ k < N, Pseq (k + 1) = covStep A B Pξ (K k) (Pseq k)) ∧
        IsCovBoundaryValid N Pi Pf Pseq :=
  Iff.rfl

/-- Joint admissibility predicate for the full distribution steering problem (DD-DS). -/
def IsDDDSAdmissible {n m : ℕ} (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Pξ : Matrix (Fin n) (Fin n) ℝ)
    (μi μf : Fin n → ℝ) (Pi Pf : Matrix (Fin n) (Fin n) ℝ)
    (μ : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ)
    (Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) : Prop :=
  IsDDMSAdmissible N A B μi μf μ v ∧ IsDDCSAdmissible N A B Pξ Pi Pf Pseq K

/-- Definitional equivalence for `IsDDDSAdmissible`. -/
theorem isDDDSAdmissible_def {n m : ℕ} (N : ℕ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin m) ℝ) (Pξ : Matrix (Fin n) (Fin n) ℝ)
    (μi μf : Fin n → ℝ) (Pi Pf : Matrix (Fin n) (Fin n) ℝ)
    (μ : ℕ → Fin n → ℝ) (v : ℕ → Fin m → ℝ)
    (Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ) (K : ℕ → Matrix (Fin m) (Fin n) ℝ) :
    IsDDDSAdmissible N A B Pξ μi μf Pi Pf μ v Pseq K ↔
      IsDDMSAdmissible N A B μi μf μ v ∧ IsDDCSAdmissible N A B Pξ Pi Pf Pseq K :=
  Iff.rfl

@[simp, grind =]
lemma isDDDSAdmissible_iff {n m : ℕ} {N : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin m) ℝ} {Pξ : Matrix (Fin n) (Fin n) ℝ}
    {μi μf : Fin n → ℝ} {Pi Pf : Matrix (Fin n) (Fin n) ℝ}
    {μ : ℕ → Fin n → ℝ} {v : ℕ → Fin m → ℝ}
    {Pseq : ℕ → Matrix (Fin n) (Fin n) ℝ} {K : ℕ → Matrix (Fin m) (Fin n) ℝ} :
    IsDDDSAdmissible N A B Pξ μi μf Pi Pf μ v Pseq K ↔
      IsDDMSAdmissible N A B μi μf μ v ∧ IsDDCSAdmissible N A B Pξ Pi Pf Pseq K :=
  Iff.rfl

/-! ### 2. Hankel matrices and persistency of excitation -/

/-- Block Hankel matrix $Z_{i,\ell,j} \in \mathbb{R}^{(\ell \sigma) \times j}$ of depth $\ell$ and
width $j$ starting at index $i \in \mathbb{Z}$ for a vector signal $z : \mathbb{Z} \to
\mathbb{R}^\sigma$. -/
def hankelMatrix {σ : ℕ} (z : ℤ → Fin σ → ℝ) (i : ℤ) (ℓ j : ℕ) :
    Matrix (Fin ℓ × Fin σ) (Fin j) ℝ :=
  Matrix.of fun (r : Fin ℓ × Fin σ) (c : Fin j) ↦ z (i + (r.1 : ℕ) + (c : ℕ)) r.2

/-- Definitional expansion of `hankelMatrix`. -/
theorem hankelMatrix_def {σ : ℕ} (z : ℤ → Fin σ → ℝ) (i : ℤ) (ℓ j : ℕ) :
    hankelMatrix z i ℓ j =
      Matrix.of fun (r : Fin ℓ × Fin σ) (c : Fin j) ↦ z (i + (r.1 : ℕ) + (c : ℕ)) r.2 := rfl

@[simp, grind =]
lemma hankelMatrix_apply {σ : ℕ} (z : ℤ → Fin σ → ℝ) (i : ℤ) (ℓ j : ℕ)
    (r : Fin ℓ × Fin σ) (c : Fin j) :
    hankelMatrix z i ℓ j r c = z (i + (r.1 : ℕ) + (c : ℕ)) r.2 := rfl

/-- Depth-$1$ Hankel data matrix $Z_{i,j} = [z_i \ \dots \ z_{i+j-1}] \in
\mathbb{R}^{\sigma \times j}$ for a signal $z : \mathbb{N} \to \mathbb{R}^\sigma$. -/
def hankelMatrix1 {σ : ℕ} (z : ℕ → Fin σ → ℝ) (i j : ℕ) : Matrix (Fin σ) (Fin j) ℝ :=
  Matrix.of fun (r : Fin σ) (c : Fin j) ↦ z (i + (c : ℕ)) r

/-- Definitional expansion of `hankelMatrix1`. -/
theorem hankelMatrix1_def {σ : ℕ} (z : ℕ → Fin σ → ℝ) (i j : ℕ) :
    hankelMatrix1 z i j = Matrix.of fun (r : Fin σ) (c : Fin j) ↦ z (i + (c : ℕ)) r := rfl

@[simp, grind =]
lemma hankelMatrix1_apply {σ : ℕ} (z : ℕ → Fin σ → ℝ) (i j : ℕ) (r : Fin σ) (c : Fin j) :
    hankelMatrix1 z i j r c = z (i + (c : ℕ)) r := rfl

/-- A finite signal $\{z_k\}_{k=0}^{T-1}$ in $\mathbb{R}^\sigma$ is persistently exciting of order
$\ell$ when $1 \le \ell \le T$ and its depth-$\ell$ Hankel matrix $Z_{0,\ell,T-\ell+1}$ has full
row rank $\ell \sigma$. -/
def IsPersistentlyExciting {σ : ℕ} (T ℓ : ℕ) (z : ℕ → Fin σ → ℝ) : Prop :=
  1 ≤ ℓ ∧ ℓ ≤ T ∧ (hankelMatrix (fun k ↦ z k.toNat) 0 ℓ (T - ℓ + 1)).rank = ℓ * σ

/-- Definitional equivalence for `IsPersistentlyExciting`. -/
theorem isPersistentlyExciting_def {σ : ℕ} (T ℓ : ℕ) (z : ℕ → Fin σ → ℝ) :
    IsPersistentlyExciting T ℓ z ↔
      1 ≤ ℓ ∧ ℓ ≤ T ∧ (hankelMatrix (fun k ↦ z k.toNat) 0 ℓ (T - ℓ + 1)).rank = ℓ * σ :=
  Iff.rfl

@[simp, grind =]
lemma isPersistentlyExciting_iff {σ : ℕ} {T ℓ : ℕ} {z : ℕ → Fin σ → ℝ} :
    IsPersistentlyExciting T ℓ z ↔
      1 ≤ ℓ ∧ ℓ ≤ T ∧ (hankelMatrix (fun k ↦ z k.toNat) 0 ℓ (T - ℓ + 1)).rank = ℓ * σ :=
  Iff.rfl

/-- Persistency of excitation of order $\ell$ implies the classical minimum horizon length bound
$(\sigma + 1) \ell - 1 \le T$. -/
theorem IsPersistentlyExciting.length_ge {σ T ℓ : ℕ} {z : ℕ → Fin σ → ℝ}
    (h : IsPersistentlyExciting T ℓ z) : (σ + 1) * ℓ - 1 ≤ T := by
  rcases h with ⟨hℓ, hℓT, hrank⟩
  have hcol :
      (hankelMatrix (fun k ↦ z k.toNat) 0 ℓ (T - ℓ + 1)).rank ≤ T - ℓ + 1 := by
    simpa [Fintype.card_fin] using
      (hankelMatrix (fun k ↦ z k.toNat) 0 ℓ (T - ℓ + 1)).rank_le_card_width
  rw [hrank] at hcol
  have hmul : (σ + 1) * ℓ = ℓ * σ + ℓ := by ring
  omega

/-! ### 3. Ambiguity sets and uncertainty radii -/

/-- Vector-space quadratic confidence ellipsoid `{ξ | ξᵀ Sigma_pinv ξ ≤ Qval}`. -/
def vecEllipsoidSet {q : Type*} [Fintype q] (Sigma_pinv : Matrix q q ℝ) (Qval : ℝ) :
    Set (q → ℝ) :=
  {ξ | ξ ⬝ᵥ (Sigma_pinv *ᵥ ξ) ≤ Qval}

/-- Definitional expansion of `vecEllipsoidSet`. -/
theorem vecEllipsoidSet_def {q : Type*} [Fintype q] (Sigma_pinv : Matrix q q ℝ) (Qval : ℝ) :
    vecEllipsoidSet Sigma_pinv Qval = {ξ | ξ ⬝ᵥ (Sigma_pinv *ᵥ ξ) ≤ Qval} :=
  rfl

/-- Membership characterization for `vecEllipsoidSet`. -/
@[simp, grind =]
theorem mem_vecEllipsoidSet_iff {q : Type*} [Fintype q] (Sigma_pinv : Matrix q q ℝ) (Qval : ℝ)
    (ξ : q → ℝ) :
    ξ ∈ vecEllipsoidSet Sigma_pinv Qval ↔ ξ ⬝ᵥ (Sigma_pinv *ᵥ ξ) ≤ Qval :=
  Iff.rfl

/-- Canonical Frobenius-norm ball `{ΔΞ | ‖ΔΞ‖ ≤ ρ}` in `Matrix (Fin n) (Fin T) ℝ`. -/
def frobeniusBall (n T : ℕ) (ρ : ℝ) : Set (Matrix (Fin n) (Fin T) ℝ) :=
  {ΔΞ | ‖ΔΞ‖ ≤ ρ}

/-- Definitional expansion of `frobeniusBall`. -/
theorem frobeniusBall_def (n T : ℕ) (ρ : ℝ) :
    frobeniusBall n T ρ = {ΔΞ | ‖ΔΞ‖ ≤ ρ} :=
  rfl

/-- Membership characterization for `frobeniusBall`. -/
@[simp, grind =]
theorem mem_frobeniusBall_iff {n T : ℕ} (ρ : ℝ) (ΔΞ : Matrix (Fin n) (Fin T) ℝ) :
    ΔΞ ∈ frobeniusBall n T ρ ↔ ‖ΔΞ‖ ≤ ρ :=
  Iff.rfl

/-- Canonical spectral-norm ball `{ΔΞ | Matrix.spectralNorm ΔΞ ≤ ρ}`. -/
def spectralBall (n T : ℕ) (ρ : ℝ) : Set (Matrix (Fin n) (Fin T) ℝ) :=
  {ΔΞ | Matrix.spectralNorm ΔΞ ≤ ρ}

/-- Definitional expansion of `spectralBall`. -/
theorem spectralBall_def (n T : ℕ) (ρ : ℝ) :
    spectralBall n T ρ = {ΔΞ | Matrix.spectralNorm ΔΞ ≤ ρ} :=
  rfl

/-- Membership characterization for `spectralBall`. -/
@[simp, grind =]
theorem mem_spectralBall_iff {n T : ℕ} (ρ : ℝ) (ΔΞ : Matrix (Fin n) (Fin T) ℝ) :
    ΔΞ ∈ spectralBall n T ρ ↔ Matrix.spectralNorm ΔΞ ≤ ρ :=
  Iff.rfl

/-- Every matrix in the Frobenius ball of radius `ρ` belongs to the spectral-norm ball of radius
`ρ`. -/
theorem frobeniusBall_subset_spectralBall {n T : ℕ} (ρ : ℝ) :
    frobeniusBall n T ρ ⊆ spectralBall n T ρ :=
  fun ΔΞ hΔ ↦ (Matrix.spectralNorm_le_frobenius_norm ΔΞ).trans hΔ

/-- Monotonicity of `spectralBall` with respect to the radius `ρ`. -/
theorem spectralBall_mono {n T : ℕ} {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    spectralBall n T ρ₁ ⊆ spectralBall n T ρ₂ :=
  fun _ hΔ ↦ hΔ.trans hρ

/-- Constrained MLE uncertainty radius `ρ(δ) = ‖Σξ^{1/2}‖ * √Q`. -/
noncomputable def mleUncertaintyRadius (normSigmaHalf Qval : ℝ) : ℝ :=
  normSigmaHalf * Real.sqrt Qval

/-- Definitional expansion of `mleUncertaintyRadius`. -/
theorem mleUncertaintyRadius_def (normSigmaHalf Qval : ℝ) :
    mleUncertaintyRadius normSigmaHalf Qval = normSigmaHalf * Real.sqrt Qval :=
  rfl

end Papers.arxiv_2408_02777
