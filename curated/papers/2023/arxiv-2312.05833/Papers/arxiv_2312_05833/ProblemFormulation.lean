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

public import PaperLib.Analysis.Matrix.Loewner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import TauCeti.Analysis.Matrix.Sqrt

/-!
# Problem Formulation and Moment Reformulation for Covariance Control

This module formalizes Section 2 of Joshua Pilipovsky and Panagiotis Tsiotras, *Data-Driven Robust
Covariance Control for Uncertain Linear Systems* (`arXiv:2312.05833v1`), in standard Lean axioms:

1. **Discrete-Time Stochastic LTI System and Quadratic Objective**:
   Single-step state transition `ltiNextState`, recursive state trajectory `ltiStateTraj`, stage
   quadratic cost `stageQuadCost`, finite-horizon expected quadratic cost `expectedQuadCost`, and
   affine state-feedback control law `feedbackControl`.
2. **Decoupled Mean and Covariance Dynamics and Cost**:
   Open-loop mean dynamics `meanNext`, `IsMeanTrajectory`, `IsMeanBoundary`, process disturbance
   covariance `noiseCov`, closed-loop covariance dynamics `covNext`, `IsCovTrajectory`,
   `IsCovBoundary`, recursive closed-loop actual covariance trajectory `actualCovTraj`, decoupled
   objectives `meanCost` and `covCost`, Loewner monotonicity (`covNext_mono`,
   `actualCovTraj_le_of_step_le`, `covCost_mono_sig`), Bochner-integral moment propagation and
   cost decoupling ($J = J_\mu + J_\Sigma$), and feasibility/optimality predicates
   (`IsMeanSteeringFeasible`, `IsMeanSteeringOptimal`, `IsCovSteeringFeasible`,
   `IsCovSteeringOptimal`).

## Main declarations

- `ltiNextState`, `ltiStateTraj`, `stageQuadCost`, `expectedQuadCost`, `feedbackControl`
- `meanNext`, `IsMeanTrajectory`, `IsMeanBoundary`, `noiseCov`, `covNext`, `IsCovTrajectory`,
  `IsCovBoundary`, `actualCovTraj`, `covNext_mono`, `actualCovTraj_le_of_step_le`
- `meanCost`, `covCost`, `covCost_mono_sig`, `stageQuadCost_feedbackControl`,
  `vecMulVec_ltiNextState_feedbackControl_sub_meanNext`, `integral_ltiNextState_feedbackControl`,
  `integral_vecMulVec_ltiNextState_feedbackControl`, `integral_stageQuadCost_feedbackControl`,
  `expectedQuadCost_feedbackControl_eq_add`
- `IsMeanSteeringFeasible`, `IsMeanSteeringOptimal`, `IsCovSteeringFeasible`,
  `IsCovSteeringOptimal`

## Source correspondence

- Section 2, Subsections 2.2–2.3: `\label{eq:1}`, Problem 1, Problem 2,
  Problem 3.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix MatrixOrder

namespace Papers.arxiv_2312_05833

section PrivateHelpers

private lemma dotProduct_mulVec_symm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (x y : ι → ℝ) : x ⬝ᵥ M *ᵥ y = y ⬝ᵥ M *ᵥ x := by
  rw [dotProduct_mulVec, dotProduct_comm, ← mulVec_transpose, hM.eq]

private lemma dotProduct_add_mulVec_of_isSymm {ι : Type*} [Fintype ι] {M : Matrix ι ι ℝ}
    (hM : M.IsSymm) (a b : ι → ℝ) :
    (a + b) ⬝ᵥ M *ᵥ (a + b) = a ⬝ᵥ M *ᵥ a + b ⬝ᵥ M *ᵥ b + 2 * (a ⬝ᵥ M *ᵥ b) := by
  simp only [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_mulVec_symm hM b a]; ring

private lemma dotProduct_mulVec_eq_sum {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M : Matrix ι₁ ι₂ ℝ) (u : ι₁ → ℝ) (w : ι₂ → ℝ) :
    u ⬝ᵥ M *ᵥ w = ∑ j : ι₂, (Mᵀ *ᵥ u) j * w j := by
  rw [dotProduct_mulVec, ← mulVec_transpose, dotProduct]

private lemma integrable_dotProduct_mulVec {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
    [Fintype ι₁] [Fintype ι₂] {μ : Measure Ω} (M : Matrix ι₁ ι₂ ℝ) (u : ι₁ → ℝ)
    {Y : Ω → ι₂ → ℝ} (hY : ∀ j, Integrable (fun ω ↦ Y ω j) μ) :
    Integrable (fun ω ↦ u ⬝ᵥ M *ᵥ Y ω) μ := by
  simp_rw [dotProduct_mulVec_eq_sum M u]
  exact integrable_finsetSum Finset.univ fun i _ ↦ (hY i).const_mul _

private lemma integral_dotProduct_mulVec_eq_zero {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω]
    [Fintype ι₁] [Fintype ι₂] {μ : Measure Ω} (M : Matrix ι₁ ι₂ ℝ) (u : ι₁ → ℝ)
    {Y : Ω → ι₂ → ℝ} (hY : ∀ j, Integrable (fun ω ↦ Y ω j) μ) (hY0 : ∀ j, ∫ ω, Y ω j ∂μ = 0) :
    ∫ ω, u ⬝ᵥ M *ᵥ Y ω ∂μ = 0 := by
  simp_rw [dotProduct_mulVec_eq_sum M u]
  rw [integral_finsetSum Finset.univ fun i _ ↦ (hY i).const_mul _]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [integral_const_mul, hY0 i, mul_zero]

private lemma trace_mul_vecMulVec {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (a b : ι → ℝ) :
    (M * vecMulVec a b).trace = b ⬝ᵥ M *ᵥ a := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma vecMulVec_mulVec {ι₁ ι₂ ι₃ ι₄ : Type*} [Fintype ι₂] [Fintype ι₄]
    (A : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₃ ι₄ ℝ) (x : ι₂ → ℝ) (y : ι₄ → ℝ) :
    vecMulVec (A *ᵥ x) (B *ᵥ y) = A * vecMulVec x y * Bᵀ := by
  ext i j
  simp only [vecMulVec_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec,
    dotProduct, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

private lemma vecMulVec_add {ι₁ ι₂ : Type*} (a₁ a₂ : ι₁ → ℝ) (b₁ b₂ : ι₂ → ℝ) :
    vecMulVec (a₁ + a₂) (b₁ + b₂) =
      vecMulVec a₁ b₁ + vecMulVec a₁ b₂ + vecMulVec a₂ b₁ + vecMulVec a₂ b₂ := by
  ext i j; simp only [vecMulVec_apply, Pi.add_apply, Matrix.add_apply]; ring

private lemma trace_mul_nonneg_of_posSemidef {ι : Type*} [Fintype ι]
    {R M : Matrix ι ι ℝ} (hR : R.PosSemidef) (hM : M.PosSemidef) : 0 ≤ (R * M).trace := by
  classical
  rw [← hM.trace_sqrt_mul_mul_sqrt R]
  have hsqrt : (CFC.sqrt M).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian
  have hpsd : (CFC.sqrt M * R * CFC.sqrt M).PosSemidef := by
    simpa only [hsqrt.eq] using hR.conjTranspose_mul_mul_same (CFC.sqrt M)
  exact hpsd.trace_nonneg

private lemma integral_mulVec_apply {Ω ι₁ ι₂ : Type*} [MeasurableSpace Ω] [Fintype ι₂]
    {μ : Measure Ω} (A : Matrix ι₁ ι₂ ℝ) {Y : Ω → ι₂ → ℝ}
    (hY : ∀ j, Integrable (fun ω ↦ Y ω j) μ) (i : ι₁) :
    ∫ ω, (A *ᵥ Y ω) i ∂μ = (A *ᵥ fun j ↦ ∫ ω, Y ω j ∂μ) i := by
  simp only [Matrix.mulVec, dotProduct]
  rw [integral_finsetSum Finset.univ fun j _ ↦ (hY j).const_mul (A i j)]
  exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul (A i j) _

private lemma integrable_mul_mul_entry {Ω ι₁ ι₂ ι₃ ι₄ : Type*} [MeasurableSpace Ω]
    [Fintype ι₂] [Fintype ι₃] {μ : Measure Ω} (L : Matrix ι₁ ι₂ ℝ) {M : Ω → Matrix ι₂ ι₃ ℝ}
    (R : Matrix ι₃ ι₄ ℝ) (hM : ∀ a b, Integrable (fun ω ↦ M ω a b) μ) (i : ι₁) (j : ι₄) :
    Integrable (fun ω ↦ (L * M ω * R) i j) μ := by
  simp only [Matrix.mul_apply]
  refine integrable_finsetSum Finset.univ fun b _ ↦ ?_
  exact (integrable_finsetSum Finset.univ fun a _ ↦ (hM a b).const_mul (L i a)).mul_const (R b j)

private lemma integral_mul_mul_entry {Ω ι₁ ι₂ ι₃ ι₄ : Type*} [MeasurableSpace Ω]
    [Fintype ι₂] [Fintype ι₃] {μ : Measure Ω} (L : Matrix ι₁ ι₂ ℝ) {M : Ω → Matrix ι₂ ι₃ ℝ}
    (R : Matrix ι₃ ι₄ ℝ) (hM : ∀ a b, Integrable (fun ω ↦ M ω a b) μ) (i : ι₁) (j : ι₄) :
    ∫ ω, (L * M ω * R) i j ∂μ = (L * Matrix.of (fun a b ↦ ∫ ω, M ω a b ∂μ) * R) i j := by
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [integral_finsetSum Finset.univ fun b _ ↦
    (integrable_finsetSum Finset.univ fun a _ ↦ (hM a b).const_mul (L i a)).mul_const (R b j)]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [integral_mul_const, integral_finsetSum Finset.univ fun a _ ↦ (hM a b).const_mul (L i a)]
  congr 1; exact Finset.sum_congr rfl fun a _ ↦ integral_const_mul (L i a) _

private lemma integral_trace_of_integrable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {M : Ω → Matrix ι ι ℝ} (hM : ∀ i j, Integrable (fun ω ↦ M ω i j) μ) :
    ∫ ω, (M ω).trace ∂μ = (Matrix.of fun i j ↦ ∫ ω, M ω i j ∂μ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.of_apply]
  exact integral_finsetSum Finset.univ fun i _ ↦ hM i i

end PrivateHelpers

/-! ### Section 2: Problem Statement and Moment Reformulation -/

section ProblemStatement
variable {n m d : Type*}

/-- Single-step discrete-time stochastic LTI state transition $x_{k+1} = A x_k + B u_k + D w_k$. -/
def ltiNextState [Fintype n] [Fintype m] [Fintype d] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (D : Matrix n d ℝ) (x : n → ℝ) (u : m → ℝ) (w : d → ℝ) : n → ℝ := A *ᵥ x + B *ᵥ u + D *ᵥ w

/-- Definitional expansion of `ltiNextState`. -/
theorem ltiNextState_def [Fintype n] [Fintype m] [Fintype d] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (D : Matrix n d ℝ) (x : n → ℝ) (u : m → ℝ) (w : d → ℝ) :
    ltiNextState A B D x u w = A *ᵥ x + B *ᵥ u + D *ᵥ w := rfl

@[simp, grind =] theorem ltiNextState_apply [Fintype n] [Fintype m] [Fintype d] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (D : Matrix n d ℝ) (x : n → ℝ) (u : m → ℝ) (w : d → ℝ) (i : n) :
    ltiNextState A B D x u w i = (A *ᵥ x) i + (B *ᵥ u) i + (D *ᵥ w) i := rfl

@[simp] theorem ltiNextState_zero [Fintype n] [Fintype m] [Fintype d] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (D : Matrix n d ℝ) : ltiNextState A B D 0 0 0 = 0 := by
  simp [ltiNextState_def]

/-- Recursive state trajectory $x_k$ of the discrete-time LTI system from initial state $x_0$. -/
def ltiStateTraj [Fintype n] [Fintype m] [Fintype d] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (D : Matrix n d ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (w : ℕ → d → ℝ) : ℕ → n → ℝ
  | 0 => x₀
  | k + 1 => ltiNextState A B D (ltiStateTraj A B D x₀ u w k) (u k) (w k)

@[simp, grind =] theorem ltiStateTraj_zero [Fintype n] [Fintype m] [Fintype d] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (D : Matrix n d ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (w : ℕ → d → ℝ) :
    ltiStateTraj A B D x₀ u w 0 = x₀ := rfl

@[simp, grind =] theorem ltiStateTraj_succ [Fintype n] [Fintype m] [Fintype d] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (D : Matrix n d ℝ) (x₀ : n → ℝ) (u : ℕ → m → ℝ) (w : ℕ → d → ℝ) (k : ℕ) :
    ltiStateTraj A B D x₀ u w (k + 1) =
      ltiNextState A B D (ltiStateTraj A B D x₀ u w k) (u k) (w k) := rfl

/-- Stage quadratic cost $x^\top Q x + u^\top R u$ for state weight `Q` and control weight `R`. -/
def stageQuadCost [Fintype n] [Fintype m] (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (x : n → ℝ) (u : m → ℝ) : ℝ := x ⬝ᵥ Q *ᵥ x + u ⬝ᵥ R *ᵥ u

/-- Definitional expansion of `stageQuadCost`. -/
theorem stageQuadCost_def [Fintype n] [Fintype m] (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (x : n → ℝ) (u : m → ℝ) : stageQuadCost Q R x u = x ⬝ᵥ Q *ᵥ x + u ⬝ᵥ R *ᵥ u := rfl

@[simp] theorem stageQuadCost_zero [Fintype n] [Fintype m] (Q : Matrix n n ℝ) (R : Matrix m m ℝ) :
    stageQuadCost Q R 0 0 = 0 := by simp [stageQuadCost_def]

/-- When `Q` and `R` are positive semidefinite, `stageQuadCost Q R x u` is nonnegative. -/
theorem stageQuadCost_nonneg [Fintype n] [Fintype m] {Q : Matrix n n ℝ} {R : Matrix m m ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (x : n → ℝ) (u : m → ℝ) :
    0 ≤ stageQuadCost Q R x u := by
  rw [stageQuadCost_def]
  exact add_nonneg (by simpa only [star_trivial] using hQ.dotProduct_mulVec_nonneg x)
    (by simpa only [star_trivial] using hR.dotProduct_mulVec_nonneg u)

/-- Expected finite-horizon quadratic cost
$J = \mathbb{E}[\sum_{k=0}^{N-1} (x_k^\top Q_k x_k + u_k^\top R_k u_k)]$ over `(Ω, μ)`. -/
def expectedQuadCost [Fintype n] [Fintype m] {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (N : ℕ) (Q : Fin N → Matrix n n ℝ) (R : Fin N → Matrix m m ℝ)
    (X : ℕ → Ω → n → ℝ) (U : ℕ → Ω → m → ℝ) : ℝ :=
  ∫ ω, (∑ k : Fin N, stageQuadCost (Q k) (R k) (X k.1 ω) (U k.1 ω)) ∂μ

/-- Definitional expansion of `expectedQuadCost`. -/
theorem expectedQuadCost_def [Fintype n] [Fintype m] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (N : ℕ) (Q : Fin N → Matrix n n ℝ) (R : Fin N → Matrix m m ℝ)
    (X : ℕ → Ω → n → ℝ) (U : ℕ → Ω → m → ℝ) :
    expectedQuadCost μ N Q R X U =
      ∫ ω, (∑ k : Fin N, stageQuadCost (Q k) (R k) (X k.1 ω) (U k.1 ω)) ∂μ := rfl

@[simp] theorem expectedQuadCost_zero_horizon [Fintype n] [Fintype m] {Ω : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) (Q : Fin 0 → Matrix n n ℝ) (R : Fin 0 → Matrix m m ℝ)
    (X : ℕ → Ω → n → ℝ) (U : ℕ → Ω → m → ℝ) : expectedQuadCost μ 0 Q R X U = 0 := by
  simp [expectedQuadCost_def]

/-- Affine state-feedback control law $u_k = K_k (x_k - \mu_k) + v_k$. -/
def feedbackControl [Fintype n] (K : Matrix m n ℝ) (mean : n → ℝ) (v : m → ℝ) (x : n → ℝ) :
    m → ℝ := K *ᵥ (x - mean) + v

/-- Definitional expansion of `feedbackControl`. -/
theorem feedbackControl_def [Fintype n] (K : Matrix m n ℝ) (mean : n → ℝ) (v : m → ℝ)
    (x : n → ℝ) : feedbackControl K mean v x = K *ᵥ (x - mean) + v := rfl

@[simp, grind =] theorem feedbackControl_apply [Fintype n] (K : Matrix m n ℝ) (mean : n → ℝ)
    (v : m → ℝ) (x : n → ℝ) (i : m) : feedbackControl K mean v x i = (K *ᵥ (x - mean)) i + v i :=
  rfl

@[simp, grind =] theorem feedbackControl_self [Fintype n] (K : Matrix m n ℝ) (mean : n → ℝ)
    (v : m → ℝ) : feedbackControl K mean v mean = v := by simp [feedbackControl_def]

@[simp, grind =] theorem feedbackControl_sub_feedforward [Fintype n] (K : Matrix m n ℝ)
    (mean : n → ℝ) (v : m → ℝ) (x : n → ℝ) : feedbackControl K mean v x - v = K *ᵥ (x - mean) :=
  add_sub_cancel_right (K *ᵥ (x - mean)) v

/-- Closed-loop state transition decomposition under `feedbackControl`. -/
theorem ltiNextState_feedbackControl [Fintype n] [Fintype m] [Fintype d]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix n d ℝ) (K : Matrix m n ℝ)
    (mean : n → ℝ) (v : m → ℝ) (x : n → ℝ) (w : d → ℝ) :
    ltiNextState A B D x (feedbackControl K mean v x) w =
      (A *ᵥ mean + B *ᵥ v) + ((A + B * K) *ᵥ (x - mean) + D *ᵥ w) := by
  have hx : A *ᵥ x = A *ᵥ mean + A *ᵥ (x - mean) := by rw [← mulVec_add, add_sub_cancel]
  rw [ltiNextState_def, feedbackControl_def, hx, mulVec_add, add_mulVec, mulVec_mulVec]; abel

/-- One-step open-loop mean transition $\mu_{k+1} = A \mu_k + B v_k$. -/
def meanNext [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (mean : n → ℝ) (v : m → ℝ) : n → ℝ := A *ᵥ mean + B *ᵥ v

/-- Definitional expansion of `meanNext`. -/
theorem meanNext_def [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (mean : n → ℝ) (v : m → ℝ) : meanNext A B mean v = A *ᵥ mean + B *ᵥ v := rfl

@[simp, grind =] theorem meanNext_apply [Fintype n] [Fintype m] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (mean : n → ℝ) (v : m → ℝ) (i : n) :
    meanNext A B mean v i = (A *ᵥ mean) i + (B *ᵥ v) i := rfl

/-- Closed-loop state deviation $x_{k+1} - \mu_{k+1} = (A + B K_k)(x_k - \mu_k) + D w_k$. -/
theorem ltiNextState_feedbackControl_sub_meanNext [Fintype n] [Fintype m] [Fintype d]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix n d ℝ) (K : Matrix m n ℝ)
    (mean : n → ℝ) (v : m → ℝ) (x : n → ℝ) (w : d → ℝ) :
    ltiNextState A B D x (feedbackControl K mean v x) w - meanNext A B mean v =
      (A + B * K) *ᵥ (x - mean) + D *ᵥ w := by
  rw [ltiNextState_feedbackControl, meanNext_def, add_sub_cancel_left]

/-- Finite-horizon mean dynamics $\mu_{k+1} = A \mu_k + B v_k$ for all $k < N$. -/
def IsMeanTrajectory [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (N : ℕ)
    (mean : ℕ → n → ℝ) (v : Fin N → m → ℝ) : Prop :=
  ∀ k : Fin N, mean (k.1 + 1) = meanNext A B (mean k.1) (v k)

/-- Definitional expansion of `IsMeanTrajectory`. -/
theorem isMeanTrajectory_def [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (N : ℕ) (mean : ℕ → n → ℝ) (v : Fin N → m → ℝ) :
    IsMeanTrajectory A B N mean v ↔
      ∀ k : Fin N, mean (k.1 + 1) = meanNext A B (mean k.1) (v k) := Iff.rfl

@[simp, grind =] theorem isMeanTrajectory_iff [Fintype n] [Fintype m] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {N : ℕ} {mean : ℕ → n → ℝ} {v : Fin N → m → ℝ} :
    IsMeanTrajectory A B N mean v ↔
      ∀ k : Fin N, mean (k.1 + 1) = meanNext A B (mean k.1) (v k) := Iff.rfl

/-- Initial and terminal mean boundary conditions $\mu_0 = \mu_i$ and $\mu_N = \mu_f$. -/
def IsMeanBoundary (N : ℕ) (μ_i μ_f : n → ℝ) (mean : ℕ → n → ℝ) : Prop :=
  mean 0 = μ_i ∧ mean N = μ_f

/-- Definitional expansion of `IsMeanBoundary`. -/
theorem isMeanBoundary_def (N : ℕ) (μ_i μ_f : n → ℝ) (mean : ℕ → n → ℝ) :
    IsMeanBoundary N μ_i μ_f mean ↔ mean 0 = μ_i ∧ mean N = μ_f := Iff.rfl

@[simp, grind =] theorem isMeanBoundary_iff {N : ℕ} {μ_i μ_f : n → ℝ} {mean : ℕ → n → ℝ} :
    IsMeanBoundary N μ_i μ_f mean ↔ mean 0 = μ_i ∧ mean N = μ_f := Iff.rfl

/-- Process disturbance covariance matrix $\Sigma_\xi = D D^\top$. -/
def noiseCov [Fintype d] (D : Matrix n d ℝ) : Matrix n n ℝ := D * Dᵀ

/-- Definitional expansion of `noiseCov`. -/
theorem noiseCov_def [Fintype d] (D : Matrix n d ℝ) : noiseCov D = D * Dᵀ := rfl

@[simp, grind =] theorem noiseCov_apply [Fintype d] (D : Matrix n d ℝ) (i j : n) :
    noiseCov D i j = (D * Dᵀ) i j := rfl

/-- `noiseCov D` is symmetric for every `D`. -/
theorem isSymm_noiseCov [Fintype d] (D : Matrix n d ℝ) : (noiseCov D).IsSymm := by
  rw [noiseCov_def, IsSymm, transpose_mul, transpose_transpose]

/-- `noiseCov D` is positive semidefinite for every `D`. -/
theorem posSemidef_noiseCov [Fintype d] (D : Matrix n d ℝ) :
    (noiseCov D).PosSemidef := by
  rw [noiseCov_def, ← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_self_mul_conjTranspose D

/-- One-step closed-loop state covariance propagation
$\Sigma_{k+1} = (A + B K_k) \Sigma_k (A + B K_k)^\top + D D^\top$. -/
def covNext [Fintype n] [Fintype m] [Fintype d] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (D : Matrix n d ℝ) (Sig : Matrix n n ℝ) (K : Matrix m n ℝ) : Matrix n n ℝ :=
  (A + B * K) * Sig * (A + B * K)ᵀ + noiseCov D

/-- Definitional expansion of `covNext`. -/
theorem covNext_def [Fintype n] [Fintype m] [Fintype d] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (D : Matrix n d ℝ) (Sig : Matrix n n ℝ) (K : Matrix m n ℝ) :
    covNext A B D Sig K = (A + B * K) * Sig * (A + B * K)ᵀ + noiseCov D := rfl

@[simp, grind =] theorem covNext_apply [Fintype n] [Fintype m] [Fintype d] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (D : Matrix n d ℝ) (Sig : Matrix n n ℝ) (K : Matrix m n ℝ) (i j : n) :
    covNext A B D Sig K i j = ((A + B * K) * Sig * (A + B * K)ᵀ + noiseCov D) i j := rfl

/-- `covNext` preserves matrix symmetry. -/
theorem isSymm_covNext [Fintype n] [Fintype m] [Fintype d] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (D : Matrix n d ℝ) {Sig : Matrix n n ℝ} (hSig : Sig.IsSymm) (K : Matrix m n ℝ) :
    (covNext A B D Sig K).IsSymm := by
  rw [covNext_def]; refine IsSymm.add ?_ (isSymm_noiseCov D)
  rw [IsSymm, transpose_mul, transpose_mul, transpose_transpose, hSig.eq, Matrix.mul_assoc]

/-- `covNext` preserves positive semidefiniteness. -/
theorem posSemidef_covNext [Fintype n] [Fintype m] [Fintype d] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (D : Matrix n d ℝ) {Sig : Matrix n n ℝ} (hSig : Sig.PosSemidef)
    (K : Matrix m n ℝ) : (covNext A B D Sig K).PosSemidef := by
  rw [covNext_def, ← conjTranspose_eq_transpose_of_trivial]
  exact (hSig.mul_mul_conjTranspose_same (A + B * K)).add (posSemidef_noiseCov D)

/-- If `Sig` is positive definite and `A + B * K` is invertible, `covNext A B D Sig K` is positive
definite. -/
theorem posDef_covNext_of_isUnit [Fintype n] [DecidableEq n] [Fintype m] [Fintype d]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix n d ℝ)
    {Sig : Matrix n n ℝ} (hSig : Sig.PosDef) {K : Matrix m n ℝ} (hCL : IsUnit (A + B * K)) :
    (covNext A B D Sig K).PosDef := by
  rw [covNext_def, ← conjTranspose_eq_transpose_of_trivial]
  exact (hSig.mul_mul_conjTranspose_same (vecMul_injective_iff_isUnit.mpr hCL)).add_posSemidef
    (posSemidef_noiseCov D)

/-- If `Sig` is positive semidefinite and `noiseCov D` is positive definite, `covNext A B D Sig K`
is positive definite. -/
theorem posDef_covNext_of_posDef_noiseCov [Fintype n] [Fintype m] [Fintype d]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix n d ℝ)
    {Sig : Matrix n n ℝ} (hSig : Sig.PosSemidef) (K : Matrix m n ℝ) (hD : (noiseCov D).PosDef) :
    (covNext A B D Sig K).PosDef := by
  rw [covNext_def, ← conjTranspose_eq_transpose_of_trivial]
  exact Matrix.PosDef.posSemidef_add (hSig.mul_mul_conjTranspose_same (A + B * K)) hD

/-- `covNext` is monotone in the state covariance matrix with respect to the Loewner order. -/
theorem covNext_mono [Fintype n] [Fintype m] [Fintype d] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (D : Matrix n d ℝ) {Sig₁ Sig₂ : Matrix n n ℝ} (hSig : Sig₁ ≤ Sig₂) (K : Matrix m n ℝ) :
    covNext A B D Sig₁ K ≤ covNext A B D Sig₂ K := by
  rw [covNext_def, covNext_def, Matrix.le_iff]
  have hdiff : ((A + B * K) * Sig₂ * (A + B * K)ᵀ + noiseCov D) -
      ((A + B * K) * Sig₁ * (A + B * K)ᵀ + noiseCov D) =
      (A + B * K) * (Sig₂ - Sig₁) * (A + B * K)ᴴ := by
    rw [conjTranspose_eq_transpose_of_trivial, add_sub_add_right_eq_sub,
      Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff]
  exact (Matrix.le_iff.mp hSig).mul_mul_conjTranspose_same (A + B * K)

/-- Finite-horizon covariance dynamics
$\Sigma_{k+1} = (A + B K_k)\Sigma_k(A + B K_k)^\top + D D^\top$ for all $k < N$. -/
def IsCovTrajectory [Fintype n] [Fintype m] [Fintype d] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (D : Matrix n d ℝ) (N : ℕ) (Sig : ℕ → Matrix n n ℝ) (K : Fin N → Matrix m n ℝ) : Prop :=
  ∀ k : Fin N, Sig (k.1 + 1) = covNext A B D (Sig k.1) (K k)

/-- Definitional expansion of `IsCovTrajectory`. -/
theorem isCovTrajectory_def [Fintype n] [Fintype m] [Fintype d] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (D : Matrix n d ℝ) (N : ℕ) (Sig : ℕ → Matrix n n ℝ)
    (K : Fin N → Matrix m n ℝ) :
    IsCovTrajectory A B D N Sig K ↔
      ∀ k : Fin N, Sig (k.1 + 1) = covNext A B D (Sig k.1) (K k) := Iff.rfl

@[simp, grind =] theorem isCovTrajectory_iff [Fintype n] [Fintype m] [Fintype d] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {D : Matrix n d ℝ} {N : ℕ} {Sig : ℕ → Matrix n n ℝ}
    {K : Fin N → Matrix m n ℝ} :
    IsCovTrajectory A B D N Sig K ↔
      ∀ k : Fin N, Sig (k.1 + 1) = covNext A B D (Sig k.1) (K k) := Iff.rfl

/-- Along any covariance trajectory starting from a positive semidefinite initial covariance
`Sig 0`, every covariance `Sig k` for `k ≤ N` is positive semidefinite. -/
theorem IsCovTrajectory.posSemidef_of_le [Fintype n] [Fintype m] [Fintype d]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {D : Matrix n d ℝ} {N : ℕ}
    {Sig : ℕ → Matrix n n ℝ} {K : Fin N → Matrix m n ℝ}
    (hTraj : IsCovTrajectory A B D N Sig K) (hSig₀ : (Sig 0).PosSemidef) :
    ∀ {k : ℕ}, k ≤ N → (Sig k).PosSemidef
  | 0, _ => hSig₀
  | k + 1, hk => by
    have hkN : k < N := Nat.lt_of_succ_le hk
    rw [hTraj ⟨k, hkN⟩]
    exact posSemidef_covNext A B D (hTraj.posSemidef_of_le hSig₀ (le_of_lt hkN)) (K ⟨k, hkN⟩)

/-- Actual closed-loop state covariance trajectory propagated recursively from initial covariance
`Sig_i` under feedback gains `K` over horizon `N`. -/
def actualCovTraj [Fintype n] [Fintype m] [Fintype d] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (D : Matrix n d ℝ) (N : ℕ) (Sig_i : Matrix n n ℝ) (K : Fin N → Matrix m n ℝ) :
    ℕ → Matrix n n ℝ
  | 0 => Sig_i
  | k + 1 =>
    if hk : k < N then covNext A B D (actualCovTraj A B D N Sig_i K k) (K ⟨k, hk⟩)
    else actualCovTraj A B D N Sig_i K k

@[simp, grind =] theorem actualCovTraj_zero [Fintype n] [Fintype m] [Fintype d]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix n d ℝ) (N : ℕ) (Sig_i : Matrix n n ℝ)
    (K : Fin N → Matrix m n ℝ) :
    actualCovTraj A B D N Sig_i K 0 = Sig_i := rfl

@[simp, grind =] theorem actualCovTraj_succ_of_lt [Fintype n] [Fintype m] [Fintype d]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix n d ℝ) (N : ℕ) (Sig_i : Matrix n n ℝ)
    (K : Fin N → Matrix m n ℝ) {k : ℕ} (hk : k < N) :
    actualCovTraj A B D N Sig_i K (k + 1) =
      covNext A B D (actualCovTraj A B D N Sig_i K k) (K ⟨k, hk⟩) := by
  simp [actualCovTraj, hk]

/-- The recursively propagated closed-loop covariance trajectory `actualCovTraj` satisfies the
exact finite-horizon covariance dynamics `IsCovTrajectory`. -/
theorem isCovTrajectory_actualCovTraj [Fintype n] [Fintype m] [Fintype d]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix n d ℝ) (N : ℕ) (Sig_i : Matrix n n ℝ)
    (K : Fin N → Matrix m n ℝ) :
    IsCovTrajectory A B D N (actualCovTraj A B D N Sig_i K) K :=
  fun k ↦ actualCovTraj_succ_of_lt A B D N Sig_i K k.2

/-- Multi-step covariance domination: if `Sig_i ≤ Sig 0` and the upper-bound sequence `Sig`
satisfies the one-step relaxed inequality `covNext A B D (Sig k.1) (K k) ≤ Sig (k.1 + 1)` for
all `k : Fin N`, then `actualCovTraj A B D N Sig_i K k ≤ Sig k` for all `k ≤ N`. -/
theorem actualCovTraj_le_of_step_le [Fintype n] [Fintype m] [Fintype d]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {D : Matrix n d ℝ} {N : ℕ}
    {Sig_i : Matrix n n ℝ} {Sig : ℕ → Matrix n n ℝ} {K : Fin N → Matrix m n ℝ}
    (h0 : Sig_i ≤ Sig 0)
    (hStep : ∀ k : Fin N, covNext A B D (Sig k.1) (K k) ≤ Sig (k.1 + 1)) :
    ∀ {k : ℕ}, k ≤ N → actualCovTraj A B D N Sig_i K k ≤ Sig k
  | 0, _ => by rw [actualCovTraj_zero]; exact h0
  | k + 1, hk => by
    have hkN : k < N := Nat.lt_of_succ_le hk
    rw [actualCovTraj_succ_of_lt A B D N Sig_i K hkN]
    exact le_trans
      (covNext_mono A B D (actualCovTraj_le_of_step_le h0 hStep (le_of_lt hkN)) (K ⟨k, hkN⟩))
      (hStep ⟨k, hkN⟩)

/-- Initial and terminal covariance boundary conditions $\Sigma_0 = \Sigma_i$ and
$\Sigma_N = \Sigma_f$. -/
def IsCovBoundary (N : ℕ) (Sig_i Sig_f : Matrix n n ℝ) (Sig : ℕ → Matrix n n ℝ) : Prop :=
  Sig 0 = Sig_i ∧ Sig N = Sig_f

/-- Definitional expansion of `IsCovBoundary`. -/
theorem isCovBoundary_def (N : ℕ) (Sig_i Sig_f : Matrix n n ℝ) (Sig : ℕ → Matrix n n ℝ) :
    IsCovBoundary N Sig_i Sig_f Sig ↔ Sig 0 = Sig_i ∧ Sig N = Sig_f := Iff.rfl

@[simp, grind =] theorem isCovBoundary_iff {N : ℕ} {Sig_i Sig_f : Matrix n n ℝ}
    {Sig : ℕ → Matrix n n ℝ} :
    IsCovBoundary N Sig_i Sig_f Sig ↔ Sig 0 = Sig_i ∧ Sig N = Sig_f := Iff.rfl

/-- Finite-horizon mean steering cost
$J_\mu = \sum_{k=0}^{N-1} (\mu_k^\top Q_k \mu_k + v_k^\top R_k v_k)$. -/
def meanCost [Fintype n] [Fintype m] (N : ℕ) (Q : Fin N → Matrix n n ℝ) (R : Fin N → Matrix m m ℝ)
    (mean : ℕ → n → ℝ) (v : Fin N → m → ℝ) : ℝ :=
  ∑ k : Fin N, (mean k.1 ⬝ᵥ Q k *ᵥ mean k.1 + v k ⬝ᵥ R k *ᵥ v k)

/-- Definitional expansion of `meanCost`. -/
theorem meanCost_def [Fintype n] [Fintype m] (N : ℕ) (Q : Fin N → Matrix n n ℝ)
    (R : Fin N → Matrix m m ℝ) (mean : ℕ → n → ℝ) (v : Fin N → m → ℝ) :
    meanCost N Q R mean v =
      ∑ k : Fin N, (mean k.1 ⬝ᵥ Q k *ᵥ mean k.1 + v k ⬝ᵥ R k *ᵥ v k) := rfl

/-- When all `Q k` and `R k` are positive semidefinite, `meanCost N Q R mean v` is nonnegative. -/
theorem meanCost_nonneg [Fintype n] [Fintype m] {N : ℕ} {Q : Fin N → Matrix n n ℝ}
    {R : Fin N → Matrix m m ℝ} (hQ : ∀ k, (Q k).PosSemidef) (hR : ∀ k, (R k).PosSemidef)
    (mean : ℕ → n → ℝ) (v : Fin N → m → ℝ) : 0 ≤ meanCost N Q R mean v :=
  Finset.sum_nonneg fun k _ ↦ stageQuadCost_nonneg (hQ k) (hR k) (mean k.1) (v k)

/-- Finite-horizon covariance steering cost
$J_\Sigma = \sum_{k=0}^{N-1} (\mathrm{tr}(Q_k \Sigma_k) + \mathrm{tr}(R_k K_k \Sigma_k K_k^\top))$.
-/
def covCost [Fintype n] [Fintype m] (N : ℕ) (Q : Fin N → Matrix n n ℝ) (R : Fin N → Matrix m m ℝ)
    (Sig : ℕ → Matrix n n ℝ) (K : Fin N → Matrix m n ℝ) : ℝ :=
  ∑ k : Fin N, ((Q k * Sig k.1).trace + (R k * K k * Sig k.1 * (K k)ᵀ).trace)

/-- Definitional expansion of `covCost`. -/
theorem covCost_def [Fintype n] [Fintype m] (N : ℕ) (Q : Fin N → Matrix n n ℝ)
    (R : Fin N → Matrix m m ℝ) (Sig : ℕ → Matrix n n ℝ) (K : Fin N → Matrix m n ℝ) :
    covCost N Q R Sig K =
      ∑ k : Fin N, ((Q k * Sig k.1).trace + (R k * K k * Sig k.1 * (K k)ᵀ).trace) := rfl

/-- When `Q k`, `R k`, and `Sig k.1` are positive semidefinite, `covCost N Q R Sig K` is
nonnegative. -/
theorem covCost_nonneg [Fintype n] [Fintype m] {N : ℕ} {Q : Fin N → Matrix n n ℝ}
    {R : Fin N → Matrix m m ℝ} {Sig : ℕ → Matrix n n ℝ} (hQ : ∀ k, (Q k).PosSemidef)
    (hR : ∀ k, (R k).PosSemidef) (hSig : ∀ k : Fin N, (Sig k.1).PosSemidef)
    (K : Fin N → Matrix m n ℝ) : 0 ≤ covCost N Q R Sig K := by
  refine Finset.sum_nonneg fun k _ ↦ add_nonneg (trace_mul_nonneg_of_posSemidef (hQ k) (hSig k)) ?_
  have hKSig : (K k * Sig k.1 * (K k)ᵀ).PosSemidef := by
    rw [← conjTranspose_eq_transpose_of_trivial]
    exact (hSig k).mul_mul_conjTranspose_same (K k)
  simpa only [Matrix.mul_assoc] using trace_mul_nonneg_of_posSemidef (hR k) hKSig

/-- Monotonicity of `covCost` in the state covariance trajectory with respect to the Loewner order
when all stage weight matrices `Q k` and `R k` are positive semidefinite. -/
theorem covCost_mono_sig [Fintype n] [Fintype m] {N : ℕ}
    {Q : Fin N → Matrix n n ℝ} {R : Fin N → Matrix m m ℝ}
    {Sig₁ Sig₂ : ℕ → Matrix n n ℝ} (hQ : ∀ k : Fin N, (Q k).PosSemidef)
    (hR : ∀ k : Fin N, (R k).PosSemidef) (hSig : ∀ k : Fin N, Sig₁ k.1 ≤ Sig₂ k.1)
    (K : Fin N → Matrix m n ℝ) :
    covCost N Q R Sig₁ K ≤ covCost N Q R Sig₂ K := by
  rw [covCost_def, covCost_def]
  refine Finset.sum_le_sum fun k _ ↦ add_le_add ?_ ?_
  · have hdiff : (Sig₂ k.1 - Sig₁ k.1).PosSemidef := Matrix.le_iff.mp (hSig k)
    have htr := trace_mul_nonneg_of_posSemidef (hQ k) hdiff
    rw [Matrix.mul_sub, Matrix.trace_sub] at htr
    linarith
  · have hdiff : (Sig₂ k.1 - Sig₁ k.1).PosSemidef := Matrix.le_iff.mp (hSig k)
    have hKdiff : (K k * (Sig₂ k.1 - Sig₁ k.1) * (K k)ᵀ).PosSemidef := by
      rw [← conjTranspose_eq_transpose_of_trivial]
      exact hdiff.mul_mul_conjTranspose_same (K k)
    have htr := trace_mul_nonneg_of_posSemidef (hR k) hKdiff
    have hsub : R k * (K k * (Sig₂ k.1 - Sig₁ k.1) * (K k)ᵀ) =
        R k * K k * Sig₂ k.1 * (K k)ᵀ - R k * K k * Sig₁ k.1 * (K k)ᵀ := by
      simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    rw [hsub, Matrix.trace_sub] at htr
    linarith

/-- Pointwise quadratic stage cost decomposition under `u = feedbackControl K mean v x` for
symmetric weight matrices `Q` and `R`. -/
theorem stageQuadCost_feedbackControl [Fintype n] [Fintype m]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm)
    (K : Matrix m n ℝ) (mean : n → ℝ) (v : m → ℝ) (x : n → ℝ) :
    stageQuadCost Q R x (feedbackControl K mean v x) =
      (mean ⬝ᵥ Q *ᵥ mean + v ⬝ᵥ R *ᵥ v) +
        ((Q * vecMulVec (x - mean) (x - mean)).trace +
          (R * K * vecMulVec (x - mean) (x - mean) * Kᵀ).trace) +
        2 * (mean ⬝ᵥ Q *ᵥ (x - mean) + v ⬝ᵥ R *ᵥ (K *ᵥ (x - mean))) := by
  set δ : n → ℝ := x - mean
  have hx : x = mean + δ := (add_sub_cancel mean x).symm
  have hu : feedbackControl K mean v x = v + K *ᵥ δ := by rw [feedbackControl_def, add_comm]
  have hQx : x ⬝ᵥ Q *ᵥ x =
      mean ⬝ᵥ Q *ᵥ mean + (Q * vecMulVec δ δ).trace + 2 * (mean ⬝ᵥ Q *ᵥ δ) := by
    rw [hx, dotProduct_add_mulVec_of_isSymm hQ mean δ, trace_mul_vecMulVec]
  have hRu : feedbackControl K mean v x ⬝ᵥ R *ᵥ feedbackControl K mean v x =
      v ⬝ᵥ R *ᵥ v + (R * K * vecMulVec δ δ * Kᵀ).trace + 2 * (v ⬝ᵥ R *ᵥ (K *ᵥ δ)) := by
    rw [hu, dotProduct_add_mulVec_of_isSymm hR v (K *ᵥ δ),
      ← trace_mul_vecMulVec R (K *ᵥ δ) (K *ᵥ δ), vecMulVec_mulVec]
    simp only [Matrix.mul_assoc]
  rw [stageQuadCost_def, hQx, hRu]; ring

/-- Pointwise outer-product expansion of the centered next state
$x_{k+1} - \mu_{k+1} = (A + B K)(x_k - \mu_k) + D w_k$. -/
theorem vecMulVec_ltiNextState_feedbackControl_sub_meanNext [Fintype n] [Fintype m] [Fintype d]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix n d ℝ)
    (K : Matrix m n ℝ) (mean : n → ℝ) (v : m → ℝ) (x : n → ℝ) (w : d → ℝ) :
    let x_next := ltiNextState A B D x (feedbackControl K mean v x) w
    let μ_next := meanNext A B mean v
    vecMulVec (x_next - μ_next) (x_next - μ_next) =
      (A + B * K) * vecMulVec (x - mean) (x - mean) * (A + B * K)ᵀ +
        (A + B * K) * vecMulVec (x - mean) w * Dᵀ +
        D * vecMulVec w (x - mean) * (A + B * K)ᵀ +
        D * vecMulVec w w * Dᵀ := by
  intro x_next μ_next
  change vecMulVec (ltiNextState A B D x (feedbackControl K mean v x) w - meanNext A B mean v)
    (ltiNextState A B D x (feedbackControl K mean v x) w - meanNext A B mean v) = _
  rw [ltiNextState_feedbackControl_sub_meanNext, vecMulVec_add,
    vecMulVec_mulVec (A + B * K) (A + B * K), vecMulVec_mulVec (A + B * K) D,
    vecMulVec_mulVec D (A + B * K), vecMulVec_mulVec D D]

/-- **Bochner-integral mean propagation**: on a probability space `(Ω, μ)`, if the state `X` has
mean `mean` and the disturbance `W` has mean `0`, then the next state under `feedbackControl`
has expectation `meanNext A B mean v`. -/
theorem integral_ltiNextState_feedbackControl [Fintype n] [Fintype m] [Fintype d]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix n d ℝ)
    (K : Matrix m n ℝ) (mean : n → ℝ) (v : m → ℝ) {X : Ω → n → ℝ} {W : Ω → d → ℝ}
    (hX_int : ∀ i, Integrable (fun ω ↦ X ω i) μ) (hW_int : ∀ j, Integrable (fun ω ↦ W ω j) μ)
    (hX_mean : ∀ i, ∫ ω, X ω i ∂μ = mean i) (hW_mean : ∀ j, ∫ ω, W ω j ∂μ = 0) (i : n) :
    ∫ ω, ltiNextState A B D (X ω) (feedbackControl K mean v (X ω)) (W ω) i ∂μ =
      meanNext A B mean v i := by
  have hδ_int : ∀ j, Integrable (fun ω ↦ (X ω - mean) j) μ :=
    fun j ↦ (hX_int j).sub (integrable_const (mean j))
  have hδ_mean : (fun j ↦ ∫ ω, (X ω - mean) j ∂μ) = 0 := by
    ext j; simp only [Pi.sub_apply, Pi.zero_apply]
    rw [integral_sub (hX_int j) (integrable_const (mean j)), hX_mean j, integral_const,
      probReal_univ, one_smul, sub_self]
  have hCL_int : Integrable (fun ω ↦ ((A + B * K) *ᵥ (X ω - mean)) i) μ := by
    simp only [Matrix.mulVec, dotProduct]
    exact integrable_finsetSum Finset.univ fun j _ ↦ (hδ_int j).const_mul _
  have hDW_int : Integrable (fun ω ↦ (D *ᵥ W ω) i) μ := by
    simp only [Matrix.mulVec, dotProduct]
    exact integrable_finsetSum Finset.univ fun j _ ↦ (hW_int j).const_mul _
  have hpt : (fun ω ↦ ltiNextState A B D (X ω) (feedbackControl K mean v (X ω)) (W ω) i) =
      fun ω ↦ meanNext A B mean v i + (((A + B * K) *ᵥ (X ω - mean)) i + (D *ᵥ W ω) i) := by
    ext ω; simpa only [meanNext_def, Pi.add_apply] using
      congrFun (ltiNextState_feedbackControl A B D K mean v (X ω) (W ω)) i
  have hSum_int : Integrable (fun ω ↦ ((A + B * K) *ᵥ (X ω - mean)) i + (D *ᵥ W ω) i) μ :=
    hCL_int.add hDW_int
  rw [hpt, integral_add (integrable_const _) hSum_int,
    integral_add hCL_int hDW_int, integral_const, probReal_univ, one_smul,
    integral_mulVec_apply (A + B * K) hδ_int i, hδ_mean, mulVec_zero, Pi.zero_apply,
    integral_mulVec_apply D hW_int i, show (fun j ↦ ∫ ω, W ω j ∂μ) = 0 from funext hW_mean,
    mulVec_zero, Pi.zero_apply, add_zero, add_zero]

/-- **Bochner-integral covariance propagation**: if `X - mean` has covariance `Sig`, the
disturbance `W` has unit covariance `1`, and `X - mean` and `W` are uncorrelated, then the
centered next state under `feedbackControl` has covariance `covNext A B D Sig K`. -/
theorem integral_vecMulVec_ltiNextState_feedbackControl [Fintype n] [Fintype m] [Fintype d]
    [DecidableEq d] {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (D : Matrix n d ℝ)
    (K : Matrix m n ℝ) (mean : n → ℝ) (v : m → ℝ) (Sig : Matrix n n ℝ)
    {X : Ω → n → ℝ} {W : Ω → d → ℝ}
    (hXX_int : ∀ i j, Integrable (fun ω ↦ vecMulVec (X ω - mean) (X ω - mean) i j) μ)
    (hXW_int : ∀ i j, Integrable (fun ω ↦ vecMulVec (X ω - mean) (W ω) i j) μ)
    (hWW_int : ∀ i j, Integrable (fun ω ↦ vecMulVec (W ω) (W ω) i j) μ)
    (hXX : (Matrix.of fun i j ↦ ∫ ω, vecMulVec (X ω - mean) (X ω - mean) i j ∂μ) = Sig)
    (hXW : (Matrix.of fun i j ↦ ∫ ω, vecMulVec (X ω - mean) (W ω) i j ∂μ) = 0)
    (hWW : (Matrix.of fun i j ↦ ∫ ω, vecMulVec (W ω) (W ω) i j ∂μ) = 1) :
    (Matrix.of fun i j ↦ ∫ ω, vecMulVec
        (ltiNextState A B D (X ω) (feedbackControl K mean v (X ω)) (W ω) - meanNext A B mean v)
        (ltiNextState A B D (X ω) (feedbackControl K mean v (X ω)) (W ω) - meanNext A B mean v)
        i j ∂μ) = covNext A B D Sig K := by
  have hWX_int : ∀ j i, Integrable (fun ω ↦ vecMulVec (W ω) (X ω - mean) j i) μ :=
    fun j i ↦ by simpa only [vecMulVec_apply, mul_comm] using hXW_int i j
  have hWX : (Matrix.of fun j i ↦ ∫ ω, vecMulVec (W ω) (X ω - mean) j i ∂μ) = 0 := by
    ext j i; simpa only [Matrix.of_apply, vecMulVec_apply, mul_comm, Matrix.zero_apply] using
      congrFun (congrFun hXW i) j
  ext i j; simp only [Matrix.of_apply]
  have h1_int := integrable_mul_mul_entry (A + B * K) (A + B * K)ᵀ hXX_int i j
  have h2_int := integrable_mul_mul_entry (A + B * K) Dᵀ hXW_int i j
  have h3_int := integrable_mul_mul_entry D (A + B * K)ᵀ hWX_int i j
  have h4_int := integrable_mul_mul_entry D Dᵀ hWW_int i j
  have h12_int : Integrable (fun ω ↦
      ((A + B * K) * vecMulVec (X ω - mean) (X ω - mean) * (A + B * K)ᵀ) i j +
        ((A + B * K) * vecMulVec (X ω - mean) (W ω) * Dᵀ) i j) μ := h1_int.add h2_int
  have h34_int : Integrable (fun ω ↦
      (D * vecMulVec (W ω) (X ω - mean) * (A + B * K)ᵀ) i j +
        (D * vecMulVec (W ω) (W ω) * Dᵀ) i j) μ := h3_int.add h4_int
  have hpt :
      (fun ω ↦ vecMulVec
        (ltiNextState A B D (X ω) (feedbackControl K mean v (X ω)) (W ω) - meanNext A B mean v)
        (ltiNextState A B D (X ω) (feedbackControl K mean v (X ω)) (W ω) - meanNext A B mean v)
        i j) =
      fun ω ↦
        (((A + B * K) * vecMulVec (X ω - mean) (X ω - mean) * (A + B * K)ᵀ) i j +
          ((A + B * K) * vecMulVec (X ω - mean) (W ω) * Dᵀ) i j) +
        ((D * vecMulVec (W ω) (X ω - mean) * (A + B * K)ᵀ) i j +
          (D * vecMulVec (W ω) (W ω) * Dᵀ) i j) := by
    ext ω; simpa only [Matrix.add_apply, add_assoc] using congrFun (congrFun
      (vecMulVec_ltiNextState_feedbackControl_sub_meanNext A B D K mean v (X ω) (W ω)) i) j
  rw [hpt, integral_add h12_int h34_int, integral_add h1_int h2_int,
    integral_add h3_int h4_int, integral_mul_mul_entry (A + B * K) (A + B * K)ᵀ hXX_int i j,
    integral_mul_mul_entry (A + B * K) Dᵀ hXW_int i j,
    integral_mul_mul_entry D (A + B * K)ᵀ hWX_int i j,
    integral_mul_mul_entry D Dᵀ hWW_int i j, hXX, hXW, hWX, hWW]
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.zero_apply, add_zero,
    zero_add, covNext_apply, noiseCov_def, Matrix.add_apply]

private lemma integrable_stageQuadCost_feedbackControl [Fintype n] [Fintype m]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm)
    (K : Matrix m n ℝ) (mean : n → ℝ) (v : m → ℝ) {X : Ω → n → ℝ}
    (hX_int : ∀ i, Integrable (fun ω ↦ X ω i) μ)
    (hXX_int : ∀ i j, Integrable (fun ω ↦ vecMulVec (X ω - mean) (X ω - mean) i j) μ) :
    Integrable (fun ω ↦ stageQuadCost Q R (X ω) (feedbackControl K mean v (X ω))) μ := by
  have hδ_int : ∀ i, Integrable (fun ω ↦ (X ω - mean) i) μ :=
    fun i ↦ (hX_int i).sub (integrable_const (mean i))
  have hQSig_int : ∀ i j, Integrable (fun ω ↦ (Q * vecMulVec (X ω - mean) (X ω - mean)) i j) μ :=
    fun i j ↦ by classical simpa only [Matrix.mul_one] using
      integrable_mul_mul_entry Q (1 : Matrix n n ℝ) hXX_int i j
  have hRKSig_int := integrable_mul_mul_entry (R * K) Kᵀ hXX_int
  have hTr1_int : Integrable (fun ω ↦ (Q * vecMulVec (X ω - mean) (X ω - mean)).trace) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ hQSig_int i i
  have hTr2_int :
      Integrable (fun ω ↦ (R * K * vecMulVec (X ω - mean) (X ω - mean) * Kᵀ).trace) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ hRKSig_int i i
  have hCross1_int := integrable_dotProduct_mulVec Q mean hδ_int
  have hCross2_int : Integrable (fun ω ↦ v ⬝ᵥ R *ᵥ (K *ᵥ (X ω - mean))) μ := by
    simp_rw [mulVec_mulVec]; exact integrable_dotProduct_mulVec (R * K) v hδ_int
  have hpt : (fun ω ↦ stageQuadCost Q R (X ω) (feedbackControl K mean v (X ω))) =
      fun ω ↦ ((mean ⬝ᵥ Q *ᵥ mean + v ⬝ᵥ R *ᵥ v) +
        ((Q * vecMulVec (X ω - mean) (X ω - mean)).trace +
          (R * K * vecMulVec (X ω - mean) (X ω - mean) * Kᵀ).trace)) +
        2 * (mean ⬝ᵥ Q *ᵥ (X ω - mean) + v ⬝ᵥ R *ᵥ (K *ᵥ (X ω - mean))) :=
    funext fun ω ↦ stageQuadCost_feedbackControl hQ hR K mean v (X ω)
  rw [hpt]; exact ((integrable_const _).add (hTr1_int.add hTr2_int)).add
    ((hCross1_int.add hCross2_int).const_mul 2)

/-- **Single-stage expected cost decomposition**: on a probability space `(Ω, μ)`, if `Q` and `R`
are symmetric and `X` has mean `mean` and covariance `Sig`, then the expected stage cost under
`feedbackControl K mean v` equals
`(mean ⬝ᵥ Q *ᵥ mean + v ⬝ᵥ R *ᵥ v) + ((Q * Sig).trace + (R * K * Sig * Kᵀ).trace)`. -/
theorem integral_stageQuadCost_feedbackControl [Fintype n] [Fintype m]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Q : Matrix n n ℝ} {R : Matrix m m ℝ} (hQ : Q.IsSymm) (hR : R.IsSymm)
    (K : Matrix m n ℝ) (mean : n → ℝ) (v : m → ℝ) (Sig : Matrix n n ℝ) {X : Ω → n → ℝ}
    (hX_int : ∀ i, Integrable (fun ω ↦ X ω i) μ)
    (hXX_int : ∀ i j, Integrable (fun ω ↦ vecMulVec (X ω - mean) (X ω - mean) i j) μ)
    (hX_mean : ∀ i, ∫ ω, X ω i ∂μ = mean i)
    (hXX : (Matrix.of fun i j ↦ ∫ ω, vecMulVec (X ω - mean) (X ω - mean) i j ∂μ) = Sig) :
    ∫ ω, stageQuadCost Q R (X ω) (feedbackControl K mean v (X ω)) ∂μ =
      (mean ⬝ᵥ Q *ᵥ mean + v ⬝ᵥ R *ᵥ v) + ((Q * Sig).trace + (R * K * Sig * Kᵀ).trace) := by
  have hδ_int : ∀ i, Integrable (fun ω ↦ (X ω - mean) i) μ :=
    fun i ↦ (hX_int i).sub (integrable_const (mean i))
  have hδ_mean : ∀ i, ∫ ω, (X ω - mean) i ∂μ = 0 := fun i ↦ by
    simp only [Pi.sub_apply]
    rw [integral_sub (hX_int i) (integrable_const (mean i)), hX_mean i, integral_const,
      probReal_univ, one_smul, sub_self]
  have hQSig_int : ∀ i j, Integrable (fun ω ↦ (Q * vecMulVec (X ω - mean) (X ω - mean)) i j) μ :=
    fun i j ↦ by classical simpa only [Matrix.mul_one] using
      integrable_mul_mul_entry Q (1 : Matrix n n ℝ) hXX_int i j
  have hRKSig_int := integrable_mul_mul_entry (R * K) Kᵀ hXX_int
  have hTr1_int : Integrable (fun ω ↦ (Q * vecMulVec (X ω - mean) (X ω - mean)).trace) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ hQSig_int i i
  have hTr2_int :
      Integrable (fun ω ↦ (R * K * vecMulVec (X ω - mean) (X ω - mean) * Kᵀ).trace) μ :=
    integrable_finsetSum Finset.univ fun i _ ↦ hRKSig_int i i
  have hCross1_int := integrable_dotProduct_mulVec Q mean hδ_int
  have hCross1_zero := integral_dotProduct_mulVec_eq_zero Q mean hδ_int hδ_mean
  have hCross2_int : Integrable (fun ω ↦ v ⬝ᵥ R *ᵥ (K *ᵥ (X ω - mean))) μ := by
    simp_rw [mulVec_mulVec]; exact integrable_dotProduct_mulVec (R * K) v hδ_int
  have hCross2_zero : ∫ ω, v ⬝ᵥ R *ᵥ (K *ᵥ (X ω - mean)) ∂μ = 0 := by
    simp_rw [mulVec_mulVec]; exact integral_dotProduct_mulVec_eq_zero (R * K) v hδ_int hδ_mean
  have hTr12_int : Integrable (fun ω ↦
      (Q * vecMulVec (X ω - mean) (X ω - mean)).trace +
        (R * K * vecMulVec (X ω - mean) (X ω - mean) * Kᵀ).trace) μ := hTr1_int.add hTr2_int
  have hMain_int : Integrable (fun ω ↦
      (mean ⬝ᵥ Q *ᵥ mean + v ⬝ᵥ R *ᵥ v) +
        ((Q * vecMulVec (X ω - mean) (X ω - mean)).trace +
          (R * K * vecMulVec (X ω - mean) (X ω - mean) * Kᵀ).trace)) μ :=
    (integrable_const _).add hTr12_int
  have hCross2x_int : Integrable (fun ω ↦
      2 * (mean ⬝ᵥ Q *ᵥ (X ω - mean) + v ⬝ᵥ R *ᵥ (K *ᵥ (X ω - mean)))) μ :=
    (hCross1_int.add hCross2_int).const_mul 2
  have hpt : (fun ω ↦ stageQuadCost Q R (X ω) (feedbackControl K mean v (X ω))) =
      fun ω ↦ ((mean ⬝ᵥ Q *ᵥ mean + v ⬝ᵥ R *ᵥ v) +
        ((Q * vecMulVec (X ω - mean) (X ω - mean)).trace +
          (R * K * vecMulVec (X ω - mean) (X ω - mean) * Kᵀ).trace)) +
        2 * (mean ⬝ᵥ Q *ᵥ (X ω - mean) + v ⬝ᵥ R *ᵥ (K *ᵥ (X ω - mean))) :=
    funext fun ω ↦ stageQuadCost_feedbackControl hQ hR K mean v (X ω)
  rw [hpt, integral_add hMain_int hCross2x_int,
    integral_add (integrable_const _) hTr12_int,
    integral_add hTr1_int hTr2_int, integral_const_mul, integral_add hCross1_int hCross2_int,
    hCross1_zero, hCross2_zero, add_zero, mul_zero, add_zero, integral_const, probReal_univ,
    one_smul, integral_trace_of_integrable hQSig_int, integral_trace_of_integrable hRKSig_int]
  have hQSig_eq :
      (Matrix.of fun i j ↦ ∫ ω, (Q * vecMulVec (X ω - mean) (X ω - mean)) i j ∂μ) = Q * Sig := by
    ext i j; classical simpa only [Matrix.of_apply, Matrix.mul_one, hXX] using
      integral_mul_mul_entry Q (1 : Matrix n n ℝ) hXX_int i j
  have hRKSig_eq :
      (Matrix.of fun i j ↦ ∫ ω, (R * K * vecMulVec (X ω - mean) (X ω - mean) * Kᵀ) i j ∂μ) =
        R * K * Sig * Kᵀ := by
    ext i j; simpa only [Matrix.of_apply, hXX] using integral_mul_mul_entry (R * K) Kᵀ hXX_int i j
  rw [hQSig_eq, hRKSig_eq]

/-- **Finite-horizon cost decoupling ($J = J_\mu + J_\Sigma$)**: on a probability space `(Ω, μ)`,
when `Q k` and `R k` are symmetric and `X k.1` has mean `mean k.1` and covariance `Sig k.1`, the
expected quadratic cost under `feedbackControl` decomposes as
`meanCost N Q R mean v + covCost N Q R Sig K`. -/
theorem expectedQuadCost_feedbackControl_eq_add [Fintype n] [Fintype m]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (N : ℕ) {Q : Fin N → Matrix n n ℝ} {R : Fin N → Matrix m m ℝ}
    (hQ : ∀ k, (Q k).IsSymm) (hR : ∀ k, (R k).IsSymm)
    (mean : ℕ → n → ℝ) (v : Fin N → m → ℝ) (Sig : ℕ → Matrix n n ℝ) (K : Fin N → Matrix m n ℝ)
    {X : ℕ → Ω → n → ℝ}
    (hX_int : ∀ (k : Fin N) (i : n), Integrable (fun ω ↦ X k.1 ω i) μ)
    (hXX_int : ∀ (k : Fin N) (i j : n),
      Integrable (fun ω ↦ vecMulVec (X k.1 ω - mean k.1) (X k.1 ω - mean k.1) i j) μ)
    (hX_mean : ∀ (k : Fin N) (i : n), ∫ ω, X k.1 ω i ∂μ = mean k.1 i)
    (hXX : ∀ k : Fin N,
      (Matrix.of fun i j ↦ ∫ ω, vecMulVec (X k.1 ω - mean k.1) (X k.1 ω - mean k.1) i j ∂μ) =
        Sig k.1) :
    expectedQuadCost μ N Q R X
        (fun k ω ↦
          if hk : k < N then feedbackControl (K ⟨k, hk⟩) (mean k) (v ⟨k, hk⟩) (X k ω) else 0) =
      meanCost N Q R mean v + covCost N Q R Sig K := by
  have hStage_int : ∀ k : Fin N,
      Integrable (fun ω ↦ stageQuadCost (Q k) (R k) (X k.1 ω)
        (feedbackControl (K k) (mean k.1) (v k) (X k.1 ω))) μ :=
    fun k ↦ integrable_stageQuadCost_feedbackControl (hQ k) (hR k) (K k) (mean k.1) (v k)
      (hX_int k) (hXX_int k)
  rw [expectedQuadCost_def]
  have hsum :
      (fun ω ↦ ∑ k : Fin N, stageQuadCost (Q k) (R k) (X k.1 ω)
        (if hk : k.1 < N then feedbackControl (K ⟨k.1, hk⟩) (mean k.1) (v ⟨k.1, hk⟩) (X k.1 ω)
          else 0)) =
      fun ω ↦ ∑ k : Fin N, stageQuadCost (Q k) (R k) (X k.1 ω)
        (feedbackControl (K k) (mean k.1) (v k) (X k.1 ω)) := by
    ext ω; refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk; · rfl
    · exact (hk k.2).elim
  rw [hsum, integral_finsetSum Finset.univ fun k _ ↦ hStage_int k]
  refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans
    (by rw [Finset.sum_add_distrib, meanCost_def, covCost_def])
  exact integral_stageQuadCost_feedbackControl (hQ k) (hR k) (K k) (mean k.1) (v k) (Sig k.1)
    (hX_int k) (hXX_int k) (hX_mean k) (hXX k)

/-- Model-based mean steering feasibility (`IsMeanTrajectory` and `IsMeanBoundary`). -/
def IsMeanSteeringFeasible [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (N : ℕ)
    (μ_i μ_f : n → ℝ) (mean : ℕ → n → ℝ) (v : Fin N → m → ℝ) : Prop :=
  IsMeanTrajectory A B N mean v ∧ IsMeanBoundary N μ_i μ_f mean

/-- Definitional expansion of `IsMeanSteeringFeasible`. -/
theorem isMeanSteeringFeasible_def [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (N : ℕ) (μ_i μ_f : n → ℝ) (mean : ℕ → n → ℝ) (v : Fin N → m → ℝ) :
    IsMeanSteeringFeasible A B N μ_i μ_f mean v ↔
      IsMeanTrajectory A B N mean v ∧ IsMeanBoundary N μ_i μ_f mean := Iff.rfl

@[simp, grind =] theorem isMeanSteeringFeasible_iff [Fintype n] [Fintype m] {A : Matrix n n ℝ}
    {B : Matrix n m ℝ} {N : ℕ} {μ_i μ_f : n → ℝ} {mean : ℕ → n → ℝ} {v : Fin N → m → ℝ} :
    IsMeanSteeringFeasible A B N μ_i μ_f mean v ↔
      IsMeanTrajectory A B N mean v ∧ IsMeanBoundary N μ_i μ_f mean := Iff.rfl

/-- Model-based mean steering optimality predicate. -/
def IsMeanSteeringOptimal [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ) (N : ℕ)
    (Q : Fin N → Matrix n n ℝ) (R : Fin N → Matrix m m ℝ)
    (μ_i μ_f : n → ℝ) (mean : ℕ → n → ℝ) (v : Fin N → m → ℝ) : Prop :=
  IsMeanSteeringFeasible A B N μ_i μ_f mean v ∧
    ∀ (mean' : ℕ → n → ℝ) (v' : Fin N → m → ℝ),
      IsMeanSteeringFeasible A B N μ_i μ_f mean' v' →
        meanCost N Q R mean v ≤ meanCost N Q R mean' v'

/-- Definitional expansion of `IsMeanSteeringOptimal`. -/
theorem isMeanSteeringOptimal_def [Fintype n] [Fintype m] (A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (N : ℕ) (Q : Fin N → Matrix n n ℝ) (R : Fin N → Matrix m m ℝ)
    (μ_i μ_f : n → ℝ) (mean : ℕ → n → ℝ) (v : Fin N → m → ℝ) :
    IsMeanSteeringOptimal A B N Q R μ_i μ_f mean v ↔
      IsMeanSteeringFeasible A B N μ_i μ_f mean v ∧
        ∀ (mean' : ℕ → n → ℝ) (v' : Fin N → m → ℝ),
          IsMeanSteeringFeasible A B N μ_i μ_f mean' v' →
            meanCost N Q R mean v ≤ meanCost N Q R mean' v' := Iff.rfl

/-- Model-based covariance steering feasibility (`IsCovTrajectory` and `IsCovBoundary`). -/
def IsCovSteeringFeasible [Fintype n] [Fintype m] [Fintype d] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (D : Matrix n d ℝ) (N : ℕ) (Sig_i Sig_f : Matrix n n ℝ)
    (Sig : ℕ → Matrix n n ℝ) (K : Fin N → Matrix m n ℝ) : Prop :=
  IsCovTrajectory A B D N Sig K ∧ IsCovBoundary N Sig_i Sig_f Sig

/-- Definitional expansion of `IsCovSteeringFeasible`. -/
theorem isCovSteeringFeasible_def [Fintype n] [Fintype m] [Fintype d] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (D : Matrix n d ℝ) (N : ℕ) (Sig_i Sig_f : Matrix n n ℝ)
    (Sig : ℕ → Matrix n n ℝ) (K : Fin N → Matrix m n ℝ) :
    IsCovSteeringFeasible A B D N Sig_i Sig_f Sig K ↔
      IsCovTrajectory A B D N Sig K ∧ IsCovBoundary N Sig_i Sig_f Sig := Iff.rfl

@[simp, grind =] theorem isCovSteeringFeasible_iff [Fintype n] [Fintype m] [Fintype d]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {D : Matrix n d ℝ} {N : ℕ}
    {Sig_i Sig_f : Matrix n n ℝ} {Sig : ℕ → Matrix n n ℝ} {K : Fin N → Matrix m n ℝ} :
    IsCovSteeringFeasible A B D N Sig_i Sig_f Sig K ↔
      IsCovTrajectory A B D N Sig K ∧ IsCovBoundary N Sig_i Sig_f Sig := Iff.rfl

/-- Model-based covariance steering optimality predicate. -/
def IsCovSteeringOptimal [Fintype n] [Fintype m] [Fintype d] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (D : Matrix n d ℝ) (N : ℕ) (Q : Fin N → Matrix n n ℝ)
    (R : Fin N → Matrix m m ℝ) (Sig_i Sig_f : Matrix n n ℝ) (Sig : ℕ → Matrix n n ℝ)
    (K : Fin N → Matrix m n ℝ) : Prop :=
  IsCovSteeringFeasible A B D N Sig_i Sig_f Sig K ∧
    ∀ (Sig' : ℕ → Matrix n n ℝ) (K' : Fin N → Matrix m n ℝ),
      IsCovSteeringFeasible A B D N Sig_i Sig_f Sig' K' →
        covCost N Q R Sig K ≤ covCost N Q R Sig' K'

/-- Definitional expansion of `IsCovSteeringOptimal`. -/
theorem isCovSteeringOptimal_def [Fintype n] [Fintype m] [Fintype d] (A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (D : Matrix n d ℝ) (N : ℕ) (Q : Fin N → Matrix n n ℝ)
    (R : Fin N → Matrix m m ℝ) (Sig_i Sig_f : Matrix n n ℝ) (Sig : ℕ → Matrix n n ℝ)
    (K : Fin N → Matrix m n ℝ) :
    IsCovSteeringOptimal A B D N Q R Sig_i Sig_f Sig K ↔
      IsCovSteeringFeasible A B D N Sig_i Sig_f Sig K ∧
        ∀ (Sig' : ℕ → Matrix n n ℝ) (K' : Fin N → Matrix m n ℝ),
          IsCovSteeringFeasible A B D N Sig_i Sig_f Sig' K' →
            covCost N Q R Sig K ≤ covCost N Q R Sig' K' := Iff.rfl

end ProblemStatement

end Papers.arxiv_2312_05833

end
