module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niladri Das, Raktim Bhattacharya,
   "Optimal Sensor Precision for Multi-Rate Sensing for Bounded Estimation Error",
   arXiv:2106.06906 (v1), https://arxiv.org/abs/2106.06906. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Data.Matrix.Block
public import PaperLib.Probability.Filtering.KalmanRecursion

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Multi-Rate Lifted Discrete-Time Systems and Kalman Covariance Propagation

Formalization under standard Lean axioms of the multi-rate lifted state-space dynamics,
diagonal sensor-precision parameterization, prior and Joseph-form posterior covariance
propagation, stochastic second-order moment propagation, and terminal state extraction from Das and
Bhattacharya, *Optimal Sensor Precision for Multi-Rate Sensing for Bounded Estimation Error*
(arXiv:2106.06906v1).

## Main declarations

- `Papers.arxiv_2106_06906.transitionProd`, `Papers.arxiv_2106_06906.ltvStateTrajectory`,
  `Papers.arxiv_2106_06906.ltvStateTrajectory_add`: ordered state-transition matrix products
  and horizon-shifted discrete-time linear time-varying (LTV) trajectories.
- `Papers.arxiv_2106_06906.LiftedMeasIdx`, `Papers.arxiv_2106_06906.liftedStateMatrix`,
  `Papers.arxiv_2106_06906.liftedProcessMatrix`, `Papers.arxiv_2106_06906.liftedStateVec`,
  `Papers.arxiv_2106_06906.liftedProcessVec`, `Papers.arxiv_2106_06906.liftedStateVec_eq`,
  `Papers.arxiv_2106_06906.liftedObsMatrix`, `Papers.arxiv_2106_06906.liftedMeasVec`,
  `Papers.arxiv_2106_06906.liftedNoiseVec`, `Papers.arxiv_2106_06906.liftedMeasVec_eq`:
  multi-rate $m$-step lifted state and observation equations.
- `Papers.arxiv_2106_06906.liftedProcessCov`,
  `Papers.arxiv_2106_06906.posSemidef_liftedProcessCov`,
  `Papers.arxiv_2106_06906.precisionDiag`, `Papers.arxiv_2106_06906.noiseCovOfPrecision`,
  `Papers.arxiv_2106_06906.posSemidef_precisionDiag`,
  `Papers.arxiv_2106_06906.posDef_precisionDiag`,
  `Papers.arxiv_2106_06906.posDef_noiseCovOfPrecision`,
  `Papers.arxiv_2106_06906.precisionDiag_mul_noiseCovOfPrecision`,
  `Papers.arxiv_2106_06906.trace_precisionDiag_eq_l1`,
  `Papers.arxiv_2106_06906.liftedMeasCov`,
  `Papers.arxiv_2106_06906.posSemidef_liftedMeasCov`,
  `Papers.arxiv_2106_06906.posDef_liftedMeasCov`,
  `Papers.arxiv_2106_06906.liftedMeasCov_eq_noiseCovOfPrecision`: block-diagonal process and
  measurement noise covariances, diagonal sensor precision and inverse noise covariance matrices,
  and trace-$l_1$ equivalence.
- `Papers.arxiv_2106_06906.liftedPriorCov`,
  `Papers.arxiv_2106_06906.posSemidef_liftedPriorCov`,
  `Papers.arxiv_2106_06906.josephPosteriorCov`,
  `Papers.arxiv_2106_06906.posSemidef_josephPosteriorCov`,
  `Papers.arxiv_2106_06906.josephPosteriorCov_kalmanGain_eq`,
  `Papers.arxiv_2106_06906.kalmanMeasUpdateCov_le_josephPosteriorCov`,
  `Papers.arxiv_2106_06906.terminalStateMask`,
  `Papers.arxiv_2106_06906.terminalStateMask_mulVec`,
  `Papers.arxiv_2106_06906.terminalStateMask_mul_transpose`,
  `Papers.arxiv_2106_06906.terminalStateMask_one`,
  `Papers.arxiv_2106_06906.terminalPosteriorCov`,
  `Papers.arxiv_2106_06906.posSemidef_terminalPosteriorCov`: lifted prior covariance
  propagation, Joseph-stabilized posterior covariance, Loewner optimality of the Kalman gain,
  and terminal state covariance extraction.
- `Papers.arxiv_2106_06906.memLp_liftedProcessVec`,
  `Papers.arxiv_2106_06906.memLp_liftedNoiseVec`,
  `Papers.arxiv_2106_06906.memLp_liftedStateVec`,
  `Papers.arxiv_2106_06906.vecMean_liftedStateVec`,
  `Papers.arxiv_2106_06906.vecCov_liftedProcessVec`,
  `Papers.arxiv_2106_06906.vecCov_liftedNoiseVec`,
  `Papers.arxiv_2106_06906.vecCov_liftedStateVec`,
  `Papers.arxiv_2106_06906.isVecUncorrelated_liftedStateVec_liftedNoiseVec`,
  `Papers.arxiv_2106_06906.vecCov_liftedPostError`,
  `Papers.arxiv_2106_06906.vecCov_terminalPostError`: stochastic mean and second-order
  covariance propagation for lifted states, noise vectors, Joseph-form posterior estimation
  errors, and terminal state errors.

## Source correspondence

- `\label{eqn:processDynamics}`, `\label{eqn:sensing}`: discrete-time LTV dynamics and ordered
  transition products (`transitionProd`, `ltvStateTrajectory`, `ltvStateTrajectory_add`).
- `\label{eqn:augDyn}`, `\label{eqn:Ck}`: multi-rate lifted dynamics and
  stacked measurement model (`LiftedMeasIdx`, `liftedStateMatrix`, `liftedProcessMatrix`,
  `liftedStateVec`, `liftedProcessVec`, `liftedStateVec_eq`, `liftedObsMatrix`,
  `liftedMeasVec`, `liftedNoiseVec`, `liftedMeasVec_eq`).
- `\label{eqn:Rk}`: block-diagonal process and measurement noise covariances, diagonal sensor
  precision and noise covariance matrices, and $l_1$-norm trace identity (`liftedProcessCov`,
  `liftedMeasCov`, `precisionDiag`, `noiseCovOfPrecision`,
  `liftedMeasCov_eq_noiseCovOfPrecision`, `trace_precisionDiag_eq_l1`).
- `\label{eqn:P+}`, `\label{eqn:Mn}`:
  lifted prior covariance, Joseph-form posterior covariance and Loewner optimality of the
  Kalman gain, terminal state extraction, and stochastic second-order error propagation
  (`liftedPriorCov`, `josephPosteriorCov`, `josephPosteriorCov_kalmanGain_eq`,
  `kalmanMeasUpdateCov_le_josephPosteriorCov`, `terminalStateMask`, `terminalPosteriorCov`,
  `vecMean_liftedStateVec`, `vecCov_liftedProcessVec`, `vecCov_liftedNoiseVec`,
  `vecCov_liftedStateVec`, `vecCov_liftedPostError`, `vecCov_terminalPostError`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2106_06906

open Matrix

section TrajectoryAndTransition

/-- Ordered matrix transition product $\prod_{i=i_1}^{i_2} A_i = A_{i_2} \cdots A_{i_1}$ for
$i_1 \le i_2$, and $I_{n_x}$ when $i_2 < i_1$. -/
def transitionProd {nx : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (i₁ : ℕ) :
    ℕ → Matrix (Fin nx) (Fin nx) ℝ
  | 0 => if i₁ = 0 then A 0 else 1
  | i₂ + 1 => if i₁ ≤ i₂ + 1 then A (i₂ + 1) * transitionProd A i₁ i₂ else 1

/-- Definitional recursor form of `transitionProd`. -/
lemma transitionProd_def {nx : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (i₁ i₂ : ℕ) :
    transitionProd A i₁ i₂ =
      @Nat.rec (fun _ ↦ Matrix (Fin nx) (Fin nx) ℝ) (if i₁ = 0 then A 0 else 1)
        (fun k acc ↦ if i₁ ≤ k + 1 then A (k + 1) * acc else 1) i₂ := by
  induction i₂ with
  | zero => rfl
  | succ k ih => simp [transitionProd, ih]

/-- Entry `(a, b)` of `transitionProd A i₁ i₂`. -/
@[simp, grind =] lemma transitionProd_apply {nx : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (i₁ i₂ : ℕ) (a b : Fin nx) :
    transitionProd A i₁ i₂ a b =
      (@Nat.rec (fun _ ↦ Matrix (Fin nx) (Fin nx) ℝ) (if i₁ = 0 then A 0 else 1)
        (fun k acc ↦ if i₁ ≤ k + 1 then A (k + 1) * acc else 1) i₂) a b := by
  rw [transitionProd_def]

/-- Empty ordered transition product equals the identity matrix when `i₂ < i₁`. -/
theorem transitionProd_of_lt {nx : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    {i₁ i₂ : ℕ} (h : i₂ < i₁) : transitionProd A i₁ i₂ = 1 := by
  cases i₂ with
  | zero => simp [transitionProd, Nat.ne_of_gt h]
  | succ k => simp [transitionProd, Nat.not_le_of_gt h]

/-- Single-step ordered transition product `transitionProd A i i = A i`. -/
theorem transitionProd_self {nx : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (i : ℕ) :
    transitionProd A i i = A i := by
  cases i with
  | zero => simp [transitionProd]
  | succ k => simp [transitionProd, transitionProd_of_lt A (Nat.lt_succ_self k)]

/-- Right-factoring identity for `transitionProd` when `i₁ ≤ i₂ + 1`. -/
theorem transitionProd_succ_right {nx : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    {i₁ i₂ : ℕ} (h : i₁ ≤ i₂ + 1) :
    transitionProd A i₁ (i₂ + 1) = A (i₂ + 1) * transitionProd A i₁ i₂ := by
  simp [transitionProd, h]

/-- Left-factoring identity for `transitionProd` when `i₁ ≤ i₂`. -/
theorem transitionProd_succ_left {nx : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    {i₁ i₂ : ℕ} (h : i₁ ≤ i₂) :
    transitionProd A i₁ i₂ = transitionProd A (i₁ + 1) i₂ * A i₁ := by
  induction i₂ with
  | zero =>
    obtain rfl : i₁ = 0 := Nat.le_zero.mp h
    rw [transitionProd_self, transitionProd_of_lt A Nat.zero_lt_one, Matrix.one_mul]
  | succ k ih =>
    rcases eq_or_lt_of_le h with rfl | hlt
    · rw [transitionProd_self, transitionProd_of_lt A (Nat.lt_succ_self _), Matrix.one_mul]
    · have hik : i₁ ≤ k := Nat.lt_succ_iff.mp hlt
      rw [transitionProd_succ_right A h, transitionProd_succ_right A hlt, ih hik,
        Matrix.mul_assoc]

/-- Discrete-time linear time-varying state trajectory $x_{t+1} = A_t x_t + B_t w_t$
initialized at $x_0$. -/
def ltvStateTrajectory {nx nw : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nw) ℝ) (x₀ : Fin nx → ℝ) (w : ℕ → Fin nw → ℝ) :
    ℕ → Fin nx → ℝ
  | 0 => x₀
  | t + 1 => A t *ᵥ ltvStateTrajectory A B x₀ w t + B t *ᵥ w t

/-- Definitional recursor form of `ltvStateTrajectory`. -/
lemma ltvStateTrajectory_def {nx nw : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nw) ℝ) (x₀ : Fin nx → ℝ) (w : ℕ → Fin nw → ℝ) :
    ltvStateTrajectory A B x₀ w =
      @Nat.rec (fun _ ↦ Fin nx → ℝ) x₀ fun t xt ↦ A t *ᵥ xt + B t *ᵥ w t := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp [ltvStateTrajectory, ih]

/-- Coordinate `i` of `ltvStateTrajectory A B x₀ w t`. -/
@[simp, grind =] lemma ltvStateTrajectory_apply {nx nw : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nw) ℝ)
    (x₀ : Fin nx → ℝ) (w : ℕ → Fin nw → ℝ) (t : ℕ) (i : Fin nx) :
    ltvStateTrajectory A B x₀ w t i =
      (@Nat.rec (fun _ ↦ Fin nx → ℝ) x₀ (fun k xk ↦ A k *ᵥ xk + B k *ᵥ w k) t) i := by
  rw [ltvStateTrajectory_def]

/-- Initial state `ltvStateTrajectory A B x₀ w 0 = x₀`. -/
@[simp, grind =] lemma ltvStateTrajectory_zero {nx nw : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nw) ℝ)
    (x₀ : Fin nx → ℝ) (w : ℕ → Fin nw → ℝ) :
    ltvStateTrajectory A B x₀ w 0 = x₀ := rfl

/-- One-step state update `ltvStateTrajectory A B x₀ w (t + 1)`. -/
@[simp, grind =] lemma ltvStateTrajectory_succ {nx nw : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nw) ℝ)
    (x₀ : Fin nx → ℝ) (w : ℕ → Fin nw → ℝ) (t : ℕ) :
    ltvStateTrajectory A B x₀ w (t + 1) =
      A t *ᵥ ltvStateTrajectory A B x₀ w t + B t *ᵥ w t := rfl

private lemma ltvStateTrajectory_add_succ {nx nw : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nw) ℝ)
    (x₀ : Fin nx → ℝ) (w : ℕ → Fin nw → ℝ) (t₀ r : ℕ) :
    ltvStateTrajectory A B x₀ w (t₀ + r + 1) =
      transitionProd A t₀ (t₀ + r) *ᵥ ltvStateTrajectory A B x₀ w t₀ +
        ∑ c : Fin (r + 1),
          (transitionProd A (t₀ + c.1 + 1) (t₀ + r) * B (t₀ + c.1)) *ᵥ w (t₀ + c.1) := by
  induction r with
  | zero =>
    simp [transitionProd_self, transitionProd_of_lt A (Nat.lt_succ_self _)]
  | succ r ih =>
    have hstep : t₀ + (r + 1) + 1 = (t₀ + r + 1) + 1 := by omega
    have hadd : t₀ + (r + 1) = t₀ + r + 1 := (Nat.add_assoc t₀ r 1).symm
    rw [hstep, ltvStateTrajectory_succ, ih, Matrix.mulVec_add, Matrix.mulVec_mulVec, hadd,
      transitionProd_succ_right A (by omega : t₀ ≤ t₀ + r + 1)]
    have hsum : A (t₀ + r + 1) *ᵥ (∑ c : Fin (r + 1),
        (transitionProd A (t₀ + c.1 + 1) (t₀ + r) * B (t₀ + c.1)) *ᵥ w (t₀ + c.1)) =
        ∑ c : Fin (r + 1),
          (transitionProd A (t₀ + c.1 + 1) (t₀ + r + 1) * B (t₀ + c.1)) *ᵥ w (t₀ + c.1) := by
      rw [Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
        ← transitionProd_succ_right A (by omega : t₀ + c.1 + 1 ≤ t₀ + r + 1)]
    have hlast : B (t₀ + r + 1) *ᵥ w (t₀ + r + 1) =
        (transitionProd A (t₀ + r + 1 + 1) (t₀ + r + 1) * B (t₀ + r + 1)) *ᵥ
          w (t₀ + r + 1) := by
      rw [transitionProd_of_lt A (by omega : t₀ + r + 1 < t₀ + r + 1 + 1), Matrix.one_mul]
    rw [hsum, add_assoc, hlast]
    congr 1
    rw [Fin.sum_univ_castSucc (n := r + 1)]
    rfl

/-- Multi-step horizon shift expressing $x_{t_0 + r}$ in terms of $x_{t_0}$, ordered state
transition products, and intermediate process noise inputs
$w_{t_0}, \dots, w_{t_0 + r - 1}$. -/
theorem ltvStateTrajectory_add {nx nw : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nw) ℝ)
    (x₀ : Fin nx → ℝ) (w : ℕ → Fin nw → ℝ) (t₀ r : ℕ) :
    ltvStateTrajectory A B x₀ w (t₀ + r) =
      (if r = 0 then 1 else transitionProd A t₀ (t₀ + r - 1)) *ᵥ
        ltvStateTrajectory A B x₀ w t₀ +
        ∑ c : Fin r,
          (transitionProd A (t₀ + c.1 + 1) (t₀ + r - 1) * B (t₀ + c.1)) *ᵥ
            w (t₀ + c.1) := by
  cases r with
  | zero => simp
  | succ s =>
    have hsub : t₀ + (s + 1) - 1 = t₀ + s := by omega
    rw [ite_eq_right (Nat.succ_ne_zero s), hsub]
    exact ltvStateTrajectory_add_succ A B x₀ w t₀ s

end TrajectoryAndTransition

section MultiRateLiftedModel

/-- Dependent index type for the stacked $m$-step observation vector
$Y_k \in \mathbb{R}^{n_{y_{k,m}}}$ over times $km + 1, \dots, (k+1)m$. -/
abbrev LiftedMeasIdx (ny : ℕ → ℕ) (k m : ℕ) :=
  (j : Fin m) × Fin (ny (k * m + j.1 + 1))

/-- Lifted state-transition matrix $\mathcal{A}_k \in \mathbb{R}^{(m n_x) \times n_x}$
whose $j$-th block row ($0 \le j < m$) is $\prod_{i=0}^{j} A_{km + i}$. -/
def liftedStateMatrix {nx : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (k m : ℕ) :
    Matrix (Fin m × Fin nx) (Fin nx) ℝ :=
  Matrix.of fun ja b ↦ transitionProd A (k * m) (k * m + ja.1.1) ja.2 b

/-- Definitional unfolding of `liftedStateMatrix`. -/
lemma liftedStateMatrix_def {nx : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (k m : ℕ) :
    liftedStateMatrix A k m =
      Matrix.of fun ja b ↦ transitionProd A (k * m) (k * m + ja.1.1) ja.2 b := rfl

/-- Entry `((j, a), b)` of `liftedStateMatrix A k m`. -/
@[simp, grind =] lemma liftedStateMatrix_apply {nx : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (k m : ℕ) (j : Fin m) (a b : Fin nx) :
    liftedStateMatrix A k m (j, a) b = transitionProd A (k * m) (k * m + j.1) a b := rfl

/-- Block lower-triangular lifted process-noise input matrix
$\mathcal{B}_k \in \mathbb{R}^{(m n_x) \times (m n_w)}$ whose $(r, c)$ block is
$(\prod_{i=c+1}^{r} A_{km + i}) B_{km + c}$ for $c \le r$ and $0$ for $r < c$. -/
def liftedProcessMatrix {nx nw : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nw) ℝ) (k m : ℕ) :
    Matrix (Fin m × Fin nx) (Fin m × Fin nw) ℝ :=
  Matrix.of fun ra cb ↦
    if cb.1.1 ≤ ra.1.1 then
      (transitionProd A (k * m + cb.1.1 + 1) (k * m + ra.1.1) * B (k * m + cb.1.1)) ra.2 cb.2
    else 0

/-- Definitional unfolding of `liftedProcessMatrix`. -/
lemma liftedProcessMatrix_def {nx nw : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nw) ℝ) (k m : ℕ) :
    liftedProcessMatrix A B k m = Matrix.of fun ra cb ↦
      if cb.1.1 ≤ ra.1.1 then
        (transitionProd A (k * m + cb.1.1 + 1) (k * m + ra.1.1) * B (k * m + cb.1.1)) ra.2 cb.2
      else 0 := rfl

/-- Entry `((r, a), (c, b))` of `liftedProcessMatrix A B k m`. -/
@[simp, grind =] lemma liftedProcessMatrix_apply {nx nw : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nw) ℝ)
    (k m : ℕ) (r : Fin m) (a : Fin nx) (c : Fin m) (b : Fin nw) :
    liftedProcessMatrix A B k m (r, a) (c, b) =
      if c.1 ≤ r.1 then
        (transitionProd A (k * m + c.1 + 1) (k * m + r.1) * B (k * m + c.1)) a b
      else 0 := rfl

/-- Lifted $m$-step state vector $X_k \in \mathbb{R}^{m n_x}$ stacking
$x_{km + 1}, \dots, x_{(k+1)m}$. -/
def liftedStateVec {nx : ℕ} (x : ℕ → Fin nx → ℝ) (k m : ℕ) : Fin m × Fin nx → ℝ :=
  fun ja ↦ x (k * m + ja.1.1 + 1) ja.2

/-- Definitional unfolding of `liftedStateVec`. -/
lemma liftedStateVec_def {nx : ℕ} (x : ℕ → Fin nx → ℝ) (k m : ℕ) :
    liftedStateVec x k m = fun ja ↦ x (k * m + ja.1.1 + 1) ja.2 := rfl

/-- Coordinate `(j, a)` of `liftedStateVec x k m`. -/
@[simp, grind =] lemma liftedStateVec_apply {nx : ℕ}
    (x : ℕ → Fin nx → ℝ) (k m : ℕ) (j : Fin m) (a : Fin nx) :
    liftedStateVec x k m (j, a) = x (k * m + j.1 + 1) a := rfl

/-- Lifted $m$-step process noise vector $W_k \in \mathbb{R}^{m n_w}$ stacking
$w_{km}, \dots, w_{km + m - 1}$. -/
def liftedProcessVec {nw : ℕ} (w : ℕ → Fin nw → ℝ) (k m : ℕ) : Fin m × Fin nw → ℝ :=
  fun jb ↦ w (k * m + jb.1.1) jb.2

/-- Definitional unfolding of `liftedProcessVec`. -/
lemma liftedProcessVec_def {nw : ℕ} (w : ℕ → Fin nw → ℝ) (k m : ℕ) :
    liftedProcessVec w k m = fun jb ↦ w (k * m + jb.1.1) jb.2 := rfl

/-- Coordinate `(j, b)` of `liftedProcessVec w k m`. -/
@[simp, grind =] lemma liftedProcessVec_apply {nw : ℕ}
    (w : ℕ → Fin nw → ℝ) (k m : ℕ) (j : Fin m) (b : Fin nw) :
    liftedProcessVec w k m (j, b) = w (k * m + j.1) b := rfl

/-- Multi-rate lifted state equation $X_k = \mathcal{A}_k x_{km} + \mathcal{B}_k W_k$ for the
discrete-time LTV trajectory `ltvStateTrajectory A B x₀ w`. -/
theorem liftedStateVec_eq {nx nw : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nw) ℝ) (x₀ : Fin nx → ℝ) (w : ℕ → Fin nw → ℝ)
    (k m : ℕ) :
    liftedStateVec (ltvStateTrajectory A B x₀ w) k m =
      liftedStateMatrix A k m *ᵥ ltvStateTrajectory A B x₀ w (k * m) +
        liftedProcessMatrix A B k m *ᵥ liftedProcessVec w k m := by
  ext ⟨r, a⟩
  simp only [Pi.add_apply, liftedStateVec_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type]
  rw [ltvStateTrajectory_add_succ A B x₀ w (k * m) r.1]
  simp only [Pi.add_apply, Finset.sum_apply, Matrix.mulVec, dotProduct]
  have hstate : (∑ b : Fin nx, transitionProd A (k * m) (k * m + r.1) a b *
      ltvStateTrajectory A B x₀ w (k * m) b) =
      ∑ b : Fin nx, liftedStateMatrix A k m (r, a) b *
        ltvStateTrajectory A B x₀ w (k * m) b := by
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [liftedStateMatrix_apply]
  have hproc : (∑ c : Fin m, ∑ b : Fin nw,
      liftedProcessMatrix A B k m (r, a) (c, b) * liftedProcessVec w k m (c, b)) =
      ∑ c : Fin (r.1 + 1), ∑ b : Fin nw,
        (transitionProd A (k * m + c.1 + 1) (k * m + r.1) * B (k * m + c.1)) a b *
          w (k * m + c.1) b := by
    let f : ℕ → ℝ := fun i ↦ ∑ b : Fin nw,
      (transitionProd A (k * m + i + 1) (k * m + r.1) * B (k * m + i)) a b * w (k * m + i) b
    have h1 : (∑ c : Fin m, ∑ b : Fin nw,
        liftedProcessMatrix A B k m (r, a) (c, b) * liftedProcessVec w k m (c, b)) =
        ∑ c : Fin m, if c.1 ≤ r.1 then f c.1 else 0 := by
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      split_ifs with hcr
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [liftedProcessMatrix_apply, ite_eq_left hcr, liftedProcessVec_apply]
      · refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [liftedProcessMatrix_apply, ite_eq_right hcr, zero_mul]
    change (∑ c : Fin m, ∑ b : Fin nw,
      liftedProcessMatrix A B k m (r, a) (c, b) * liftedProcessVec w k m (c, b)) =
      ∑ c : Fin (r.1 + 1), f c.1
    rw [h1, Fin.sum_univ_eq_sum_range (fun i ↦ if i ≤ r.1 then f i else 0) m,
      Fin.sum_univ_eq_sum_range f (r.1 + 1), ← Finset.sum_filter]
    have hfilt : (Finset.range m).filter (· ≤ r.1) = Finset.range (r.1 + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hfilt]
  rw [hstate, hproc]

/-- Multi-rate lifted state equation $X_k = \mathcal{A}_k x_{km} + \mathcal{B}_k W_k$ for any
state sequence satisfying $x_{t+1} = A_t x_t + B_t w_t$. -/
theorem liftedStateVec_eq_of_step {nx nw : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nw) ℝ) (x : ℕ → Fin nx → ℝ) (w : ℕ → Fin nw → ℝ)
    (hx : ∀ t, x (t + 1) = A t *ᵥ x t + B t *ᵥ w t) (k m : ℕ) :
    liftedStateVec x k m =
      liftedStateMatrix A k m *ᵥ x (k * m) +
        liftedProcessMatrix A B k m *ᵥ liftedProcessVec w k m := by
  have htraj : x = ltvStateTrajectory A B (x 0) w := by
    funext t
    induction t with
    | zero => rfl
    | succ t ih => rw [hx t, ltvStateTrajectory_succ, ih]
  rw [htraj]
  exact liftedStateVec_eq A B (x 0) w k m

/-- Block-diagonal lifted observation matrix
$\mathcal{C}_k = \mathrm{diag}(C_{km+1}, \dots, C_{(k+1)m})$. -/
def liftedObsMatrix {nx : ℕ} {ny : ℕ → ℕ} (C : ∀ t, Matrix (Fin (ny t)) (Fin nx) ℝ)
    (k m : ℕ) : Matrix (LiftedMeasIdx ny k m) (Fin m × Fin nx) ℝ :=
  Matrix.of fun ji ra ↦
    if ji.1 = ra.1 then C (k * m + ji.1.1 + 1) ji.2 ra.2 else 0

/-- Definitional unfolding of `liftedObsMatrix`. -/
lemma liftedObsMatrix_def {nx : ℕ} {ny : ℕ → ℕ} (C : ∀ t, Matrix (Fin (ny t)) (Fin nx) ℝ)
    (k m : ℕ) :
    liftedObsMatrix C k m = Matrix.of fun ji ra ↦
      if ji.1 = ra.1 then C (k * m + ji.1.1 + 1) ji.2 ra.2 else 0 := rfl

/-- Entry `(⟨j, i⟩, (r, a))` of `liftedObsMatrix C k m`. -/
@[simp, grind =] lemma liftedObsMatrix_apply {nx : ℕ} {ny : ℕ → ℕ}
    (C : ∀ t, Matrix (Fin (ny t)) (Fin nx) ℝ) (k m : ℕ)
    (j : Fin m) (i : Fin (ny (k * m + j.1 + 1))) (r : Fin m) (a : Fin nx) :
    liftedObsMatrix C k m ⟨j, i⟩ (r, a) =
      if j = r then C (k * m + j.1 + 1) i a else 0 := rfl

/-- Stacked $m$-step measurement vector $Y_k \in \mathbb{R}^{n_{y_{k,m}}}$ over times
$km + 1, \dots, (k+1)m$. -/
def liftedMeasVec {ny : ℕ → ℕ} (y : ∀ t, Fin (ny t) → ℝ) (k m : ℕ) :
    LiftedMeasIdx ny k m → ℝ :=
  fun ji ↦ y (k * m + ji.1.1 + 1) ji.2

/-- Definitional unfolding of `liftedMeasVec`. -/
lemma liftedMeasVec_def {ny : ℕ → ℕ} (y : ∀ t, Fin (ny t) → ℝ) (k m : ℕ) :
    liftedMeasVec y k m = fun ji ↦ y (k * m + ji.1.1 + 1) ji.2 := rfl

/-- Coordinate `⟨j, i⟩` of `liftedMeasVec y k m`. -/
@[simp, grind =] lemma liftedMeasVec_apply {ny : ℕ → ℕ} (y : ∀ t, Fin (ny t) → ℝ)
    (k m : ℕ) (j : Fin m) (i : Fin (ny (k * m + j.1 + 1))) :
    liftedMeasVec y k m ⟨j, i⟩ = y (k * m + j.1 + 1) i := rfl

/-- Stacked $m$-step observation noise vector $N_k \in \mathbb{R}^{n_{y_{k,m}}}$ over times
$km + 1, \dots, (k+1)m$. -/
def liftedNoiseVec {ny : ℕ → ℕ} (n : ∀ t, Fin (ny t) → ℝ) (k m : ℕ) :
    LiftedMeasIdx ny k m → ℝ :=
  fun ji ↦ n (k * m + ji.1.1 + 1) ji.2

/-- Definitional unfolding of `liftedNoiseVec`. -/
lemma liftedNoiseVec_def {ny : ℕ → ℕ} (n : ∀ t, Fin (ny t) → ℝ) (k m : ℕ) :
    liftedNoiseVec n k m = fun ji ↦ n (k * m + ji.1.1 + 1) ji.2 := rfl

/-- Coordinate `⟨j, i⟩` of `liftedNoiseVec n k m`. -/
@[simp, grind =] lemma liftedNoiseVec_apply {ny : ℕ → ℕ} (n : ∀ t, Fin (ny t) → ℝ)
    (k m : ℕ) (j : Fin m) (i : Fin (ny (k * m + j.1 + 1))) :
    liftedNoiseVec n k m ⟨j, i⟩ = n (k * m + j.1 + 1) i := rfl

/-- Multi-rate lifted measurement equation $Y_k = \mathcal{C}_k X_k + N_k$ whenever
$y_t = C_t x_t + n_t$ for all $t$. -/
theorem liftedMeasVec_eq {nx : ℕ} {ny : ℕ → ℕ}
    (C : ∀ t, Matrix (Fin (ny t)) (Fin nx) ℝ) (x : ℕ → Fin nx → ℝ)
    (y n : ∀ t, Fin (ny t) → ℝ) (hy : ∀ t, y t = C t *ᵥ x t + n t) (k m : ℕ) :
    liftedMeasVec y k m =
      liftedObsMatrix C k m *ᵥ liftedStateVec x k m + liftedNoiseVec n k m := by
  ext ⟨j, i⟩
  simp only [Pi.add_apply, liftedMeasVec_apply, liftedNoiseVec_apply, Matrix.mulVec,
    dotProduct, Fintype.sum_prod_type]
  rw [hy (k * m + j.1 + 1)]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  congr 1
  rw [Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [liftedObsMatrix_apply, ite_eq_left rfl, liftedStateVec_apply]
  · intro r _ hrj
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [liftedObsMatrix_apply, ite_eq_right hrj.symm, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

end MultiRateLiftedModel

section NoiseCovariancesAndPrecision

/-- Block-diagonal lifted process noise covariance
$\mathcal{Q}_k = \mathrm{diag}(Q_{km}, \dots, Q_{km + m - 1})$. -/
def liftedProcessCov {nw : ℕ} (Q : ℕ → Matrix (Fin nw) (Fin nw) ℝ) (k m : ℕ) :
    Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ :=
  Matrix.of fun ra cb ↦ if ra.1 = cb.1 then Q (k * m + ra.1.1) ra.2 cb.2 else 0

/-- Definitional unfolding of `liftedProcessCov`. -/
lemma liftedProcessCov_def {nw : ℕ} (Q : ℕ → Matrix (Fin nw) (Fin nw) ℝ) (k m : ℕ) :
    liftedProcessCov Q k m =
      Matrix.of fun ra cb ↦ if ra.1 = cb.1 then Q (k * m + ra.1.1) ra.2 cb.2 else 0 := rfl

/-- Entry `((r, a), (c, b))` of `liftedProcessCov Q k m`. -/
@[simp, grind =] lemma liftedProcessCov_apply {nw : ℕ}
    (Q : ℕ → Matrix (Fin nw) (Fin nw) ℝ) (k m : ℕ) (r : Fin m) (a : Fin nw)
    (c : Fin m) (b : Fin nw) :
    liftedProcessCov Q k m (r, a) (c, b) =
      if r = c then Q (k * m + r.1) a b else 0 := rfl

/-- If each step process-noise covariance $Q_t$ is positive semidefinite, then so is the
lifted process-noise covariance $\mathcal{Q}_k$. -/
theorem posSemidef_liftedProcessCov {nw : ℕ} (Q : ℕ → Matrix (Fin nw) (Fin nw) ℝ)
    (k m : ℕ) (hQ : ∀ t, (Q t).PosSemidef) :
    (liftedProcessCov Q k m).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext ⟨r, a⟩ ⟨c, b⟩
    simp only [Matrix.conjTranspose_apply, star_trivial, liftedProcessCov_apply]
    rcases eq_or_ne r c with rfl | hrc
    · simp only [↓reduceIte]
      simpa using (hQ (k * m + r.1)).isHermitian.apply a b
    · simp [hrc, hrc.symm]
  · simp only [dotProduct, Matrix.mulVec, star_trivial, Fintype.sum_prod_type]
    refine Finset.sum_nonneg fun r _ ↦ ?_
    have hr : (∑ a : Fin nw, v (r, a) * ∑ c : Fin m, ∑ b : Fin nw,
        liftedProcessCov Q k m (r, a) (c, b) * v (c, b)) =
        star (fun a ↦ v (r, a)) ⬝ᵥ (Q (k * m + r.1) *ᵥ fun b ↦ v (r, b)) := by
      simp only [dotProduct, Matrix.mulVec, star_trivial]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      congr 1
      rw [Finset.sum_eq_single r]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [liftedProcessCov_apply, ite_eq_left rfl]
      · intro c _ hcr
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        rw [liftedProcessCov_apply, ite_eq_right hcr.symm, zero_mul]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    rw [hr]
    exact (hQ (k * m + r.1)).dotProduct_mulVec_nonneg (fun a ↦ v (r, a))

/-- Diagonal sensor precision matrix $S = \mathrm{diag}(s)$. -/
def precisionDiag {ι : Type*} [DecidableEq ι] (s : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal s

/-- Definitional unfolding of `precisionDiag`. -/
lemma precisionDiag_def {ι : Type*} [DecidableEq ι] (s : ι → ℝ) :
    precisionDiag s = Matrix.diagonal s := rfl

/-- Entry `(i, j)` of `precisionDiag s`. -/
@[simp, grind =] lemma precisionDiag_apply {ι : Type*} [DecidableEq ι]
    (s : ι → ℝ) (i j : ι) :
    precisionDiag s i j = if i = j then s i else 0 := rfl

/-- Diagonal sensor noise covariance matrix $R = S^{-1} = \mathrm{diag}(s_i^{-1})$ associated
with sensor precision vector $s$. -/
noncomputable def noiseCovOfPrecision {ι : Type*} [DecidableEq ι] (s : ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.diagonal (fun i ↦ (s i)⁻¹)

/-- Definitional unfolding of `noiseCovOfPrecision`. -/
lemma noiseCovOfPrecision_def {ι : Type*} [DecidableEq ι] (s : ι → ℝ) :
    noiseCovOfPrecision s = Matrix.diagonal (fun i ↦ (s i)⁻¹) := rfl

/-- Entry `(i, j)` of `noiseCovOfPrecision s`. -/
@[simp, grind =] lemma noiseCovOfPrecision_apply {ι : Type*} [DecidableEq ι]
    (s : ι → ℝ) (i j : ι) :
    noiseCovOfPrecision s i j = if i = j then (s i)⁻¹ else 0 := rfl

/-- Componentwise nonnegative sensor precisions yield a positive semidefinite
`precisionDiag`. -/
theorem posSemidef_precisionDiag {ι : Type*} [DecidableEq ι] {s : ι → ℝ}
    (hs : ∀ i, 0 ≤ s i) : (precisionDiag s).PosSemidef :=
  Matrix.PosSemidef.diagonal hs

/-- Componentwise positive sensor precisions yield a positive definite `precisionDiag`. -/
theorem posDef_precisionDiag {ι : Type*} [DecidableEq ι] {s : ι → ℝ}
    (hs : ∀ i, 0 < s i) : (precisionDiag s).PosDef :=
  Matrix.PosDef.diagonal hs

/-- Componentwise positive sensor precisions yield a positive definite noise covariance
`noiseCovOfPrecision s`. -/
theorem posDef_noiseCovOfPrecision {ι : Type*} [DecidableEq ι] {s : ι → ℝ}
    (hs : ∀ i, 0 < s i) : (noiseCovOfPrecision s).PosDef :=
  Matrix.PosDef.diagonal fun i ↦ inv_pos.mpr (hs i)

/-- For nonzero sensor precisions, `precisionDiag s` and `noiseCovOfPrecision s` are matrix
inverses. -/
theorem precisionDiag_mul_noiseCovOfPrecision {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ι → ℝ} (hs : ∀ i, s i ≠ 0) :
    precisionDiag s * noiseCovOfPrecision s = 1 := by
  rw [precisionDiag_def, noiseCovOfPrecision_def, Matrix.diagonal_mul_diagonal]
  ext i j
  simp only [Matrix.diagonal_apply, Matrix.one_apply]
  split_ifs with hij
  · subst hij
    exact mul_inv_cancel₀ (hs i)
  · rfl

/-- For nonnegative sensor precisions, the trace of `precisionDiag s` equals the $l_1$ norm
$\sum_i |s_i|$. -/
theorem trace_precisionDiag_eq_l1 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ι → ℝ} (hs : ∀ i, 0 ≤ s i) :
    (precisionDiag s).trace = ∑ i, |s i| := by
  rw [precisionDiag_def, Matrix.trace_diagonal]
  exact Finset.sum_congr rfl fun i _ ↦ (abs_of_nonneg (hs i)).symm

/-- Block-diagonal lifted measurement noise covariance
$\mathcal{R}_k = \mathrm{diag}(R_{km+1}, \dots, R_{(k+1)m})$. -/
def liftedMeasCov {ny : ℕ → ℕ} (R : ∀ t, Matrix (Fin (ny t)) (Fin (ny t)) ℝ) (k m : ℕ) :
    Matrix (LiftedMeasIdx ny k m) (LiftedMeasIdx ny k m) ℝ :=
  Matrix.blockDiagonal' fun j : Fin m ↦ R (k * m + j.1 + 1)

/-- Definitional unfolding of `liftedMeasCov`. -/
lemma liftedMeasCov_def {ny : ℕ → ℕ} (R : ∀ t, Matrix (Fin (ny t)) (Fin (ny t)) ℝ)
    (k m : ℕ) :
    liftedMeasCov R k m = Matrix.blockDiagonal' fun j : Fin m ↦ R (k * m + j.1 + 1) := rfl

/-- Diagonal block entry `(⟨j, a⟩, ⟨j, b⟩)` of `liftedMeasCov R k m`. -/
@[simp, grind =] lemma liftedMeasCov_apply_same {ny : ℕ → ℕ}
    (R : ∀ t, Matrix (Fin (ny t)) (Fin (ny t)) ℝ) (k m : ℕ) (j : Fin m)
    (a b : Fin (ny (k * m + j.1 + 1))) :
    liftedMeasCov R k m ⟨j, a⟩ ⟨j, b⟩ = R (k * m + j.1 + 1) a b :=
  Matrix.blockDiagonal'_apply_eq (fun j : Fin m ↦ R (k * m + j.1 + 1)) j a b

/-- Off-diagonal block entry `(⟨j, a⟩, ⟨j', b⟩)` of `liftedMeasCov R k m` for `j ≠ j'`. -/
@[simp, grind =] lemma liftedMeasCov_apply_ne {ny : ℕ → ℕ}
    (R : ∀ t, Matrix (Fin (ny t)) (Fin (ny t)) ℝ) (k m : ℕ) {j j' : Fin m}
    (a : Fin (ny (k * m + j.1 + 1))) (b : Fin (ny (k * m + j'.1 + 1))) (h : j ≠ j') :
    liftedMeasCov R k m ⟨j, a⟩ ⟨j', b⟩ = 0 :=
  Matrix.blockDiagonal'_apply_ne (fun j : Fin m ↦ R (k * m + j.1 + 1)) a b h

private lemma isHermitian_liftedMeasCov {ny : ℕ → ℕ}
    (R : ∀ t, Matrix (Fin (ny t)) (Fin (ny t)) ℝ) (k m : ℕ)
    (hR : ∀ t, (R t).IsHermitian) :
    (liftedMeasCov R k m).IsHermitian := by
  rw [Matrix.IsHermitian, liftedMeasCov_def, Matrix.blockDiagonal'_conjTranspose]
  congr 1
  ext j : 1
  exact (hR (k * m + j.1 + 1)).eq

private lemma dotProduct_mulVec_liftedMeasCov {ny : ℕ → ℕ}
    (R : ∀ t, Matrix (Fin (ny t)) (Fin (ny t)) ℝ) (k m : ℕ)
    (v : LiftedMeasIdx ny k m → ℝ) :
    star v ⬝ᵥ (liftedMeasCov R k m *ᵥ v) =
      ∑ j : Fin m,
        star (fun a ↦ v ⟨j, a⟩) ⬝ᵥ (R (k * m + j.1 + 1) *ᵥ fun b ↦ v ⟨j, b⟩) := by
  simp only [dotProduct, Matrix.mulVec, star_trivial]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  rw [Fintype.sum_sigma, Finset.sum_eq_single j]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [liftedMeasCov_apply_same]
  · intro j' _ hj'
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    rw [liftedMeasCov_apply_ne R k m a b hj'.symm, zero_mul]
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- If each step measurement-noise covariance $R_t$ is positive semidefinite, then so is the
lifted measurement-noise covariance $\mathcal{R}_k$. -/
theorem posSemidef_liftedMeasCov {ny : ℕ → ℕ}
    (R : ∀ t, Matrix (Fin (ny t)) (Fin (ny t)) ℝ) (k m : ℕ)
    (hR : ∀ t, (R t).PosSemidef) :
    (liftedMeasCov R k m).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_liftedMeasCov R k m fun t ↦ (hR t).isHermitian) fun v ↦ ?_
  rw [dotProduct_mulVec_liftedMeasCov]
  exact Finset.sum_nonneg fun j _ ↦
    (hR (k * m + j.1 + 1)).dotProduct_mulVec_nonneg fun a ↦ v ⟨j, a⟩

/-- If each step measurement-noise covariance $R_t$ is positive definite, then so is the lifted
measurement-noise covariance $\mathcal{R}_k$. -/
theorem posDef_liftedMeasCov {ny : ℕ → ℕ}
    (R : ∀ t, Matrix (Fin (ny t)) (Fin (ny t)) ℝ) (k m : ℕ)
    (hR : ∀ t, (R t).PosDef) :
    (liftedMeasCov R k m).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (isHermitian_liftedMeasCov R k m fun t ↦ (hR t).isHermitian) fun v hv ↦ ?_
  rw [dotProduct_mulVec_liftedMeasCov]
  obtain ⟨⟨j₀, a₀⟩, hne⟩ := Function.ne_iff.mp hv
  have hv₀ : (fun a ↦ v ⟨j₀, a⟩) ≠ 0 := fun h0 ↦ hne (congr_fun h0 a₀)
  exact Finset.sum_pos'
    (fun j _ ↦ (hR (k * m + j.1 + 1)).posSemidef.dotProduct_mulVec_nonneg fun a ↦ v ⟨j, a⟩)
    ⟨j₀, Finset.mem_univ j₀, (hR (k * m + j₀.1 + 1)).dotProduct_mulVec_pos hv₀⟩

/-- When each measurement noise covariance $R_t = \mathrm{diag}(r_t)$ is diagonal with inverse
diagonal precisions $s_{\langle j, i \rangle} = r_{km + j + 1, i}^{-1}$, `liftedMeasCov R k m`
coincides with `noiseCovOfPrecision s`. -/
theorem liftedMeasCov_eq_noiseCovOfPrecision {ny : ℕ → ℕ}
    (R : ∀ t, Matrix (Fin (ny t)) (Fin (ny t)) ℝ) (r : ∀ t, Fin (ny t) → ℝ)
    (k m : ℕ) (s : LiftedMeasIdx ny k m → ℝ)
    (hR : ∀ t, R t = Matrix.diagonal (r t))
    (hs : ∀ j i, s ⟨j, i⟩ = (r (k * m + j.1 + 1) i)⁻¹) :
    liftedMeasCov R k m = noiseCovOfPrecision s := by
  rw [liftedMeasCov_def]
  simp_rw [hR]
  rw [Matrix.blockDiagonal'_diagonal, noiseCovOfPrecision_def]
  congr 1
  funext ⟨j, i⟩
  rw [hs j i, inv_inv]

end NoiseCovariancesAndPrecision

section CovariancePropagationAndMask

/-- Lifted prior error covariance
$P_k^- = \mathcal{A}_k \Sigma_{km}^+ \mathcal{A}_k^\top +
\mathcal{B}_k \mathcal{Q}_k \mathcal{B}_k^\top$. -/
def liftedPriorCov {nx nw : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nw) ℝ) (Q : ℕ → Matrix (Fin nw) (Fin nw) ℝ)
    (SigmaPlus : Matrix (Fin nx) (Fin nx) ℝ) (k m : ℕ) :
    Matrix (Fin m × Fin nx) (Fin m × Fin nx) ℝ :=
  liftedStateMatrix A k m * SigmaPlus * (liftedStateMatrix A k m)ᵀ +
    liftedProcessMatrix A B k m * liftedProcessCov Q k m * (liftedProcessMatrix A B k m)ᵀ

/-- Definitional unfolding of `liftedPriorCov`. -/
lemma liftedPriorCov_def {nx nw : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nw) ℝ) (Q : ℕ → Matrix (Fin nw) (Fin nw) ℝ)
    (SigmaPlus : Matrix (Fin nx) (Fin nx) ℝ) (k m : ℕ) :
    liftedPriorCov A B Q SigmaPlus k m =
      liftedStateMatrix A k m * SigmaPlus * (liftedStateMatrix A k m)ᵀ +
        liftedProcessMatrix A B k m * liftedProcessCov Q k m *
          (liftedProcessMatrix A B k m)ᵀ := rfl

/-- Entry `(u, v)` of `liftedPriorCov A B Q SigmaPlus k m`. -/
@[simp, grind =] lemma liftedPriorCov_apply {nx nw : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nw) ℝ)
    (Q : ℕ → Matrix (Fin nw) (Fin nw) ℝ) (SigmaPlus : Matrix (Fin nx) (Fin nx) ℝ)
    (k m : ℕ) (u v : Fin m × Fin nx) :
    liftedPriorCov A B Q SigmaPlus k m u v =
      (liftedStateMatrix A k m * SigmaPlus * (liftedStateMatrix A k m)ᵀ +
        liftedProcessMatrix A B k m * liftedProcessCov Q k m *
          (liftedProcessMatrix A B k m)ᵀ) u v := rfl

/-- If $\Sigma_{km}^+ \succeq 0$ and $Q_t \succeq 0$ for all $t$, then the lifted prior
covariance $P_k^-$ is positive semidefinite. -/
theorem posSemidef_liftedPriorCov {nx nw : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nw) ℝ) (Q : ℕ → Matrix (Fin nw) (Fin nw) ℝ)
    (SigmaPlus : Matrix (Fin nx) (Fin nx) ℝ) (k m : ℕ)
    (hSigma : SigmaPlus.PosSemidef) (hQ : ∀ t, (Q t).PosSemidef) :
    (liftedPriorCov A B Q SigmaPlus k m).PosSemidef := by
  rw [liftedPriorCov_def]
  exact (hSigma.mul_mul_conjTranspose_same (liftedStateMatrix A k m)).add
    ((posSemidef_liftedProcessCov Q k m hQ).mul_mul_conjTranspose_same
      (liftedProcessMatrix A B k m))

/-- Joseph-stabilized posterior error covariance
$P^+(K) = (I - K C) P^- (I - K C)^\top + K R K^\top$ for an arbitrary gain matrix $K$. -/
def josephPosteriorCov {nx ny : Type*} [Fintype nx] [Fintype ny] [DecidableEq nx]
    (C : Matrix ny nx ℝ) (R : Matrix ny ny ℝ) (Pminus : Matrix nx nx ℝ)
    (K : Matrix nx ny ℝ) : Matrix nx nx ℝ :=
  (1 - K * C) * Pminus * (1 - K * C)ᵀ + K * R * Kᵀ

/-- Definitional unfolding of `josephPosteriorCov`. -/
lemma josephPosteriorCov_def {nx ny : Type*} [Fintype nx] [Fintype ny] [DecidableEq nx]
    (C : Matrix ny nx ℝ) (R : Matrix ny ny ℝ) (Pminus : Matrix nx nx ℝ)
    (K : Matrix nx ny ℝ) :
    josephPosteriorCov C R Pminus K =
      (1 - K * C) * Pminus * (1 - K * C)ᵀ + K * R * Kᵀ := rfl

/-- Entry `(i, j)` of `josephPosteriorCov C R Pminus K`. -/
@[simp, grind =] lemma josephPosteriorCov_apply {nx ny : Type*} [Fintype nx] [Fintype ny]
    [DecidableEq nx] (C : Matrix ny nx ℝ) (R : Matrix ny ny ℝ)
    (Pminus : Matrix nx nx ℝ) (K : Matrix nx ny ℝ) (i j : nx) :
    josephPosteriorCov C R Pminus K i j =
      (((1 : Matrix nx nx ℝ) - K * C) * Pminus * ((1 : Matrix nx nx ℝ) - K * C)ᵀ +
        K * R * Kᵀ) i j := rfl

/-- For any gain $K$, if $P^- \succeq 0$ and $R \succeq 0$, then
`josephPosteriorCov C R Pminus K` is positive semidefinite. -/
theorem posSemidef_josephPosteriorCov {nx ny : Type*} [Fintype nx] [Fintype ny]
    [DecidableEq nx] (C : Matrix ny nx ℝ) {R : Matrix ny ny ℝ} {Pminus : Matrix nx nx ℝ}
    (hP : Pminus.PosSemidef) (hR : R.PosSemidef) (K : Matrix nx ny ℝ) :
    (josephPosteriorCov C R Pminus K).PosSemidef := by
  rw [josephPosteriorCov_def]
  exact (hP.mul_mul_conjTranspose_same (1 - K * C)).add (hR.mul_mul_conjTranspose_same K)

/-- At the Kalman filter gain, `josephPosteriorCov` equals the conventional measurement-update
posterior covariance `ProbabilityTheory.kalmanMeasUpdateCov C R Pminus`. -/
theorem josephPosteriorCov_kalmanGain_eq {nx ny : Type*} [Fintype nx] [Fintype ny]
    [DecidableEq nx] [DecidableEq ny] (C : Matrix ny nx ℝ) {R : Matrix ny ny ℝ}
    {Pminus : Matrix nx nx ℝ} (hP : Pminus.PosSemidef) (hR : R.PosDef) :
    josephPosteriorCov C R Pminus (ProbabilityTheory.kalmanFilterGain C R Pminus) =
      ProbabilityTheory.kalmanMeasUpdateCov C R Pminus := by
  rw [josephPosteriorCov_def, ← ProbabilityTheory.kalmanMeasUpdateCov_eq_joseph C hP hR]

/-- Loewner optimality of the Kalman filter gain: for any candidate gain $K$,
`josephPosteriorCov C R Pminus K - ProbabilityTheory.kalmanMeasUpdateCov C R Pminus` is
positive semidefinite whenever $P^- \succeq 0$ and $R \succ 0$. -/
theorem kalmanMeasUpdateCov_le_josephPosteriorCov {nx ny : Type*} [Fintype nx] [Fintype ny]
    [DecidableEq nx] [DecidableEq ny] (C : Matrix ny nx ℝ) {R : Matrix ny ny ℝ}
    {Pminus : Matrix nx nx ℝ} (hP : Pminus.PosSemidef) (hR : R.PosDef) (K : Matrix nx ny ℝ) :
    (josephPosteriorCov C R Pminus K -
      ProbabilityTheory.kalmanMeasUpdateCov C R Pminus).PosSemidef := by
  rw [josephPosteriorCov_def, ProbabilityTheory.joseph_completion_of_squares C hP hR K,
    add_sub_cancel_left]
  exact (ProbabilityTheory.posDef_kalmanInnovCov C hP hR).posSemidef.mul_mul_conjTranspose_same
    (K - ProbabilityTheory.kalmanFilterGain C R Pminus)

/-- Terminal state extraction matrix $M_m = [0_{n_x \times n_x (m - 1)}, I_{n_x}]$ selecting
the final $n_x$-dimensional block $x_{(k+1)m}$ from the lifted state vector $X_k$. -/
def terminalStateMask (nx m : ℕ) (hm : 0 < m) : Matrix (Fin nx) (Fin m × Fin nx) ℝ :=
  Matrix.of fun a jb ↦
    if jb = (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩, a) then 1 else 0

/-- Definitional unfolding of `terminalStateMask`. -/
lemma terminalStateMask_def (nx m : ℕ) (hm : 0 < m) :
    terminalStateMask nx m hm = Matrix.of fun a jb ↦
      if jb = (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩, a) then 1 else 0 := rfl

/-- Entry `(a, (j, b))` of `terminalStateMask nx m hm`. -/
@[simp, grind =] lemma terminalStateMask_apply (nx m : ℕ) (hm : 0 < m)
    (a : Fin nx) (j : Fin m) (b : Fin nx) :
    terminalStateMask nx m hm a (j, b) =
      if (j, b) = (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩, a) then 1 else 0 := rfl

private lemma terminalStateMask_mulVec_general (nx m : ℕ) (hm : 0 < m)
    (v : Fin m × Fin nx → ℝ) :
    terminalStateMask nx m hm *ᵥ v = fun a ↦ v (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩, a) := by
  ext a
  simp [Matrix.mulVec, dotProduct, terminalStateMask_def]

/-- Multiplying the lifted state vector $X_k$ by $M_m$ extracts $x_{(k+1)m}$. -/
theorem terminalStateMask_mulVec {nx : ℕ} (x : ℕ → Fin nx → ℝ) (k m : ℕ) (hm : 0 < m) :
    terminalStateMask nx m hm *ᵥ liftedStateVec x k m = x ((k + 1) * m) := by
  rw [terminalStateMask_mulVec_general]
  ext a
  rw [liftedStateVec_apply]
  have hidx : k * m + (m - 1) + 1 = (k + 1) * m := by
    have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm
    calc
      k * m + (m - 1) + 1 = k * m + (m - 1 + 1) := by ring
      _ = k * m + m := by rw [hsub]
      _ = (k + 1) * m := by ring
  rw [hidx]

/-- Orthonormality of rows: $M_m M_m^\top = I_{n_x}$. -/
theorem terminalStateMask_mul_transpose (nx m : ℕ) (hm : 0 < m) :
    terminalStateMask nx m hm * (terminalStateMask nx m hm)ᵀ = 1 := by
  ext a c
  simp only [Matrix.mul_apply, Matrix.transpose_apply, terminalStateMask_def, Matrix.of_apply,
    Matrix.one_apply]
  rw [Finset.sum_eq_single_of_mem (⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩, a) (Finset.mem_univ _)]
  · simp
  · intro jb _ hne
    simp [hne]

/-- Single-step specialization ($m = 1$): $M_1 v$ extracts the unique block $v(0, \cdot)$. -/
theorem terminalStateMask_one (nx : ℕ) (hm : 0 < 1) (v : Fin 1 × Fin nx → ℝ) :
    terminalStateMask nx 1 hm *ᵥ v = fun a ↦ v (⟨0, hm⟩, a) :=
  terminalStateMask_mulVec_general nx 1 hm v

/-- Terminal state posterior error covariance $\Sigma_{(k+1)m}^+ = M_m P_k^+ M_m^\top$
extracted from the lifted posterior error covariance $P_k^+$. -/
def terminalPosteriorCov (nx m : ℕ) (hm : 0 < m)
    (Pplus : Matrix (Fin m × Fin nx) (Fin m × Fin nx) ℝ) : Matrix (Fin nx) (Fin nx) ℝ :=
  terminalStateMask nx m hm * Pplus * (terminalStateMask nx m hm)ᵀ

/-- Definitional unfolding of `terminalPosteriorCov`. -/
lemma terminalPosteriorCov_def (nx m : ℕ) (hm : 0 < m)
    (Pplus : Matrix (Fin m × Fin nx) (Fin m × Fin nx) ℝ) :
    terminalPosteriorCov nx m hm Pplus =
      terminalStateMask nx m hm * Pplus * (terminalStateMask nx m hm)ᵀ := rfl

/-- Entry `(a, b)` of `terminalPosteriorCov nx m hm Pplus`. -/
@[simp, grind =] lemma terminalPosteriorCov_apply (nx m : ℕ) (hm : 0 < m)
    (Pplus : Matrix (Fin m × Fin nx) (Fin m × Fin nx) ℝ) (a b : Fin nx) :
    terminalPosteriorCov nx m hm Pplus a b =
      (terminalStateMask nx m hm * Pplus * (terminalStateMask nx m hm)ᵀ) a b := rfl

/-- If the lifted posterior covariance $P_k^+$ is positive semidefinite, then the extracted
terminal posterior covariance $\Sigma_{(k+1)m}^+ = M_m P_k^+ M_m^\top$ is positive
semidefinite. -/
theorem posSemidef_terminalPosteriorCov (nx m : ℕ) (hm : 0 < m)
    {Pplus : Matrix (Fin m × Fin nx) (Fin m × Fin nx) ℝ} (hP : Pplus.PosSemidef) :
    (terminalPosteriorCov nx m hm Pplus).PosSemidef := by
  rw [terminalPosteriorCov_def]
  exact hP.mul_mul_conjTranspose_same (terminalStateMask nx m hm)

end CovariancePropagationAndMask

section StochasticCovariancePropagation

open MeasureTheory ProbabilityTheory

private lemma integrable_mulVec {Ω ι ι' : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} (A : Matrix ι' ι ℝ) {X : Ω → ι → ℝ}
    (hX : ∀ i, Integrable (fun ω ↦ X ω i) P) (i' : ι') :
    Integrable (fun ω ↦ (A *ᵥ X ω) i') P :=
  integrable_finsetSum Finset.univ fun i _ ↦ (hX i).const_mul (A i' i)

/-- Coordinatewise $L^2(P)$ membership of the lifted $m$-step process noise vector $W_k$. -/
lemma memLp_liftedProcessVec {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {nw : ℕ}
    {w : ℕ → Ω → Fin nw → ℝ} (hw : ∀ t b, MemLp (fun ω ↦ w t ω b) 2 P) (k m : ℕ)
    (jb : Fin m × Fin nw) :
    MemLp (fun ω ↦ liftedProcessVec (fun t ↦ w t ω) k m jb) 2 P :=
  hw (k * m + jb.1.1) jb.2

/-- Coordinatewise $L^2(P)$ membership of the lifted $m$-step measurement noise vector $N_k$. -/
lemma memLp_liftedNoiseVec {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) {ny : ℕ → ℕ}
    {n : ∀ t, Ω → Fin (ny t) → ℝ} (hn : ∀ t i, MemLp (fun ω ↦ n t ω i) 2 P) (k m : ℕ)
    (ji : LiftedMeasIdx ny k m) :
    MemLp (fun ω ↦ liftedNoiseVec (fun t ↦ n t ω) k m ji) 2 P :=
  hn (k * m + ji.1.1 + 1) ji.2

/-- Coordinatewise $L^2(P)$ membership of the lifted $m$-step state vector $X_k$ whenever
$x_{km}$ and all process noise vectors $w_t$ have coordinatewise $L^2(P)$ moments. -/
lemma memLp_liftedStateVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {nx nw : ℕ} (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : ℕ → Matrix (Fin nx) (Fin nw) ℝ) {x : ℕ → Ω → Fin nx → ℝ} {w : ℕ → Ω → Fin nw → ℝ}
    (k m : ℕ) (hx : ∀ t ω, x (t + 1) ω = A t *ᵥ x t ω + B t *ᵥ w t ω)
    (hx_mem : ∀ a, MemLp (fun ω ↦ x (k * m) ω a) 2 P)
    (hw_mem : ∀ t b, MemLp (fun ω ↦ w t ω b) 2 P) (ra : Fin m × Fin nx) :
    MemLp (fun ω ↦ liftedStateVec (fun t ↦ x t ω) k m ra) 2 P := by
  have h1 := memLp_mulVec (liftedStateMatrix A k m) hx_mem ra
  have h2 := memLp_mulVec (liftedProcessMatrix A B k m)
    (memLp_liftedProcessVec P hw_mem k m) ra
  have heq : (fun ω ↦ liftedStateVec (fun t ↦ x t ω) k m ra) =
      fun ω ↦ (liftedStateMatrix A k m *ᵥ x (k * m) ω +
        liftedProcessMatrix A B k m *ᵥ liftedProcessVec (fun t ↦ w t ω) k m) ra :=
    funext fun ω ↦ congr_fun
      (liftedStateVec_eq_of_step A B (fun t ↦ x t ω) (fun t ↦ w t ω) (fun t ↦ hx t ω) k m) ra
  rw [heq]
  exact h1.add h2

/-- Expectation propagation $\mathbb{E}[X_k] = \mathcal{A}_k \mu_{km}$ for the lifted $m$-step
state vector under zero-mean process noise $w_t$. -/
theorem vecMean_liftedStateVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {nx nw : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nw) ℝ)
    {x : ℕ → Ω → Fin nx → ℝ} {w : ℕ → Ω → Fin nw → ℝ} {μkm : Fin nx → ℝ} (k m : ℕ)
    (hx : ∀ t ω, x (t + 1) ω = A t *ᵥ x t ω + B t *ᵥ w t ω)
    (hx_int : ∀ a, Integrable (fun ω ↦ x (k * m) ω a) P)
    (hw_int : ∀ t b, Integrable (fun ω ↦ w t ω b) P)
    (hx_mean : vecMean P (x (k * m)) = μkm)
    (hw_mean : ∀ t, vecMean P (w t) = 0) :
    vecMean P (fun ω ↦ liftedStateVec (fun t ↦ x t ω) k m) = liftedStateMatrix A k m *ᵥ μkm := by
  let W : Ω → Fin m × Fin nw → ℝ := fun ω ↦ liftedProcessVec (fun t ↦ w t ω) k m
  have hW_int : ∀ jb, Integrable (fun ω ↦ W ω jb) P :=
    fun jb ↦ hw_int (k * m + jb.1.1) jb.2
  have hW_mean : vecMean P W = 0 := by
    ext jb
    rw [vecMean_apply]
    change ∫ ω, w (k * m + jb.1.1) ω jb.2 ∂P = 0
    rw [← vecMean_apply, hw_mean (k * m + jb.1.1), Pi.zero_apply]
  have h1_int := integrable_mulVec (liftedStateMatrix A k m) hx_int
  have h2_int := integrable_mulVec (liftedProcessMatrix A B k m) hW_int
  have heq : (fun ω ↦ liftedStateVec (fun t ↦ x t ω) k m) =
      fun ω ↦ liftedStateMatrix A k m *ᵥ x (k * m) ω +
        liftedProcessMatrix A B k m *ᵥ W ω :=
    funext fun ω ↦ liftedStateVec_eq_of_step A B (fun t ↦ x t ω) (fun t ↦ w t ω)
      (fun t ↦ hx t ω) k m
  calc
    vecMean P (fun ω ↦ liftedStateVec (fun t ↦ x t ω) k m)
      = vecMean P (fun ω ↦ liftedStateMatrix A k m *ᵥ x (k * m) ω +
          liftedProcessMatrix A B k m *ᵥ W ω) := by rw [heq]
    _ = vecMean P (fun ω ↦ liftedStateMatrix A k m *ᵥ x (k * m) ω) +
          vecMean P (fun ω ↦ liftedProcessMatrix A B k m *ᵥ W ω) :=
        vecMean_add h1_int h2_int
    _ = liftedStateMatrix A k m *ᵥ vecMean P (x (k * m)) +
          liftedProcessMatrix A B k m *ᵥ vecMean P W := by
        rw [vecMean_mulVec (liftedStateMatrix A k m) hx_int,
          vecMean_mulVec (liftedProcessMatrix A B k m) hW_int]
    _ = liftedStateMatrix A k m *ᵥ μkm := by
        rw [hx_mean, hW_mean, Matrix.mulVec_zero, add_zero]

/-- Covariance identity $\mathrm{Cov}_P(W_k) = \mathcal{Q}_k$ for the lifted $m$-step process
noise vector of pairwise uncorrelated step process noises with covariances $Q_t$. -/
theorem vecCov_liftedProcessVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {nw : ℕ}
    {w : ℕ → Ω → Fin nw → ℝ} {Q : ℕ → Matrix (Fin nw) (Fin nw) ℝ} (k m : ℕ)
    (hQ : ∀ t, vecCov P (w t) = Q t)
    (hw_uncorr : ∀ j l, j ≠ l → IsVecUncorrelated P (w j) (w l)) :
    vecCov P (fun ω ↦ liftedProcessVec (fun t ↦ w t ω) k m) = liftedProcessCov Q k m := by
  ext ⟨r, a⟩ ⟨c, b⟩
  simp only [vecCov_apply, liftedProcessVec_apply, liftedProcessCov_apply]
  rcases eq_or_ne r c with rfl | hrc
  · simp only [↓reduceIte]
    have hentry := congr_fun (congr_fun (hQ (k * m + r.1)) a) b
    simpa [vecCov_apply] using hentry
  · rw [ite_eq_right hrc]
    have hne : k * m + r.1 ≠ k * m + c.1 := by
      have hval : r.1 ≠ c.1 := Fin.val_ne_of_ne hrc
      omega
    exact hw_uncorr (k * m + r.1) (k * m + c.1) hne a b

/-- Covariance identity $\mathrm{Cov}_P(N_k) = \mathcal{R}_k$ for the lifted $m$-step
measurement noise vector of pairwise uncorrelated step measurement noises with covariances $R_t$. -/
theorem vecCov_liftedNoiseVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ny : ℕ → ℕ}
    {n : ∀ t, Ω → Fin (ny t) → ℝ} {R : ∀ t, Matrix (Fin (ny t)) (Fin (ny t)) ℝ} (k m : ℕ)
    (hR : ∀ t, vecCov P (n t) = R t)
    (hn_uncorr : ∀ j l, j ≠ l → IsVecUncorrelated P (n j) (n l)) :
    vecCov P (fun ω ↦ liftedNoiseVec (fun t ↦ n t ω) k m) = liftedMeasCov R k m := by
  ext ⟨r, a⟩ ⟨c, b⟩
  simp only [vecCov_apply, liftedNoiseVec_apply]
  rcases eq_or_ne r c with rfl | hrc
  · rw [liftedMeasCov_apply_same]
    have hentry := congr_fun (congr_fun (hR (k * m + r.1 + 1)) a) b
    simpa [vecCov_apply] using hentry
  · rw [liftedMeasCov_apply_ne R k m a b hrc]
    have hne : k * m + r.1 + 1 ≠ k * m + c.1 + 1 := by
      have hval : r.1 ≠ c.1 := Fin.val_ne_of_ne hrc
      omega
    exact hn_uncorr (k * m + r.1 + 1) (k * m + c.1 + 1) hne a b

/-- Prior covariance propagation
$\mathrm{Cov}_P(X_k) = \mathcal{A}_k \Sigma_{km}^+ \mathcal{A}_k^\top +
\mathcal{B}_k \mathcal{Q}_k \mathcal{B}_k^\top = P_k^-$ for the lifted $m$-step state vector. -/
theorem vecCov_liftedStateVec {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {nx nw : ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nw) ℝ)
    {x : ℕ → Ω → Fin nx → ℝ} {w : ℕ → Ω → Fin nw → ℝ}
    {Q : ℕ → Matrix (Fin nw) (Fin nw) ℝ} {SigmaPlus : Matrix (Fin nx) (Fin nx) ℝ}
    (k m : ℕ)
    (hx : ∀ t ω, x (t + 1) ω = A t *ᵥ x t ω + B t *ᵥ w t ω)
    (hx_mem : ∀ a, MemLp (fun ω ↦ x (k * m) ω a) 2 P)
    (hw_mem : ∀ t b, MemLp (fun ω ↦ w t ω b) 2 P)
    (hx_cov : vecCov P (x (k * m)) = SigmaPlus)
    (hw_cov : ∀ t, vecCov P (w t) = Q t)
    (hxw_uncorr : ∀ t, IsVecUncorrelated P (x (k * m)) (w t))
    (hw_uncorr : ∀ j l, j ≠ l → IsVecUncorrelated P (w j) (w l)) :
    vecCov P (fun ω ↦ liftedStateVec (fun t ↦ x t ω) k m) =
      liftedPriorCov A B Q SigmaPlus k m := by
  let W : Ω → Fin m × Fin nw → ℝ := fun ω ↦ liftedProcessVec (fun t ↦ w t ω) k m
  let Ak := liftedStateMatrix A k m
  let Bk := liftedProcessMatrix A B k m
  have hW_mem : ∀ jb, MemLp (fun ω ↦ W ω jb) 2 P := memLp_liftedProcessVec P hw_mem k m
  have h1_mem := memLp_mulVec Ak hx_mem
  have h2_mem := memLp_mulVec Bk hW_mem
  have hXW : IsVecUncorrelated P (x (k * m)) W :=
    fun a jb ↦ hxw_uncorr (k * m + jb.1.1) a jb.2
  have h12 : IsVecUncorrelated P (fun ω ↦ Ak *ᵥ x (k * m) ω) (fun ω ↦ Bk *ᵥ W ω) :=
    isVecUncorrelated_mulVec_right h1_mem hW_mem
      (isVecUncorrelated_mulVec_left hx_mem hW_mem hXW Ak) Bk
  have heq : (fun ω ↦ liftedStateVec (fun t ↦ x t ω) k m) =
      fun ω ↦ Ak *ᵥ x (k * m) ω + Bk *ᵥ W ω :=
    funext fun ω ↦ liftedStateVec_eq_of_step A B (fun t ↦ x t ω) (fun t ↦ w t ω)
      (fun t ↦ hx t ω) k m
  calc
    vecCov P (fun ω ↦ liftedStateVec (fun t ↦ x t ω) k m)
      = vecCov P (fun ω ↦ Ak *ᵥ x (k * m) ω + Bk *ᵥ W ω) := by rw [heq]
    _ = vecCov P (fun ω ↦ Ak *ᵥ x (k * m) ω) + vecCov P (fun ω ↦ Bk *ᵥ W ω) :=
        vecCov_add_of_isVecUncorrelated h1_mem h2_mem h12
    _ = Ak * vecCov P (x (k * m)) * Akᵀ + Bk * vecCov P W * Bkᵀ := by
        rw [vecCov_mulVec Ak hx_mem, vecCov_mulVec Bk hW_mem]
    _ = liftedPriorCov A B Q SigmaPlus k m := by
        rw [hx_cov, vecCov_liftedProcessVec k m hw_cov hw_uncorr, ← liftedPriorCov_def]

/-- If $x_{km}$ and every process noise $w_t$ are uncorrelated with every measurement noise $n_s$,
then the lifted state vector $X_k$ and lifted measurement noise vector $N_k$ are uncorrelated. -/
theorem isVecUncorrelated_liftedStateVec_liftedNoiseVec {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {nx nw : ℕ} {ny : ℕ → ℕ}
    (A : ℕ → Matrix (Fin nx) (Fin nx) ℝ) (B : ℕ → Matrix (Fin nx) (Fin nw) ℝ)
    {x : ℕ → Ω → Fin nx → ℝ} {w : ℕ → Ω → Fin nw → ℝ} {n : ∀ t, Ω → Fin (ny t) → ℝ}
    (k m : ℕ)
    (hx : ∀ t ω, x (t + 1) ω = A t *ᵥ x t ω + B t *ᵥ w t ω)
    (hx_mem : ∀ a, MemLp (fun ω ↦ x (k * m) ω a) 2 P)
    (hw_mem : ∀ t b, MemLp (fun ω ↦ w t ω b) 2 P)
    (hn_mem : ∀ t i, MemLp (fun ω ↦ n t ω i) 2 P)
    (hxn : ∀ t, IsVecUncorrelated P (x (k * m)) (n t))
    (hwn : ∀ t s, IsVecUncorrelated P (w t) (n s)) :
    IsVecUncorrelated P (fun ω ↦ liftedStateVec (fun t ↦ x t ω) k m)
      (fun ω ↦ liftedNoiseVec (fun t ↦ n t ω) k m) := by
  let W : Ω → Fin m × Fin nw → ℝ := fun ω ↦ liftedProcessVec (fun t ↦ w t ω) k m
  let N : Ω → LiftedMeasIdx ny k m → ℝ := fun ω ↦ liftedNoiseVec (fun t ↦ n t ω) k m
  have hW_mem : ∀ jb, MemLp (fun ω ↦ W ω jb) 2 P := memLp_liftedProcessVec P hw_mem k m
  have hN_mem : ∀ ji, MemLp (fun ω ↦ N ω ji) 2 P := memLp_liftedNoiseVec P hn_mem k m
  have h1_mem := memLp_mulVec (liftedStateMatrix A k m) hx_mem
  have h2_mem := memLp_mulVec (liftedProcessMatrix A B k m) hW_mem
  have hXN : IsVecUncorrelated P (x (k * m)) N :=
    fun a ji ↦ hxn (k * m + ji.1.1 + 1) a ji.2
  have hWN : IsVecUncorrelated P W N :=
    fun jb ji ↦ hwn (k * m + jb.1.1) (k * m + ji.1.1 + 1) jb.2 ji.2
  have hsum : IsVecUncorrelated P
      (fun ω ↦ liftedStateMatrix A k m *ᵥ x (k * m) ω +
        liftedProcessMatrix A B k m *ᵥ W ω) N :=
    isVecUncorrelated_add_left h1_mem h2_mem hN_mem
      (isVecUncorrelated_mulVec_left hx_mem hN_mem hXN (liftedStateMatrix A k m))
      (isVecUncorrelated_mulVec_left hW_mem hN_mem hWN (liftedProcessMatrix A B k m))
  have heq : (fun ω ↦ liftedStateVec (fun t ↦ x t ω) k m) =
      fun ω ↦ liftedStateMatrix A k m *ᵥ x (k * m) ω +
        liftedProcessMatrix A B k m *ᵥ W ω :=
    funext fun ω ↦ liftedStateVec_eq_of_step A B (fun t ↦ x t ω) (fun t ↦ w t ω)
      (fun t ↦ hx t ω) k m
  rwa [heq]

private lemma liftedPostError_eq {nx m : ℕ} {ny : ℕ → ℕ} {k : ℕ}
    (C : Matrix (LiftedMeasIdx ny k m) (Fin m × Fin nx) ℝ)
    (X Xbar : (Fin m × Fin nx) → ℝ) (Y N : LiftedMeasIdx ny k m → ℝ)
    (K : Matrix (Fin m × Fin nx) (LiftedMeasIdx ny k m) ℝ)
    (hY : Y = C *ᵥ X + N) :
    X - (Xbar + K *ᵥ (Y - C *ᵥ Xbar)) =
      ((1 - K * C) *ᵥ X + (-K) *ᵥ N) - (1 - K * C) *ᵥ Xbar := by
  rw [hY, add_sub_right_comm, ← Matrix.mulVec_sub, Matrix.mulVec_add, Matrix.mulVec_mulVec]
  calc
    X - (Xbar + ((K * C) *ᵥ (X - Xbar) + K *ᵥ N))
      = (X - Xbar) - (K * C) *ᵥ (X - Xbar) - K *ᵥ N := by
        ext u
        simp only [Pi.sub_apply, Pi.add_apply]
        ring
    _ = (1 : Matrix (Fin m × Fin nx) (Fin m × Fin nx) ℝ) *ᵥ (X - Xbar) -
          (K * C) *ᵥ (X - Xbar) - K *ᵥ N := by
        rw [Matrix.one_mulVec]
    _ = (1 - K * C) *ᵥ (X - Xbar) - K *ᵥ N := by
        rw [← Matrix.sub_mulVec]
    _ = ((1 - K * C) *ᵥ X - (1 - K * C) *ᵥ Xbar) - K *ᵥ N := by
        rw [Matrix.mulVec_sub]
    _ = ((1 - K * C) *ᵥ X + (-K) *ᵥ N) - (1 - K * C) *ᵥ Xbar := by
        rw [Matrix.neg_mulVec, ← sub_eq_add_neg, sub_right_comm]

private lemma memLp_liftedPostError {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {nx m : ℕ} {ny : ℕ → ℕ} {k : ℕ}
    (C : Matrix (LiftedMeasIdx ny k m) (Fin m × Fin nx) ℝ)
    {X : Ω → (Fin m × Fin nx) → ℝ} {Y N : Ω → LiftedMeasIdx ny k m → ℝ}
    (Xbar : (Fin m × Fin nx) → ℝ)
    (K : Matrix (Fin m × Fin nx) (LiftedMeasIdx ny k m) ℝ)
    (hX_mem : ∀ u, MemLp (fun ω ↦ X ω u) 2 P)
    (hN_mem : ∀ v, MemLp (fun ω ↦ N ω v) 2 P)
    (hY : ∀ ω, Y ω = C *ᵥ X ω + N ω) (u : Fin m × Fin nx) :
    MemLp (fun ω ↦ (X ω - (Xbar + K *ᵥ (Y ω - C *ᵥ Xbar))) u) 2 P := by
  let E₀ : Ω → (Fin m × Fin nx) → ℝ := fun ω ↦ (1 - K * C) *ᵥ X ω + (-K) *ᵥ N ω
  have heq : (fun ω ↦ (X ω - (Xbar + K *ᵥ (Y ω - C *ᵥ Xbar))) u) =
      fun ω ↦ E₀ ω u - ((1 - K * C) *ᵥ Xbar) u :=
    funext fun ω ↦ congr_fun (liftedPostError_eq C (X ω) Xbar (Y ω) (N ω) K (hY ω)) u
  rw [heq]
  exact ((memLp_mulVec (1 - K * C) hX_mem u).add (memLp_mulVec (-K) hN_mem u)).sub
    (memLp_const _)

/-- Joseph-form posterior covariance propagation for the lifted state estimation error:
for any prior lifted state $X$ with $\mathrm{Cov}_P(X) = P^-$, uncorrelated observation noise $N$
with $\mathrm{Cov}_P(N) = R$, measurement $Y = \mathcal{C} X + N$, prior mean $\bar{X}$, and
arbitrary gain $K$, the posterior error $X - \hat{X}^+$ has covariance
$(I - K \mathcal{C}) P^- (I - K \mathcal{C})^\top + K R K^\top$. -/
theorem vecCov_liftedPostError {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {nx m : ℕ} {ny : ℕ → ℕ} {k : ℕ}
    (C : Matrix (LiftedMeasIdx ny k m) (Fin m × Fin nx) ℝ)
    {Rlifted : Matrix (LiftedMeasIdx ny k m) (LiftedMeasIdx ny k m) ℝ}
    {Pminus : Matrix (Fin m × Fin nx) (Fin m × Fin nx) ℝ}
    {X : Ω → (Fin m × Fin nx) → ℝ} {Y N : Ω → LiftedMeasIdx ny k m → ℝ}
    (Xbar : (Fin m × Fin nx) → ℝ)
    (K : Matrix (Fin m × Fin nx) (LiftedMeasIdx ny k m) ℝ)
    (hX_mem : ∀ u, MemLp (fun ω ↦ X ω u) 2 P)
    (hN_mem : ∀ v, MemLp (fun ω ↦ N ω v) 2 P)
    (hX_cov : vecCov P X = Pminus)
    (hN_cov : vecCov P N = Rlifted)
    (hXN : IsVecUncorrelated P X N)
    (hY : ∀ ω, Y ω = C *ᵥ X ω + N ω) :
    let XhatPlus : Ω → (Fin m × Fin nx) → ℝ := fun ω ↦ Xbar + K *ᵥ (Y ω - C *ᵥ Xbar)
    vecCov P (fun ω ↦ X ω - XhatPlus ω) = josephPosteriorCov C Rlifted Pminus K := by
  intro XhatPlus
  let E₀ : Ω → (Fin m × Fin nx) → ℝ := fun ω ↦ (1 - K * C) *ᵥ X ω + (-K) *ᵥ N ω
  have h1_mem := memLp_mulVec (1 - K * C) hX_mem
  have h2_mem := memLp_mulVec (-K) hN_mem
  have hE₀_mem : ∀ u, MemLp (fun ω ↦ E₀ ω u) 2 P := fun u ↦ (h1_mem u).add (h2_mem u)
  have hE₀_int : ∀ u, Integrable (fun ω ↦ E₀ ω u) P :=
    fun u ↦ (hE₀_mem u).integrable one_le_two
  have h12 : IsVecUncorrelated P (fun ω ↦ (1 - K * C) *ᵥ X ω) (fun ω ↦ (-K) *ᵥ N ω) :=
    isVecUncorrelated_mulVec_right h1_mem hN_mem
      (isVecUncorrelated_mulVec_left hX_mem hN_mem hXN (1 - K * C)) (-K)
  have herr : (fun ω ↦ X ω - XhatPlus ω) = fun ω ↦ E₀ ω - (1 - K * C) *ᵥ Xbar :=
    funext fun ω ↦ liftedPostError_eq C (X ω) Xbar (Y ω) (N ω) K (hY ω)
  rw [herr, vecCov_sub_const hE₀_int ((1 - K * C) *ᵥ Xbar),
    vecCov_add_of_isVecUncorrelated h1_mem h2_mem h12,
    vecCov_mulVec (1 - K * C) hX_mem, vecCov_mulVec (-K) hN_mem, hX_cov, hN_cov]
  simp only [Matrix.neg_mul, Matrix.transpose_neg, Matrix.mul_neg, neg_neg,
    ← josephPosteriorCov_def]

/-- Terminal posterior covariance propagation for the extracted state estimation error
$M_m (X - \hat{X}^+)$ at the end of the $m$-step lifting window. -/
theorem vecCov_terminalPostError {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {nx m : ℕ} (hm : 0 < m) {ny : ℕ → ℕ} {k : ℕ}
    (C : Matrix (LiftedMeasIdx ny k m) (Fin m × Fin nx) ℝ)
    {Rlifted : Matrix (LiftedMeasIdx ny k m) (LiftedMeasIdx ny k m) ℝ}
    {Pminus : Matrix (Fin m × Fin nx) (Fin m × Fin nx) ℝ}
    {X : Ω → (Fin m × Fin nx) → ℝ} {Y N : Ω → LiftedMeasIdx ny k m → ℝ}
    (Xbar : (Fin m × Fin nx) → ℝ)
    (K : Matrix (Fin m × Fin nx) (LiftedMeasIdx ny k m) ℝ)
    (hX_mem : ∀ u, MemLp (fun ω ↦ X ω u) 2 P)
    (hN_mem : ∀ v, MemLp (fun ω ↦ N ω v) 2 P)
    (hX_cov : vecCov P X = Pminus)
    (hN_cov : vecCov P N = Rlifted)
    (hXN : IsVecUncorrelated P X N)
    (hY : ∀ ω, Y ω = C *ᵥ X ω + N ω) :
    let XhatPlus : Ω → (Fin m × Fin nx) → ℝ := fun ω ↦ Xbar + K *ᵥ (Y ω - C *ᵥ Xbar)
    vecCov P (fun ω ↦ terminalStateMask nx m hm *ᵥ (X ω - XhatPlus ω)) =
      terminalPosteriorCov nx m hm (josephPosteriorCov C Rlifted Pminus K) := by
  intro XhatPlus
  rw [vecCov_mulVec (terminalStateMask nx m hm)
      (memLp_liftedPostError C Xbar K hX_mem hN_mem hY),
    vecCov_liftedPostError C Xbar K hX_mem hN_mem hX_cov hN_cov hXN hY,
    ← terminalPosteriorCov_def]

end StochasticCovariancePropagation

end Papers.arxiv_2106_06906
