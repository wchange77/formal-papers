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

public import Papers.arxiv_2106_06906.ColoredNoiseAugmentation
public import Papers.arxiv_2106_06906.MultiRateLifting
public import Papers.arxiv_2106_06906.SingleStepPrecision
public import Papers.arxiv_2106_06906.SteadyStateFilter
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic

import PaperLib.Optimization.Control.DiscreteLyapunov.Detectable
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import TauCeti.Topology.Instances.Matrix

/-!
# Aerospace Application Models: Flight Control and Satellite Tracking

Formalization under standard Lean axioms of the longitudinal aircraft flight-control model,
continuous-time disturbance-filter augmentation, Tustin bilinear discretization, sensor pruning,
precision-bound monotonicity, periodic linearized satellite tracking dynamics, continuous-time
LTV Lyapunov covariance propagation, and discrete-time process-noise covariance integral from
Section 5 of Das and Bhattacharya, *Optimal Sensor Precision for Multi-Rate Sensing for Bounded
Estimation Error* (arXiv:2106.06906v1).

## Main declarations

- `Papers.arxiv_2106_06906.flightControlA`, `Papers.arxiv_2106_06906.flightControlB`,
  `Papers.arxiv_2106_06906.flightControlC`, `Papers.arxiv_2106_06906.flightControlD`,
  `Papers.arxiv_2106_06906.flightControlCutoffFreq`,
  `Papers.arxiv_2106_06906.flightControlProcessNoiseVar`,
  `Papers.arxiv_2106_06906.flightControlErrorBudget`: continuous-time longitudinal aircraft
  state-space matrices and disturbance/accuracy parameters.
- `Papers.arxiv_2106_06906.contAugStateMat`, `Papers.arxiv_2106_06906.contAugInputMat`,
  `Papers.arxiv_2106_06906.contAugObsMat`, `Papers.arxiv_2106_06906.contAugDynamics_iff`:
  continuous-time colored-noise filter state augmentation and trajectory equivalence.
- `Papers.arxiv_2106_06906.tustinStateMat`,
  `Papers.arxiv_2106_06906.tustin_lyapunov_identity`,
  `Papers.arxiv_2106_06906.isSchurStable_tustinStateMat`: Tustin (bilinear) discretization,
  exact Cayley–Lyapunov algebraic identity, and Schur stability preservation from Hurwitz
  Lyapunov certificates.
- `Papers.arxiv_2106_06906.prunedSensor_steadyStateCov_eq`,
  `Papers.arxiv_2106_06906.boundedPrecisionObjectives`,
  `Papers.arxiv_2106_06906.precisionCap_feasible_mono`: steady-state covariance invariance
  under zero-precision sensor pruning and monotonicity of feasible precision sets and infima in
  the sensor precision cap $s_{\max}$.
- `Papers.arxiv_2106_06906.satelliteStateMat`, `Papers.arxiv_2106_06906.satelliteInputMat`,
  `Papers.arxiv_2106_06906.satelliteStateMat_periodic`,
  `Papers.arxiv_2106_06906.lyapunovVariationOfConstants`,
  `Papers.arxiv_2106_06906.lyapunovODE_variationOfConstants`,
  `Papers.arxiv_2106_06906.discreteProcessCov_eq_integral`,
  `Papers.arxiv_2106_06906.posSemidef_discreteProcessCov`,
  `Papers.arxiv_2106_06906.satelliteErrorBudget`: periodic linearized satellite tracking
  dynamics, variation-of-constants solution of the continuous-time LTV Lyapunov covariance ODE,
  exact discretized process-noise covariance integral, and Example 3 posterior trace budget.

## Source correspondence

- `\label{sec:model}`, `\label{dynamics}`: longitudinal aircraft state-space matrices and
  first-order disturbance filter augmentation (`flightControlA`, `flightControlB`,
  `flightControlC`, `flightControlD`, `contAugStateMat`, `contAugInputMat`, `contAugObsMat`,
  `contAugDynamics_iff`).
- Examples 1–2: Tustin discretization (`tustinStateMat`,
  `tustin_lyapunov_identity`, `isSchurStable_tustinStateMat`), zero-precision sensor pruning
  (`prunedSensor_steadyStateCov_eq`), and $s_{\max}$ feasibility/infimum monotonicity
  (`boundedPrecisionObjectives`, `precisionCap_feasible_mono`).
- `\label{satDyn}`, `\label{stat:icCov}`:
  orbital parameters, $2\pi/12.4$-periodic linearized satellite dynamics (`satelliteStateMat`,
  `satelliteInputMat`, `satelliteStateMat_periodic`), LTV Lyapunov ODE variation-of-constants
  solution (`lyapunovODE_variationOfConstants`), discretized process-noise covariance integral
  (`discreteProcessCov_eq_integral`, `posSemidef_discreteProcessCov`), and Example 3 budget
  (`satelliteErrorBudget`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2106_06906

open Matrix MeasureTheory intervalIntegral
open scoped MatrixOrder Topology

/-! ### Section 5.1: Longitudinal Flight Control Model and Examples 1–2 -/

section FlightControlModel

/-- Continuous-time longitudinal aircraft state matrix $A \in \mathbb{R}^{4 \times 4}$ for
state $[V, \alpha, \theta, q]^\top$. -/
def flightControlA : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-0.0179,  33.2244, -32.1700,  0.6728;
     -0.0001,  -1.4528,   0,       0.9323;
      0,        0,        0,       1.0000;
     -0.0000,  -4.1970,   0,      -1.8836]

/-- Definitional unfolding of `flightControlA`. -/
lemma flightControlA_def :
    flightControlA =
      !![-0.0179,  33.2244, -32.1700,  0.6728;
         -0.0001,  -1.4528,   0,       0.9323;
          0,        0,        0,       1.0000;
         -0.0000,  -4.1970,   0,      -1.8836] := by rfl

/-- Entry `(i, j)` of `flightControlA`. -/
@[simp, grind =] lemma flightControlA_apply (i j : Fin 4) :
    flightControlA i j =
      (!![-0.0179,  33.2244, -32.1700,  0.6728;
          -0.0001,  -1.4528,   0,       0.9323;
           0,        0,        0,       1.0000;
          -0.0000,  -4.1970,   0,      -1.8836] : Matrix (Fin 4) (Fin 4) ℝ) i j := by rfl

/-- Continuous-time longitudinal aircraft disturbance input matrix
$B \in \mathbb{R}^{4 \times 1}$. -/
def flightControlB : Matrix (Fin 4) (Fin 1) ℝ :=
  !![0.5697; -0.0029; 0; -0.4670]

/-- Definitional unfolding of `flightControlB`. -/
lemma flightControlB_def :
    flightControlB = !![0.5697; -0.0029; 0; -0.4670] := by rfl

/-- Entry `(i, j)` of `flightControlB`. -/
@[simp, grind =] lemma flightControlB_apply (i : Fin 4) (j : Fin 1) :
    flightControlB i j =
      (!![0.5697; -0.0029; 0; -0.4670] : Matrix (Fin 4) (Fin 1) ℝ) i j := by rfl

/-- Continuous-time longitudinal aircraft sensor observation matrix
$C \in \mathbb{R}^{5 \times 4}$ for outputs $[\dot{u}, \dot{w}, \alpha, q, \bar{q}]^\top$. -/
def flightControlC : Matrix (Fin 5) (Fin 4) ℝ :=
  (1000 : ℝ) •
    !![-0.0000,  0.0332, -0.0322, 0.0007;
       -0.0001, -1.3544,  0,      0.8692;
        0,       0.0010,  0,      0;
        0,       0,       0,      0.0010;
        0.0017,  0,       0,      0]

/-- Definitional unfolding of `flightControlC`. -/
lemma flightControlC_def :
    flightControlC =
      (1000 : ℝ) •
        !![-0.0000,  0.0332, -0.0322, 0.0007;
           -0.0001, -1.3544,  0,      0.8692;
            0,       0.0010,  0,      0;
            0,       0,       0,      0.0010;
            0.0017,  0,       0,      0] := by rfl

/-- Entry `(i, j)` of `flightControlC`. -/
@[simp, grind =] lemma flightControlC_apply (i : Fin 5) (j : Fin 4) :
    flightControlC i j =
      ((1000 : ℝ) •
        !![-0.0000,  0.0332, -0.0322, 0.0007;
           -0.0001, -1.3544,  0,      0.8692;
            0,       0.0010,  0,      0;
            0,       0,       0,      0.0010;
            0.0017,  0,       0,      0] : Matrix (Fin 5) (Fin 4) ℝ) i j := by rfl

/-- Continuous-time direct disturbance feedthrough matrix $D \in \mathbb{R}^{5 \times 1}$. -/
def flightControlD : Matrix (Fin 5) (Fin 1) ℝ :=
  !![0.5697; -2.7345; 0; 0; 0]

/-- Definitional unfolding of `flightControlD`. -/
lemma flightControlD_def :
    flightControlD = !![0.5697; -2.7345; 0; 0; 0] := by rfl

/-- Entry `(i, j)` of `flightControlD`. -/
@[simp, grind =] lemma flightControlD_apply (i : Fin 5) (j : Fin 1) :
    flightControlD i j =
      (!![0.5697; -2.7345; 0; 0; 0] : Matrix (Fin 5) (Fin 1) ℝ) i j := by rfl

/-- Cutoff frequency $\omega_c = 10\text{ rad/s}$ of the first-order disturbance filter. -/
def flightControlCutoffFreq : ℝ := 10

/-- Definitional unfolding of `flightControlCutoffFreq`. -/
lemma flightControlCutoffFreq_def : flightControlCutoffFreq = 10 := by rfl

/-- White-noise driving variance $5\text{ deg}^2$ for the vibrating control-surface disturbance. -/
def flightControlProcessNoiseVar : ℝ := 5

/-- Definitional unfolding of `flightControlProcessNoiseVar`. -/
lemma flightControlProcessNoiseVar_def : flightControlProcessNoiseVar = 5 := by rfl

/-- Steady-state estimation error trace budget $\gamma_d = 0.1$ in Examples 1 and 2. -/
def flightControlErrorBudget : ℝ := 0.1

/-- Definitional unfolding of `flightControlErrorBudget`. -/
lemma flightControlErrorBudget_def : flightControlErrorBudget = 0.1 := by rfl

/-- Sampling interval $\Delta t = 0.01\text{ s}$ ($100\text{ Hz}$) in Example 1. -/
def flightControlSampleTimeEx1 : ℝ := 0.01

/-- Definitional unfolding of `flightControlSampleTimeEx1`. -/
lemma flightControlSampleTimeEx1_def : flightControlSampleTimeEx1 = 0.01 := by rfl

/-- Fast sensing interval $dt = 1/1000\text{ s}$ ($1\text{ kHz}$) in Example 2. -/
noncomputable def flightControlSampleTimeEx2 : ℝ := 1 / 1000

/-- Definitional unfolding of `flightControlSampleTimeEx2`. -/
lemma flightControlSampleTimeEx2_def : flightControlSampleTimeEx2 = 1 / 1000 := by rfl

/-- Multi-rate window ratio $q = 10$ ($1\text{ kHz}$ sensing vs. $100\text{ Hz}$ control) in
Example 2. -/
def flightControlMultiRateRatio : ℕ := 10

/-- Definitional unfolding of `flightControlMultiRateRatio`. -/
lemma flightControlMultiRateRatio_def : flightControlMultiRateRatio = 10 := by rfl

/-- Continuous-time colored-noise filter state matrix $G_c = -\omega_c I_1$ for
$\dot{x}_d = \omega_c (-x_d + w)$. -/
def flightControlFilterStateMat : Matrix (Fin 1) (Fin 1) ℝ :=
  -flightControlCutoffFreq • 1

/-- Definitional unfolding of `flightControlFilterStateMat`. -/
lemma flightControlFilterStateMat_def :
    flightControlFilterStateMat = -flightControlCutoffFreq • 1 := by rfl

/-- Entry `(i, j)` of `flightControlFilterStateMat`. -/
@[simp, grind =] lemma flightControlFilterStateMat_apply (i j : Fin 1) :
    flightControlFilterStateMat i j =
      (-flightControlCutoffFreq • (1 : Matrix (Fin 1) (Fin 1) ℝ)) i j := by rfl

/-- Continuous-time colored-noise filter input matrix $H_c = \omega_c I_1$ for
$\dot{x}_d = \omega_c (-x_d + w)$. -/
def flightControlFilterInputMat : Matrix (Fin 1) (Fin 1) ℝ :=
  flightControlCutoffFreq • 1

/-- Definitional unfolding of `flightControlFilterInputMat`. -/
lemma flightControlFilterInputMat_def :
    flightControlFilterInputMat = flightControlCutoffFreq • 1 := by rfl

/-- Entry `(i, j)` of `flightControlFilterInputMat`. -/
@[simp, grind =] lemma flightControlFilterInputMat_apply (i j : Fin 1) :
    flightControlFilterInputMat i j =
      (flightControlCutoffFreq • (1 : Matrix (Fin 1) (Fin 1) ℝ)) i j := by rfl

/-- Continuous-time augmented state matrix
$\begin{bmatrix} A & B \\ 0 & G_c \end{bmatrix}$ coupling plant states $x$ and disturbance filter
states $x_d$. -/
def contAugStateMat {nx nw : ℕ} (A : Matrix (Fin nx) (Fin nx) ℝ)
    (B : Matrix (Fin nx) (Fin nw) ℝ) (Gc : Matrix (Fin nw) (Fin nw) ℝ) :
    Matrix (Fin nx ⊕ Fin nw) (Fin nx ⊕ Fin nw) ℝ :=
  Matrix.fromBlocks A B 0 Gc

/-- Definitional unfolding of `contAugStateMat`. -/
lemma contAugStateMat_def {nx nw : ℕ} (A : Matrix (Fin nx) (Fin nx) ℝ)
    (B : Matrix (Fin nx) (Fin nw) ℝ) (Gc : Matrix (Fin nw) (Fin nw) ℝ) :
    contAugStateMat A B Gc = Matrix.fromBlocks A B 0 Gc := by rfl

/-- Entry `(i, j)` of `contAugStateMat A B Gc`. -/
@[simp, grind =] lemma contAugStateMat_apply {nx nw : ℕ} (A : Matrix (Fin nx) (Fin nx) ℝ)
    (B : Matrix (Fin nx) (Fin nw) ℝ) (Gc : Matrix (Fin nw) (Fin nw) ℝ)
    (i j : Fin nx ⊕ Fin nw) :
    contAugStateMat A B Gc i j = Matrix.fromBlocks A B 0 Gc i j := by rfl

/-- Continuous-time augmented white-noise input matrix
$\begin{bmatrix} 0 \\ H_c \end{bmatrix}$. -/
def contAugInputMat (nx : ℕ) {nw : ℕ} (Hc : Matrix (Fin nw) (Fin nw) ℝ) :
    Matrix (Fin nx ⊕ Fin nw) (Fin nw) ℝ :=
  Matrix.fromRows 0 Hc

/-- Definitional unfolding of `contAugInputMat`. -/
lemma contAugInputMat_def (nx : ℕ) {nw : ℕ} (Hc : Matrix (Fin nw) (Fin nw) ℝ) :
    contAugInputMat nx Hc = Matrix.fromRows 0 Hc := by rfl

/-- Entry `(i, j)` of `contAugInputMat nx Hc`. -/
@[simp, grind =] lemma contAugInputMat_apply (nx : ℕ) {nw : ℕ} (Hc : Matrix (Fin nw) (Fin nw) ℝ)
    (i : Fin nx ⊕ Fin nw) (j : Fin nw) :
    contAugInputMat nx Hc i j = Matrix.fromRows 0 Hc i j := by rfl

/-- Continuous-time augmented observation matrix $\begin{bmatrix} C & D \end{bmatrix}$ absorbing
direct disturbance feedthrough $D x_d$ into the augmented state output. -/
def contAugObsMat {nx nw ny : ℕ} (C : Matrix (Fin ny) (Fin nx) ℝ)
    (D : Matrix (Fin ny) (Fin nw) ℝ) : Matrix (Fin ny) (Fin nx ⊕ Fin nw) ℝ :=
  Matrix.fromCols C D

/-- Definitional unfolding of `contAugObsMat`. -/
lemma contAugObsMat_def {nx nw ny : ℕ} (C : Matrix (Fin ny) (Fin nx) ℝ)
    (D : Matrix (Fin ny) (Fin nw) ℝ) :
    contAugObsMat C D = Matrix.fromCols C D := by rfl

/-- Entry `(i, j)` of `contAugObsMat C D`. -/
@[simp, grind =] lemma contAugObsMat_apply {nx nw ny : ℕ} (C : Matrix (Fin ny) (Fin nx) ℝ)
    (D : Matrix (Fin ny) (Fin nw) ℝ) (i : Fin ny) (j : Fin nx ⊕ Fin nw) :
    contAugObsMat C D i j = Matrix.fromCols C D i j := by rfl

/-- Output equivalence $C x + D x_d + n = \begin{bmatrix} C & D \end{bmatrix}
\begin{bmatrix} x \\ x_d \end{bmatrix} + n$. -/
theorem contAugOutput_eq {nx nw ny : ℕ} (C : Matrix (Fin ny) (Fin nx) ℝ)
    (D : Matrix (Fin ny) (Fin nw) ℝ) (x : Fin nx → ℝ) (xd : Fin nw → ℝ) (n : Fin ny → ℝ) :
    C *ᵥ x + D *ᵥ xd + n = contAugObsMat C D *ᵥ Sum.elim x xd + n := by
  rw [contAugObsMat_def, Matrix.fromCols_mulVec_sumElim]

/-- Equivalence between coupled continuous-time plant-filter ODEs
$\dot{x} = A x + B x_d$, $\dot{x}_d = G_c x_d + H_c w$ and the augmented state-space ODE
$\frac{d}{dt} \begin{bmatrix} x \\ x_d \end{bmatrix} =
\begin{bmatrix} A & B \\ 0 & G_c \end{bmatrix} \begin{bmatrix} x \\ x_d \end{bmatrix} +
\begin{bmatrix} 0 \\ H_c \end{bmatrix} w$. -/
theorem contAugDynamics_iff {nx nw : ℕ} (A : Matrix (Fin nx) (Fin nx) ℝ)
    (B : Matrix (Fin nx) (Fin nw) ℝ) (Gc Hc : Matrix (Fin nw) (Fin nw) ℝ)
    (x : ℝ → Fin nx → ℝ) (xd w : ℝ → Fin nw → ℝ) (t : ℝ) :
    (HasDerivAt x (A *ᵥ x t + B *ᵥ xd t) t ∧
      HasDerivAt xd (Gc *ᵥ xd t + Hc *ᵥ w t) t) ↔
      HasDerivAt (fun s ↦ Sum.elim (x s) (xd s))
        (contAugStateMat A B Gc *ᵥ Sum.elim (x t) (xd t) +
          contAugInputMat nx Hc *ᵥ w t) t := by
  rw [hasDerivAt_pi, hasDerivAt_pi, hasDerivAt_pi, Sum.forall]
  refine and_congr ?_ ?_
  · refine forall_congr' fun i ↦ ?_
    have hi : (contAugStateMat A B Gc *ᵥ Sum.elim (x t) (xd t) +
        contAugInputMat nx Hc *ᵥ w t) (Sum.inl i) = (A *ᵥ x t + B *ᵥ xd t) i := by
      simp [contAugStateMat_def, contAugInputMat_def, Matrix.fromBlocks_mulVec,
        Matrix.fromRows_mulVec]
    rw [hi]
    simp only [Sum.elim_inl]
  · refine forall_congr' fun j ↦ ?_
    have hj : (contAugStateMat A B Gc *ᵥ Sum.elim (x t) (xd t) +
        contAugInputMat nx Hc *ᵥ w t) (Sum.inr j) = (Gc *ᵥ xd t + Hc *ᵥ w t) j := by
      simp [contAugStateMat_def, contAugInputMat_def, Matrix.fromBlocks_mulVec,
        Matrix.fromRows_mulVec]
    rw [hj]
    simp only [Sum.elim_inr]

/-! ### Tustin (Bilinear) Discretization and Lyapunov Stability Preservation -/

/-- Tustin (bilinear) state transition matrix
$A_d = (I + \frac{\Delta t}{2} A_c)(I - \frac{\Delta t}{2} A_c)^{-1}$ for step size $\Delta t$. -/
noncomputable def tustinStateMat {n : Type*} [Fintype n] [DecidableEq n]
    (Ac : Matrix n n ℝ) (dt : ℝ) : Matrix n n ℝ :=
  (1 + (dt / 2) • Ac) * (1 - (dt / 2) • Ac)⁻¹

/-- Definitional unfolding of `tustinStateMat`. -/
lemma tustinStateMat_def {n : Type*} [Fintype n] [DecidableEq n]
    (Ac : Matrix n n ℝ) (dt : ℝ) :
    tustinStateMat Ac dt = (1 + (dt / 2) • Ac) * (1 - (dt / 2) • Ac)⁻¹ := by rfl

/-- Entry `(i, j)` of `tustinStateMat Ac dt`. -/
@[simp, grind =] lemma tustinStateMat_apply {n : Type*} [Fintype n] [DecidableEq n]
    (Ac : Matrix n n ℝ) (dt : ℝ) (i j : n) :
    tustinStateMat Ac dt i j = ((1 + (dt / 2) • Ac) * (1 - (dt / 2) • Ac)⁻¹) i j := by rfl

/-- Exact Cayley–Lyapunov algebraic identity for Tustin discretization: whenever
$I - \frac{\Delta t}{2} A_c$ is invertible,
$A_d^\top P A_d - P = \Delta t \, (I - \frac{\Delta t}{2} A_c)^{-\top} (A_c^\top P + P A_c)
(I - \frac{\Delta t}{2} A_c)^{-1}$. -/
theorem tustin_lyapunov_identity {n : Type*} [Fintype n] [DecidableEq n]
    (Ac P : Matrix n n ℝ) (dt : ℝ) (hunit : IsUnit (1 - (dt / 2) • Ac)) :
    (tustinStateMat Ac dt)ᵀ * P * (tustinStateMat Ac dt) - P =
      dt • (((1 - (dt / 2) • Ac)⁻¹)ᵀ * (Acᵀ * P + P * Ac) * (1 - (dt / 2) • Ac)⁻¹) := by
  set h := dt / 2
  set M := (1 : Matrix n n ℝ) - h • Ac
  set N := (1 : Matrix n n ℝ) + h • Ac
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
  have hM_mul : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hMt_mul : (M⁻¹)ᵀ * Mᵀ = 1 := by
    rw [← Matrix.transpose_mul, hM_mul, Matrix.transpose_one]
  have hquad : Nᵀ * P * N - Mᵀ * P * M = dt • (Acᵀ * P + P * Ac) := by
    have hdiff : Nᵀ * P * N - Mᵀ * P * M = (2 * h) • (Acᵀ * P + P * Ac) := by
      dsimp only [M, N]
      rw [Matrix.transpose_add, Matrix.transpose_sub, Matrix.transpose_one,
        Matrix.transpose_smul]
      simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.mul_add, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul]
      module
    have h2h : 2 * h = dt := by
      dsimp only [h]
      ring
    rwa [h2h] at hdiff
  calc
    (tustinStateMat Ac dt)ᵀ * P * (tustinStateMat Ac dt) - P
      = ((M⁻¹)ᵀ * Nᵀ) * P * (N * M⁻¹) - ((M⁻¹)ᵀ * Mᵀ) * P * (M * M⁻¹) := by
          rw [tustinStateMat_def, Matrix.transpose_mul, hMt_mul, hM_mul, Matrix.one_mul,
            Matrix.mul_one]
    _ = (M⁻¹)ᵀ * (Nᵀ * P * N - Mᵀ * P * M) * M⁻¹ := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    _ = dt • ((M⁻¹)ᵀ * (Acᵀ * P + P * Ac) * M⁻¹) := by
          rw [hquad, Matrix.mul_smul, Matrix.smul_mul]

/-- Schur stability preservation under Tustin discretization: if $\Delta t > 0$,
$I - \frac{\Delta t}{2} A_c$ is invertible, and $(A_c, P)$ satisfies the strict continuous-time
Hurwitz Lyapunov inequality $P \succ 0$ and $-(A_c^\top P + P A_c) \succ 0$, then
`tustinStateMat Ac dt` is Schur stable. -/
theorem isSchurStable_tustinStateMat {n : Type*} [Fintype n] [DecidableEq n]
    {Ac P : Matrix n n ℝ} {dt : ℝ} (hdt : 0 < dt)
    (hunit : IsUnit (1 - (dt / 2) • Ac)) (hP : P.PosDef)
    (hlyap : (-(Acᵀ * P + P * Ac)).PosDef) :
    (tustinStateMat Ac dt).IsSchurStable := by
  set Ad := tustinStateMat Ac dt
  set M := (1 : Matrix n n ℝ) - (dt / 2) • Ac
  set Q := -(Acᵀ * P + P * Ac)
  set S := Matrix.steinLinearMap Ad P
  have hS_eq : S = dt • ((M⁻¹)ᵀ * Q * M⁻¹) := by
    have hid := tustin_lyapunov_identity Ac P dt hunit
    dsimp only [S, Ad, M, Q]
    rw [Matrix.steinLinearMap_apply]
    have hneg : P - (tustinStateMat Ac dt)ᵀ * P * (tustinStateMat Ac dt) =
        -((tustinStateMat Ac dt)ᵀ * P * (tustinStateMat Ac dt) - P) := by abel
    rw [hneg, hid, ← smul_neg, Matrix.mul_neg, Matrix.neg_mul]
  have hdetM : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hunit
  have hS_posDef : S.PosDef := by
    rw [hS_eq]
    refine (Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_).smul hdt
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
        Matrix.transpose_mul, Matrix.transpose_transpose,
        hlyap.isHermitian.isSymm.eq, Matrix.mul_assoc]
    · have hy : M⁻¹ *ᵥ x ≠ 0 := by
        intro hy0
        apply hx
        have h1 : (M * M⁻¹) *ᵥ x = 0 := by rw [← Matrix.mulVec_mulVec, hy0, Matrix.mulVec_zero]
        rwa [Matrix.mul_nonsing_inv M hdetM, Matrix.one_mulVec] at h1
      have hquad : star x ⬝ᵥ (((M⁻¹)ᵀ * Q * M⁻¹) *ᵥ x) =
          star (M⁻¹ *ᵥ x) ⬝ᵥ (Q *ᵥ (M⁻¹ *ᵥ x)) := by
        simp only [star_trivial, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
          Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      rw [hquad]
      exact hlyap.dotProduct_mulVec_pos hy
  let Cobs : Matrix n n ℝ := CFC.sqrt S
  have hCS_symm : Cobsᵀ = Cobs := (CFC.sqrt_nonneg S).posSemidef.isHermitian.isSymm
  have hCS : Cobsᵀ * Cobs = S := by
    rw [hCS_symm]
    exact CFC.sqrt_mul_sqrt_self S hS_posDef.posSemidef.nonneg
  have hCobs_unit : IsUnit Cobs := by
    have hmul : Cobs * Cobs = S := CFC.sqrt_mul_sqrt_self S hS_posDef.posSemidef.nonneg
    exact isUnit_mul_self_iff.mp (hmul.symm ▸ hS_posDef.isUnit)
  have hCobs_det : IsUnit Cobs.det := (Matrix.isUnit_iff_isUnit_det Cobs).mp hCobs_unit
  have hdet : Matrix.IsDetectable Ad Cobs := by
    rw [Matrix.isDetectable_iff]
    refine ⟨Ad * Cobs⁻¹, ?_⟩
    have hzero : Ad - (Ad * Cobs⁻¹) * Cobs = 0 := by
      rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Cobs hCobs_det, Matrix.mul_one, sub_self]
    rw [hzero]
    exact Matrix.isSchurStable_zero
  have hstein_sub : (Matrix.steinLinearMap Ad P - Cobsᵀ * Cobs).PosSemidef := by
    rw [hCS, sub_self]
    exact Matrix.PosSemidef.zero
  exact Matrix.isSchurStable_of_posSemidef_steinLinearMap_sub_of_isDetectable
    hP.posSemidef hstein_sub hdet

/-! ### Sensor Pruning Equivalence and Precision Cap Monotonicity (Examples 1–3) -/

/-- Zero-precision sensor pruning invariance: when sensors are partitioned into active channels
`ny₁` with observation matrix `C₁` and noise covariance `R₁ ≻ 0` and pruned channels `ny₂` with
observation matrix `C₂` and zero precision (gain columns zeroed on `ny₂`), the full-dictionary
Riccati operator with zero-padded gain `K_full = [K₁, 0]` coincides with the active-sensor
Riccati operator, and the unique stabilizing ARE solution `P₁ = steadyStateFilterARE A B C₁ Q R₁`
satisfies the full-dictionary stabilizing Riccati equation with identical plant-state covariance
`steadyStateCov nx nw m P₁`. -/
theorem prunedSensor_steadyStateCov_eq {nx nw m : ℕ} {ny₁ ny₂ : Type*}
    [Fintype ny₁] [Fintype ny₂] [DecidableEq ny₁]
    (A : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    (B : Matrix (Fin nx ⊕ (Fin m × Fin nw)) (Fin m × Fin nw) ℝ)
    (C₁ : Matrix ny₁ (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    (C₂ : Matrix ny₂ (Fin nx ⊕ (Fin m × Fin nw)) ℝ)
    {Q : Matrix (Fin m × Fin nw) (Fin m × Fin nw) ℝ} {R₁ : Matrix ny₁ ny₁ ℝ}
    (R₂ : Matrix ny₂ ny₂ ℝ)
    (hQ : Q.PosSemidef) (hR₁ : R₁.PosDef)
    (hdet₁ : Matrix.IsDetectable A C₁)
    (hstab : Matrix.IsStabilizable A (B * matrixSqrt Q)) :
    let P₁ := steadyStateFilterARE A B C₁ Q R₁
    let K₁ := ProbabilityTheory.kalmanFilterGain C₁ R₁ P₁
    let Cfull := Matrix.fromRows C₁ C₂
    let Rfull := Matrix.fromBlocks R₁ 0 0 R₂
    let Kfull := Matrix.fromCols K₁ (0 : Matrix (Fin nx ⊕ (Fin m × Fin nw)) ny₂ ℝ)
    filterRiccatiStepOfGain A B Cfull Q Rfull Kfull P₁ = P₁ ∧
      (A - A * Kfull * Cfull).IsSchurStable ∧
      steadyStateCov nx nw m (filterRiccatiStepOfGain A B Cfull Q Rfull Kfull P₁) =
        steadyStateCov nx nw m P₁ := by
  intro P₁ K₁ Cfull Rfull Kfull
  have hKC : Kfull * Cfull = K₁ * C₁ := by
    dsimp only [Kfull, Cfull]
    rw [Matrix.fromCols_mul_fromRows, Matrix.zero_mul, add_zero]
  have hKRK : Kfull * Rfull * Kfullᵀ = K₁ * R₁ * K₁ᵀ := by
    dsimp only [Kfull, Rfull]
    rw [Matrix.transpose_fromCols, Matrix.transpose_zero, Matrix.fromCols_mul_fromBlocks,
      Matrix.mul_zero, add_zero, Matrix.fromCols_mul_fromRows, Matrix.mul_zero, add_zero]
  have hstep_eq : filterRiccatiStepOfGain A B Cfull Q Rfull Kfull P₁ =
      filterRiccatiStepOfGain A B C₁ Q R₁ K₁ P₁ := by
    rw [filterRiccatiStepOfGain_def, filterRiccatiStepOfGain_def, hKC, hKRK]
  obtain ⟨hP₁_psd, hare₁, hstab₁⟩ :=
    isStabilizingFilterARE_iff.mp (steadyStateFilterARE_spec hQ hR₁ hdet₁ hstab)
  have hfixed : filterRiccatiStepOfGain A B Cfull Q Rfull Kfull P₁ = P₁ := by
    rw [hstep_eq, ← filterRiccatiStep_eq_of_kalmanGain A B C₁ Q hP₁_psd hR₁, hare₁]
  refine ⟨hfixed, ?_, congrArg (steadyStateCov nx nw m) hfixed⟩
  have hcl : A - A * Kfull * Cfull = A - A * K₁ * C₁ := by
    rw [Matrix.mul_assoc, hKC, ← Matrix.mul_assoc]
  rwa [hcl]

/-- Set of weighted $l_1$ precision objectives `∑ i, w i * s i` over strictly positive bounded
sensor precisions `0 < s ≤ smax` satisfying a feasibility predicate `P s`. -/
def boundedPrecisionObjectives {ι : Type*} [Fintype ι] (w smax : ι → ℝ)
    (P : (ι → ℝ) → Prop) : Set ℝ :=
  { obj : ℝ | ∃ s : ι → ℝ, (∀ i, 0 < s i) ∧ (∀ i, s i ≤ smax i) ∧ P s ∧
    obj = ∑ i, w i * s i }

/-- Definitional unfolding of `boundedPrecisionObjectives`. -/
lemma boundedPrecisionObjectives_def {ι : Type*} [Fintype ι] (w smax : ι → ℝ)
    (P : (ι → ℝ) → Prop) :
    boundedPrecisionObjectives w smax P =
      { obj : ℝ | ∃ s : ι → ℝ, (∀ i, 0 < s i) ∧ (∀ i, s i ≤ smax i) ∧ P s ∧
        obj = ∑ i, w i * s i } := by rfl

/-- Membership characterization for `boundedPrecisionObjectives`. -/
@[simp, grind =] lemma mem_boundedPrecisionObjectives_iff {ι : Type*} [Fintype ι]
    (w smax : ι → ℝ) (P : (ι → ℝ) → Prop) (obj : ℝ) :
    obj ∈ boundedPrecisionObjectives w smax P ↔
      ∃ s : ι → ℝ, (∀ i, 0 < s i) ∧ (∀ i, s i ≤ smax i) ∧ P s ∧
        obj = ∑ i, w i * s i := Iff.rfl

/-- Increasing the upper sensor precision cap `smax₁ ≤ smax₂` enlarges the feasible objective set
and decreases (antitone) the optimal infimum precision objective (Examples 2 and 3). -/
theorem precisionCap_feasible_mono {ι : Type*} [Fintype ι] {w smax₁ smax₂ : ι → ℝ}
    {P : (ι → ℝ) → Prop} (hw : ∀ i, 0 ≤ w i) (hsmax : ∀ i, smax₁ i ≤ smax₂ i)
    (hne : (boundedPrecisionObjectives w smax₁ P).Nonempty) :
    boundedPrecisionObjectives w smax₁ P ⊆ boundedPrecisionObjectives w smax₂ P ∧
      sInf (boundedPrecisionObjectives w smax₂ P) ≤
        sInf (boundedPrecisionObjectives w smax₁ P) := by
  have hsub : boundedPrecisionObjectives w smax₁ P ⊆ boundedPrecisionObjectives w smax₂ P := by
    rintro obj ⟨s, hs0, hs1, hP, rfl⟩
    exact ⟨s, hs0, fun i ↦ (hs1 i).trans (hsmax i), hP, rfl⟩
  have hbdd : BddBelow (boundedPrecisionObjectives w smax₂ P) :=
    ⟨0, by
      rintro obj ⟨s, hs0, _, _, rfl⟩
      exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hs0 i).le⟩
  exact ⟨hsub, csInf_le_csInf hbdd hne hsub⟩

end FlightControlModel

/-! ### Section 5.2: Satellite Tracking Model and Example 3 -/

section SatelliteTrackingModel

/-- Earth equatorial radius $R_E = 6378.1363\text{ km}$ (Table 1). -/
def satEarthRadius : ℝ := 6378.1363

/-- Definitional unfolding of `satEarthRadius`. -/
lemma satEarthRadius_def : satEarthRadius = 6378.1363 := by rfl

/-- Earth gravitational parameter $\mu_E = 398600.4415\text{ km}^3/\text{s}^2$ (Table 1). -/
def satGravParam : ℝ := 398600.4415

/-- Definitional unfolding of `satGravParam`. -/
lemma satGravParam_def : satGravParam = 398600.4415 := by rfl

/-- Nominal orbital period $T_p = 5.48 \times 10^3\text{ s}$ (Table 1). -/
def satOrbitPeriod : ℝ := 5480

/-- Definitional unfolding of `satOrbitPeriod`. -/
lemma satOrbitPeriod_def : satOrbitPeriod = 5480 := by rfl

/-- Earth oblateness coefficient $J_2 = 1.7555 \times 10^{10}\text{ km}^5/\text{s}^2$
(Table 1). -/
def satJ2Coeff : ℝ := 1.7555e10

/-- Definitional unfolding of `satJ2Coeff`. -/
lemma satJ2Coeff_def : satJ2Coeff = 1.7555e10 := by rfl

/-- Nominal tangential orbital velocity $V_\theta = 7.7027\text{ km/s}$ (Table 1). -/
def satTangentialVel : ℝ := 7.7027

/-- Definitional unfolding of `satTangentialVel`. -/
lemma satTangentialVel_def : satTangentialVel = 7.7027 := by rfl

/-- Nominal orbital altitude $h = 340\text{ km}$ (Table 1). -/
def satAltitude : ℝ := 340

/-- Definitional unfolding of `satAltitude`. -/
lemma satAltitude_def : satAltitude = 340 := by rfl

/-- Normalized station-keeping thrust disturbance standard deviation $\sigma_w = 0.0471$. -/
def satDisturbanceStd : ℝ := 0.0471

/-- Definitional unfolding of `satDisturbanceStd`. -/
lemma satDisturbanceStd_def : satDisturbanceStd = 0.0471 := by rfl

/-- Normalized discretization time step $dt = 0.1$ on $[0, 1]$. -/
def satDiscretizationDt : ℝ := 0.1

/-- Definitional unfolding of `satDiscretizationDt`. -/
lemma satDiscretizationDt_def : satDiscretizationDt = 0.1 := by rfl

/-- Number of Earth-based laser-ranging tracking sites ($10$ sensors) in Example 3. -/
def satNumSensors : ℕ := 10

/-- Definitional unfolding of `satNumSensors`. -/
lemma satNumSensors_def : satNumSensors = 10 := by rfl

/-- Continuous-time station-keeping process noise covariance $Q = 0.0471^2 I_2$. -/
def satProcessNoiseCov : Matrix (Fin 2) (Fin 2) ℝ :=
  (satDisturbanceStd ^ 2) • 1

/-- Definitional unfolding of `satProcessNoiseCov`. -/
lemma satProcessNoiseCov_def :
    satProcessNoiseCov = (satDisturbanceStd ^ 2) • 1 := by rfl

/-- Entry `(i, j)` of `satProcessNoiseCov`. -/
@[simp, grind =] lemma satProcessNoiseCov_apply (i j : Fin 2) :
    satProcessNoiseCov i j =
      ((satDisturbanceStd ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) i j := by rfl

/-- Positive semidefiniteness of `satProcessNoiseCov`. -/
theorem posSemidef_satProcessNoiseCov : satProcessNoiseCov.PosSemidef := by
  rw [satProcessNoiseCov_def]
  exact Matrix.PosSemidef.one.smul (sq_nonneg _)

/-- Initial perturbation mean $\bar{\mu}(t_0) = [50 / R_E, 0, 0, 0]^\top$. -/
noncomputable def satInitMean : Fin 4 → ℝ :=
  ![50 / satEarthRadius, 0, 0, 0]

/-- Definitional unfolding of `satInitMean`. -/
lemma satInitMean_def :
    satInitMean = ![50 / satEarthRadius, 0, 0, 0] := by rfl

/-- Coordinate `i` of `satInitMean`. -/
@[simp, grind =] lemma satInitMean_apply (i : Fin 4) :
    satInitMean i = (![50 / satEarthRadius, 0, 0, 0] : Fin 4 → ℝ) i := by rfl

/-- Initial perturbation covariance $\bar{\Sigma}(t_0) = 0.01 \, \mathrm{diag}(\bar{\mu}(t_0))$. -/
noncomputable def satInitCov : Matrix (Fin 4) (Fin 4) ℝ :=
  (0.01 : ℝ) • Matrix.diagonal satInitMean

/-- Definitional unfolding of `satInitCov`. -/
lemma satInitCov_def :
    satInitCov = (0.01 : ℝ) • Matrix.diagonal satInitMean := by rfl

/-- Entry `(i, j)` of `satInitCov`. -/
@[simp, grind =] lemma satInitCov_apply (i j : Fin 4) :
    satInitCov i j = ((0.01 : ℝ) • Matrix.diagonal satInitMean) i j := by rfl

/-- Positive semidefiniteness of `satInitCov`. -/
theorem posSemidef_satInitCov : satInitCov.PosSemidef := by
  rw [satInitCov_def]
  refine (Matrix.PosSemidef.diagonal fun i ↦ ?_).smul (by norm_num)
  fin_cases i
  · simp [satInitMean_def, satEarthRadius_def]
    norm_num
  · simp [satInitMean_def]
  · simp [satInitMean_def]
  · simp [satInitMean_def]

/-- Periodic linearized satellite state matrix $A(t) \in \mathbb{R}^{4 \times 4}$ for
perturbation state $[r, \dot{r}, \theta, \dot{\theta}]^\top$. -/
noncomputable def satelliteStateMat (t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0;
     0.416 * Real.cos (12.4 * t) + 126.4, 0, 0.2113 * Real.sin (12.4 * t), 12.59;
     0, 0, 0, 1;
     0.2774 * Real.sin (12.4 * t), -12.21, -0.1408 * Real.cos (12.4 * t), 0]

/-- Definitional unfolding of `satelliteStateMat`. -/
lemma satelliteStateMat_def (t : ℝ) :
    satelliteStateMat t =
      !![0, 1, 0, 0;
         0.416 * Real.cos (12.4 * t) + 126.4, 0, 0.2113 * Real.sin (12.4 * t), 12.59;
         0, 0, 0, 1;
         0.2774 * Real.sin (12.4 * t), -12.21, -0.1408 * Real.cos (12.4 * t), 0] := by rfl

/-- Entry `(i, j)` of `satelliteStateMat t`. -/
@[simp, grind =] lemma satelliteStateMat_apply (t : ℝ) (i j : Fin 4) :
    satelliteStateMat t i j =
      (!![0, 1, 0, 0;
          0.416 * Real.cos (12.4 * t) + 126.4, 0, 0.2113 * Real.sin (12.4 * t), 12.59;
          0, 0, 0, 1;
          0.2774 * Real.sin (12.4 * t), -12.21, -0.1408 * Real.cos (12.4 * t), 0] :
        Matrix (Fin 4) (Fin 4) ℝ) i j := by rfl

/-- Station-keeping thrust input matrix $B \in \mathbb{R}^{4 \times 2}$ in the linearized
satellite dynamics. -/
def satelliteInputMat : Matrix (Fin 4) (Fin 2) ℝ :=
  !![0, 0;
     1, 0;
     0, 0;
     0, 1]

/-- Definitional unfolding of `satelliteInputMat`. -/
lemma satelliteInputMat_def :
    satelliteInputMat = !![0, 0; 1, 0; 0, 0; 0, 1] := by rfl

/-- Entry `(i, j)` of `satelliteInputMat`. -/
@[simp, grind =] lemma satelliteInputMat_apply (i : Fin 4) (j : Fin 2) :
    satelliteInputMat i j =
      (!![0, 0; 1, 0; 0, 0; 0, 1] : Matrix (Fin 4) (Fin 2) ℝ) i j := by rfl

/-- Periodicity $A(t + 2\pi / 12.4) = A(t)$ of the linearized satellite state matrix. -/
theorem satelliteStateMat_periodic (t : ℝ) :
    satelliteStateMat (t + 2 * Real.pi / 12.4) = satelliteStateMat t := by
  have harg : (12.4 : ℝ) * (t + 2 * Real.pi / 12.4) = 12.4 * t + 2 * Real.pi := by ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [satelliteStateMat_apply, harg, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-! ### Continuous-Time LTV Lyapunov Covariance ODE and Exact Discretization -/

private def matOfCLM {m n : Type*} : (m → n → ℝ) →L[ℝ] Matrix m n ℝ where
  toFun := Matrix.of
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_apply_apply _ _

open scoped Pointwise in
private lemma hasDerivAt_matrix_apply {m n : Type*}
    {M : ℝ → Matrix m n ℝ} {M' : Matrix m n ℝ} {t : ℝ}
    (h : HasDerivAt M M' t) (i : m) (j : n) :
    HasDerivAt (fun s ↦ M s i j) (M' i j) t := by
  rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  let U : Set (Matrix m n ℝ) := {X | |X i j| < 1}
  have hU : U ∈ 𝓝 (0 : Matrix m n ℝ) :=
    (isOpen_lt (continuous_abs.comp (continuous_apply_apply i j)) continuous_const).mem_nhds
      (by simp : |(0 : Matrix m n ℝ) i j| < 1)
  obtain ⟨V, hV, hbound⟩ := h.isLittleOTVS.exists_eventuallyLE_mul U hU
  obtain ⟨r, hr_pos, hrV⟩ := Metric.mem_nhds_iff.mp hV
  let ε₀ : ℝ := min 1 (c * r / 4)
  have hε₀_pos : 0 < ε₀ := lt_min zero_lt_one (by positivity)
  let ε : NNReal := ⟨ε₀, hε₀_pos.le⟩
  have hε_ne : ε ≠ 0 := NNReal.coe_ne_zero.mp hε₀_pos.ne'
  have hdiag : Filter.Tendsto (fun s : ℝ ↦ (s, t)) (𝓝 t) (𝓝 t ×ˢ pure t) :=
    Filter.Tendsto.prodMk Filter.tendsto_id (by simp)
  have hev := hdiag.eventually (hbound ε hε_ne)
  filter_upwards [hev] with s hs
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  set E : Matrix m n ℝ := M s - M t - (s - t) • M'
  have hEij : E i j = M s i j - M t i j - (s - t) • M' i j := rfl
  rw [← hEij]
  rcases eq_or_ne s t with rfl | hst
  · simp [E]
  · have hst_abs : 0 < |s - t| := abs_pos.mpr (sub_ne_zero.mpr hst)
    have hcs_pos : 0 < c * |s - t| := mul_pos hc hst_abs
    have hv_le : egauge ℝ V (s - t) ≤ ENNReal.ofReal (2 * |s - t| / r) := by
      let a : ℝ := 2 * |s - t| / r
      have ha_pos : 0 < a := div_pos (mul_pos two_pos hst_abs) hr_pos
      have hmem : s - t ∈ a • V := by
        refine ⟨a⁻¹ * (s - t), hrV ?_, ?_⟩
        · simp only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_mul,
            abs_of_pos (inv_pos.mpr ha_pos), a]
          have : (2 * |s - t| / r)⁻¹ * |s - t| = r / 2 := by
            field_simp [hr_pos.ne', hst_abs.ne']
          linarith
        · simp [smul_eq_mul, mul_inv_cancel_left₀ ha_pos.ne']
      calc egauge ℝ V (s - t)
          ≤ ‖a‖ₑ := iInf₂_le a hmem
        _ = ENNReal.ofReal a := by simp [Real.eNorm_eq_ofReal_abs, abs_of_pos ha_pos]
    have hgauge_lt : egauge ℝ U E < ENNReal.ofReal (c * |s - t|) := by
      have h1 : egauge ℝ U E ≤ (ε : ENNReal) * ENNReal.ofReal (2 * |s - t| / r) :=
        hs.trans (mul_le_mul_right hv_le (ε : ENNReal))
      have h2 : (ε : ENNReal) * ENNReal.ofReal (2 * |s - t| / r) =
          ENNReal.ofReal (ε₀ * (2 * |s - t| / r)) := by
        rw [← ENNReal.ofReal_coe_nnreal]
        change ENNReal.ofReal ε₀ * ENNReal.ofReal (2 * |s - t| / r) = _
        rw [← ENNReal.ofReal_mul hε₀_pos.le]
      rw [h2] at h1
      refine lt_of_le_of_lt h1 ((ENNReal.ofReal_lt_ofReal_iff hcs_pos).mpr ?_)
      have hε_le : ε₀ ≤ c * r / 4 := min_le_right _ _
      have hmul : ε₀ * (2 * |s - t| / r) ≤ (c * r / 4) * (2 * |s - t| / r) :=
        mul_le_mul_of_nonneg_right hε_le (by positivity)
      have hsimp : (c * r / 4) * (2 * |s - t| / r) = c * |s - t| / 2 := by
        field_simp [hr_pos.ne']
        norm_num
      linarith
    have hex : ∃ b : ℝ, E ∈ b • U ∧ ‖b‖ₑ < ENNReal.ofReal (c * |s - t|) := by
      simpa [egauge, iInf_lt_iff] using hgauge_lt
    obtain ⟨b, ⟨X, hXU, hbX⟩, hb⟩ := hex
    rw [← hbX]
    have hb_abs : |b| < c * |s - t| := by
      rw [Real.eNorm_eq_ofReal_abs] at hb
      exact (ENNReal.ofReal_lt_ofReal_iff hcs_pos).mp hb
    simp only [Matrix.smul_apply, smul_eq_mul, abs_mul]
    have hXij : |X i j| < 1 := hXU
    nlinarith [abs_nonneg b, abs_nonneg (X i j)]

private lemma hasDerivAt_matrix_of_apply {m n : Type*} [Finite m] [Finite n]
    {M : ℝ → Matrix m n ℝ} {M' : Matrix m n ℝ} {t : ℝ}
    (h : ∀ i j, HasDerivAt (fun s ↦ M s i j) (M' i j) t) :
    HasDerivAt M M' t := by
  cases nonempty_fintype m
  cases nonempty_fintype n
  have hpi : HasDerivAt (fun s i j ↦ M s i j) (fun i j ↦ M' i j) t :=
    hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h i j
  exact matOfCLM.hasFDerivAt.comp t hpi

private lemma hasDerivAt_matrix_mul {m n p : Type*} [Finite m] [Fintype n] [Finite p]
    {M : ℝ → Matrix m n ℝ} {N : ℝ → Matrix n p ℝ}
    {M' : Matrix m n ℝ} {N' : Matrix n p ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) (hN : HasDerivAt N N' t) :
    HasDerivAt (fun s ↦ M s * N s) (M' * N t + M t * N') t := by
  refine hasDerivAt_matrix_of_apply fun i j ↦ ?_
  simp only [Matrix.mul_apply, Matrix.add_apply]
  simpa [Finset.sum_add_distrib] using HasDerivAt.fun_sum fun k _ ↦
    (hasDerivAt_matrix_apply hM i k).mul (hasDerivAt_matrix_apply hN k j)

private lemma hasDerivAt_matrix_transpose {m n : Type*} [Finite m] [Finite n]
    {M : ℝ → Matrix m n ℝ} {M' : Matrix m n ℝ} {t : ℝ}
    (hM : HasDerivAt M M' t) :
    HasDerivAt (fun s ↦ (M s)ᵀ) M'ᵀ t :=
  hasDerivAt_matrix_of_apply fun i j ↦ hasDerivAt_matrix_apply hM j i

/-- Entrywise interval integral $\int_{t_0}^{t} M(\tau) \, d\tau$ for a matrix-valued
function $M : \mathbb{R} \to \mathbb{R}^{m \times n}$. -/
noncomputable def matIntervalIntegral {m n : Type*} (M : ℝ → Matrix m n ℝ) (t₀ t : ℝ) :
    Matrix m n ℝ :=
  Matrix.of fun i j ↦ ∫ τ in t₀..t, M τ i j

/-- Definitional unfolding of `matIntervalIntegral`. -/
lemma matIntervalIntegral_def {m n : Type*} (M : ℝ → Matrix m n ℝ) (t₀ t : ℝ) :
    matIntervalIntegral M t₀ t = Matrix.of fun i j ↦ ∫ τ in t₀..t, M τ i j := by rfl

/-- Entry `(i, j)` of `matIntervalIntegral M t₀ t`. -/
@[simp, grind =] lemma matIntervalIntegral_apply {m n : Type*}
    (M : ℝ → Matrix m n ℝ) (t₀ t : ℝ) (i : m) (j : n) :
    matIntervalIntegral M t₀ t i j = ∫ τ in t₀..t, M τ i j := by rfl

/-- Variation-of-constants covariance trajectory
$\bar{\Sigma}(t) = \Phi(t, t_0) \Sigma_0 \Phi(t, t_0)^\top +
\int_{t_0}^{t} \Phi(t, \tau) B Q B^\top \Phi(t, \tau)^\top \, d\tau$
for the continuous-time LTV Lyapunov differential equation. -/
noncomputable def lyapunovVariationOfConstants {nx nw : ℕ}
    (Φ : ℝ → ℝ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Matrix (Fin nx) (Fin nw) ℝ) (Q : Matrix (Fin nw) (Fin nw) ℝ)
    (Sigma0 : Matrix (Fin nx) (Fin nx) ℝ) (t₀ t : ℝ) :
    Matrix (Fin nx) (Fin nx) ℝ :=
  Φ t t₀ * Sigma0 * (Φ t t₀)ᵀ +
    matIntervalIntegral (fun τ ↦ Φ t τ * B * Q * Bᵀ * (Φ t τ)ᵀ) t₀ t

/-- Definitional unfolding of `lyapunovVariationOfConstants`. -/
lemma lyapunovVariationOfConstants_def {nx nw : ℕ}
    (Φ : ℝ → ℝ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Matrix (Fin nx) (Fin nw) ℝ) (Q : Matrix (Fin nw) (Fin nw) ℝ)
    (Sigma0 : Matrix (Fin nx) (Fin nx) ℝ) (t₀ t : ℝ) :
    lyapunovVariationOfConstants Φ B Q Sigma0 t₀ t =
      Φ t t₀ * Sigma0 * (Φ t t₀)ᵀ +
        matIntervalIntegral (fun τ ↦ Φ t τ * B * Q * Bᵀ * (Φ t τ)ᵀ) t₀ t := by rfl

/-- Entry `(i, j)` of `lyapunovVariationOfConstants Φ B Q Sigma0 t₀ t`. -/
@[simp, grind =] lemma lyapunovVariationOfConstants_apply {nx nw : ℕ}
    (Φ : ℝ → ℝ → Matrix (Fin nx) (Fin nx) ℝ)
    (B : Matrix (Fin nx) (Fin nw) ℝ) (Q : Matrix (Fin nw) (Fin nw) ℝ)
    (Sigma0 : Matrix (Fin nx) (Fin nx) ℝ) (t₀ t : ℝ) (i j : Fin nx) :
    lyapunovVariationOfConstants Φ B Q Sigma0 t₀ t i j =
      (Φ t t₀ * Sigma0 * (Φ t t₀)ᵀ +
        matIntervalIntegral (fun τ ↦ Φ t τ * B * Q * Bᵀ * (Φ t τ)ᵀ) t₀ t) i j := by rfl

private lemma continuous_phi_second {nx : ℕ}
    {A : ℝ → Matrix (Fin nx) (Fin nx) ℝ}
    {Φ : ℝ → ℝ → Matrix (Fin nx) (Fin nx) ℝ}
    (hΦ_id : ∀ s, Φ s s = 1)
    (hΦ_deriv : ∀ t s, HasDerivAt (fun r ↦ Φ r s) (A t * Φ t s) t)
    (hΦ_semi : ∀ t u s, Φ t u * Φ u s = Φ t s) (t₀ : ℝ) :
    Continuous (fun τ ↦ Φ t₀ τ) := by
  have hcont₁ : Continuous (fun τ ↦ Φ τ t₀) :=
    continuous_pi fun i ↦ continuous_pi fun j ↦
      continuous_iff_continuousAt.mpr fun τ ↦
        (hasDerivAt_matrix_apply (hΦ_deriv τ t₀) i j).continuousAt
  have hinv_eq : (fun τ ↦ Φ t₀ τ) = fun τ ↦ (Φ τ t₀)⁻¹ := by
    funext τ
    have hmul : Φ τ t₀ * Φ t₀ τ = 1 := by rw [hΦ_semi, hΦ_id]
    exact (Matrix.inv_eq_right_inv hmul).symm
  rw [hinv_eq]
  refine continuous_iff_continuousAt.mpr fun τ ↦ (hcont₁.continuousAt (x := τ)).matrix_inv ?_
  have hmul : Φ τ t₀ * Φ t₀ τ = 1 := by rw [hΦ_semi, hΦ_id]
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_iff_exists_inv.mpr ⟨Φ t₀ τ, hmul⟩)).ne_zero

private lemma intervalIntegral_sum {ι : Type*} (s : Finset ι)
    {f : ι → ℝ → ℝ} {a b : ℝ} (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume a b) :
    (∫ τ in a..b, ∑ i ∈ s, f i τ) = ∑ i ∈ s, ∫ τ in a..b, f i τ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have h1 : (fun τ ↦ ∑ i ∈ insert x s, f i τ) = fun τ ↦ f x τ + ∑ i ∈ s, f i τ :=
      funext fun τ ↦ Finset.sum_insert hx
    have hsum_int : IntervalIntegrable (fun τ ↦ ∑ i ∈ s, f i τ) volume a b := by
      convert IntervalIntegrable.sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi) using 1
      ext τ
      simp
    rw [h1, Finset.sum_insert hx,
      intervalIntegral.integral_add (hf x (Finset.mem_insert_self x s)) hsum_int,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma lyapunovVariationOfConstants_factor_eq {nx nw : ℕ}
    {A : ℝ → Matrix (Fin nx) (Fin nx) ℝ}
    {Φ : ℝ → ℝ → Matrix (Fin nx) (Fin nx) ℝ}
    (hΦ_id : ∀ s, Φ s s = 1)
    (hΦ_deriv : ∀ t s, HasDerivAt (fun r ↦ Φ r s) (A t * Φ t s) t)
    (hΦ_semi : ∀ t u s, Φ t u * Φ u s = Φ t s)
    (B : Matrix (Fin nx) (Fin nw) ℝ) (Q : Matrix (Fin nw) (Fin nw) ℝ)
    (Sigma0 : Matrix (Fin nx) (Fin nx) ℝ) (t₀ t : ℝ) :
    lyapunovVariationOfConstants Φ B Q Sigma0 t₀ t =
      Φ t t₀ * (Sigma0 + matIntervalIntegral (fun τ ↦ Φ t₀ τ * B * Q * Bᵀ * (Φ t₀ τ)ᵀ) t₀ t) *
        (Φ t t₀)ᵀ := by
  let g : ℝ → Matrix (Fin nx) (Fin nx) ℝ := fun τ ↦ Φ t₀ τ * B * Q * Bᵀ * (Φ t₀ τ)ᵀ
  have hg_cont : Continuous g := by
    have hφ := continuous_phi_second hΦ_id hΦ_deriv hΦ_semi t₀
    exact ((((hφ.matrix_mul continuous_const).matrix_mul continuous_const).matrix_mul
      continuous_const).matrix_mul hφ.matrix_transpose)
  have hg_int : ∀ a b, IntervalIntegrable (fun τ ↦ g τ a b) volume t₀ t := fun a b ↦
    ((continuous_apply_apply a b).comp hg_cont).intervalIntegrable t₀ t
  have hpull : matIntervalIntegral (fun τ ↦ Φ t τ * B * Q * Bᵀ * (Φ t τ)ᵀ) t₀ t =
      Φ t t₀ * matIntervalIntegral g t₀ t * (Φ t t₀)ᵀ := by
    ext i j
    have hcongr : (fun τ ↦ (Φ t τ * B * Q * Bᵀ * (Φ t τ)ᵀ) i j) =
        fun τ ↦ ∑ a : Fin nx, ∑ b : Fin nx, Φ t t₀ i a * (g τ a b * Φ t t₀ j b) := by
      funext τ
      have hmat : Φ t τ * B * Q * Bᵀ * (Φ t τ)ᵀ = Φ t t₀ * g τ * (Φ t t₀)ᵀ := by
        dsimp only [g]
        rw [← hΦ_semi t t₀ τ, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      rw [hmat]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
    have hint_ab : ∀ a b, IntervalIntegrable
        (fun τ ↦ Φ t t₀ i a * (g τ a b * Φ t t₀ j b)) volume t₀ t := fun a b ↦
      ((hg_int a b).mul_const (Φ t t₀ j b)).const_mul (Φ t t₀ i a)
    rw [matIntervalIntegral_apply, hcongr, intervalIntegral_sum]
    · simp only [Matrix.mul_apply, Matrix.transpose_apply, matIntervalIntegral_apply,
        Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [intervalIntegral_sum]
      · refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_mul_const, mul_assoc]
      · intro b _
        exact hint_ab a b
    · intro a _
      convert IntervalIntegrable.sum Finset.univ (fun b _ ↦ hint_ab a b) using 1
      ext τ
      simp
  rw [lyapunovVariationOfConstants_def, hpull, Matrix.mul_add, Matrix.add_mul]

/-- Solution of the continuous-time LTV Lyapunov covariance differential equation:
`lyapunovVariationOfConstants Φ B Q Sigma0 t₀` satisfies
$\bar{\Sigma}(t_0) = \Sigma_0$ and
$\dot{\bar{\Sigma}}(t) = A(t)\bar{\Sigma}(t) + \bar{\Sigma}(t)A(t)^\top + B Q B^\top$. -/
theorem lyapunovODE_variationOfConstants {nx nw : ℕ}
    {A : ℝ → Matrix (Fin nx) (Fin nx) ℝ}
    {Φ : ℝ → ℝ → Matrix (Fin nx) (Fin nx) ℝ}
    (hΦ_id : ∀ s, Φ s s = 1)
    (hΦ_deriv : ∀ t s, HasDerivAt (fun r ↦ Φ r s) (A t * Φ t s) t)
    (hΦ_semi : ∀ t u s, Φ t u * Φ u s = Φ t s)
    (B : Matrix (Fin nx) (Fin nw) ℝ) (Q : Matrix (Fin nw) (Fin nw) ℝ)
    (Sigma0 : Matrix (Fin nx) (Fin nx) ℝ) (t₀ t : ℝ) :
    lyapunovVariationOfConstants Φ B Q Sigma0 t₀ t₀ = Sigma0 ∧
      HasDerivAt (lyapunovVariationOfConstants Φ B Q Sigma0 t₀)
        (A t * lyapunovVariationOfConstants Φ B Q Sigma0 t₀ t +
          lyapunovVariationOfConstants Φ B Q Sigma0 t₀ t * (A t)ᵀ + B * Q * Bᵀ) t := by
  have hzero_mat : (Matrix.of fun (_ _ : Fin nx) ↦ (0 : ℝ)) = 0 := by
    ext
    rfl
  refine ⟨by simp [lyapunovVariationOfConstants_def, matIntervalIntegral_def, hΦ_id,
    hzero_mat], ?_⟩
  let g : ℝ → Matrix (Fin nx) (Fin nx) ℝ := fun τ ↦ Φ t₀ τ * B * Q * Bᵀ * (Φ t₀ τ)ᵀ
  have hg_cont : Continuous g := by
    have hφ := continuous_phi_second hΦ_id hΦ_deriv hΦ_semi t₀
    exact ((((hφ.matrix_mul continuous_const).matrix_mul continuous_const).matrix_mul
      continuous_const).matrix_mul hφ.matrix_transpose)
  let I : ℝ → Matrix (Fin nx) (Fin nx) ℝ := fun s ↦ matIntervalIntegral g t₀ s
  have hI_deriv : HasDerivAt I (g t) t := by
    refine hasDerivAt_matrix_of_apply fun i j ↦ ?_
    have hij_cont : Continuous (fun τ ↦ g τ i j) := (continuous_apply_apply i j).comp hg_cont
    exact integral_hasDerivAt_right (hij_cont.intervalIntegrable t₀ t)
      hij_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hij_cont.continuousAt
  have hM_deriv : HasDerivAt (fun s ↦ Sigma0 + I s) (g t) t := by
    refine hasDerivAt_matrix_of_apply fun i j ↦ ?_
    exact (hasDerivAt_matrix_apply hI_deriv i j).const_add (Sigma0 i j)
  have hΦ_t : HasDerivAt (fun s ↦ Φ s t₀) (A t * Φ t t₀) t := hΦ_deriv t t₀
  have hΦT_t : HasDerivAt (fun s ↦ (Φ s t₀)ᵀ) ((Φ t t₀)ᵀ * (A t)ᵀ) t := by
    simpa [Matrix.transpose_mul] using hasDerivAt_matrix_transpose hΦ_t
  have hprod := hasDerivAt_matrix_mul (hasDerivAt_matrix_mul hΦ_t hM_deriv) hΦT_t
  have hfun : lyapunovVariationOfConstants Φ B Q Sigma0 t₀ =
      fun s ↦ Φ s t₀ * (Sigma0 + I s) * (Φ s t₀)ᵀ :=
    funext fun s ↦ lyapunovVariationOfConstants_factor_eq hΦ_id hΦ_deriv hΦ_semi B Q Sigma0 t₀ s
  rw [hfun]
  have hcollapse : ((A t * Φ t t₀) * (Sigma0 + I t) + Φ t t₀ * g t) * (Φ t t₀)ᵀ +
      Φ t t₀ * (Sigma0 + I t) * ((Φ t t₀)ᵀ * (A t)ᵀ) =
      A t * (Φ t t₀ * (Sigma0 + I t) * (Φ t t₀)ᵀ) +
        (Φ t t₀ * (Sigma0 + I t) * (Φ t t₀)ᵀ) * (A t)ᵀ + B * Q * Bᵀ := by
    have hmid : Φ t t₀ * g t * (Φ t t₀)ᵀ = B * Q * Bᵀ := by
      dsimp only [g]
      have h1 : Φ t t₀ * Φ t₀ t = 1 := by rw [hΦ_semi, hΦ_id]
      have h2 : (Φ t₀ t)ᵀ * (Φ t t₀)ᵀ = 1 := by
        rw [← Matrix.transpose_mul, h1, Matrix.transpose_one]
      calc
        Φ t t₀ * (Φ t₀ t * B * Q * Bᵀ * (Φ t₀ t)ᵀ) * (Φ t t₀)ᵀ
          = (Φ t t₀ * Φ t₀ t) * B * Q * Bᵀ * ((Φ t₀ t)ᵀ * (Φ t t₀)ᵀ) := by
              simp only [Matrix.mul_assoc]
        _ = B * Q * Bᵀ := by rw [h1, h2, Matrix.one_mul, Matrix.mul_one]
    rw [Matrix.add_mul, hmid]
    simp only [Matrix.mul_assoc]
    abel
  rwa [hcollapse] at hprod

/-- Exact discrete-time process-noise covariance identity: setting
$A_d = \Phi(t_1, t_0)$, the discrete-time covariance residual
$Q_d = \bar{\Sigma}(t_1) - A_d \bar{\Sigma}(t_0) A_d^\top$ equals the exact transition integral
$\int_{t_0}^{t_1} \Phi(t_1, \tau) B Q B^\top \Phi(t_1, \tau)^\top \, d\tau$. -/
theorem discreteProcessCov_eq_integral {nx nw : ℕ}
    (Φ : ℝ → ℝ → Matrix (Fin nx) (Fin nx) ℝ)
    (hΦ_id : ∀ s, Φ s s = 1)
    (B : Matrix (Fin nx) (Fin nw) ℝ) (Q : Matrix (Fin nw) (Fin nw) ℝ)
    (Sigma0 : Matrix (Fin nx) (Fin nx) ℝ) (t₀ t₁ : ℝ) :
    let Ad := Φ t₁ t₀
    lyapunovVariationOfConstants Φ B Q Sigma0 t₀ t₁ -
        Ad * lyapunovVariationOfConstants Φ B Q Sigma0 t₀ t₀ * Adᵀ =
      matIntervalIntegral (fun τ ↦ Φ t₁ τ * B * Q * Bᵀ * (Φ t₁ τ)ᵀ) t₀ t₁ := by
  intro Ad
  have hzero_mat : (Matrix.of fun (_ _ : Fin nx) ↦ (0 : ℝ)) = 0 := by
    ext
    rfl
  have h0 : lyapunovVariationOfConstants Φ B Q Sigma0 t₀ t₀ = Sigma0 := by
    simp [lyapunovVariationOfConstants_def, matIntervalIntegral_def, hΦ_id, hzero_mat]
  rw [h0, lyapunovVariationOfConstants_def, add_sub_cancel_left]

/-- Positive semidefiniteness of the exact discretized process-noise covariance integral
$Q_d = \int_{t_0}^{t_1} \Phi(t_1, \tau) B Q B^\top \Phi(t_1, \tau)^\top \, d\tau$ whenever
$Q \succeq 0$ and $t_0 \le t_1$. -/
theorem posSemidef_discreteProcessCov {nx nw : ℕ}
    {A : ℝ → Matrix (Fin nx) (Fin nx) ℝ}
    {Φ : ℝ → ℝ → Matrix (Fin nx) (Fin nx) ℝ}
    (hΦ_id : ∀ s, Φ s s = 1)
    (hΦ_deriv : ∀ t s, HasDerivAt (fun r ↦ Φ r s) (A t * Φ t s) t)
    (hΦ_semi : ∀ t u s, Φ t u * Φ u s = Φ t s)
    (B : Matrix (Fin nx) (Fin nw) ℝ) {Q : Matrix (Fin nw) (Fin nw) ℝ}
    (hQ : Q.PosSemidef) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) :
    (matIntervalIntegral (fun τ ↦ Φ t₁ τ * B * Q * Bᵀ * (Φ t₁ τ)ᵀ) t₀ t₁).PosSemidef := by
  let G : ℝ → Matrix (Fin nx) (Fin nx) ℝ := fun τ ↦ Φ t₁ τ * B * Q * Bᵀ * (Φ t₁ τ)ᵀ
  have hG_psd : ∀ τ, (G τ).PosSemidef := fun τ ↦ by
    have h1 : G τ = (Φ t₁ τ * B) * Q * (Φ t₁ τ * B)ᴴ := by
      dsimp only [G]
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    rw [h1]
    exact hQ.mul_mul_conjTranspose_same (Φ t₁ τ * B)
  have hG_cont : Continuous G := by
    have hφ := continuous_phi_second hΦ_id hΦ_deriv hΦ_semi t₁
    exact ((((hφ.matrix_mul continuous_const).matrix_mul continuous_const).matrix_mul
      continuous_const).matrix_mul hφ.matrix_transpose)
  have hG_int : ∀ a b, IntervalIntegrable (fun τ ↦ G τ a b) volume t₀ t₁ := fun a b ↦
    ((continuous_apply_apply a b).comp hG_cont).intervalIntegrable t₀ t₁
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, matIntervalIntegral_apply]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    simpa using (hG_psd τ).isHermitian.apply i j
  · have hquad : star x ⬝ᵥ (matIntervalIntegral G t₀ t₁ *ᵥ x) =
        ∫ τ in t₀..t₁, star x ⬝ᵥ (G τ *ᵥ x) := by
      have hint_ij : ∀ i j, IntervalIntegrable
          (fun τ ↦ x i * (G τ i j * x j)) volume t₀ t₁ := fun i j ↦
        ((hG_int i j).mul_const (x j)).const_mul (x i)
      simp only [dotProduct, Matrix.mulVec, star_trivial, matIntervalIntegral_apply,
        Finset.mul_sum]
      rw [intervalIntegral_sum]
      · refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [intervalIntegral_sum]
        · refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← intervalIntegral.integral_mul_const, ← intervalIntegral.integral_const_mul]
        · intro j _
          exact hint_ij i j
      · intro i _
        convert IntervalIntegrable.sum Finset.univ (fun j _ ↦ hint_ij i j) using 1
        ext τ
        simp
    rw [hquad]
    exact intervalIntegral.integral_nonneg_of_forall ht fun τ ↦
      (hG_psd τ).dotProduct_mulVec_nonneg x

/-- Example 3 terminal posterior trace budget
$\gamma_d = 0.1 \, \mathrm{tr}(\bar{\Sigma}^-(t_k = 1))$ requiring the posterior trace to be at
most $10\%$ of the propagated prior trace. -/
noncomputable def satelliteErrorBudget (SigmaPrior : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  (1 / 10 : ℝ) * SigmaPrior.trace

/-- Definitional unfolding of `satelliteErrorBudget`. -/
lemma satelliteErrorBudget_def (SigmaPrior : Matrix (Fin 4) (Fin 4) ℝ) :
    satelliteErrorBudget SigmaPrior = (1 / 10 : ℝ) * SigmaPrior.trace := by rfl

/-- Nonnegativity of `satelliteErrorBudget SigmaPrior` whenever `SigmaPrior` is positive
semidefinite. -/
theorem satelliteErrorBudget_nonneg {SigmaPrior : Matrix (Fin 4) (Fin 4) ℝ}
    (hSigma : SigmaPrior.PosSemidef) :
    0 ≤ satelliteErrorBudget SigmaPrior := by
  rw [satelliteErrorBudget_def]
  exact mul_nonneg (by norm_num) hSigma.trace_nonneg

/-- Strict positivity of `satelliteErrorBudget SigmaPrior` whenever `0 < SigmaPrior.trace`. -/
theorem satelliteErrorBudget_pos {SigmaPrior : Matrix (Fin 4) (Fin 4) ℝ}
    (htr : 0 < SigmaPrior.trace) :
    0 < satelliteErrorBudget SigmaPrior := by
  rw [satelliteErrorBudget_def]
  exact mul_pos (by norm_num) htr

end SatelliteTrackingModel

end Papers.arxiv_2106_06906
