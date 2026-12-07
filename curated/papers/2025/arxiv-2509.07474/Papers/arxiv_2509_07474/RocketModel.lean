module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuan Wu, Sicheng He, "DKFNet:
   Differentiable Kalman Filter for Field Inversion and Machine Learning", arXiv:2509.07474,
   https://arxiv.org/abs/2509.07474. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.AdjointSensitivity.FirstOrder
public import Mathlib.Order.Filter.Extr
public import Papers.arxiv_2509_07474.StateSpaceAndKalman

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# Rocket Launch State-Space Model, Field-Inversion Loss, and Sensitivity Verification

Formalization of Section 4.1 (`\label{subsec:Rocket}`, lines 612--807) and Appendix C
(`\label{sec:Verification of sensitivity}`, lines 1505--1578) of Yuan Wu and Sicheng He,
*DKFNet: Differentiable Kalman Filter for Field Inversion and Machine Learning*
(`arXiv:2509.07474v1`, `main.tex`), proved entirely under standard
Lean axioms.

## Main declarations

- **2D rocket state-space operators**:
  `Papers.«arxiv-2509.07474».rocketTransitionMatrix`,
  `Papers.«arxiv-2509.07474».rocketControlMatrix`,
  `Papers.«arxiv-2509.07474».rocketGravityForcing`,
  `Papers.«arxiv-2509.07474».rocketThrustSchedule`,
  `Papers.«arxiv-2509.07474».rocketObsMatrix`,
  `Papers.«arxiv-2509.07474».rocketOperators`.
- **Exact rocket kinematics and burn/free-fall phase trajectories**:
  `Papers.«arxiv-2509.07474».rocketDeterminant_transition`,
  `Papers.«arxiv-2509.07474».isUnit_rocketTransitionMatrix`,
  `Papers.«arxiv-2509.07474».rocketForcedStep_altitude`,
  `Papers.«arxiv-2509.07474».rocketForcedStep_velocity`,
  `Papers.«arxiv-2509.07474».rocketConstAccel_trajectory_shift`,
  `Papers.«arxiv-2509.07474».rocketBurnPhase_trajectory`,
  `Papers.«arxiv-2509.07474».rocketFreeFallPhase_trajectory`,
  `Papers.«arxiv-2509.07474».rocketForcedMeasurementSeq_apply`.
- **Field-inversion objective, Kalman residual specialization, and Jacobian verification**:
  `Papers.«arxiv-2509.07474».rocketOptLoss`,
  `Papers.«arxiv-2509.07474».rocketOptLoss_nonneg`,
  `Papers.«arxiv-2509.07474».rocketOptLoss_eq_zero_iff`,
  `Papers.«arxiv-2509.07474».isMinOn_rocketOptLoss_of_exact`,
  `Papers.«arxiv-2509.07474».isMinOn_rocketOptLoss_dkfTransition_of_exact`,
  `Papers.«arxiv-2509.07474».rocketInnovVar`,
  `Papers.«arxiv-2509.07474».rocketKalmanGain_col`,
  `Papers.«arxiv-2509.07474».rocketStepGain_col`,
  `Papers.«arxiv-2509.07474».rocketStateStepResidual_zero`,
  `Papers.«arxiv-2509.07474».rocketStateStepResidual_one`,
  `Papers.«arxiv-2509.07474».rocketCovStepResidual_apply`,
  `Papers.«arxiv-2509.07474».rocketGlobalResidual_eq_zero_iff`,
  `Papers.«arxiv-2509.07474».rocketStateStepResidual_eq_affine`,
  `Papers.«arxiv-2509.07474».coordJacobian_rocketStateStepResidual_xPrev`,
  `Papers.«arxiv-2509.07474».coordJacobian_rocketStateStepResidual_xCurr`,
  `Papers.«arxiv-2509.07474».centralDiffJacobian`,
  `Papers.«arxiv-2509.07474».centralDiffJacobian_rocketStateStepResidual_xPrev`,
  `Papers.«arxiv-2509.07474».centralDiffJacobian_rocketStateStepResidual_xCurr`.
- **Intended-domain rocket benchmark witness (`Δt = 1 / 10`, `n_t = 100`)**:
  `Papers.«arxiv-2509.07474».rocketModel_intended_witness`.

## Source correspondence

- `\label{subsec:Rocket}`, `\label{eq:rocket_dynamics}` (lines 615--646):
  `rocketTransitionMatrix`, `rocketControlMatrix`, `rocketGravityForcing`,
  `rocketThrustSchedule`, `rocketObsMatrix`, `rocketOperators`, `rocketForcedStep_altitude`,
  `rocketForcedStep_velocity`, `rocketBurnPhase_trajectory`, `rocketFreeFallPhase_trajectory`,
  `rocketForcedMeasurementSeq_apply`.
- `\label{subsec:Rocket}` optimization problem (lines 686--696) and `\label{tab:F_compare}`
  (lines 718--770): `rocketOptLoss`, `rocketOptLoss_eq_sum_obs_sq`, `rocketOptLoss_nonneg`,
  `rocketOptLoss_eq_zero_iff`, `isMinOn_rocketOptLoss_of_exact`,
  `isMinOn_rocketOptLoss_dkfTransition_of_exact`, `rocketModel_intended_witness`.
- `\label{sec:Verification of sensitivity}` (lines 1505--1578):
  `rocketStateStepResidual_eq_affine`, `coordJacobian_rocketStateStepResidual_xPrev`,
  `coordJacobian_rocketStateStepResidual_xCurr`, `centralDiffJacobian`,
  `centralDiffJacobian_rocketStateStepResidual_xPrev`,
  `centralDiffJacobian_rocketStateStepResidual_xCurr`, `rocketModel_intended_witness`.
-/

public section

namespace Papers.arxiv_2509_07474

open Matrix ProbabilityTheory

/-! ### 1. 2D Rocket State-Space Operators -/

section RocketOperators

/-- Two-dimensional kinematic state-transition matrix $\begin{bmatrix} 1 & \Delta t \\ 0 & 1
\end{bmatrix}$ mapping `![altitude, velocity]` across step size `Δt`. -/
def rocketTransitionMatrix (Δt : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun | 0, 0 => 1 | 0, 1 => Δt | 1, 0 => 0 | 1, 1 => 1

lemma rocketTransitionMatrix_def (Δt : ℝ) : rocketTransitionMatrix Δt =
    Matrix.of fun | 0, 0 => 1 | 0, 1 => Δt | 1, 0 => 0 | 1, 1 => 1 := by rfl
@[simp, grind =] lemma rocketTransitionMatrix_zero_zero (Δt : ℝ) :
    rocketTransitionMatrix Δt 0 0 = 1 := by rfl
@[simp, grind =] lemma rocketTransitionMatrix_zero_one (Δt : ℝ) :
    rocketTransitionMatrix Δt 0 1 = Δt := by rfl
@[simp, grind =] lemma rocketTransitionMatrix_one_zero (Δt : ℝ) :
    rocketTransitionMatrix Δt 1 0 = 0 := by rfl
@[simp, grind =] lemma rocketTransitionMatrix_one_one (Δt : ℝ) :
    rocketTransitionMatrix Δt 1 1 = 1 := by rfl

@[simp] lemma rocketTransitionMatrix_zero : rocketTransitionMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Additive one-parameter group law for `rocketTransitionMatrix`. -/
theorem rocketTransitionMatrix_mul (Δt₁ Δt₂ : ℝ) :
    rocketTransitionMatrix Δt₁ * rocketTransitionMatrix Δt₂ =
      rocketTransitionMatrix (Δt₁ + Δt₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

@[simp] lemma rocketTransitionMatrix_mulVec_zero (Δt : ℝ) (x : Fin 2 → ℝ) :
    (rocketTransitionMatrix Δt *ᵥ x) 0 = x 0 + Δt * x 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp] lemma rocketTransitionMatrix_mulVec_one (Δt : ℝ) (x : Fin 2 → ℝ) :
    (rocketTransitionMatrix Δt *ᵥ x) 1 = x 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Rocket scalar-thrust control input matrix $\begin{bmatrix} 0 \\ \Delta t \, F_T / m
\end{bmatrix} \in \mathbb{R}^{2 \times 1}$. -/
noncomputable def rocketControlMatrix (Δt thrust mass : ℝ) : Matrix (Fin 2) Unit ℝ :=
  Matrix.of fun | 0, _ => 0 | 1, _ => Δt * thrust / mass

lemma rocketControlMatrix_def (Δt thrust mass : ℝ) : rocketControlMatrix Δt thrust mass =
    Matrix.of fun | 0, _ => 0 | 1, _ => Δt * thrust / mass := by rfl
@[simp, grind =] lemma rocketControlMatrix_zero (Δt thrust mass : ℝ) (j : Unit) :
    rocketControlMatrix Δt thrust mass 0 j = 0 := by rfl
@[simp, grind =] lemma rocketControlMatrix_one (Δt thrust mass : ℝ) (j : Unit) :
    rocketControlMatrix Δt thrust mass 1 j = Δt * thrust / mass := by rfl

@[simp] lemma rocketControlMatrix_mulVec_zero (Δt thrust mass : ℝ) (u : Unit → ℝ) :
    (rocketControlMatrix Δt thrust mass *ᵥ u) 0 = 0 := by
  simp [Matrix.mulVec, dotProduct]

@[simp] lemma rocketControlMatrix_mulVec_one (Δt thrust mass : ℝ) (u : Unit → ℝ) :
    (rocketControlMatrix Δt thrust mass *ᵥ u) 1 = (Δt * thrust / mass) * u () := by
  simp [Matrix.mulVec, dotProduct]

/-- Deterministic gravitational velocity impulse $\begin{bmatrix} 0 \\ -g \Delta t
\end{bmatrix}$. -/
def rocketGravityForcing (Δt g : ℝ) : Fin 2 → ℝ :=
  fun | 0 => 0 | 1 => -(g * Δt)

lemma rocketGravityForcing_def (Δt g : ℝ) :
    rocketGravityForcing Δt g = fun | 0 => 0 | 1 => -(g * Δt) := by rfl
@[simp, grind =] lemma rocketGravityForcing_zero (Δt g : ℝ) :
    rocketGravityForcing Δt g 0 = 0 := by rfl
@[simp, grind =] lemma rocketGravityForcing_one (Δt g : ℝ) :
    rocketGravityForcing Δt g 1 = -(g * Δt) := by rfl

/-- Piecewise-constant scalar thrust indicator equal to `1` while `(k : ℝ) * Δt < tBurn` and `0`
once `(k : ℝ) * Δt ≥ tBurn`. -/
noncomputable def rocketThrustSchedule (Δt tBurn : ℝ) (k : ℕ) : Unit → ℝ :=
  fun _ ↦ if (k : ℝ) * Δt < tBurn then 1 else 0

lemma rocketThrustSchedule_def (Δt tBurn : ℝ) (k : ℕ) :
    rocketThrustSchedule Δt tBurn k = fun _ ↦ if (k : ℝ) * Δt < tBurn then 1 else 0 := by rfl
@[simp, grind =] lemma rocketThrustSchedule_apply (Δt tBurn : ℝ) (k : ℕ) (j : Unit) :
    rocketThrustSchedule Δt tBurn k j = if (k : ℝ) * Δt < tBurn then 1 else 0 := by rfl

/-- During the burn phase `(k : ℝ) * Δt < tBurn`, the thrust schedule equals `1`. -/
lemma rocketThrustSchedule_of_lt {Δt tBurn : ℝ} {k : ℕ} (h : (k : ℝ) * Δt < tBurn) (j : Unit) :
    rocketThrustSchedule Δt tBurn k j = 1 := by
  rw [rocketThrustSchedule_apply, ite_eq_left_iff.mpr fun hn ↦ absurd h hn]

/-- At or after burnout `tBurn ≤ (k : ℝ) * Δt`, the thrust schedule equals `0`. -/
lemma rocketThrustSchedule_of_le {Δt tBurn : ℝ} {k : ℕ} (h : tBurn ≤ (k : ℝ) * Δt) (j : Unit) :
    rocketThrustSchedule Δt tBurn k j = 0 := by
  rw [rocketThrustSchedule_apply, ite_eq_right_iff.mpr fun hlt ↦ absurd hlt (not_lt.mpr h)]

/-- Strictly after burnout `tBurn < (k : ℝ) * Δt`, the thrust schedule equals `0`. -/
lemma rocketThrustSchedule_of_gt {Δt tBurn : ℝ} {k : ℕ} (h : tBurn < (k : ℝ) * Δt) (j : Unit) :
    rocketThrustSchedule Δt tBurn k j = 0 :=
  rocketThrustSchedule_of_le h.le j

/-- Altitude observation operator $H = \begin{bmatrix} 1 & 0 \end{bmatrix}$ extracting the first
state component. -/
def rocketObsMatrix : Matrix Unit (Fin 2) ℝ :=
  Matrix.of fun | _, 0 => 1 | _, 1 => 0

lemma rocketObsMatrix_def : rocketObsMatrix = Matrix.of fun | _, 0 => 1 | _, 1 => 0 := by rfl
@[simp, grind =] lemma rocketObsMatrix_zero (i : Unit) : rocketObsMatrix i 0 = 1 := by rfl
@[simp, grind =] lemma rocketObsMatrix_one (i : Unit) : rocketObsMatrix i 1 = 0 := by rfl

@[simp] lemma rocketObsMatrix_mulVec_apply (x : Fin 2 → ℝ) (i : Unit) :
    (rocketObsMatrix *ᵥ x) i = x 0 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Bundled linear state-space operators `(F, B, H, u, f, Q, R)` for the 2D rocket model with
state `Fin 2 → ℝ`, scalar control `Unit → ℝ`, and scalar altitude observation `Unit → ℝ`. -/
noncomputable def rocketOperators (Δt thrust mass g tBurn : ℝ)
    (Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (R : ℕ → Matrix Unit Unit ℝ) :
    LinearStateSpaceOperators (Fin 2) Unit Unit where
  F := fun _ ↦ rocketTransitionMatrix Δt
  B := fun _ ↦ rocketControlMatrix Δt thrust mass
  H := fun _ ↦ rocketObsMatrix
  u := rocketThrustSchedule Δt tBurn
  f := fun _ ↦ rocketGravityForcing Δt g
  Q := Q
  R := R

lemma rocketOperators_def (Δt thrust mass g tBurn : ℝ)
    (Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (R : ℕ → Matrix Unit Unit ℝ) :
    rocketOperators Δt thrust mass g tBurn Q R =
      { F := fun _ ↦ rocketTransitionMatrix Δt, B := fun _ ↦ rocketControlMatrix Δt thrust mass,
        H := fun _ ↦ rocketObsMatrix, u := rocketThrustSchedule Δt tBurn,
        f := fun _ ↦ rocketGravityForcing Δt g, Q := Q, R := R } := by rfl
@[simp, grind =] lemma rocketOperators_F (Δt thrust mass g tBurn : ℝ)
    (Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (R : ℕ → Matrix Unit Unit ℝ) (k : ℕ) :
    (rocketOperators Δt thrust mass g tBurn Q R).F k = rocketTransitionMatrix Δt := by rfl
@[simp, grind =] lemma rocketOperators_B (Δt thrust mass g tBurn : ℝ)
    (Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (R : ℕ → Matrix Unit Unit ℝ) (k : ℕ) :
    (rocketOperators Δt thrust mass g tBurn Q R).B k =
      rocketControlMatrix Δt thrust mass := by rfl
@[simp, grind =] lemma rocketOperators_H (Δt thrust mass g tBurn : ℝ)
    (Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (R : ℕ → Matrix Unit Unit ℝ) (k : ℕ) :
    (rocketOperators Δt thrust mass g tBurn Q R).H k = rocketObsMatrix := by rfl
@[simp, grind =] lemma rocketOperators_u (Δt thrust mass g tBurn : ℝ)
    (Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (R : ℕ → Matrix Unit Unit ℝ) (k : ℕ) :
    (rocketOperators Δt thrust mass g tBurn Q R).u k = rocketThrustSchedule Δt tBurn k := by rfl
@[simp, grind =] lemma rocketOperators_f (Δt thrust mass g tBurn : ℝ)
    (Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (R : ℕ → Matrix Unit Unit ℝ) (k : ℕ) :
    (rocketOperators Δt thrust mass g tBurn Q R).f k = rocketGravityForcing Δt g := by rfl
@[simp, grind =] lemma rocketOperators_Q (Δt thrust mass g tBurn : ℝ)
    (Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (R : ℕ → Matrix Unit Unit ℝ) (k : ℕ) :
    (rocketOperators Δt thrust mass g tBurn Q R).Q k = Q k := by rfl
@[simp, grind =] lemma rocketOperators_R (Δt thrust mass g tBurn : ℝ)
    (Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (R : ℕ → Matrix Unit Unit ℝ) (k : ℕ) :
    (rocketOperators Δt thrust mass g tBurn Q R).R k = R k := by rfl

end RocketOperators

/-! ### 2. Exact Rocket Kinematics and Burn / Free-Fall Phase Laws -/

section RocketKinematics

/-- `rocketTransitionMatrix Δt` is unimodular (`det = 1`) for every time step `Δt`. -/
@[simp] theorem rocketDeterminant_transition (Δt : ℝ) :
    (rocketTransitionMatrix Δt).det = 1 := by
  rw [Matrix.det_fin_two]; simp

/-- `rocketTransitionMatrix Δt` is invertible in `Matrix (Fin 2) (Fin 2) ℝ` for every `Δt`. -/
theorem isUnit_rocketTransitionMatrix (Δt : ℝ) :
    IsUnit (rocketTransitionMatrix Δt) := by
  rw [Matrix.isUnit_iff_isUnit_det, rocketDeterminant_transition]; exact isUnit_one

/-- Explicit inverse `(rocketTransitionMatrix Δt)⁻¹ = rocketTransitionMatrix (-Δt)`. -/
theorem inv_rocketTransitionMatrix (Δt : ℝ) :
    (rocketTransitionMatrix Δt)⁻¹ = rocketTransitionMatrix (-Δt) :=
  Matrix.inv_eq_right_inv <| by
    rw [rocketTransitionMatrix_mul, add_neg_cancel, rocketTransitionMatrix_zero]

/-- One-step altitude recurrence $x_{k+1}(0) = x_k(0) + \Delta t \, x_k(1) + w_{k+1}(0)$ for the
forced rocket trajectory. -/
theorem rocketForcedStep_altitude {Ω : Type*} (Δt thrust mass g tBurn : ℝ)
    (Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (R : ℕ → Matrix Unit Unit ℝ)
    (x₀ : Ω → Fin 2 → ℝ) (w : ℕ → Ω → Fin 2 → ℝ) (k : ℕ) (ω : Ω) :
    forcedStateTrajectory (rocketOperators Δt thrust mass g tBurn Q R) x₀ w (k + 1) ω 0 =
      forcedStateTrajectory (rocketOperators Δt thrust mass g tBurn Q R) x₀ w k ω 0 +
        Δt * forcedStateTrajectory (rocketOperators Δt thrust mass g tBurn Q R) x₀ w k ω 1 +
        w (k + 1) ω 0 := by
  rw [forcedStateTrajectory_succ]; simp [Pi.add_apply]

/-- One-step velocity recurrence
$x_{k+1}(1) = x_k(1) + \Delta t ((F_T / m) u_{k+1} - g) + w_{k+1}(1)$ for the forced rocket
trajectory. -/
theorem rocketForcedStep_velocity {Ω : Type*} (Δt thrust mass g tBurn : ℝ)
    (Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (R : ℕ → Matrix Unit Unit ℝ)
    (x₀ : Ω → Fin 2 → ℝ) (w : ℕ → Ω → Fin 2 → ℝ) (k : ℕ) (ω : Ω) :
    forcedStateTrajectory (rocketOperators Δt thrust mass g tBurn Q R) x₀ w (k + 1) ω 1 =
      forcedStateTrajectory (rocketOperators Δt thrust mass g tBurn Q R) x₀ w k ω 1 +
        Δt * ((thrust / mass) * rocketThrustSchedule Δt tBurn (k + 1) () - g) +
        w (k + 1) ω 1 := by
  rw [forcedStateTrajectory_succ]
  simp only [Pi.add_apply, rocketOperators_F, rocketTransitionMatrix_mulVec_one,
    rocketOperators_B, rocketOperators_u, rocketControlMatrix_mulVec_one,
    rocketOperators_f, rocketGravityForcing_one]
  ring

private lemma nat_choose_two_step (m : ℕ) :
    ((m * (m - 1) : ℕ) : ℝ) / 2 + (m : ℝ) = (((m + 1) * m : ℕ) : ℝ) / 2 := by
  cases m with | zero => simp | succ d => push_cast; ring

/-- Multi-step closed-form noise-free rocket kinematics from epoch `k₀` across `n` steps of
constant effective acceleration `a`:
- velocity: $v_{k_0 + n} = v_{k_0} + n \Delta t \, a$,
- altitude: $x_{k_0 + n} = x_{k_0} + n \Delta t \, v_{k_0} + \frac{n(n-1)}{2} \Delta t^2 a$. -/
theorem rocketConstAccel_trajectory_shift {Ω : Type*} {Δt thrust mass g tBurn a : ℝ}
    {Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ} {R : ℕ → Matrix Unit Unit ℝ}
    {x₀ : Ω → Fin 2 → ℝ} {w : ℕ → Ω → Fin 2 → ℝ} {k₀ n : ℕ} {ω : Ω}
    (hw : ∀ j < n, w (k₀ + j + 1) ω = 0)
    (ha : ∀ j < n, (thrust / mass) * rocketThrustSchedule Δt tBurn (k₀ + j + 1) () - g = a) :
    let x := fun k ↦ forcedStateTrajectory (rocketOperators Δt thrust mass g tBurn Q R) x₀ w k ω
    x (k₀ + n) 1 = x k₀ 1 + (n : ℝ) * Δt * a ∧
      x (k₀ + n) 0 =
        x k₀ 0 + (n : ℝ) * Δt * x k₀ 1 + ((n * (n - 1) : ℕ) : ℝ) / 2 * Δt ^ 2 * a := by
  dsimp only
  induction n with
  | zero => simp
  | succ m ih =>
    obtain ⟨ihv, ihx⟩ := ih (fun j hj ↦ hw j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ ha j (Nat.lt_succ_of_lt hj))
    have hwm : w (k₀ + m + 1) ω = 0 := hw m (Nat.lt_succ_self m)
    have ham : (thrust / mass) * rocketThrustSchedule Δt tBurn (k₀ + m + 1) () - g = a :=
      ha m (Nat.lt_succ_self m)
    have hstep_v := rocketForcedStep_velocity Δt thrust mass g tBurn Q R x₀ w (k₀ + m) ω
    have hstep_x := rocketForcedStep_altitude Δt thrust mass g tBurn Q R x₀ w (k₀ + m) ω
    rw [show k₀ + (m + 1) = k₀ + m + 1 by omega]
    refine ⟨?_, ?_⟩
    · rw [hstep_v, ihv, ham, hwm]; simp only [Pi.zero_apply, Nat.cast_add, Nat.cast_one]; ring
    · rw [hstep_x, ihx, ihv, hwm]
      simp only [Pi.zero_apply, add_zero, Nat.add_sub_cancel]
      rw [← nat_choose_two_step m, Nat.cast_add, Nat.cast_one]; ring

/-- Closed-form noise-free burn-phase trajectory (`(n : ℝ) * Δt < tBurn`, `0 ≤ Δt`) with constant
upward net acceleration `a = thrust / mass - g`. -/
theorem rocketBurnPhase_trajectory {Ω : Type*} {Δt thrust mass g tBurn : ℝ}
    (hΔt : 0 ≤ Δt) (Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (R : ℕ → Matrix Unit Unit ℝ)
    (x₀ : Ω → Fin 2 → ℝ) {n : ℕ} (hBurn : (n : ℝ) * Δt < tBurn) (ω : Ω) :
    let x := fun k ↦ forcedStateTrajectory (rocketOperators Δt thrust mass g tBurn Q R) x₀ 0 k ω
    x n 1 = x₀ ω 1 + (n : ℝ) * Δt * (thrust / mass - g) ∧
      x n 0 = x₀ ω 0 + (n : ℝ) * Δt * x₀ ω 1 +
        ((n * (n - 1) : ℕ) : ℝ) / 2 * Δt ^ 2 * (thrust / mass - g) := by
  have h := rocketConstAccel_trajectory_shift (Δt := Δt) (thrust := thrust) (mass := mass)
    (g := g) (tBurn := tBurn) (a := thrust / mass - g) (Q := Q) (R := R) (x₀ := x₀) (w := 0)
    (k₀ := 0) (n := n) (ω := ω) (fun _ _ ↦ rfl) fun j hj ↦ by
      have hjle : ((j + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hj
      have hjlt : ((0 + j + 1 : ℕ) : ℝ) * Δt < tBurn := by
        rw [zero_add]; exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hjle hΔt) hBurn
      rw [rocketThrustSchedule_of_lt hjlt, mul_one]
  simpa [zero_add] using h

/-- Closed-form noise-free free-fall (coast) phase trajectory from any post-burn step `k₀`
satisfying `tBurn ≤ ((k₀ + 1 : ℕ) : ℝ) * Δt` (`0 ≤ Δt`), evolving under constant gravitational
acceleration `a = -g`. -/
theorem rocketFreeFallPhase_trajectory {Ω : Type*} {Δt thrust mass g tBurn : ℝ}
    (hΔt : 0 ≤ Δt) (Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (R : ℕ → Matrix Unit Unit ℝ)
    (x₀ : Ω → Fin 2 → ℝ) {k₀ : ℕ} (hCoast : tBurn ≤ ((k₀ + 1 : ℕ) : ℝ) * Δt) (n : ℕ) (ω : Ω) :
    let x := fun k ↦ forcedStateTrajectory (rocketOperators Δt thrust mass g tBurn Q R) x₀ 0 k ω
    x (k₀ + n) 1 = x k₀ 1 + (n : ℝ) * Δt * (-g) ∧
      x (k₀ + n) 0 = x k₀ 0 + (n : ℝ) * Δt * x k₀ 1 +
        ((n * (n - 1) : ℕ) : ℝ) / 2 * Δt ^ 2 * (-g) :=
  rocketConstAccel_trajectory_shift (fun _ _ ↦ rfl) fun j _ ↦ by
    have hjle : ((k₀ + 1 : ℕ) : ℝ) ≤ ((k₀ + j + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
    have hjge : tBurn ≤ ((k₀ + j + 1 : ℕ) : ℝ) * Δt :=
      le_trans hCoast (mul_le_mul_of_nonneg_right hjle hΔt)
    rw [rocketThrustSchedule_of_le hjge, mul_zero, zero_sub]

/-- Scalar altitude measurement extraction for `rocketOperators`:
`z_k(ω) = x_k(ω)_0 + v_k(ω)`. -/
@[simp] theorem rocketForcedMeasurementSeq_apply {Ω : Type*}
    (Δt thrust mass g tBurn : ℝ) (Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ)
    (R : ℕ → Matrix Unit Unit ℝ) (x₀ : Ω → Fin 2 → ℝ)
    (w : ℕ → Ω → Fin 2 → ℝ) (v : ℕ → Ω → Unit → ℝ) (k : ℕ) (ω : Ω) :
    forcedMeasurementSeq (rocketOperators Δt thrust mass g tBurn Q R) x₀ w v k ω () =
      forcedStateTrajectory (rocketOperators Δt thrust mass g tBurn Q R) x₀ w k ω 0 +
        v k ω () := by
  rw [forcedMeasurementSeq_apply]; simp

end RocketKinematics

/-! ### 3. Rocket Field-Inversion Objective, Kalman Gain, and Residual Jacobians -/

section RocketOptimizationAndSensitivity

/-- Squared altitude-discrepancy field-inversion objective
$\sum_{k=1}^{n_t} (\hat{x}_k(0) - \hat{z}_k)^2$ over `Fin n_t`. -/
def rocketOptLoss {n_t : ℕ} (x : Fin n_t → Fin 2 → ℝ) (z : Fin n_t → Unit → ℝ) : ℝ :=
  ∑ k : Fin n_t, (x k 0 - z k ()) ^ 2

lemma rocketOptLoss_def {n_t : ℕ} (x : Fin n_t → Fin 2 → ℝ) (z : Fin n_t → Unit → ℝ) :
    rocketOptLoss x z = ∑ k : Fin n_t, (x k 0 - z k ()) ^ 2 := by rfl

/-- Identification of `rocketOptLoss` with $\sum_k \|H \hat{x}_k - \hat{z}_k\|_2^2$ for the
altitude observation operator `rocketObsMatrix`. -/
theorem rocketOptLoss_eq_sum_obs_sq {n_t : ℕ} (x : Fin n_t → Fin 2 → ℝ)
    (z : Fin n_t → Unit → ℝ) :
    rocketOptLoss x z = ∑ k : Fin n_t, ∑ i : Unit, ((rocketObsMatrix *ᵥ x k - z k) i) ^ 2 := by
  rw [rocketOptLoss_def]; exact Finset.sum_congr rfl fun k _ ↦ by simp

/-- `rocketOptLoss` is nonnegative for all trajectories and observation sequences. -/
theorem rocketOptLoss_nonneg {n_t : ℕ} (x : Fin n_t → Fin 2 → ℝ) (z : Fin n_t → Unit → ℝ) :
    0 ≤ rocketOptLoss x z := by
  rw [rocketOptLoss_def]; exact Finset.sum_nonneg fun k _ ↦ sq_nonneg (x k 0 - z k ())

/-- `rocketOptLoss x z = 0` if and only if every filtered altitude `x k 0` matches `z k ()`. -/
theorem rocketOptLoss_eq_zero_iff {n_t : ℕ} (x : Fin n_t → Fin 2 → ℝ)
    (z : Fin n_t → Unit → ℝ) :
    rocketOptLoss x z = 0 ↔ ∀ k : Fin n_t, x k 0 = z k () := by
  rw [rocketOptLoss_def, Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg _]
  exact ⟨fun h k ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp (h k (Finset.mem_univ k))),
    fun h k _ ↦ by rw [h k, sub_self, sq, mul_zero]⟩

/-- Strict positivity characterization of `rocketOptLoss`: `0 < rocketOptLoss x z` if and only if
some step exhibits nonzero altitude discrepancy. -/
theorem rocketOptLoss_pos_iff {n_t : ℕ} (x : Fin n_t → Fin 2 → ℝ) (z : Fin n_t → Unit → ℝ) :
    0 < rocketOptLoss x z ↔ ∃ k : Fin n_t, x k 0 ≠ z k () := by
  rw [lt_iff_le_and_ne]
  refine ⟨fun ⟨_, hne⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ ⟨rocketOptLoss_nonneg x z,
      fun h0 ↦ hk ((rocketOptLoss_eq_zero_iff x z).mp h0.symm k)⟩⟩
  by_contra! hall; exact hne ((rocketOptLoss_eq_zero_iff x z).mpr hall).symm

/-- Global optimality of exact altitude recovery: any trajectory `x` matching `z k ()` at every
step globally minimizes `y ↦ rocketOptLoss y z` over `Set.univ`. -/
theorem isMinOn_rocketOptLoss_of_exact {n_t : ℕ} (z : Fin n_t → Unit → ℝ)
    {x : Fin n_t → Fin 2 → ℝ} (h : ∀ k : Fin n_t, x k 0 = z k ()) :
    IsMinOn (fun y : Fin n_t → Fin 2 → ℝ ↦ rocketOptLoss y z) Set.univ x := fun y _ ↦ by
  change rocketOptLoss x z ≤ rocketOptLoss y z
  rw [(rocketOptLoss_eq_zero_iff x z).mpr h]
  exact rocketOptLoss_nonneg y z

/-- Reduced transition-operator optimality: any candidate sequence `F_opt` whose DKF filtered
altitude trajectory matches the measurements `z (k.val + 1) ()` globally minimizes the reduced
field-inversion objective over all transition matrix sequences. -/
theorem isMinOn_rocketOptLoss_dkfTransition_of_exact {n_t : ℕ}
    (op : LinearStateSpaceOperators (Fin 2) Unit Unit)
    (x₀ : Fin 2 → ℝ) (P₀ : Matrix (Fin 2) (Fin 2) ℝ) (z : ℕ → Unit → ℝ)
    {F_opt : ℕ → Matrix (Fin 2) (Fin 2) ℝ}
    (h : ∀ k : Fin n_t,
      dkfFilteredState { op with F := F_opt } x₀ P₀ z (k.val + 1) 0 = z (k.val + 1) ()) :
    IsMinOn
      (fun F_cand : ℕ → Matrix (Fin 2) (Fin 2) ℝ ↦
        rocketOptLoss
          (fun k : Fin n_t ↦ dkfFilteredState { op with F := F_cand } x₀ P₀ z (k.val + 1))
          (fun k : Fin n_t ↦ z (k.val + 1)))
      Set.univ F_opt := fun _ _ ↦
  isMinOn_rocketOptLoss_of_exact (fun k : Fin n_t ↦ z (k.val + 1)) h trivial

private lemma matrix_unit_inv_apply (M : Matrix Unit Unit ℝ) (i j : Unit) :
    M⁻¹ i j = (M () ())⁻¹ := by
  by_cases h0 : M () () = 0
  · have hM : M = 0 := by ext ⟨⟩ ⟨⟩; exact h0
    simp [hM]
  · have hinv : M⁻¹ = Matrix.of fun _ _ ↦ (M () ())⁻¹ :=
      Matrix.inv_eq_right_inv <| by ext ⟨⟩ ⟨⟩; simp [Matrix.mul_apply, mul_inv_cancel₀ h0]
    rw [hinv]; rfl

/-- Positive definiteness of a `1 × 1` matrix over `Unit` is equivalent to strict positivity of
its unique entry. -/
theorem posDef_matrix_unit_iff (M : Matrix Unit Unit ℝ) :
    M.PosDef ↔ 0 < M () () := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, hpos⟩ ↦ ?_, fun h00 ↦ ⟨by ext ⟨⟩ ⟨⟩; rfl, fun v hv ↦ ?_⟩⟩
  · have h1 : (fun _ : Unit ↦ (1 : ℝ)) ≠ 0 := fun h ↦ one_ne_zero (congr_fun h ())
    simpa [dotProduct, Matrix.mulVec] using hpos h1
  · have hv0 : v () ≠ 0 := fun h ↦ hv (funext fun ⟨⟩ ↦ h)
    have hquad : star v ⬝ᵥ (M *ᵥ v) = M () () * (v ()) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, sq]; ring
    rw [hquad]; exact mul_pos h00 (sq_pos_of_ne_zero hv0)

/-- Scalar rocket Kalman innovation variance $S_k = P_{\mathrm{pred}}(0, 0) + R_k((), ())$. -/
def rocketInnovVar (PPred : Matrix (Fin 2) (Fin 2) ℝ) (Rk : Matrix Unit Unit ℝ) : ℝ :=
  PPred 0 0 + Rk () ()

lemma rocketInnovVar_def (PPred : Matrix (Fin 2) (Fin 2) ℝ) (Rk : Matrix Unit Unit ℝ) :
    rocketInnovVar PPred Rk = PPred 0 0 + Rk () () := by rfl

/-- For altitude observation operator `rocketObsMatrix`, every entry of `kalmanInnovCov` equals
`rocketInnovVar PPred Rk`. -/
theorem kalmanInnovCov_rocketObsMatrix_apply
    (PPred : Matrix (Fin 2) (Fin 2) ℝ) (Rk : Matrix Unit Unit ℝ) (i j : Unit) :
    kalmanInnovCov rocketObsMatrix Rk PPred i j = rocketInnovVar PPred Rk := by
  rw [kalmanInnovCov_apply, rocketInnovVar_def]
  rcases i with ⟨⟩; rcases j with ⟨⟩; simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- For positive semidefinite `PPred` and positive definite `Rk`, the rocket innovation variance
`rocketInnovVar PPred Rk` is strictly positive. -/
theorem rocketInnovVar_pos {PPred : Matrix (Fin 2) (Fin 2) ℝ} {Rk : Matrix Unit Unit ℝ}
    (hP : PPred.PosSemidef) (hR : Rk.PosDef) :
    0 < rocketInnovVar PPred Rk := by
  have h00 := (posDef_matrix_unit_iff _).mp (posDef_kalmanInnovCov rocketObsMatrix hP hR)
  rwa [kalmanInnovCov_rocketObsMatrix_apply] at h00

/-- Entrywise rocket Kalman gain formula $K_k = \begin{bmatrix} P_{\mathrm{pred}}(0, 0) / S_k \\
P_{\mathrm{pred}}(1, 0) / S_k \end{bmatrix}$ for observation matrix `rocketObsMatrix`. -/
theorem rocketKalmanGain_col (PPred : Matrix (Fin 2) (Fin 2) ℝ) (Rk : Matrix Unit Unit ℝ) :
    (fun i ↦ kalmanFilterGain rocketObsMatrix Rk PPred i ()) =
      ![PPred 0 0 / rocketInnovVar PPred Rk, PPred 1 0 / rocketInnovVar PPred Rk] := by
  ext i
  rw [kalmanFilterGain_eq_mul_inv_kalmanInnovCov, Matrix.mul_apply, Fintype.sum_unique,
    matrix_unit_inv_apply, kalmanInnovCov_rocketObsMatrix_apply]
  fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, div_eq_mul_inv]

/-- Unrolled single-step rocket Kalman gain column vector in terms of
`PPred = rocketTransitionMatrix Δt * PPrev * (rocketTransitionMatrix Δt)ᵀ + Qk`. -/
theorem rocketStepGain_col (Δt : ℝ) (Qk : Matrix (Fin 2) (Fin 2) ℝ)
    (Rk : Matrix Unit Unit ℝ) (PPrev : Matrix (Fin 2) (Fin 2) ℝ) :
    let PPred := rocketTransitionMatrix Δt * PPrev * (rocketTransitionMatrix Δt)ᵀ + Qk
    let S := rocketInnovVar PPred Rk
    (fun i ↦ kalmanStepGain (rocketTransitionMatrix Δt) rocketObsMatrix Qk Rk PPrev i ()) =
      ![PPred 0 0 / S, PPred 1 0 / S] := by
  dsimp only; rw [kalmanStepGain_def]; exact rocketKalmanGain_col _ Rk

/-- Specialization of `dkfInnovCov` to `rocketOperators` gives `rocketInnovVar`. -/
@[simp] theorem rocket_dkfInnovCov_apply (Δt thrust mass g tBurn : ℝ)
    (Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (R : ℕ → Matrix Unit Unit ℝ)
    (P₀ : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) (i j : Unit) :
    dkfInnovCov (rocketOperators Δt thrust mass g tBurn Q R) P₀ k i j =
      rocketInnovVar
        (dkfPredictedCov (rocketOperators Δt thrust mass g tBurn Q R) P₀ k) (R (k + 1)) := by
  rw [dkfInnovCov_apply, rocketOperators_H, rocketOperators_R,
    ← kalmanInnovCov_def, kalmanInnovCov_rocketObsMatrix_apply]

/-- Specialization of `dkfGain` to `rocketOperators` yields
`![PPred 0 0 / S_k, PPred 1 0 / S_k]`. -/
theorem rocket_dkfGain_col (Δt thrust mass g tBurn : ℝ)
    (Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (R : ℕ → Matrix Unit Unit ℝ)
    (P₀ : Matrix (Fin 2) (Fin 2) ℝ) (k : ℕ) :
    let op := rocketOperators Δt thrust mass g tBurn Q R
    let PPred := dkfPredictedCov op P₀ k
    let S := rocketInnovVar PPred (R (k + 1))
    (fun i ↦ dkfGain op P₀ k i ()) = ![PPred 0 0 / S, PPred 1 0 / S] := by
  dsimp only
  rw [show dkfGain (rocketOperators Δt thrust mass g tBurn Q R) P₀ k =
    kalmanFilterGain rocketObsMatrix (R (k + 1))
      (dkfPredictedCov (rocketOperators Δt thrust mass g tBurn Q R) P₀ k) by
    rw [dkfGain_apply, dkfInnovCov_apply, rocketOperators_H, rocketOperators_R,
      kalmanFilterGain_def]]
  exact rocketKalmanGain_col _ (R (k + 1))

/-- Explicit $2 \times 2$ entries of `1 - K * rocketObsMatrix` for any gain `K : Matrix (Fin 2)
Unit ℝ`. -/
theorem one_sub_mul_rocketObsMatrix (K : Matrix (Fin 2) Unit ℝ) :
    (1 : Matrix (Fin 2) (Fin 2) ℝ) - K * rocketObsMatrix =
      Matrix.of fun | 0, 0 => 1 - K 0 () | 0, 1 => 0 | 1, 0 => -(K 1 ()) | 1, 1 => 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]

/-- Explicit altitude component of `kalmanStateStepResidual` for the rocket state-space model. -/
theorem rocketStateStepResidual_zero (Δt thrust mass g : ℝ) (u : Unit → ℝ)
    (Qk : Matrix (Fin 2) (Fin 2) ℝ) (Rk : Matrix Unit Unit ℝ) (zk : Unit → ℝ)
    (xPrev : Fin 2 → ℝ) (PPrev : Matrix (Fin 2) (Fin 2) ℝ) (xCurr : Fin 2 → ℝ) :
    let F := rocketTransitionMatrix Δt
    let B := rocketControlMatrix Δt thrust mass
    let f := rocketGravityForcing Δt g
    let K := kalmanStepGain F rocketObsMatrix Qk Rk PPrev
    kalmanStateStepResidual F B rocketObsMatrix u f Qk Rk zk xPrev PPrev xCurr 0 =
      xCurr 0 - (1 - K 0 ()) * (xPrev 0 + Δt * xPrev 1) - K 0 () * zk () := by
  dsimp only
  rw [kalmanStateStepResidual_def]
  simp [one_sub_mul_rocketObsMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Explicit velocity component of `kalmanStateStepResidual` for the rocket state-space model. -/
theorem rocketStateStepResidual_one (Δt thrust mass g : ℝ) (u : Unit → ℝ)
    (Qk : Matrix (Fin 2) (Fin 2) ℝ) (Rk : Matrix Unit Unit ℝ) (zk : Unit → ℝ)
    (xPrev : Fin 2 → ℝ) (PPrev : Matrix (Fin 2) (Fin 2) ℝ) (xCurr : Fin 2 → ℝ) :
    let F := rocketTransitionMatrix Δt
    let B := rocketControlMatrix Δt thrust mass
    let f := rocketGravityForcing Δt g
    let K := kalmanStepGain F rocketObsMatrix Qk Rk PPrev
    kalmanStateStepResidual F B rocketObsMatrix u f Qk Rk zk xPrev PPrev xCurr 1 =
      xCurr 1 - (xPrev 1 + Δt * ((thrust / mass) * u () - g)) -
        K 1 () * (zk () - (xPrev 0 + Δt * xPrev 1)) := by
  dsimp only
  rw [kalmanStateStepResidual_def]
  simp [one_sub_mul_rocketObsMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  ring

/-- Explicit entrywise covariance residual formula for `rocketOperators` in terms of `PPred` and
the rocket step gain `K`. -/
theorem rocketCovStepResidual_apply (Δt : ℝ) (Qk : Matrix (Fin 2) (Fin 2) ℝ)
    (Rk : Matrix Unit Unit ℝ) (PPrev PCurr : Matrix (Fin 2) (Fin 2) ℝ) (i j : Fin 2) :
    let PPred := rocketTransitionMatrix Δt * PPrev * (rocketTransitionMatrix Δt)ᵀ + Qk
    let K := kalmanStepGain (rocketTransitionMatrix Δt) rocketObsMatrix Qk Rk PPrev
    kalmanCovStepResidual (rocketTransitionMatrix Δt) rocketObsMatrix Qk Rk PPrev PCurr i j =
      PCurr i j -
        (if i = 0 then (1 - K 0 ()) * PPred 0 j else PPred 1 j - K 1 () * PPred 0 j) := by
  dsimp only
  rw [kalmanCovStepResidual_def, Matrix.sub_apply, one_sub_mul_rocketObsMatrix]
  fin_cases i
  · simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Fin.sum_univ_two]; ring

/-- Global Kalman residual zero characterization specialized to `rocketOperators`. -/
theorem rocketGlobalResidual_eq_zero_iff {n_t : ℕ} (Δt thrust mass g tBurn : ℝ)
    (Q : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (R : ℕ → Matrix Unit Unit ℝ)
    (x₀ : Fin 2 → ℝ) (P₀ : Matrix (Fin 2) (Fin 2) ℝ) (z : ℕ → Unit → ℝ)
    (x : Fin n_t → Fin 2 → ℝ) (P : Fin n_t → Matrix (Fin 2) (Fin 2) ℝ) :
    let op := rocketOperators Δt thrust mass g tBurn Q R
    kalmanGlobalResidual op x₀ P₀ z x P = 0 ↔ ∀ k : Fin n_t,
      x k = dkfFilteredState op x₀ P₀ z (k.val + 1) ∧
        P k = dkfFilteredCov op P₀ (k.val + 1) :=
  kalmanGlobalResidual_eq_zero_iff (rocketOperators Δt thrust mass g tBurn Q R) x₀ P₀ z x P

/-- Exact joint affine decomposition of `kalmanStateStepResidual` in `(xPrev, xCurr)` for fixed
`PPrev`: the `xCurr` linear part is `1` and the `xPrev` linear part is `-((1 - K_k * H) * F)`. -/
theorem kalmanStateStepResidual_eq_affine {nx nu nz : Type*} [Fintype nx] [Fintype nu]
    [Fintype nz] [DecidableEq nx] [DecidableEq nz]
    (F : Matrix nx nx ℝ) (B : Matrix nx nu ℝ) (H : Matrix nz nx ℝ) (u : nu → ℝ) (f : nx → ℝ)
    (Q : Matrix nx nx ℝ) (R : Matrix nz nz ℝ) (z : nz → ℝ)
    (xPrev : nx → ℝ) (PPrev : Matrix nx nx ℝ) (xCurr : nx → ℝ) :
    let K := kalmanStepGain F H Q R PPrev
    kalmanStateStepResidual F B H u f Q R z xPrev PPrev xCurr =
      (1 : Matrix nx nx ℝ) *ᵥ xCurr + (-((1 - K * H) * F)) *ᵥ xPrev -
        ((1 - K * H) *ᵥ (B *ᵥ u + f) + K *ᵥ z) := by
  dsimp only
  set K := kalmanStepGain F H Q R PPrev
  rw [kalmanStateStepResidual_def, Matrix.one_mulVec, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec,
    show F *ᵥ xPrev + B *ᵥ u + f = F *ᵥ xPrev + (B *ᵥ u + f) by abel, Matrix.mulVec_add]
  abel

/-- Specialization of `kalmanStateStepResidual_eq_affine` to the rocket state-space operators. -/
theorem rocketStateStepResidual_eq_affine (Δt thrust mass g : ℝ) (u : Unit → ℝ)
    (Qk : Matrix (Fin 2) (Fin 2) ℝ) (Rk : Matrix Unit Unit ℝ) (zk : Unit → ℝ)
    (xPrev : Fin 2 → ℝ) (PPrev : Matrix (Fin 2) (Fin 2) ℝ) (xCurr : Fin 2 → ℝ) :
    let F := rocketTransitionMatrix Δt
    let B := rocketControlMatrix Δt thrust mass
    let f := rocketGravityForcing Δt g
    let K := kalmanStepGain F rocketObsMatrix Qk Rk PPrev
    kalmanStateStepResidual F B rocketObsMatrix u f Qk Rk zk xPrev PPrev xCurr =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ xCurr +
        (-((1 - K * rocketObsMatrix) * F)) *ᵥ xPrev -
        ((1 - K * rocketObsMatrix) *ᵥ (B *ᵥ u + f) + K *ᵥ zk) :=
  kalmanStateStepResidual_eq_affine _ _ _ _ _ _ _ _ _ _ _

private lemma rocketStateStepResidual_fun_xPrev (Δt thrust mass g : ℝ) (u : Unit → ℝ)
    (Qk : Matrix (Fin 2) (Fin 2) ℝ) (Rk : Matrix Unit Unit ℝ) (zk : Unit → ℝ)
    (PPrev : Matrix (Fin 2) (Fin 2) ℝ) (xCurr : Fin 2 → ℝ) :
    (fun xPrev ↦ kalmanStateStepResidual (rocketTransitionMatrix Δt)
      (rocketControlMatrix Δt thrust mass) rocketObsMatrix u (rocketGravityForcing Δt g)
      Qk Rk zk xPrev PPrev xCurr) =
    fun xPrev ↦
      (-((1 - kalmanStepGain (rocketTransitionMatrix Δt) rocketObsMatrix Qk Rk PPrev *
          rocketObsMatrix) * rocketTransitionMatrix Δt)) *ᵥ xPrev +
        (xCurr - ((1 - kalmanStepGain (rocketTransitionMatrix Δt) rocketObsMatrix Qk Rk PPrev *
          rocketObsMatrix) *ᵥ (rocketControlMatrix Δt thrust mass *ᵥ u +
            rocketGravityForcing Δt g) +
          kalmanStepGain (rocketTransitionMatrix Δt) rocketObsMatrix Qk Rk PPrev *ᵥ zk)) := by
  ext xPrev i; rw [rocketStateStepResidual_eq_affine, Matrix.one_mulVec]
  simp only [Pi.add_apply, Pi.sub_apply]; ring

private lemma rocketStateStepResidual_fun_xCurr (Δt thrust mass g : ℝ) (u : Unit → ℝ)
    (Qk : Matrix (Fin 2) (Fin 2) ℝ) (Rk : Matrix Unit Unit ℝ) (zk : Unit → ℝ)
    (xPrev : Fin 2 → ℝ) (PPrev : Matrix (Fin 2) (Fin 2) ℝ) :
    (fun xCurr ↦ kalmanStateStepResidual (rocketTransitionMatrix Δt)
      (rocketControlMatrix Δt thrust mass) rocketObsMatrix u (rocketGravityForcing Δt g)
      Qk Rk zk xPrev PPrev xCurr) =
    fun xCurr ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ xCurr +
      ((-((1 - kalmanStepGain (rocketTransitionMatrix Δt) rocketObsMatrix Qk Rk PPrev *
          rocketObsMatrix) * rocketTransitionMatrix Δt)) *ᵥ xPrev -
        ((1 - kalmanStepGain (rocketTransitionMatrix Δt) rocketObsMatrix Qk Rk PPrev *
          rocketObsMatrix) *ᵥ (rocketControlMatrix Δt thrust mass *ᵥ u +
            rocketGravityForcing Δt g) +
          kalmanStepGain (rocketTransitionMatrix Δt) rocketObsMatrix Qk Rk PPrev *ᵥ zk)) := by
  ext xCurr i; rw [rocketStateStepResidual_eq_affine]
  simp only [Pi.add_apply, Pi.sub_apply]; ring

private lemma coordJacobian_affine {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix κ ι ℝ) (c : κ → ℝ) (x₀ : ι → ℝ) :
    AdjointSensitivity.coordJacobian (fun x : ι → ℝ ↦ A *ᵥ x + c) x₀ = A := by
  let p : ι → (ι → ℝ) →L[ℝ] ℝ := fun k ↦
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι ↦ ℝ) k
  ext i j
  have hmulVec : HasFDerivAt (fun x : ι → ℝ ↦ (A *ᵥ x) i) (∑ k : ι, A i k • p k) x₀ := by
    change HasFDerivAt (fun x : ι → ℝ ↦ ∑ k : ι, A i k * x k) (∑ k : ι, A i k • p k) x₀
    exact HasFDerivAt.fun_sum fun k _ ↦ (p k).hasFDerivAt.const_mul (A i k)
  rw [AdjointSensitivity.coordJacobian_apply]
  change fderiv ℝ (fun x : ι → ℝ ↦ (A *ᵥ x) i + c i) x₀ (Pi.single j 1) = A i j
  rw [(hmulVec.add_const (c i)).fderiv]
  simp [p, Pi.single_apply]

/-- Coordinate Jacobian of `kalmanStateStepResidual` with respect to `xPrev` on the rocket model
equals `-((1 - K_k * rocketObsMatrix) * rocketTransitionMatrix Δt)`. -/
theorem coordJacobian_rocketStateStepResidual_xPrev (Δt thrust mass g : ℝ) (u : Unit → ℝ)
    (Qk : Matrix (Fin 2) (Fin 2) ℝ) (Rk : Matrix Unit Unit ℝ) (zk : Unit → ℝ)
    (xPrev₀ : Fin 2 → ℝ) (PPrev : Matrix (Fin 2) (Fin 2) ℝ) (xCurr : Fin 2 → ℝ) :
    let F := rocketTransitionMatrix Δt
    let B := rocketControlMatrix Δt thrust mass
    let f := rocketGravityForcing Δt g
    let K := kalmanStepGain F rocketObsMatrix Qk Rk PPrev
    AdjointSensitivity.coordJacobian
        (fun xPrev ↦ kalmanStateStepResidual F B rocketObsMatrix u f Qk Rk zk xPrev PPrev xCurr)
        xPrev₀ =
      -((1 - K * rocketObsMatrix) * F) := by
  dsimp only
  rw [rocketStateStepResidual_fun_xPrev]
  exact coordJacobian_affine _ _ xPrev₀

/-- Coordinate Jacobian of `kalmanStateStepResidual` with respect to `xCurr` on the rocket model
equals `1`. -/
theorem coordJacobian_rocketStateStepResidual_xCurr (Δt thrust mass g : ℝ) (u : Unit → ℝ)
    (Qk : Matrix (Fin 2) (Fin 2) ℝ) (Rk : Matrix Unit Unit ℝ) (zk : Unit → ℝ)
    (xPrev : Fin 2 → ℝ) (PPrev : Matrix (Fin 2) (Fin 2) ℝ) (xCurr₀ : Fin 2 → ℝ) :
    let F := rocketTransitionMatrix Δt
    let B := rocketControlMatrix Δt thrust mass
    let f := rocketGravityForcing Δt g
    AdjointSensitivity.coordJacobian
        (fun xCurr ↦ kalmanStateStepResidual F B rocketObsMatrix u f Qk Rk zk xPrev PPrev xCurr)
        xCurr₀ = 1 := by
  dsimp only
  rw [rocketStateStepResidual_fun_xCurr]
  exact coordJacobian_affine 1 _ xCurr₀

/-- Explicit $2 \times 2$ entries of the rocket `xPrev` Jacobian block
`-((1 - K * rocketObsMatrix) * rocketTransitionMatrix Δt)`. -/
theorem rocketStateJac_xPrev_entries (Δt : ℝ) (K : Matrix (Fin 2) Unit ℝ) :
    -(((1 : Matrix (Fin 2) (Fin 2) ℝ) - K * rocketObsMatrix) * rocketTransitionMatrix Δt) =
      (Matrix.of fun
        | 0, 0 => K 0 () - 1 | 0, 1 => (K 0 () - 1) * Δt
        | 1, 0 => K 1 () | 1, 1 => K 1 () * Δt - 1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  rw [Matrix.neg_apply, one_sub_mul_rocketObsMatrix]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- Coordinate central finite-difference Jacobian matrix with step size `h`:
entry `(i, j)` is `(G (x + h • e_j)_i - G (x - h • e_j)_i) / (2 * h)`. -/
noncomputable def centralDiffJacobian {ι κ : Type*} [DecidableEq ι]
    (G : (ι → ℝ) → (κ → ℝ)) (h : ℝ) (x : ι → ℝ) : Matrix κ ι ℝ :=
  Matrix.of fun i j ↦
    (G (x + h • Pi.single j 1) i - G (x - h • Pi.single j 1) i) / (2 * h)

lemma centralDiffJacobian_def {ι κ : Type*} [DecidableEq ι]
    (G : (ι → ℝ) → (κ → ℝ)) (h : ℝ) (x : ι → ℝ) :
    centralDiffJacobian G h x =
      Matrix.of fun i j ↦
        (G (x + h • Pi.single j 1) i - G (x - h • Pi.single j 1) i) / (2 * h) := by rfl
@[simp, grind =] lemma centralDiffJacobian_apply {ι κ : Type*} [DecidableEq ι]
    (G : (ι → ℝ) → (κ → ℝ)) (h : ℝ) (x : ι → ℝ) (i : κ) (j : ι) :
    centralDiffJacobian G h x i j =
      (G (x + h • Pi.single j 1) i - G (x - h • Pi.single j 1) i) / (2 * h) := by rfl

private lemma centralDiffJacobian_affine {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix κ ι ℝ) (c : κ → ℝ) {h : ℝ} (hh : h ≠ 0) (x : ι → ℝ) :
    centralDiffJacobian (fun y : ι → ℝ ↦ A *ᵥ y + c) h x = A := by
  ext i j; rw [centralDiffJacobian_apply]
  have hej : (A *ᵥ Pi.single j (1 : ℝ)) i = A i j := by
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hplus : ((A *ᵥ (x + h • Pi.single j 1) + c) i) = (A *ᵥ x) i + h * A i j + c i := by
    rw [Pi.add_apply, Matrix.mulVec_add, Pi.add_apply, Matrix.mulVec_smul, Pi.smul_apply,
      smul_eq_mul, hej]
  have hminus : ((A *ᵥ (x - h • Pi.single j 1) + c) i) = (A *ᵥ x) i - h * A i j + c i := by
    rw [Pi.add_apply, Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_smul, Pi.smul_apply,
      smul_eq_mul, hej]
  rw [hplus, hminus]
  calc
    ((A *ᵥ x) i + h * A i j + c i - ((A *ᵥ x) i - h * A i j + c i)) / (2 * h) =
        (2 * h) * A i j / (2 * h) := by ring
    _ = A i j := mul_div_cancel_left₀ (A i j) (mul_ne_zero two_ne_zero hh)

/-- Exact consistency of central finite difference, coordinate Fréchet Jacobian, and analytical
`xPrev` block Jacobian `-((1 - K_k * rocketObsMatrix) * rocketTransitionMatrix Δt)` for any
nonzero step size `h ≠ 0`. -/
theorem centralDiffJacobian_rocketStateStepResidual_xPrev (Δt thrust mass g : ℝ) (u : Unit → ℝ)
    (Qk : Matrix (Fin 2) (Fin 2) ℝ) (Rk : Matrix Unit Unit ℝ) (zk : Unit → ℝ)
    {h : ℝ} (hh : h ≠ 0) (xPrev₀ : Fin 2 → ℝ) (PPrev : Matrix (Fin 2) (Fin 2) ℝ)
    (xCurr : Fin 2 → ℝ) :
    let F := rocketTransitionMatrix Δt
    let B := rocketControlMatrix Δt thrust mass
    let f := rocketGravityForcing Δt g
    let K := kalmanStepGain F rocketObsMatrix Qk Rk PPrev
    let G := fun xPrev ↦
      kalmanStateStepResidual F B rocketObsMatrix u f Qk Rk zk xPrev PPrev xCurr
    centralDiffJacobian G h xPrev₀ = AdjointSensitivity.coordJacobian G xPrev₀ ∧
      centralDiffJacobian G h xPrev₀ = -((1 - K * rocketObsMatrix) * F) := by
  dsimp only
  have hfd :
      centralDiffJacobian
          (fun xPrev ↦ kalmanStateStepResidual (rocketTransitionMatrix Δt)
            (rocketControlMatrix Δt thrust mass) rocketObsMatrix u (rocketGravityForcing Δt g)
            Qk Rk zk xPrev PPrev xCurr) h xPrev₀ =
        -((1 - kalmanStepGain (rocketTransitionMatrix Δt) rocketObsMatrix Qk Rk PPrev *
            rocketObsMatrix) * rocketTransitionMatrix Δt) := by
    rw [rocketStateStepResidual_fun_xPrev]
    exact centralDiffJacobian_affine _ _ hh xPrev₀
  exact ⟨hfd.trans (coordJacobian_rocketStateStepResidual_xPrev Δt thrust mass g u Qk Rk zk
    xPrev₀ PPrev xCurr).symm, hfd⟩

/-- Exact consistency of central finite difference, coordinate Fréchet Jacobian, and analytical
`xCurr` block Jacobian `1` for any nonzero step size `h ≠ 0`. -/
theorem centralDiffJacobian_rocketStateStepResidual_xCurr (Δt thrust mass g : ℝ) (u : Unit → ℝ)
    (Qk : Matrix (Fin 2) (Fin 2) ℝ) (Rk : Matrix Unit Unit ℝ) (zk : Unit → ℝ)
    {h : ℝ} (hh : h ≠ 0) (xPrev : Fin 2 → ℝ) (PPrev : Matrix (Fin 2) (Fin 2) ℝ)
    (xCurr₀ : Fin 2 → ℝ) :
    let F := rocketTransitionMatrix Δt
    let B := rocketControlMatrix Δt thrust mass
    let f := rocketGravityForcing Δt g
    let G := fun xCurr ↦
      kalmanStateStepResidual F B rocketObsMatrix u f Qk Rk zk xPrev PPrev xCurr
    centralDiffJacobian G h xCurr₀ = AdjointSensitivity.coordJacobian G xCurr₀ ∧
      centralDiffJacobian G h xCurr₀ = 1 := by
  dsimp only
  have hfd :
      centralDiffJacobian
          (fun xCurr ↦ kalmanStateStepResidual (rocketTransitionMatrix Δt)
            (rocketControlMatrix Δt thrust mass) rocketObsMatrix u (rocketGravityForcing Δt g)
            Qk Rk zk xPrev PPrev xCurr) h xCurr₀ = 1 := by
    rw [rocketStateStepResidual_fun_xCurr]
    exact centralDiffJacobian_affine 1 _ hh xCurr₀
  exact ⟨hfd.trans (coordJacobian_rocketStateStepResidual_xCurr Δt thrust mass g u Qk Rk zk
    xPrev PPrev xCurr₀).symm, hfd⟩

end RocketOptimizationAndSensitivity

/-! ### 4. Intended-Domain Rocket Benchmark Witness (`Δt = 1 / 10`, `n_t = 100`) -/

section RocketWitnesses

private noncomputable def benchmarkRocketOp : LinearStateSpaceOperators (Fin 2) Unit Unit :=
  rocketOperators (1 / 10) 20 1 (98 / 10) 5
    (fun _ ↦ (1 / 10000 : ℝ) • 1)
    (fun _ ↦ Matrix.of fun _ _ ↦ (1 / 200 : ℝ) ^ 2)

private noncomputable def benchmarkRocketP0 : Matrix (Fin 2) (Fin 2) ℝ :=
  (1 / 100 : ℝ) • 1

private lemma isWellPosed_benchmarkRocket :
    IsWellPosedStateSpaceCov benchmarkRocketP0 benchmarkRocketOp.Q benchmarkRocketOp.R := by
  rw [isWellPosedStateSpaceCov_iff]
  refine ⟨(Matrix.PosDef.one.smul (by norm_num)).posSemidef,
    fun _ ↦ (Matrix.PosDef.one.smul (by norm_num)).posSemidef,
    fun _ ↦ (posDef_matrix_unit_iff _).mpr ?_⟩
  dsimp only [benchmarkRocketOp]; rw [rocketOperators_R]; norm_num

/-- Intended-domain 100-step rocket benchmark witness (`Δt = 1 / 10`, `thrust = 20`, `mass = 1`,
`g = 98 / 10`, `tBurn = 5`, `n_t = 100`, observation noise standard deviation `σ = 1 / 200`):
verifies `IsWellPosedStateSpaceCov`, strictly positive innovation variance `S_k > 0` across all
100 steps, active thrust up to step `49` (`t = 4.9`) followed by engine cutoff at step `50`
(`t = 5.0`), exact burnout velocity `2499 / 50` and altitude `14994 / 125` at `k = 49` followed
by exact apogee (`v = 0`, altitude `2499 / 10`) at `k = 100`, vanishing `kalmanGlobalResidual` on
`Fin 100`, zero/optimal `rocketOptLoss` at exact recovery, strict positivity `rocketOptLoss = 100`
under a unit altitude perturbation, and exact agreement of central finite difference and
`coordJacobian` on `Fin 100`. -/
theorem rocketModel_intended_witness :
    let op := rocketOperators (1 / 10) 20 1 (98 / 10) 5
      (fun _ ↦ (1 / 10000 : ℝ) • 1)
      (fun _ ↦ Matrix.of fun _ _ ↦ (1 / 200 : ℝ) ^ 2)
    let P₀ : Matrix (Fin 2) (Fin 2) ℝ := (1 / 100 : ℝ) • 1
    let xTrue := fun k ↦ forcedStateTrajectory op (fun _ : Unit ↦ ![0, 0]) 0 k ()
    let z := fun k ↦ forcedMeasurementSeq op (fun _ : Unit ↦ ![0, 0]) 0 0 k ()
    let xFilt : Fin 100 → Fin 2 → ℝ := fun k ↦ dkfFilteredState op ![0, 0] P₀ z (k.val + 1)
    let PFilt : Fin 100 → Matrix (Fin 2) (Fin 2) ℝ := fun k ↦ dkfFilteredCov op P₀ (k.val + 1)
    let zFin : Fin 100 → Unit → ℝ := fun k ↦ z (k.val + 1)
    let xTrueFin : Fin 100 → Fin 2 → ℝ := fun k ↦ xTrue (k.val + 1)
    let xPertFin : Fin 100 → Fin 2 → ℝ := fun k ↦ xTrue (k.val + 1) + ![1, 0]
    IsWellPosedStateSpaceCov P₀ op.Q op.R ∧
      (∀ k : Fin 100, 0 < dkfInnovCov op P₀ k.val () ()) ∧
      rocketThrustSchedule (1 / 10) 5 49 () = 1 ∧
      rocketThrustSchedule (1 / 10) 5 50 () = 0 ∧
      xTrue 49 1 = 2499 / 50 ∧
      xTrue 49 0 = 14994 / 125 ∧
      xTrue 100 1 = 0 ∧
      xTrue 100 0 = 2499 / 10 ∧
      kalmanGlobalResidual op ![0, 0] P₀ z xFilt PFilt = 0 ∧
      kalmanGlobalResidual op ![0, 0] P₀ z (fun k ↦ xFilt k + ![1, 0]) PFilt ≠ 0 ∧
      rocketOptLoss xTrueFin zFin = 0 ∧
      IsMinOn (fun y : Fin 100 → Fin 2 → ℝ ↦ rocketOptLoss y zFin) Set.univ xTrueFin ∧
      rocketOptLoss xPertFin zFin = 100 ∧
      0 < rocketOptLoss xPertFin zFin ∧
      (∀ (k : Fin 100) {h : ℝ}, h ≠ 0 →
        centralDiffJacobian
          (fun xPrev ↦ kalmanStateStepResidual (op.F (k.val + 1)) (op.B (k.val + 1))
            (op.H (k.val + 1)) (op.u (k.val + 1)) (op.f (k.val + 1)) (op.Q (k.val + 1))
            (op.R (k.val + 1)) (z (k.val + 1)) xPrev (prevStepVal P₀ PFilt k) (xFilt k))
          h (prevStepVal ![0, 0] xFilt k) =
        -((1 - kalmanStepGain (rocketTransitionMatrix (1 / 10)) rocketObsMatrix
            (op.Q (k.val + 1)) (op.R (k.val + 1)) (prevStepVal P₀ PFilt k) * rocketObsMatrix) *
          rocketTransitionMatrix (1 / 10))) := by
  intro op P₀ xTrue z xFilt PFilt zFin xTrueFin xPertFin
  have hWP : IsWellPosedStateSpaceCov P₀ op.Q op.R := isWellPosed_benchmarkRocket
  have hInnovPos : ∀ k : Fin 100, 0 < dkfInnovCov op P₀ k.val () () := fun k ↦
    (posDef_matrix_unit_iff _).mp
      (posDef_dkfInnovCov (isWellPosedStateSpaceCov_shift hWP) k.val)
  have hu49 : rocketThrustSchedule (1 / 10) 5 49 () = 1 :=
    rocketThrustSchedule_of_lt (by norm_num) ()
  have hu50 : rocketThrustSchedule (1 / 10) 5 50 () = 0 :=
    rocketThrustSchedule_of_le (by norm_num) ()
  have hBurn := rocketBurnPhase_trajectory (Δt := 1 / 10) (thrust := 20) (mass := 1)
    (g := 98 / 10) (tBurn := 5) (by norm_num)
    (fun _ ↦ (1 / 10000 : ℝ) • 1) (fun _ ↦ Matrix.of fun _ _ ↦ (1 / 200 : ℝ) ^ 2)
    (fun _ : Unit ↦ ![0, 0]) (n := 49) (by norm_num) ()
  have hv49 : xTrue 49 1 = 2499 / 50 := by
    have h1 := hBurn.1; dsimp only [xTrue, op] at h1 ⊢; rw [h1]; norm_num
  have hx49 : xTrue 49 0 = 14994 / 125 := by
    have h0 := hBurn.2; dsimp only [xTrue, op] at h0 ⊢; rw [h0]; norm_num
  have hCoast := rocketFreeFallPhase_trajectory (Δt := 1 / 10) (thrust := 20) (mass := 1)
    (g := 98 / 10) (tBurn := 5) (by norm_num)
    (fun _ ↦ (1 / 10000 : ℝ) • 1) (fun _ ↦ Matrix.of fun _ _ ↦ (1 / 200 : ℝ) ^ 2)
    (fun _ : Unit ↦ ![0, 0]) (k₀ := 49) (by norm_num) 51 ()
  have hv100 : xTrue 100 1 = 0 := by
    have h1 := hCoast.1; dsimp only [xTrue, op] at h1 hv49 ⊢
    rw [show (100 : ℕ) = 49 + 51 by rfl, h1, hv49]; norm_num
  have hx100 : xTrue 100 0 = 2499 / 10 := by
    have h0 := hCoast.2; dsimp only [xTrue, op] at h0 hv49 hx49 ⊢
    rw [show (100 : ℕ) = 49 + 51 by rfl, h0, hv49, hx49]; norm_num
  have hResZero : kalmanGlobalResidual op ![0, 0] P₀ z xFilt PFilt = 0 :=
    (kalmanGlobalResidual_eq_zero_iff op ![0, 0] P₀ z xFilt PFilt).mpr fun _ ↦ ⟨rfl, rfl⟩
  have hResPert : kalmanGlobalResidual op ![0, 0] P₀ z (fun k ↦ xFilt k + ![1, 0]) PFilt ≠ 0 := by
    intro h0
    have hk0 := ((kalmanGlobalResidual_eq_zero_iff op ![0, 0] P₀ z
      (fun k ↦ xFilt k + ![1, 0]) PFilt).mp h0 0).1
    have hcoord := congr_fun hk0 0
    change xFilt 0 0 + 1 = xFilt 0 0 at hcoord; linarith
  have hzMatch : ∀ k : Fin 100, xTrueFin k 0 = zFin k () := fun k ↦ by
    dsimp only [xTrueFin, zFin, xTrue, z, op]; rw [rocketForcedMeasurementSeq_apply]; simp
  have hLossZero : rocketOptLoss xTrueFin zFin = 0 :=
    (rocketOptLoss_eq_zero_iff xTrueFin zFin).mpr hzMatch
  have hLossPert : rocketOptLoss xPertFin zFin = 100 := by
    rw [rocketOptLoss_def]
    have hterm : ∀ k : Fin 100, (xPertFin k 0 - zFin k ()) ^ 2 = 1 := fun k ↦ by
      have hzk := hzMatch k; change (xTrueFin k 0 + 1 - zFin k ()) ^ 2 = 1; rw [hzk]; ring
    simp [hterm]
  refine ⟨hWP, hInnovPos, hu49, hu50, hv49, hx49, hv100, hx100, hResZero, hResPert,
    hLossZero, isMinOn_rocketOptLoss_of_exact zFin hzMatch, hLossPert, by linarith, ?_⟩
  intro k h hh
  exact (centralDiffJacobian_rocketStateStepResidual_xPrev (1 / 10) 20 1 (98 / 10)
    (op.u (k.val + 1)) (op.Q (k.val + 1)) (op.R (k.val + 1)) (z (k.val + 1)) hh
    (prevStepVal ![0, 0] xFilt k) (prevStepVal P₀ PFilt k) (xFilt k)).2

end RocketWitnesses

end Papers.arxiv_2509_07474
