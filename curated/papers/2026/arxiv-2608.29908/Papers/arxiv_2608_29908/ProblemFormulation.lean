module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Negin Musavi, Ziyao Guo, Geir E. Dullerud,
   Yingying Li, "Finite Sample Identification of Analytic Nonlinear Systems", arXiv:2608.29908
   (v1), https://arxiv.org/abs/2608.29908. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.MeasureTheory.Measure.SemiContinuous
public import PaperLib.NumericalAnalysis.LinearAlgebra.SketchedLeastSquares
public import PaperLib.Statistics.TimeSeries.MartingaleSmallBall
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Moments.SubGaussian
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear

/-!
# Problem Formulation, System Assumptions, Closed-Loop Reduction, and System Filtration

This module formalizes the linearly parameterized nonlinear (LPN) system model, the ordinary
least-squares estimator (LSE), the feature regularity, noise, and local input-to-state stability
(LISS) assumptions, the equivalence between closed-loop systems under real-analytic stabilizing
policies and open-loop LPN systems, and the system filtration and independence structure from
Negin Musavi, Ziyao Guo, Geir E. Dullerud, and Yingying Li, *Finite Sample Identification of
Analytic Nonlinear Systems* (`arXiv:2608.29908v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2608.29908».LPNSystem`: linearly parameterized nonlinear system
  $x_{t+1} = \Theta_* \phi(x_t, u_t) + w_t$ with equilibrium $\Theta_* \phi(0, 0) = 0$, linearly
  independent scalar features, and open-loop and closed-loop trajectories and state-action pairs.
* `Papers.«arxiv-2608.29908».lpnDesignMatrix`, `Papers.«arxiv-2608.29908».lpnResponseMatrix`,
  `Papers.«arxiv-2608.29908».IsLPNLeastSquaresEstimator`,
  `Papers.«arxiv-2608.29908».isLPNLeastSquaresEstimator_iff_sum_norm_sq_le`,
  `Papers.«arxiv-2608.29908».lpnMinNormLSE`: matrix least-squares formulation and equivalence with
  the finite-sample sum-of-squared-Euclidean-residuals objective.
* `Papers.«arxiv-2608.29908».IsRealAnalyticMap`,
  `Papers.«arxiv-2608.29908».HasRealAnalyticFeatures`,
  `Papers.«arxiv-2608.29908».hasRealAnalyticFeatures_iff_analyticOnNhd`: real-analyticity of
  scalar feature components and vector-valued equivalence.
* `Papers.«arxiv-2608.29908».isSemiContinuous_euclidean_iff_lt_one`,
  `Papers.«arxiv-2608.29908».SatisfiesNoiseAssumptions`: semi-continuous distributions on
  $\mathbb{R}^n$ and the i.i.d. bounded sub-Gaussian semi-continuous noise assumptions.
* `Papers.«arxiv-2608.29908».nonlinearTrajectory`, `Papers.«arxiv-2608.29908».IsLocallyISS`,
  `Papers.«arxiv-2608.29908».combineDisturbance`,
  `Papers.«arxiv-2608.29908».SatisfiesOpenLoopLISS`,
  `Papers.«arxiv-2608.29908».IsStabilizingAnalyticPolicy`,
  `Papers.«arxiv-2608.29908».LPNSystem.toClosedLoop`: discrete-time LISS, open-loop and
  closed-loop stability, and reduction of closed-loop identification to an open-loop LPN system.
* `Papers.«arxiv-2608.29908».sysFiltration`,
  `Papers.«arxiv-2608.29908».sysFiltration_eq_noiseHistory`,
  `Papers.«arxiv-2608.29908».indep_step_noise_sysFiltration`,
  `Papers.«arxiv-2608.29908».map_step_noise_eq_prod`,
  `Papers.«arxiv-2608.29908».isBlockMartingaleSmallBall_one_smul_one_iff`: system filtration,
  adaptedness, noise-history equality, step-noise independence, and BMSB characterization.

## Source correspondence

* Section 2 (`Problem_Formulation.tex:4-62, 124-181`): `\label{eq:sys}`, `\label{eq:ols-eq}`,
  `\label{equ: iid input}`, `\label{equ: randomly perturbed control}`, Definitions 1–3, and
  Assumptions 1–3 (`\label{ass:analytic}`, `\label{ass:bounded-iid-noise}`, `\label{ass:liss}`).
* Section 3 (`Main_Results.tex:9-28, 86-98`) & Appendix A.1 (`appendix_1.tex:13-22`):
  Definition 4 (`\label{def:bmsb}`), filtration $\mathcal{F}_t$ in Theorem 1, Assumption 4
  (`\label{ass: stabilizing controller}`), and closed-loop system `\label{equ: new closed loop}`.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal InnerProductSpace Matrix MatrixOrder Matrix.Norms.Frobenius

namespace Papers.arxiv_2608_29908

/-! ### 1. Linearly Parameterized Nonlinear (LPN) Systems -/

/-- A discrete-time linearly parameterized nonlinear (LPN) system
$x_{t+1} = \Theta_* \phi(x_t, u_t) + w_t$ with unknown parameter matrix
$\Theta_* \in \mathbb{R}^{n_x \times n_\phi}$, known feature map
$\phi : \mathbb{R}^{n_x} \times \mathbb{R}^{n_u} \to \mathbb{R}^{n_\phi}$, equilibrium at
$(0, 0)$, and linearly independent scalar feature components $\phi_1, \dots, \phi_{n_\phi}$. -/
structure LPNSystem (nx nu nφ : ℕ) where
  /-- Unknown parameter matrix $\Theta_* \in \mathbb{R}^{n_x \times n_\phi}$. -/
  Θ_star : Matrix (Fin nx) (Fin nφ) ℝ
  /-- Known nonlinear feature map
  $\phi : \mathbb{R}^{n_x} \times \mathbb{R}^{n_u} \to \mathbb{R}^{n_\phi}$. -/
  φ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nφ)
  /-- Equilibrium at $(0, 0)$: $\Theta_* \phi(0, 0) = 0$. -/
  equilibrium : Θ_star.toEuclideanLin (φ 0) = 0
  /-- Linear independence of the scalar feature components $\phi_1, \dots, \phi_{n_\phi}$. -/
  features_linIndep : LinearIndependent ℝ (fun (i : Fin nφ) z ↦ (φ z).ofLp i)

namespace LPNSystem

variable {nx nu nφ : ℕ}

/-- One-step state transition $\Theta_* \phi(x, u) + w$ of an LPN system. -/
def step (sys : LPNSystem nx nu nφ) (x : EuclideanSpace ℝ (Fin nx))
    (u : EuclideanSpace ℝ (Fin nu)) (w : EuclideanSpace ℝ (Fin nx)) : EuclideanSpace ℝ (Fin nx) :=
  sys.Θ_star.toEuclideanLin (sys.φ (x, u)) + w

/-- State trajectory starting at `x₀` under control `u` and process noise `w`. -/
def trajectory (sys : LPNSystem nx nu nφ) (x₀ : EuclideanSpace ℝ (Fin nx))
    (u : ℕ → EuclideanSpace ℝ (Fin nu)) (w : ℕ → EuclideanSpace ℝ (Fin nx)) :
    ℕ → EuclideanSpace ℝ (Fin nx)
  | 0 => x₀
  | t + 1 => sys.step (sys.trajectory x₀ u w t) (u t) (w t)

/-- Closed-loop trajectory from `x₀` under $u_t = \pi(x_t) + \eta_t$ and process noise $w_t$. -/
def closedLoopTrajectoryFrom (sys : LPNSystem nx nu nφ)
    (π : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu)) (x₀ : EuclideanSpace ℝ (Fin nx))
    (w : ℕ → EuclideanSpace ℝ (Fin nx)) (η : ℕ → EuclideanSpace ℝ (Fin nu)) :
    ℕ → EuclideanSpace ℝ (Fin nx)
  | 0 => x₀
  | t + 1 =>
      let xt := sys.closedLoopTrajectoryFrom π x₀ w η t
      sys.step xt (π xt + η t) (w t)

variable (sys : LPNSystem nx nu nφ)

/-- Unapplied definitional unfolding of `LPNSystem.step`. -/
theorem step_def : sys.step = fun x u w ↦ sys.Θ_star.toEuclideanLin (sys.φ (x, u)) + w := by rfl
/-- Evaluation of `LPNSystem.step` at `(x, u, w)`. -/
@[simp, grind =] theorem step_apply (x : EuclideanSpace ℝ (Fin nx))
    (u : EuclideanSpace ℝ (Fin nu)) (w : EuclideanSpace ℝ (Fin nx)) :
    sys.step x u w = sys.Θ_star.toEuclideanLin (sys.φ (x, u)) + w := by rfl
/-- The origin $(0, 0, 0)$ is a fixed point of `LPNSystem.step`. -/
theorem step_zero : sys.step 0 0 0 = 0 := by simp [step_apply, Prod.mk_zero_zero, sys.equilibrium]

/-- Initial value of `LPNSystem.trajectory` at $t = 0$. -/
@[simp, grind =] theorem trajectory_zero (x₀ : EuclideanSpace ℝ (Fin nx))
    (u : ℕ → EuclideanSpace ℝ (Fin nu)) (w : ℕ → EuclideanSpace ℝ (Fin nx)) :
    sys.trajectory x₀ u w 0 = x₀ := by rfl
/-- One-step recursion of `LPNSystem.trajectory` at $t + 1$. -/
@[simp, grind =] theorem trajectory_succ (x₀ : EuclideanSpace ℝ (Fin nx))
    (u : ℕ → EuclideanSpace ℝ (Fin nu)) (w : ℕ → EuclideanSpace ℝ (Fin nx)) (t : ℕ) :
    sys.trajectory x₀ u w (t + 1) = sys.step (sys.trajectory x₀ u w t) (u t) (w t) := by rfl

/-- Open-loop trajectory starting at $x_0 = 0$ under exploration inputs $u_t = \eta_t$. -/
def openLoopTrajectory (w : ℕ → EuclideanSpace ℝ (Fin nx)) (η : ℕ → EuclideanSpace ℝ (Fin nu)) :
    ℕ → EuclideanSpace ℝ (Fin nx) := sys.trajectory 0 η w
/-- Definitional unfolding of `LPNSystem.openLoopTrajectory`. -/
theorem openLoopTrajectory_def (w : ℕ → EuclideanSpace ℝ (Fin nx))
    (η : ℕ → EuclideanSpace ℝ (Fin nu)) : sys.openLoopTrajectory w η = sys.trajectory 0 η w := by
  rfl
/-- Initial state $x_0 = 0$ of `LPNSystem.openLoopTrajectory`. -/
@[simp, grind =] theorem openLoopTrajectory_zero (w : ℕ → EuclideanSpace ℝ (Fin nx))
    (η : ℕ → EuclideanSpace ℝ (Fin nu)) : sys.openLoopTrajectory w η 0 = 0 := by rfl
/-- One-step recursion of `LPNSystem.openLoopTrajectory` at $t + 1$. -/
@[simp, grind =] theorem openLoopTrajectory_succ (w : ℕ → EuclideanSpace ℝ (Fin nx))
    (η : ℕ → EuclideanSpace ℝ (Fin nu)) (t : ℕ) :
    sys.openLoopTrajectory w η (t + 1) =
      sys.step (sys.openLoopTrajectory w η t) (η t) (w t) := by rfl

/-- Open-loop state-action pair $z_t = (x_t, \eta_t)$ along `openLoopTrajectory`. -/
def openLoopStateAction (w : ℕ → EuclideanSpace ℝ (Fin nx)) (η : ℕ → EuclideanSpace ℝ (Fin nu))
    (t : ℕ) : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) :=
  (sys.openLoopTrajectory w η t, η t)
/-- Unapplied definitional unfolding of `LPNSystem.openLoopStateAction`. -/
theorem openLoopStateAction_def (w : ℕ → EuclideanSpace ℝ (Fin nx))
    (η : ℕ → EuclideanSpace ℝ (Fin nu)) :
    sys.openLoopStateAction w η = fun t ↦ (sys.openLoopTrajectory w η t, η t) := by rfl
/-- Evaluation of `LPNSystem.openLoopStateAction` at time `t`. -/
@[simp, grind =] theorem openLoopStateAction_apply (w : ℕ → EuclideanSpace ℝ (Fin nx))
    (η : ℕ → EuclideanSpace ℝ (Fin nu)) (t : ℕ) :
    sys.openLoopStateAction w η t = (sys.openLoopTrajectory w η t, η t) := by rfl
/-- Initial open-loop state-action pair $z_0 = (0, \eta_0)$. -/
theorem openLoopStateAction_zero (w : ℕ → EuclideanSpace ℝ (Fin nx))
    (η : ℕ → EuclideanSpace ℝ (Fin nu)) : sys.openLoopStateAction w η 0 = (0, η 0) := by rfl
/-- One-step formula for `LPNSystem.openLoopStateAction` at $t + 1$. -/
theorem openLoopStateAction_succ (w : ℕ → EuclideanSpace ℝ (Fin nx))
    (η : ℕ → EuclideanSpace ℝ (Fin nu)) (t : ℕ) :
    sys.openLoopStateAction w η (t + 1) =
      (sys.Θ_star.toEuclideanLin (sys.φ (sys.openLoopStateAction w η t)) + w t, η (t + 1)) := by
  simp [openLoopStateAction_apply, openLoopTrajectory_succ, step_apply]

/-- Initial value of `LPNSystem.closedLoopTrajectoryFrom` at $t = 0$. -/
@[simp, grind =] theorem closedLoopTrajectoryFrom_zero
    (π : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu)) (x₀ : EuclideanSpace ℝ (Fin nx))
    (w : ℕ → EuclideanSpace ℝ (Fin nx)) (η : ℕ → EuclideanSpace ℝ (Fin nu)) :
    sys.closedLoopTrajectoryFrom π x₀ w η 0 = x₀ := by rfl
/-- One-step recursion of `LPNSystem.closedLoopTrajectoryFrom` at $t + 1$. -/
@[simp, grind =] theorem closedLoopTrajectoryFrom_succ
    (π : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu)) (x₀ : EuclideanSpace ℝ (Fin nx))
    (w : ℕ → EuclideanSpace ℝ (Fin nx)) (η : ℕ → EuclideanSpace ℝ (Fin nu)) (t : ℕ) :
    sys.closedLoopTrajectoryFrom π x₀ w η (t + 1) =
      sys.step (sys.closedLoopTrajectoryFrom π x₀ w η t)
        (π (sys.closedLoopTrajectoryFrom π x₀ w η t) + η t) (w t) := by rfl
/-- Under $\pi \equiv 0$, `closedLoopTrajectoryFrom` coincides with `trajectory`. -/
@[simp] theorem closedLoopTrajectoryFrom_zero_policy (x₀ : EuclideanSpace ℝ (Fin nx))
    (w : ℕ → EuclideanSpace ℝ (Fin nx)) (η : ℕ → EuclideanSpace ℝ (Fin nu)) :
    sys.closedLoopTrajectoryFrom 0 x₀ w η = sys.trajectory x₀ η w := by
  funext t; induction t with | zero => simp | succ t ih => simp [ih]

/-- Closed-loop state trajectory starting at $x_0 = 0$ under $u_t = \pi(x_t) + \eta_t$. -/
def closedLoopTrajectory (π : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu))
    (w : ℕ → EuclideanSpace ℝ (Fin nx)) (η : ℕ → EuclideanSpace ℝ (Fin nu)) :
    ℕ → EuclideanSpace ℝ (Fin nx) := sys.closedLoopTrajectoryFrom π 0 w η
/-- Definitional unfolding of `LPNSystem.closedLoopTrajectory`. -/
theorem closedLoopTrajectory_def (π : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu))
    (w : ℕ → EuclideanSpace ℝ (Fin nx)) (η : ℕ → EuclideanSpace ℝ (Fin nu)) :
    sys.closedLoopTrajectory π w η = sys.closedLoopTrajectoryFrom π 0 w η := by rfl
/-- Initial state $x_0 = 0$ of `LPNSystem.closedLoopTrajectory`. -/
@[simp, grind =] theorem closedLoopTrajectory_zero
    (π : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu))
    (w : ℕ → EuclideanSpace ℝ (Fin nx)) (η : ℕ → EuclideanSpace ℝ (Fin nu)) :
    sys.closedLoopTrajectory π w η 0 = 0 := by rfl
/-- One-step recursion of `LPNSystem.closedLoopTrajectory` at $t + 1$. -/
@[simp, grind =] theorem closedLoopTrajectory_succ
    (π : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu))
    (w : ℕ → EuclideanSpace ℝ (Fin nx)) (η : ℕ → EuclideanSpace ℝ (Fin nu)) (t : ℕ) :
    sys.closedLoopTrajectory π w η (t + 1) =
      sys.step (sys.closedLoopTrajectory π w η t)
        (π (sys.closedLoopTrajectory π w η t) + η t) (w t) := by rfl
/-- Under $\pi \equiv 0$, `closedLoopTrajectory` reduces to `openLoopTrajectory`. -/
@[simp] theorem closedLoopTrajectory_zero_policy (w : ℕ → EuclideanSpace ℝ (Fin nx))
    (η : ℕ → EuclideanSpace ℝ (Fin nu)) :
    sys.closedLoopTrajectory 0 w η = sys.openLoopTrajectory w η := by
  rw [closedLoopTrajectory_def, closedLoopTrajectoryFrom_zero_policy, openLoopTrajectory_def]

/-- Closed-loop control input sequence $u_t = \pi(x_t) + \eta_t$ along `closedLoopTrajectory`. -/
def closedLoopInput (π : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu))
    (w : ℕ → EuclideanSpace ℝ (Fin nx)) (η : ℕ → EuclideanSpace ℝ (Fin nu)) (t : ℕ) :
    EuclideanSpace ℝ (Fin nu) := π (sys.closedLoopTrajectory π w η t) + η t
/-- Unapplied definitional unfolding of `LPNSystem.closedLoopInput`. -/
theorem closedLoopInput_def (π : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu))
    (w : ℕ → EuclideanSpace ℝ (Fin nx)) (η : ℕ → EuclideanSpace ℝ (Fin nu)) :
    sys.closedLoopInput π w η = fun t ↦ π (sys.closedLoopTrajectory π w η t) + η t := by rfl
/-- Evaluation of `LPNSystem.closedLoopInput` at time `t`. -/
@[simp, grind =] theorem closedLoopInput_apply
    (π : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu))
    (w : ℕ → EuclideanSpace ℝ (Fin nx)) (η : ℕ → EuclideanSpace ℝ (Fin nu)) (t : ℕ) :
    sys.closedLoopInput π w η t = π (sys.closedLoopTrajectory π w η t) + η t := by rfl
/-- Initial closed-loop control input $u_0 = \pi(0) + \eta_0$. -/
theorem closedLoopInput_zero (π : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu))
    (w : ℕ → EuclideanSpace ℝ (Fin nx)) (η : ℕ → EuclideanSpace ℝ (Fin nu)) :
    sys.closedLoopInput π w η 0 = π 0 + η 0 := by rfl

/-- Closed-loop state-action pair $z_t = (x_t, \pi(x_t) + \eta_t)$ on `closedLoopTrajectory`. -/
def closedLoopStateAction (π : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu))
    (w : ℕ → EuclideanSpace ℝ (Fin nx)) (η : ℕ → EuclideanSpace ℝ (Fin nu)) (t : ℕ) :
    EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) :=
  (sys.closedLoopTrajectory π w η t, sys.closedLoopInput π w η t)
/-- Unapplied definitional unfolding of `LPNSystem.closedLoopStateAction`. -/
theorem closedLoopStateAction_def (π : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu))
    (w : ℕ → EuclideanSpace ℝ (Fin nx)) (η : ℕ → EuclideanSpace ℝ (Fin nu)) :
    sys.closedLoopStateAction π w η =
      fun t ↦ (sys.closedLoopTrajectory π w η t, sys.closedLoopInput π w η t) := by rfl
/-- Evaluation of `LPNSystem.closedLoopStateAction` at time `t`. -/
@[simp, grind =] theorem closedLoopStateAction_apply
    (π : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu))
    (w : ℕ → EuclideanSpace ℝ (Fin nx)) (η : ℕ → EuclideanSpace ℝ (Fin nu)) (t : ℕ) :
    sys.closedLoopStateAction π w η t =
      (sys.closedLoopTrajectory π w η t, π (sys.closedLoopTrajectory π w η t) + η t) := by rfl
/-- Initial closed-loop state-action pair $z_0 = (0, \pi(0) + \eta_0)$. -/
theorem closedLoopStateAction_zero
    (π : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu))
    (w : ℕ → EuclideanSpace ℝ (Fin nx)) (η : ℕ → EuclideanSpace ℝ (Fin nu)) :
    sys.closedLoopStateAction π w η 0 = (0, π 0 + η 0) := by rfl

/-- Closed-loop trajectory equals `trajectory` driven by `closedLoopInput`. -/
theorem closedLoopTrajectory_eq_trajectory
    (π : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu))
    (w : ℕ → EuclideanSpace ℝ (Fin nx)) (η : ℕ → EuclideanSpace ℝ (Fin nu)) :
    sys.closedLoopTrajectory π w η = sys.trajectory 0 (sys.closedLoopInput π w η) w := by
  funext t; induction t with
  | zero => simp
  | succ t ih => simp [closedLoopTrajectory_succ, trajectory_succ, closedLoopInput_apply, ← ih]

end LPNSystem

/-! ### 2. Ordinary Least-Squares Estimator (LSE) -/

section LeastSquares

variable {nx nu nφ : ℕ}

/-- Design matrix $\Phi_T \in \mathbb{R}^{T \times n_\phi}$ with rows $\phi(z_t)^\intercal$. -/
def lpnDesignMatrix
    (φ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nφ))
    (z : ℕ → EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) (T : ℕ) :
    Matrix (Fin T) (Fin nφ) ℝ := Matrix.of fun (t : Fin T) j ↦ (φ (z t)).ofLp j

/-- Definitional unfolding of `lpnDesignMatrix`. -/
theorem lpnDesignMatrix_def
    (φ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nφ))
    (z : ℕ → EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) (T : ℕ) :
    lpnDesignMatrix φ z T = Matrix.of fun (t : Fin T) j ↦ (φ (z t)).ofLp j := by rfl

/-- Entrywise evaluation of `lpnDesignMatrix`. -/
@[simp, grind =] theorem lpnDesignMatrix_apply
    (φ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nφ))
    (z : ℕ → EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) (T : ℕ)
    (t : Fin T) (j : Fin nφ) : lpnDesignMatrix φ z T t j = (φ (z t)).ofLp j := by rfl

/-- Response matrix $X_+ \in \mathbb{R}^{T \times n_x}$ with rows $x_{t+1}^\intercal$. -/
def lpnResponseMatrix (x : ℕ → EuclideanSpace ℝ (Fin nx)) (T : ℕ) : Matrix (Fin T) (Fin nx) ℝ :=
  Matrix.of fun (t : Fin T) i ↦ (x (t + 1)).ofLp i

/-- Definitional unfolding of `lpnResponseMatrix`. -/
theorem lpnResponseMatrix_def (x : ℕ → EuclideanSpace ℝ (Fin nx)) (T : ℕ) :
    lpnResponseMatrix x T = Matrix.of fun (t : Fin T) i ↦ (x (t + 1)).ofLp i := by rfl

/-- Entrywise evaluation of `lpnResponseMatrix`. -/
@[simp, grind =] theorem lpnResponseMatrix_apply (x : ℕ → EuclideanSpace ℝ (Fin nx)) (T : ℕ)
    (t : Fin T) (i : Fin nx) : lpnResponseMatrix x T t i = (x (t + 1)).ofLp i := by rfl

/-- A parameter matrix $\hat{\Theta} \in \mathbb{R}^{n_x \times n_\phi}$ is a least-squares
estimator over horizon $T$ if $\hat{\Theta}^\intercal$ minimizes $\|\Phi_T M - X_+\|_F$. -/
def IsLPNLeastSquaresEstimator
    (φ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nφ))
    (z : ℕ → EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu))
    (x : ℕ → EuclideanSpace ℝ (Fin nx)) (T : ℕ) (Θ_hat : Matrix (Fin nx) (Fin nφ) ℝ) : Prop :=
  (lpnDesignMatrix φ z T).IsMatrixLeastSquaresSol (lpnResponseMatrix x T) Θ_hatᵀ

/-- Definitional unfolding of `IsLPNLeastSquaresEstimator`. -/
theorem isLPNLeastSquaresEstimator_def
    (φ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nφ))
    (z : ℕ → EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu))
    (x : ℕ → EuclideanSpace ℝ (Fin nx)) (T : ℕ) (Θ_hat : Matrix (Fin nx) (Fin nφ) ℝ) :
    IsLPNLeastSquaresEstimator φ z x T Θ_hat ↔
      (lpnDesignMatrix φ z T).IsMatrixLeastSquaresSol (lpnResponseMatrix x T) Θ_hatᵀ := by rfl

/-- Simplification characterization of `IsLPNLeastSquaresEstimator`. -/
@[simp, grind =] theorem isLPNLeastSquaresEstimator_iff
    {φ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nφ)}
    {z : ℕ → EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)}
    {x : ℕ → EuclideanSpace ℝ (Fin nx)} {T : ℕ} {Θ_hat : Matrix (Fin nx) (Fin nφ) ℝ} :
    IsLPNLeastSquaresEstimator φ z x T Θ_hat ↔
      (lpnDesignMatrix φ z T).IsMatrixLeastSquaresSol (lpnResponseMatrix x T) Θ_hatᵀ := by rfl

/-- Squared Frobenius residual identity connecting `lpnDesignMatrix * Θᵀ - lpnResponseMatrix` to
$\sum_{t=0}^{T-1} \|x_{t+1} - \Theta \phi(z_t)\|_2^2$. -/
theorem frobenius_norm_sq_lpnDesignMatrix_mul_sub
    (φ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nφ))
    (z : ℕ → EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu))
    (x : ℕ → EuclideanSpace ℝ (Fin nx)) (T : ℕ) (Θ : Matrix (Fin nx) (Fin nφ) ℝ) :
    ‖lpnDesignMatrix φ z T * Θᵀ - lpnResponseMatrix x T‖ ^ 2 =
      ∑ t ∈ Finset.range T, ‖x (t + 1) - Θ.toEuclideanLin (φ (z t))‖ ^ 2 := by
  have hnorm : ∀ A : Matrix (Fin T) (Fin nx) ℝ,
      ‖A‖ ^ 2 = ∑ t : Fin T, ∑ i : Fin nx, (A t i) ^ 2 := fun A ↦ by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; simp_rw [sq]
  rw [hnorm, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hentry : (lpnDesignMatrix φ z T * Θᵀ - lpnResponseMatrix x T) t i =
      -((x (t + 1) - Θ.toEuclideanLin (φ (z t))).ofLp i) := by
    have hmul : (Θ.toEuclideanLin (φ (z t))).ofLp i =
        ∑ j : Fin nφ, (φ (z t)).ofLp j * Θ i j := by
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]; simp only [Matrix.mulVec, dotProduct]
      exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    simp only [Matrix.sub_apply, Matrix.mul_apply, lpnDesignMatrix_apply, Matrix.transpose_apply,
      lpnResponseMatrix_apply, WithLp.ofLp_sub, Pi.sub_apply, hmul]; ring
  rw [hentry, Real.norm_eq_abs, sq_abs, neg_sq]

/-- Equivalence between `IsLPNLeastSquaresEstimator` and minimizing the finite-sample sum of
squared Euclidean residuals $\sum_{t=0}^{T-1} \|x_{t+1} - \Theta \phi(z_t)\|_2^2$. -/
theorem isLPNLeastSquaresEstimator_iff_sum_norm_sq_le
    {φ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nφ)}
    {z : ℕ → EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)}
    {x : ℕ → EuclideanSpace ℝ (Fin nx)} {T : ℕ} {Θ_hat : Matrix (Fin nx) (Fin nφ) ℝ} :
    IsLPNLeastSquaresEstimator φ z x T Θ_hat ↔ ∀ Θ : Matrix (Fin nx) (Fin nφ) ℝ,
      ∑ t ∈ Finset.range T, ‖x (t + 1) - Θ_hat.toEuclideanLin (φ (z t))‖ ^ 2 ≤
        ∑ t ∈ Finset.range T, ‖x (t + 1) - Θ.toEuclideanLin (φ (z t))‖ ^ 2 := by
  rw [isLPNLeastSquaresEstimator_iff, Matrix.isMatrixLeastSquaresSol_iff]
  refine ⟨fun h Θ ↦ ?_, fun h N ↦ ?_⟩
  · rw [← frobenius_norm_sq_lpnDesignMatrix_mul_sub, ← frobenius_norm_sq_lpnDesignMatrix_mul_sub]
    exact pow_le_pow_left₀ (norm_nonneg _) (h Θᵀ) 2
  · have hsq := h Nᵀ
    rw [← frobenius_norm_sq_lpnDesignMatrix_mul_sub,
      ← frobenius_norm_sq_lpnDesignMatrix_mul_sub, Matrix.transpose_transpose] at hsq
    nlinarith [norm_nonneg (lpnDesignMatrix φ z T * Θ_hatᵀ - lpnResponseMatrix x T),
      norm_nonneg (lpnDesignMatrix φ z T * N - lpnResponseMatrix x T)]

/-- Minimum-norm Moore–Penrose least-squares estimator
$\hat{\Theta}_T = (\Phi_T^\dagger X_+)^\intercal \in \mathbb{R}^{n_x \times n_\phi}$. -/
def lpnMinNormLSE
    (φ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nφ))
    (z : ℕ → EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu))
    (x : ℕ → EuclideanSpace ℝ (Fin nx)) (T : ℕ) : Matrix (Fin nx) (Fin nφ) ℝ :=
  ((lpnDesignMatrix φ z T).pinv * lpnResponseMatrix x T)ᵀ

/-- Definitional unfolding of `lpnMinNormLSE`. -/
theorem lpnMinNormLSE_def
    (φ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nφ))
    (z : ℕ → EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu))
    (x : ℕ → EuclideanSpace ℝ (Fin nx)) (T : ℕ) :
    lpnMinNormLSE φ z x T = ((lpnDesignMatrix φ z T).pinv * lpnResponseMatrix x T)ᵀ := by rfl

/-- Transpose of `lpnMinNormLSE`. -/
@[simp, grind =] theorem lpnMinNormLSE_transpose
    (φ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nφ))
    (z : ℕ → EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu))
    (x : ℕ → EuclideanSpace ℝ (Fin nx)) (T : ℕ) :
    (lpnMinNormLSE φ z x T)ᵀ = (lpnDesignMatrix φ z T).pinv * lpnResponseMatrix x T := by
  simp [lpnMinNormLSE_def]

/-- The Moore–Penrose estimator `lpnMinNormLSE` always satisfies `IsLPNLeastSquaresEstimator`. -/
theorem isLPNLeastSquaresEstimator_lpnMinNormLSE
    (φ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nφ))
    (z : ℕ → EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu))
    (x : ℕ → EuclideanSpace ℝ (Fin nx)) (T : ℕ) :
    IsLPNLeastSquaresEstimator φ z x T (lpnMinNormLSE φ z x T) := by
  rw [isLPNLeastSquaresEstimator_iff, lpnMinNormLSE_transpose]
  exact Matrix.isMatrixLeastSquaresSol_pinv_mul _ _

end LeastSquares

/-! ### 3. Real-Analytic Maps and Real-Analytic Feature Condition -/

section RealAnalytic

/-- A map $f : E \to F$ between real normed spaces is globally real-analytic if it is represented
by a convergent formal multilinear power series in a neighborhood of every point $x \in E$. -/
def IsRealAnalyticMap {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) : Prop := AnalyticOnNhd ℝ f Set.univ

/-- Definitional unfolding of `IsRealAnalyticMap`. -/
theorem isRealAnalyticMap_def {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) :
    IsRealAnalyticMap f ↔ AnalyticOnNhd ℝ f Set.univ := by rfl

/-- Simplification characterization of `IsRealAnalyticMap`. -/
@[simp, grind =] theorem isRealAnalyticMap_iff {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} :
    IsRealAnalyticMap f ↔ AnalyticOnNhd ℝ f Set.univ := by rfl

/-- Pointwise power-series characterization of `IsRealAnalyticMap`. -/
theorem isRealAnalyticMap_iff_forall_hasFPowerSeriesAt {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} :
    IsRealAnalyticMap f ↔
      ∀ x : E, ∃ p : FormalMultilinearSeries ℝ E F, HasFPowerSeriesAt f p x := by
  simp [isRealAnalyticMap_iff, AnalyticOnNhd, AnalyticAt]

/-- Real-analytic feature condition: every scalar feature component $\phi_i(x, u)$ for
$1 \le i \le n_\phi$ is real-analytic on $\mathbb{R}^{n_x} \times \mathbb{R}^{n_u}$. -/
def HasRealAnalyticFeatures {nx nu nφ : ℕ}
    (φ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nφ)) :
    Prop := ∀ i : Fin nφ, AnalyticOnNhd ℝ (fun z ↦ (φ z).ofLp i) Set.univ

/-- Definitional unfolding of `HasRealAnalyticFeatures`. -/
theorem hasRealAnalyticFeatures_def {nx nu nφ : ℕ}
    (φ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nφ)) :
    HasRealAnalyticFeatures φ ↔
      ∀ i : Fin nφ, AnalyticOnNhd ℝ (fun z ↦ (φ z).ofLp i) Set.univ := by rfl

/-- Simplification characterization of `HasRealAnalyticFeatures`. -/
@[simp, grind =] theorem hasRealAnalyticFeatures_iff {nx nu nφ : ℕ}
    {φ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nφ)} :
    HasRealAnalyticFeatures φ ↔
      ∀ i : Fin nφ, AnalyticOnNhd ℝ (fun z ↦ (φ z).ofLp i) Set.univ := by rfl

/-- Componentwise real-analyticity of $\phi_1, \dots, \phi_{n_\phi}$ is equivalent to global
real-analyticity of the vector-valued feature map $\phi$. -/
theorem hasRealAnalyticFeatures_iff_analyticOnNhd {nx nu nφ : ℕ}
    {φ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nφ)} :
    HasRealAnalyticFeatures φ ↔ AnalyticOnNhd ℝ φ Set.univ := by
  constructor
  · intro h x _
    have hsum : φ = fun z ↦ ∑ i : Fin nφ,
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ)))
          ((φ z).ofLp i) := by ext z i; simp [EuclideanSpace.single, Pi.single_apply]
    rw [hsum]
    have hterm : ∀ i : Fin nφ, AnalyticAt ℝ
        (fun z ↦ ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ)))
          ((φ z).ofLp i)) x := fun i ↦
      (((ContinuousLinearMap.id ℝ ℝ).smulRight
        (EuclideanSpace.single i (1 : ℝ))).analyticAt _).comp (h i x trivial)
    induction (Finset.univ : Finset (Fin nφ)) using Finset.cons_induction with
    | empty => simpa using analyticAt_const (𝕜 := ℝ) (v := (0 : EuclideanSpace ℝ (Fin nφ)))
    | cons a s _ ih => simp_rw [Finset.sum_cons]; exact (hterm a).add ih
  · intro h i x _; exact ((EuclideanSpace.proj i).analyticAt (φ x)).comp (h x trivial)

/-- Equivalence between `HasRealAnalyticFeatures φ` and `IsRealAnalyticMap φ`. -/
theorem hasRealAnalyticFeatures_iff_isRealAnalyticMap {nx nu nφ : ℕ}
    {φ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nφ)} :
    HasRealAnalyticFeatures φ ↔ IsRealAnalyticMap φ := by
  rw [hasRealAnalyticFeatures_iff_analyticOnNhd, isRealAnalyticMap_iff]

/-- Vector-valued `AnalyticOnNhd` extracted from `HasRealAnalyticFeatures`. -/
theorem HasRealAnalyticFeatures.analyticOnNhd {nx nu nφ : ℕ}
    {φ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nφ)}
    (h : HasRealAnalyticFeatures φ) : AnalyticOnNhd ℝ φ Set.univ :=
  hasRealAnalyticFeatures_iff_analyticOnNhd.mp h

/-- Any feature map satisfying `HasRealAnalyticFeatures` is continuous. -/
theorem HasRealAnalyticFeatures.continuous {nx nu nφ : ℕ}
    {φ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nφ)}
    (h : HasRealAnalyticFeatures φ) : Continuous φ :=
  continuousOn_univ.mp h.analyticOnNhd.continuousOn

/-- Any feature map satisfying `HasRealAnalyticFeatures` is Borel-measurable. -/
theorem HasRealAnalyticFeatures.measurable {nx nu nφ : ℕ}
    {φ : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) → EuclideanSpace ℝ (Fin nφ)}
    (h : HasRealAnalyticFeatures φ) : Measurable φ := h.continuous.measurable

end RealAnalytic

/-! ### 4. Semi-Continuous Distributions and Noise Assumptions -/

section NoiseAssumptions

/-- For a probability measure $\mu$ on $\mathbb{R}^n$, semi-continuity with respect to Lebesgue
measure is equivalent to $\mu(E) < 1$ for every measurable Lebesgue-null set $E$. -/
theorem isSemiContinuous_euclidean_iff_lt_one {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] :
    μ.IsSemiContinuous (volume : Measure (EuclideanSpace ℝ (Fin n))) ↔
      ∀ E : Set (EuclideanSpace ℝ (Fin n)), MeasurableSet E → volume E = 0 → μ E < 1 :=
  MeasureTheory.Measure.isSemiContinuous_iff_lt_one

/-- For a probability measure $\mu$ on $\mathbb{R}^n$, semi-continuity with respect to Lebesgue
measure is equivalent to $\mu(E) < 1$ for every set $E$ of outer Lebesgue measure zero. -/
theorem isSemiContinuous_euclidean_iff_forall_null_lt_one {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [IsProbabilityMeasure μ] :
    μ.IsSemiContinuous (volume : Measure (EuclideanSpace ℝ (Fin n))) ↔
      ∀ E : Set (EuclideanSpace ℝ (Fin n)), volume E = 0 → μ E < 1 := by
  rw [isSemiContinuous_euclidean_iff_lt_one]
  refine ⟨fun h E hE ↦ ?_, fun h E _ hE ↦ h E hE⟩
  obtain ⟨S, hES, hSm, hS0⟩ := exists_measurable_superset_of_null hE
  exact (measure_mono hES).trans_lt (h S hSm hS0)

/-- Standing stochastic assumptions on the process noise $\{w_t\}_{t \ge 0}$ and exploration
perturbations $\{\eta_t\}_{t \ge 0}$: mutual independence, i.i.d. zero-mean sub-Gaussian laws with
covariance lower bounds $\sigma_w^2 I_{n_x} \succ 0$ and $\sigma_\eta^2 I_{n_u} \succ 0$,
almost-sure $\ell^\infty$ bounds $w_{\max}, \eta_{\max}$, and semi-continuous marginal laws. -/
def SatisfiesNoiseAssumptions {Ω : Type*} [MeasurableSpace Ω] {nx nu : ℕ}
    (μ : Measure Ω) (w : ℕ → Ω → EuclideanSpace ℝ (Fin nx))
    (η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)) (σ_w σ_η κ_w κ_η w_max η_max : ℝ) : Prop :=
  ((∀ t, Measurable (w t)) ∧ (∀ t, Measurable (η t))) ∧
  (ProbabilityTheory.iIndepFun w μ ∧ (∀ t, ProbabilityTheory.IdentDistrib (w t) (w 0) μ μ)) ∧
  (ProbabilityTheory.iIndepFun η μ ∧ (∀ t, ProbabilityTheory.IdentDistrib (η t) (η 0) μ μ)) ∧
  ProbabilityTheory.IndepFun (fun ω (t : ℕ) ↦ w t ω) (fun ω (t : ℕ) ↦ η t ω) μ ∧
  (0 < σ_w ∧ 0 < σ_η ∧ 0 ≤ κ_w ∧ 0 ≤ κ_η) ∧
  ((∀ t, ∫ ω, w t ω ∂μ = 0) ∧ (∀ t, ∫ ω, η t ω ∂μ = 0)) ∧
  (∀ t, (σ_w ^ 2) • (1 : Matrix (Fin nx) (Fin nx) ℝ) ≤ TauCeti.covMatrix (μ.map (w t))) ∧
  (∀ t, (σ_η ^ 2) • (1 : Matrix (Fin nu) (Fin nu) ℝ) ≤ TauCeti.covMatrix (μ.map (η t))) ∧
  (∀ t (u : EuclideanSpace ℝ (Fin nx)), ‖u‖ = 1 →
    ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ ⟪u, w t ω⟫_ℝ) ⟨κ_w ^ 2, sq_nonneg κ_w⟩ μ) ∧
  (∀ t (v : EuclideanSpace ℝ (Fin nu)), ‖v‖ = 1 →
    ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ ⟪v, η t ω⟫_ℝ) ⟨κ_η ^ 2, sq_nonneg κ_η⟩ μ) ∧
  (0 ≤ w_max ∧ 0 ≤ η_max ∧
    (∀ t, ∀ᵐ ω ∂μ, ‖(w t ω).ofLp‖ ≤ w_max) ∧ (∀ t, ∀ᵐ ω ∂μ, ‖(η t ω).ofLp‖ ≤ η_max)) ∧
  ((∀ t, (μ.map (w t)).IsSemiContinuous volume) ∧ (∀ t, (μ.map (η t)).IsSemiContinuous volume))

/-- Definitional unfolding of `SatisfiesNoiseAssumptions`. -/
theorem satisfiesNoiseAssumptions_def {Ω : Type*} [MeasurableSpace Ω] {nx nu : ℕ}
    (μ : Measure Ω) (w : ℕ → Ω → EuclideanSpace ℝ (Fin nx))
    (η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)) (σ_w σ_η κ_w κ_η w_max η_max : ℝ) :
    SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max ↔
      ((∀ t, Measurable (w t)) ∧ (∀ t, Measurable (η t))) ∧
      (ProbabilityTheory.iIndepFun w μ ∧ (∀ t, ProbabilityTheory.IdentDistrib (w t) (w 0) μ μ)) ∧
      (ProbabilityTheory.iIndepFun η μ ∧ (∀ t, ProbabilityTheory.IdentDistrib (η t) (η 0) μ μ)) ∧
      ProbabilityTheory.IndepFun (fun ω (t : ℕ) ↦ w t ω) (fun ω (t : ℕ) ↦ η t ω) μ ∧
      (0 < σ_w ∧ 0 < σ_η ∧ 0 ≤ κ_w ∧ 0 ≤ κ_η) ∧
      ((∀ t, ∫ ω, w t ω ∂μ = 0) ∧ (∀ t, ∫ ω, η t ω ∂μ = 0)) ∧
      (∀ t, (σ_w ^ 2) • (1 : Matrix (Fin nx) (Fin nx) ℝ) ≤ TauCeti.covMatrix (μ.map (w t))) ∧
      (∀ t, (σ_η ^ 2) • (1 : Matrix (Fin nu) (Fin nu) ℝ) ≤ TauCeti.covMatrix (μ.map (η t))) ∧
      (∀ t (u : EuclideanSpace ℝ (Fin nx)), ‖u‖ = 1 →
        ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ ⟪u, w t ω⟫_ℝ) ⟨κ_w ^ 2, sq_nonneg κ_w⟩ μ) ∧
      (∀ t (v : EuclideanSpace ℝ (Fin nu)), ‖v‖ = 1 →
        ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ ⟪v, η t ω⟫_ℝ) ⟨κ_η ^ 2, sq_nonneg κ_η⟩ μ) ∧
      (0 ≤ w_max ∧ 0 ≤ η_max ∧
        (∀ t, ∀ᵐ ω ∂μ, ‖(w t ω).ofLp‖ ≤ w_max) ∧ (∀ t, ∀ᵐ ω ∂μ, ‖(η t ω).ofLp‖ ≤ η_max)) ∧
      ((∀ t, (μ.map (w t)).IsSemiContinuous volume) ∧
        (∀ t, (μ.map (η t)).IsSemiContinuous volume)) := by rfl

/-- Simplification characterization of `SatisfiesNoiseAssumptions`. -/
@[simp, grind =] theorem satisfiesNoiseAssumptions_iff {Ω : Type*} [MeasurableSpace Ω] {nx nu : ℕ}
    {μ : Measure Ω} {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)}
    {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)} {σ_w σ_η κ_w κ_η w_max η_max : ℝ} :
    SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max ↔
      ((∀ t, Measurable (w t)) ∧ (∀ t, Measurable (η t))) ∧
      (ProbabilityTheory.iIndepFun w μ ∧ (∀ t, ProbabilityTheory.IdentDistrib (w t) (w 0) μ μ)) ∧
      (ProbabilityTheory.iIndepFun η μ ∧ (∀ t, ProbabilityTheory.IdentDistrib (η t) (η 0) μ μ)) ∧
      ProbabilityTheory.IndepFun (fun ω (t : ℕ) ↦ w t ω) (fun ω (t : ℕ) ↦ η t ω) μ ∧
      (0 < σ_w ∧ 0 < σ_η ∧ 0 ≤ κ_w ∧ 0 ≤ κ_η) ∧
      ((∀ t, ∫ ω, w t ω ∂μ = 0) ∧ (∀ t, ∫ ω, η t ω ∂μ = 0)) ∧
      (∀ t, (σ_w ^ 2) • (1 : Matrix (Fin nx) (Fin nx) ℝ) ≤ TauCeti.covMatrix (μ.map (w t))) ∧
      (∀ t, (σ_η ^ 2) • (1 : Matrix (Fin nu) (Fin nu) ℝ) ≤ TauCeti.covMatrix (μ.map (η t))) ∧
      (∀ t (u : EuclideanSpace ℝ (Fin nx)), ‖u‖ = 1 →
        ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ ⟪u, w t ω⟫_ℝ) ⟨κ_w ^ 2, sq_nonneg κ_w⟩ μ) ∧
      (∀ t (v : EuclideanSpace ℝ (Fin nu)), ‖v‖ = 1 →
        ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ ⟪v, η t ω⟫_ℝ) ⟨κ_η ^ 2, sq_nonneg κ_η⟩ μ) ∧
      (0 ≤ w_max ∧ 0 ≤ η_max ∧
        (∀ t, ∀ᵐ ω ∂μ, ‖(w t ω).ofLp‖ ≤ w_max) ∧ (∀ t, ∀ᵐ ω ∂μ, ‖(η t ω).ofLp‖ ≤ η_max)) ∧
      ((∀ t, (μ.map (w t)).IsSemiContinuous volume) ∧
        (∀ t, (μ.map (η t)).IsSemiContinuous volume)) := by rfl

namespace SatisfiesNoiseAssumptions

variable {Ω : Type*} [MeasurableSpace Ω] {nx nu : ℕ}
  {μ : Measure Ω} {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)}
  {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)} {σ_w σ_η κ_w κ_η w_max η_max : ℝ}

/-- Measurability of $w_t$. -/
theorem measurable_w (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) (t : ℕ) :
    Measurable (w t) := (satisfiesNoiseAssumptions_iff.mp h).1.1 t
/-- Measurability of $\eta_t$. -/
theorem measurable_η (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) (t : ℕ) :
    Measurable (η t) := (satisfiesNoiseAssumptions_iff.mp h).1.2 t
/-- Mutual independence of $\{w_t\}_{t \ge 0}$. -/
theorem iIndepFun_w (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) :
    ProbabilityTheory.iIndepFun w μ := (satisfiesNoiseAssumptions_iff.mp h).2.1.1
/-- Identical distribution of $w_t$ and $w_0$. -/
theorem identDistrib_w (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) (t : ℕ) :
    ProbabilityTheory.IdentDistrib (w t) (w 0) μ μ := (satisfiesNoiseAssumptions_iff.mp h).2.1.2 t
/-- Mutual independence of $\{\eta_t\}_{t \ge 0}$. -/
theorem iIndepFun_η (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) :
    ProbabilityTheory.iIndepFun η μ := (satisfiesNoiseAssumptions_iff.mp h).2.2.1.1
/-- Identical distribution of $\eta_t$ and $\eta_0$. -/
theorem identDistrib_η (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) (t : ℕ) :
    ProbabilityTheory.IdentDistrib (η t) (η 0) μ μ :=
  (satisfiesNoiseAssumptions_iff.mp h).2.2.1.2 t
/-- Independence between the full processes $\{w_t\}_{t \ge 0}$ and $\{\eta_t\}_{t \ge 0}$. -/
theorem indepFun_w_η (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) :
    ProbabilityTheory.IndepFun (fun ω (t : ℕ) ↦ w t ω) (fun ω (t : ℕ) ↦ η t ω) μ :=
  (satisfiesNoiseAssumptions_iff.mp h).2.2.2.1
/-- Strict positivity $\sigma_w > 0$. -/
theorem σ_w_pos (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) : 0 < σ_w :=
  (satisfiesNoiseAssumptions_iff.mp h).2.2.2.2.1.1
/-- Strict positivity $\sigma_\eta > 0$. -/
theorem σ_η_pos (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) : 0 < σ_η :=
  (satisfiesNoiseAssumptions_iff.mp h).2.2.2.2.1.2.1
/-- Nonnegativity $\kappa_w \ge 0$. -/
theorem κ_w_nonneg (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) : 0 ≤ κ_w :=
  (satisfiesNoiseAssumptions_iff.mp h).2.2.2.2.1.2.2.1
/-- Nonnegativity $\kappa_\eta \ge 0$. -/
theorem κ_η_nonneg (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) : 0 ≤ κ_η :=
  (satisfiesNoiseAssumptions_iff.mp h).2.2.2.2.1.2.2.2
/-- Zero mean $\mathbb{E}[w_t] = 0$. -/
theorem integral_w_eq_zero (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (t : ℕ) : ∫ ω, w t ω ∂μ = 0 := (satisfiesNoiseAssumptions_iff.mp h).2.2.2.2.2.1.1 t
/-- Zero mean $\mathbb{E}[\eta_t] = 0$. -/
theorem integral_η_eq_zero (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (t : ℕ) : ∫ ω, η t ω ∂μ = 0 := (satisfiesNoiseAssumptions_iff.mp h).2.2.2.2.2.1.2 t
/-- Loewner lower bound $\mathrm{cov}(w_t) \succeq \sigma_w^2 I_{n_x}$. -/
theorem covMatrix_w_ge (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) (t : ℕ) :
    (σ_w ^ 2) • (1 : Matrix (Fin nx) (Fin nx) ℝ) ≤ TauCeti.covMatrix (μ.map (w t)) :=
  (satisfiesNoiseAssumptions_iff.mp h).2.2.2.2.2.2.1 t
/-- Loewner lower bound $\mathrm{cov}(\eta_t) \succeq \sigma_\eta^2 I_{n_u}$. -/
theorem covMatrix_η_ge (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) (t : ℕ) :
    (σ_η ^ 2) • (1 : Matrix (Fin nu) (Fin nu) ℝ) ≤ TauCeti.covMatrix (μ.map (η t)) :=
  (satisfiesNoiseAssumptions_iff.mp h).2.2.2.2.2.2.2.1 t
/-- Directional sub-Gaussian MGF bound for $w_t$ with proxy $\kappa_w$. -/
theorem hasSubgaussianMGF_w (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (t : ℕ) {u : EuclideanSpace ℝ (Fin nx)} (hu : ‖u‖ = 1) :
    ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ ⟪u, w t ω⟫_ℝ) ⟨κ_w ^ 2, sq_nonneg κ_w⟩ μ :=
  (satisfiesNoiseAssumptions_iff.mp h).2.2.2.2.2.2.2.2.1 t u hu
/-- Directional sub-Gaussian MGF bound for $\eta_t$ with proxy $\kappa_\eta$. -/
theorem hasSubgaussianMGF_η (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (t : ℕ) {v : EuclideanSpace ℝ (Fin nu)} (hv : ‖v‖ = 1) :
    ProbabilityTheory.HasSubgaussianMGF (fun ω ↦ ⟪v, η t ω⟫_ℝ) ⟨κ_η ^ 2, sq_nonneg κ_η⟩ μ :=
  (satisfiesNoiseAssumptions_iff.mp h).2.2.2.2.2.2.2.2.2.1 t v hv
/-- Nonnegativity $w_{\max} \ge 0$. -/
theorem w_max_nonneg (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) :
    0 ≤ w_max := (satisfiesNoiseAssumptions_iff.mp h).2.2.2.2.2.2.2.2.2.2.1.1
/-- Nonnegativity $\eta_{\max} \ge 0$. -/
theorem η_max_nonneg (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) :
    0 ≤ η_max := (satisfiesNoiseAssumptions_iff.mp h).2.2.2.2.2.2.2.2.2.2.1.2.1
/-- Almost-sure $\ell^\infty$ bound $\|w_t\|_\infty \le w_{\max}$. -/
theorem ae_norm_w_le (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) (t : ℕ) :
    ∀ᵐ ω ∂μ, ‖(w t ω).ofLp‖ ≤ w_max :=
  (satisfiesNoiseAssumptions_iff.mp h).2.2.2.2.2.2.2.2.2.2.1.2.2.1 t
/-- Almost-sure $\ell^\infty$ bound $\|\eta_t\|_\infty \le \eta_{\max}$. -/
theorem ae_norm_η_le (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) (t : ℕ) :
    ∀ᵐ ω ∂μ, ‖(η t ω).ofLp‖ ≤ η_max :=
  (satisfiesNoiseAssumptions_iff.mp h).2.2.2.2.2.2.2.2.2.2.1.2.2.2 t
/-- Semi-continuity of the law of $w_t$ with respect to Lebesgue measure. -/
theorem isSemiContinuous_w (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (t : ℕ) : (μ.map (w t)).IsSemiContinuous volume :=
  (satisfiesNoiseAssumptions_iff.mp h).2.2.2.2.2.2.2.2.2.2.2.1 t
/-- Semi-continuity of the law of $\eta_t$ with respect to Lebesgue measure. -/
theorem isSemiContinuous_η (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (t : ℕ) : (μ.map (η t)).IsSemiContinuous volume :=
  (satisfiesNoiseAssumptions_iff.mp h).2.2.2.2.2.2.2.2.2.2.2.2 t

/-- Any measure satisfying `SatisfiesNoiseAssumptions` is a probability measure. -/
theorem isProbabilityMeasure (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) :
    IsProbabilityMeasure μ := h.iIndepFun_w.isProbabilityMeasure

/-- Identical marginal law $\mu \circ w_t^{-1} = \mu \circ w_0^{-1}$. -/
theorem map_w_eq (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) (t : ℕ) :
    μ.map (w t) = μ.map (w 0) := (h.identDistrib_w t).map_eq

/-- Identical marginal law $\mu \circ \eta_t^{-1} = \mu \circ \eta_0^{-1}$. -/
theorem map_η_eq (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) (t : ℕ) :
    μ.map (η t) = μ.map (η 0) := (h.identDistrib_η t).map_eq

/-- Positive definiteness $\mathrm{cov}(w_t) \succ 0$ deduced from $\sigma_w > 0$. -/
theorem posDef_covMatrix_w (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (t : ℕ) : (TauCeti.covMatrix (μ.map (w t))).PosDef := by
  have hle := Matrix.le_iff.mp (h.covMatrix_w_ge t)
  have hpd : ((σ_w ^ 2) • (1 : Matrix (Fin nx) (Fin nx) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_pos h.σ_w_pos)
  have heq : TauCeti.covMatrix (μ.map (w t)) = (σ_w ^ 2) • (1 : Matrix (Fin nx) (Fin nx) ℝ) +
      (TauCeti.covMatrix (μ.map (w t)) - (σ_w ^ 2) • (1 : Matrix (Fin nx) (Fin nx) ℝ)) := by abel
  rw [heq]; exact hpd.add_posSemidef hle

/-- Positive definiteness $\mathrm{cov}(\eta_t) \succ 0$ deduced from $\sigma_\eta > 0$. -/
theorem posDef_covMatrix_η (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (t : ℕ) : (TauCeti.covMatrix (μ.map (η t))).PosDef := by
  have hle := Matrix.le_iff.mp (h.covMatrix_η_ge t)
  have hpd : ((σ_η ^ 2) • (1 : Matrix (Fin nu) (Fin nu) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_pos h.σ_η_pos)
  have heq : TauCeti.covMatrix (μ.map (η t)) = (σ_η ^ 2) • (1 : Matrix (Fin nu) (Fin nu) ℝ) +
      (TauCeti.covMatrix (μ.map (η t)) - (σ_η ^ 2) • (1 : Matrix (Fin nu) (Fin nu) ℝ)) := by abel
  rw [heq]; exact hpd.add_posSemidef hle

/-- Simultaneous all-time almost-sure $\ell^\infty$ bound on both $\{w_t\}_{t \ge 0}$ and
$\{\eta_t\}_{t \ge 0}$ via countable intersection over $t \in \mathbb{N}$. -/
theorem ae_forall_norm_le (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) :
    ∀ᵐ ω ∂μ, ∀ t : ℕ, ‖(w t ω).ofLp‖ ≤ w_max ∧ ‖(η t ω).ofLp‖ ≤ η_max :=
  ae_all_iff.mpr fun t ↦ (h.ae_norm_w_le t).and (h.ae_norm_η_le t)

end SatisfiesNoiseAssumptions

end NoiseAssumptions

/-! ### 5. Local Input-to-State Stability (LISS) and Closed-Loop Reduction -/

section StabilityAndClosedLoop

/-- State trajectory of a general discrete-time nonlinear system $x_{t+1} = f(x_t, d_t)$ starting
at `x₀` under disturbance sequence `d`. -/
def nonlinearTrajectory {nx nd : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nd) → EuclideanSpace ℝ (Fin nx))
    (x₀ : EuclideanSpace ℝ (Fin nx)) (d : ℕ → EuclideanSpace ℝ (Fin nd)) :
    ℕ → EuclideanSpace ℝ (Fin nx)
  | 0 => x₀
  | t + 1 => f (nonlinearTrajectory f x₀ d t) (d t)

/-- Initial value of `nonlinearTrajectory` at $t = 0$. -/
@[simp, grind =] theorem nonlinearTrajectory_zero {nx nd : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nd) → EuclideanSpace ℝ (Fin nx))
    (x₀ : EuclideanSpace ℝ (Fin nx)) (d : ℕ → EuclideanSpace ℝ (Fin nd)) :
    nonlinearTrajectory f x₀ d 0 = x₀ := by rfl

/-- One-step recursion of `nonlinearTrajectory` at $t + 1$. -/
@[simp, grind =] theorem nonlinearTrajectory_succ {nx nd : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nd) → EuclideanSpace ℝ (Fin nx))
    (x₀ : EuclideanSpace ℝ (Fin nx)) (d : ℕ → EuclideanSpace ℝ (Fin nd)) (t : ℕ) :
    nonlinearTrajectory f x₀ d (t + 1) = f (nonlinearTrajectory f x₀ d t) (d t) := by rfl

/-- Local input-to-state stability (LISS) of $x_{t+1} = f(x_t, d_t)$: there exist radii
$\rho_x, \rho_d > 0$ and comparison functions $\beta \in \mathcal{KL}$, $\gamma \in \mathcal{K}$
bounding $\|x_t\|_2 \le \beta(\|x_0\|_2, t) + \gamma(\sup_{s \ge 0} \|d_s\|_\infty)$ whenever
$\|x_0\|_2 \le \rho_x$ and $\|d_s\|_\infty \le \rho_d$ for all $s \ge 0$. -/
def IsLocallyISS {nx nd : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nd) → EuclideanSpace ℝ (Fin nx)) :
    Prop := ∃ (ρ_x ρ_d : ℝ) (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
  0 < ρ_x ∧ 0 < ρ_d ∧ ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
  ∀ (x₀ : EuclideanSpace ℝ (Fin nx)) (d : ℕ → EuclideanSpace ℝ (Fin nd)),
    ‖x₀‖ ≤ ρ_x → (∀ s : ℕ, ‖(d s).ofLp‖ ≤ ρ_d) →
    ∀ t : ℕ, ‖nonlinearTrajectory f x₀ d t‖ ≤ β ‖x₀‖ (t : ℝ) + γ (⨆ s : ℕ, ‖(d s).ofLp‖)

/-- Definitional unfolding of `IsLocallyISS`. -/
theorem isLocallyISS_def {nx nd : ℕ}
    (f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nd) → EuclideanSpace ℝ (Fin nx)) :
    IsLocallyISS f ↔ ∃ (ρ_x ρ_d : ℝ) (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
      0 < ρ_x ∧ 0 < ρ_d ∧ ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin nx)) (d : ℕ → EuclideanSpace ℝ (Fin nd)),
        ‖x₀‖ ≤ ρ_x → (∀ s : ℕ, ‖(d s).ofLp‖ ≤ ρ_d) →
        ∀ t : ℕ, ‖nonlinearTrajectory f x₀ d t‖ ≤
          β ‖x₀‖ (t : ℝ) + γ (⨆ s : ℕ, ‖(d s).ofLp‖) := by rfl

/-- Simplification characterization of `IsLocallyISS`. -/
@[simp, grind =] theorem isLocallyISS_iff {nx nd : ℕ}
    {f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nd) → EuclideanSpace ℝ (Fin nx)} :
    IsLocallyISS f ↔ ∃ (ρ_x ρ_d : ℝ) (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
      0 < ρ_x ∧ 0 < ρ_d ∧ ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin nx)) (d : ℕ → EuclideanSpace ℝ (Fin nd)),
        ‖x₀‖ ≤ ρ_x → (∀ s : ℕ, ‖(d s).ofLp‖ ≤ ρ_d) →
        ∀ t : ℕ, ‖nonlinearTrajectory f x₀ d t‖ ≤
          β ‖x₀‖ (t : ℝ) + γ (⨆ s : ℕ, ‖(d s).ofLp‖) := by rfl

/-- Any locally input-to-state stable system has an equilibrium at the origin: $f(0, 0) = 0$. -/
theorem IsLocallyISS.map_zero {nx nd : ℕ}
    {f : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nd) → EuclideanSpace ℝ (Fin nx)}
    (h : IsLocallyISS f) : f 0 0 = 0 := by
  obtain ⟨ρ_x, ρ_d, β, γ, hρ_x, hρ_d, hβ, hγ, hbound⟩ := isLocallyISS_iff.mp h
  have h1 := hbound 0 (fun _ ↦ 0) (by simp [hρ_x.le]) (fun _ ↦ by simp [hρ_d.le]) 1
  simpa only [nonlinearTrajectory_zero, nonlinearTrajectory_succ, norm_zero, Nat.cast_one,
    WithLp.ofLp_zero, ciSup_const, hβ.map_zero_left zero_le_one, hγ.map_zero, add_zero,
    norm_le_zero_iff] using h1

/-- Stacked disturbance vector $d = (\eta, w) \in \mathbb{R}^{n_u + n_x}$. -/
def combineDisturbance {nu nx : ℕ} (η : EuclideanSpace ℝ (Fin nu))
    (w : EuclideanSpace ℝ (Fin nx)) : EuclideanSpace ℝ (Fin (nu + nx)) :=
  WithLp.toLp 2 (Fin.append η.ofLp w.ofLp)

/-- Definitional unfolding of `combineDisturbance`. -/
theorem combineDisturbance_def {nu nx : ℕ} (η : EuclideanSpace ℝ (Fin nu))
    (w : EuclideanSpace ℝ (Fin nx)) :
    combineDisturbance η w = WithLp.toLp 2 (Fin.append η.ofLp w.ofLp) := by rfl

/-- Coordinatewise `ofLp` evaluation of `combineDisturbance`. -/
@[simp, grind =] theorem ofLp_combineDisturbance {nu nx : ℕ} (η : EuclideanSpace ℝ (Fin nu))
    (w : EuclideanSpace ℝ (Fin nx)) :
    (combineDisturbance η w).ofLp = Fin.append η.ofLp w.ofLp := by rfl

/-- Zero stacked disturbance `combineDisturbance 0 0 = 0`. -/
@[simp] theorem combineDisturbance_zero {nu nx : ℕ} :
    combineDisturbance (0 : EuclideanSpace ℝ (Fin nu)) (0 : EuclideanSpace ℝ (Fin nx)) = 0 := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

/-- First slice extracting $\eta \in \mathbb{R}^{n_u}$ from $d \in \mathbb{R}^{n_u + n_x}$. -/
def fstDisturbance {nu nx : ℕ} (d : EuclideanSpace ℝ (Fin (nu + nx))) :
    EuclideanSpace ℝ (Fin nu) := WithLp.toLp 2 (fun i : Fin nu ↦ d.ofLp (Fin.castAdd nx i))

/-- Second slice extracting $w \in \mathbb{R}^{n_x}$ from $d \in \mathbb{R}^{n_u + n_x}$. -/
def sndDisturbance {nu nx : ℕ} (d : EuclideanSpace ℝ (Fin (nu + nx))) :
    EuclideanSpace ℝ (Fin nx) := WithLp.toLp 2 (fun j : Fin nx ↦ d.ofLp (Fin.natAdd nu j))

/-- Definitional unfolding of `fstDisturbance`. -/
theorem fstDisturbance_def {nu nx : ℕ} (d : EuclideanSpace ℝ (Fin (nu + nx))) :
    fstDisturbance d = WithLp.toLp 2 (fun i : Fin nu ↦ d.ofLp (Fin.castAdd nx i)) := by rfl

/-- Definitional unfolding of `sndDisturbance`. -/
theorem sndDisturbance_def {nu nx : ℕ} (d : EuclideanSpace ℝ (Fin (nu + nx))) :
    sndDisturbance d = WithLp.toLp 2 (fun j : Fin nx ↦ d.ofLp (Fin.natAdd nu j)) := by rfl

/-- Coordinatewise `ofLp` evaluation of `fstDisturbance`. -/
@[simp, grind =] theorem ofLp_fstDisturbance {nu nx : ℕ} (d : EuclideanSpace ℝ (Fin (nu + nx)))
    (i : Fin nu) : (fstDisturbance d).ofLp i = d.ofLp (Fin.castAdd nx i) := by rfl

/-- Coordinatewise `ofLp` evaluation of `sndDisturbance`. -/
@[simp, grind =] theorem ofLp_sndDisturbance {nu nx : ℕ} (d : EuclideanSpace ℝ (Fin (nu + nx)))
    (j : Fin nx) : (sndDisturbance d).ofLp j = d.ofLp (Fin.natAdd nu j) := by rfl

/-- Left inverse `fstDisturbance (combineDisturbance η w) = η`. -/
@[simp] theorem fstDisturbance_combineDisturbance {nu nx : ℕ} (η : EuclideanSpace ℝ (Fin nu))
    (w : EuclideanSpace ℝ (Fin nx)) : fstDisturbance (combineDisturbance η w) = η := by
  ext i; simp
/-- Left inverse `sndDisturbance (combineDisturbance η w) = w`. -/
@[simp] theorem sndDisturbance_combineDisturbance {nu nx : ℕ} (η : EuclideanSpace ℝ (Fin nu))
    (w : EuclideanSpace ℝ (Fin nx)) : sndDisturbance (combineDisturbance η w) = w := by
  ext j; simp
/-- Right inverse `combineDisturbance (fstDisturbance d) (sndDisturbance d) = d`. -/
@[simp] theorem combineDisturbance_fst_snd {nu nx : ℕ} (d : EuclideanSpace ℝ (Fin (nu + nx))) :
    combineDisturbance (fstDisturbance d) (sndDisturbance d) = d := by
  ext k; refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

/-- Exact $\ell^\infty$ norm identity
$\|(\eta, w)\|_\infty = \max(\|\eta\|_\infty, \|w\|_\infty)$. -/
theorem norm_ofLp_combineDisturbance {nu nx : ℕ}
    (η : EuclideanSpace ℝ (Fin nu)) (w : EuclideanSpace ℝ (Fin nx)) :
    ‖(combineDisturbance η w).ofLp‖ = max ‖η.ofLp‖ ‖w.ofLp‖ := by
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]; intro k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · simpa using (norm_le_pi_norm η.ofLp i).trans (le_max_left _ _)
    · simpa using (norm_le_pi_norm w.ofLp j).trans (le_max_right _ _)
  · refine max_le ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_)
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ ?_)
    · simpa using norm_le_pi_norm (combineDisturbance η w).ofLp (Fin.castAdd nx i)
    · simpa using norm_le_pi_norm (combineDisturbance η w).ofLp (Fin.natAdd nu j)

/-- Upper bound $\|(\eta, w)\|_\infty \le \max(\|\eta\|_\infty, \|w\|_\infty)$ on disturbances. -/
theorem norm_ofLp_combineDisturbance_le {nu nx : ℕ}
    (η : EuclideanSpace ℝ (Fin nu)) (w : EuclideanSpace ℝ (Fin nx)) :
    ‖(combineDisturbance η w).ofLp‖ ≤ max ‖η.ofLp‖ ‖w.ofLp‖ :=
  (norm_ofLp_combineDisturbance η w).le

/-- Open-loop disturbance-driven dynamics map $f(x, (\eta, w)) = \Theta_* \phi(x, \eta) + w$. -/
def LPNSystem.openLoopDynamics {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    (x : EuclideanSpace ℝ (Fin nx)) (d : EuclideanSpace ℝ (Fin (nu + nx))) :
    EuclideanSpace ℝ (Fin nx) := sys.step x (fstDisturbance d) (sndDisturbance d)
/-- Definitional unfolding of `LPNSystem.openLoopDynamics`. -/
theorem LPNSystem.openLoopDynamics_def {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ) :
    sys.openLoopDynamics = fun x d ↦ sys.step x (fstDisturbance d) (sndDisturbance d) := by rfl
/-- Evaluation of `LPNSystem.openLoopDynamics` at `(x, d)`. -/
@[simp, grind =] theorem LPNSystem.openLoopDynamics_apply {nx nu nφ : ℕ}
    (sys : LPNSystem nx nu nφ) (x : EuclideanSpace ℝ (Fin nx))
    (d : EuclideanSpace ℝ (Fin (nu + nx))) :
    sys.openLoopDynamics x d = sys.step x (fstDisturbance d) (sndDisturbance d) := by rfl

/-- Trajectory of `LPNSystem.openLoopDynamics` under stacked disturbances coincides with
`LPNSystem.trajectory`. -/
theorem LPNSystem.nonlinearTrajectory_openLoopDynamics {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    (x₀ : EuclideanSpace ℝ (Fin nx))
    (η : ℕ → EuclideanSpace ℝ (Fin nu)) (w : ℕ → EuclideanSpace ℝ (Fin nx)) :
    nonlinearTrajectory sys.openLoopDynamics x₀ (fun s ↦ combineDisturbance (η s) (w s)) =
      sys.trajectory x₀ η w := by
  funext t; induction t with | zero => simp | succ t ih => simp [ih]

/-- Open-loop local input-to-state stability of an LPN system under $u_t = \eta_t$ with combined
disturbance $d_t = (\eta_t, w_t)$ and radius $\rho_d \ge \max(\eta_{\max}, w_{\max})$. -/
def SatisfiesOpenLoopLISS {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ) (η_max w_max : ℝ) : Prop :=
  ∃ (ρ_x ρ_d : ℝ) (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
    0 < ρ_x ∧ 0 < ρ_d ∧ max η_max w_max ≤ ρ_d ∧ ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
    ∀ (x₀ : EuclideanSpace ℝ (Fin nx))
      (η : ℕ → EuclideanSpace ℝ (Fin nu)) (w : ℕ → EuclideanSpace ℝ (Fin nx)),
      ‖x₀‖ ≤ ρ_x → (∀ s : ℕ, ‖(combineDisturbance (η s) (w s)).ofLp‖ ≤ ρ_d) →
      ∀ t : ℕ, ‖sys.trajectory x₀ η w t‖ ≤
        β ‖x₀‖ (t : ℝ) + γ (⨆ s : ℕ, ‖(combineDisturbance (η s) (w s)).ofLp‖)

/-- Definitional unfolding of `SatisfiesOpenLoopLISS`. -/
theorem satisfiesOpenLoopLISS_def {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ) (η_max w_max : ℝ) :
    SatisfiesOpenLoopLISS sys η_max w_max ↔ ∃ (ρ_x ρ_d : ℝ) (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
      0 < ρ_x ∧ 0 < ρ_d ∧ max η_max w_max ≤ ρ_d ∧ ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin nx))
        (η : ℕ → EuclideanSpace ℝ (Fin nu)) (w : ℕ → EuclideanSpace ℝ (Fin nx)),
        ‖x₀‖ ≤ ρ_x → (∀ s : ℕ, ‖(combineDisturbance (η s) (w s)).ofLp‖ ≤ ρ_d) →
        ∀ t : ℕ, ‖sys.trajectory x₀ η w t‖ ≤
          β ‖x₀‖ (t : ℝ) + γ (⨆ s : ℕ, ‖(combineDisturbance (η s) (w s)).ofLp‖) := by rfl

/-- Simplification characterization of `SatisfiesOpenLoopLISS`. -/
@[simp, grind =] theorem satisfiesOpenLoopLISS_iff {nx nu nφ : ℕ}
    {sys : LPNSystem nx nu nφ} {η_max w_max : ℝ} :
    SatisfiesOpenLoopLISS sys η_max w_max ↔ ∃ (ρ_x ρ_d : ℝ) (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
      0 < ρ_x ∧ 0 < ρ_d ∧ max η_max w_max ≤ ρ_d ∧ ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
      ∀ (x₀ : EuclideanSpace ℝ (Fin nx))
        (η : ℕ → EuclideanSpace ℝ (Fin nu)) (w : ℕ → EuclideanSpace ℝ (Fin nx)),
        ‖x₀‖ ≤ ρ_x → (∀ s : ℕ, ‖(combineDisturbance (η s) (w s)).ofLp‖ ≤ ρ_d) →
        ∀ t : ℕ, ‖sys.trajectory x₀ η w t‖ ≤
          β ‖x₀‖ (t : ℝ) + γ (⨆ s : ℕ, ‖(combineDisturbance (η s) (w s)).ofLp‖) := by rfl

/-- `SatisfiesOpenLoopLISS` implies `IsLocallyISS` for `sys.openLoopDynamics`. -/
theorem SatisfiesOpenLoopLISS.isLocallyISS {nx nu nφ : ℕ}
    {sys : LPNSystem nx nu nφ} {η_max w_max : ℝ}
    (h : SatisfiesOpenLoopLISS sys η_max w_max) : IsLocallyISS sys.openLoopDynamics := by
  obtain ⟨ρ_x, ρ_d, β, γ, hρ_x, hρ_d, _, hβ, hγ, hbound⟩ := satisfiesOpenLoopLISS_iff.mp h
  refine isLocallyISS_iff.mpr ⟨ρ_x, ρ_d, β, γ, hρ_x, hρ_d, hβ, hγ, fun x₀ d hx₀ hd t ↦ ?_⟩
  have hd_eq : d = fun s ↦ combineDisturbance (fstDisturbance (d s)) (sndDisturbance (d s)) := by
    funext s; simp
  rw [hd_eq, sys.nonlinearTrajectory_openLoopDynamics]
  have hd' : ∀ s : ℕ,
      ‖(combineDisturbance (fstDisturbance (d s)) (sndDisturbance (d s))).ofLp‖ ≤ ρ_d := by
    simpa [← hd_eq] using hd
  simpa [← hd_eq] using hbound x₀ (fun s ↦ fstDisturbance (d s)) (fun s ↦ sndDisturbance (d s))
    hx₀ hd' t

/-- Uniform state norm bound $\|x_t\|_2 \le \gamma(\max(\eta_{\max}, w_{\max}))$ on
`openLoopTrajectory` if $\|\eta_s\|_\infty \le \eta_{\max}$ and $\|w_s\|_\infty \le w_{\max}$. -/
theorem SatisfiesOpenLoopLISS.exists_openLoopTrajectory_bound {nx nu nφ : ℕ}
    {sys : LPNSystem nx nu nφ} {η_max w_max : ℝ} (h : SatisfiesOpenLoopLISS sys η_max w_max) :
    ∃ γ : ℝ → ℝ, ODE.IsClassK γ ∧
      ∀ (w : ℕ → EuclideanSpace ℝ (Fin nx)) (η : ℕ → EuclideanSpace ℝ (Fin nu)),
        0 ≤ η_max → 0 ≤ w_max →
        (∀ s : ℕ, ‖(w s).ofLp‖ ≤ w_max) → (∀ s : ℕ, ‖(η s).ofLp‖ ≤ η_max) →
        ∀ t : ℕ, ‖sys.openLoopTrajectory w η t‖ ≤ γ (max η_max w_max) := by
  obtain ⟨ρ_x, ρ_d, β, γ, hρ_x, _, hmax_le, hβ, hγ, hbound⟩ := satisfiesOpenLoopLISS_iff.mp h
  refine ⟨γ, hγ, fun w η hη0 _ hw hη t ↦ ?_⟩
  have hd_max : ∀ s : ℕ, ‖(combineDisturbance (η s) (w s)).ofLp‖ ≤ max η_max w_max := fun s ↦ by
    rw [norm_ofLp_combineDisturbance]; exact max_le_max (hη s) (hw s)
  have hbdd : BddAbove (Set.range fun s : ℕ ↦ ‖(combineDisturbance (η s) (w s)).ofLp‖) :=
    ⟨max η_max w_max, by rintro _ ⟨s, rfl⟩; exact hd_max s⟩
  have hstep := hbound 0 η w (by simp [hρ_x.le]) (fun s ↦ (hd_max s).trans hmax_le) t
  simp only [norm_zero, hβ.map_zero_left (Nat.cast_nonneg t), zero_add,
    ← sys.openLoopTrajectory_def] at hstep
  exact hstep.trans (hγ.monotoneOn ((norm_nonneg _).trans (le_ciSup hbdd 0))
    (le_max_of_le_left hη0) (ciSup_le hd_max))

/-- Stabilizing real-analytic control policy condition:
$\pi : \mathbb{R}^{n_x} \to \mathbb{R}^{n_u}$ is globally real-analytic and renders the
closed-loop system under $u_t = \pi(x_t) + \eta_t$ locally input-to-state stable with disturbance
$d_t = (\eta_t, w_t)$ and radius $\rho_d \ge \max(\eta_{\max}, w_{\max})$. -/
def IsStabilizingAnalyticPolicy {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    (π : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu)) (η_max w_max : ℝ) : Prop :=
  AnalyticOnNhd ℝ π Set.univ ∧ ∃ (ρ_x ρ_d : ℝ) (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
    0 < ρ_x ∧ 0 < ρ_d ∧ max η_max w_max ≤ ρ_d ∧ ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
    ∀ (x₀ : EuclideanSpace ℝ (Fin nx))
      (η : ℕ → EuclideanSpace ℝ (Fin nu)) (w : ℕ → EuclideanSpace ℝ (Fin nx)),
      ‖x₀‖ ≤ ρ_x → (∀ s : ℕ, ‖(combineDisturbance (η s) (w s)).ofLp‖ ≤ ρ_d) →
      ∀ t : ℕ, ‖sys.closedLoopTrajectoryFrom π x₀ w η t‖ ≤
        β ‖x₀‖ (t : ℝ) + γ (⨆ s : ℕ, ‖(combineDisturbance (η s) (w s)).ofLp‖)

/-- Definitional unfolding of `IsStabilizingAnalyticPolicy`. -/
theorem isStabilizingAnalyticPolicy_def {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
    (π : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu)) (η_max w_max : ℝ) :
    IsStabilizingAnalyticPolicy sys π η_max w_max ↔ AnalyticOnNhd ℝ π Set.univ ∧
      ∃ (ρ_x ρ_d : ℝ) (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
        0 < ρ_x ∧ 0 < ρ_d ∧ max η_max w_max ≤ ρ_d ∧ ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
        ∀ (x₀ : EuclideanSpace ℝ (Fin nx))
          (η : ℕ → EuclideanSpace ℝ (Fin nu)) (w : ℕ → EuclideanSpace ℝ (Fin nx)),
          ‖x₀‖ ≤ ρ_x → (∀ s : ℕ, ‖(combineDisturbance (η s) (w s)).ofLp‖ ≤ ρ_d) →
          ∀ t : ℕ, ‖sys.closedLoopTrajectoryFrom π x₀ w η t‖ ≤
            β ‖x₀‖ (t : ℝ) + γ (⨆ s : ℕ, ‖(combineDisturbance (η s) (w s)).ofLp‖) := by rfl

/-- Simplification characterization of `IsStabilizingAnalyticPolicy`. -/
@[simp, grind =] theorem isStabilizingAnalyticPolicy_iff {nx nu nφ : ℕ} {sys : LPNSystem nx nu nφ}
    {π : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu)} {η_max w_max : ℝ} :
    IsStabilizingAnalyticPolicy sys π η_max w_max ↔ AnalyticOnNhd ℝ π Set.univ ∧
      ∃ (ρ_x ρ_d : ℝ) (β : ℝ → ℝ → ℝ) (γ : ℝ → ℝ),
        0 < ρ_x ∧ 0 < ρ_d ∧ max η_max w_max ≤ ρ_d ∧ ODE.IsClassKL β ∧ ODE.IsClassK γ ∧
        ∀ (x₀ : EuclideanSpace ℝ (Fin nx))
          (η : ℕ → EuclideanSpace ℝ (Fin nu)) (w : ℕ → EuclideanSpace ℝ (Fin nx)),
          ‖x₀‖ ≤ ρ_x → (∀ s : ℕ, ‖(combineDisturbance (η s) (w s)).ofLp‖ ≤ ρ_d) →
          ∀ t : ℕ, ‖sys.closedLoopTrajectoryFrom π x₀ w η t‖ ≤
            β ‖x₀‖ (t : ℝ) + γ (⨆ s : ℕ, ‖(combineDisturbance (η s) (w s)).ofLp‖) := by rfl

/-- Real-analyticity of the policy extracted from `IsStabilizingAnalyticPolicy`. -/
theorem IsStabilizingAnalyticPolicy.analyticOnNhd {nx nu nφ : ℕ} {sys : LPNSystem nx nu nφ}
    {π : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu)} {η_max w_max : ℝ}
    (hπ : IsStabilizingAnalyticPolicy sys π η_max w_max) :
    AnalyticOnNhd ℝ π Set.univ := (isStabilizingAnalyticPolicy_iff.mp hπ).1

/-- For $\pi \equiv 0$, `IsStabilizingAnalyticPolicy` is identical to `SatisfiesOpenLoopLISS`. -/
theorem isStabilizingAnalyticPolicy_zero_iff {nx nu nφ : ℕ}
    (sys : LPNSystem nx nu nφ) (η_max w_max : ℝ) :
    IsStabilizingAnalyticPolicy sys 0 η_max w_max ↔ SatisfiesOpenLoopLISS sys η_max w_max := by
  simp only [isStabilizingAnalyticPolicy_iff, satisfiesOpenLoopLISS_iff,
    LPNSystem.closedLoopTrajectoryFrom_zero_policy]
  exact and_iff_right (fun _ _ ↦ analyticAt_const)

/-- Closed-loop LISS under policy $\pi$ forces $\Theta_* \phi(0, \pi(0)) = 0$ by evaluating at
$x_0 = 0$, $d \equiv 0$, and $t = 1$. -/
theorem IsStabilizingAnalyticPolicy.equilibrium_at_zero {nx nu nφ : ℕ} {sys : LPNSystem nx nu nφ}
    {π : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu)} {η_max w_max : ℝ}
    (hπ : IsStabilizingAnalyticPolicy sys π η_max w_max) :
    sys.Θ_star.toEuclideanLin (sys.φ (0, π 0)) = 0 := by
  obtain ⟨_, ρ_x, ρ_d, β, γ, hρ_x, hρ_d, _, hβ, hγ, hbound⟩ :=
    isStabilizingAnalyticPolicy_iff.mp hπ
  have h1 := hbound 0 (fun _ ↦ 0) (fun _ ↦ 0) (by simp [hρ_x.le]) (fun _ ↦ by simp [hρ_d.le]) 1
  simpa only [LPNSystem.closedLoopTrajectoryFrom_zero, LPNSystem.closedLoopTrajectoryFrom_succ,
    LPNSystem.step_apply, add_zero, norm_zero, Nat.cast_one, combineDisturbance_zero,
    WithLp.ofLp_zero, ciSup_const, hβ.map_zero_left zero_le_one, hγ.map_zero,
    norm_le_zero_iff] using h1

namespace LPNSystem

variable {nx nu nφ : ℕ} (sys : LPNSystem nx nu nφ)
  (π : EuclideanSpace ℝ (Fin nx) → EuclideanSpace ℝ (Fin nu)) {η_max w_max : ℝ}

/-- Equivalent open-loop LPN system induced by a stabilizing real-analytic feedback policy $\pi$,
with transformed features $\tilde{\phi}(x, u) = \phi(x, \pi(x) + u)$ and unchanged $\Theta_*$. -/
def toClosedLoop (hπ : IsStabilizingAnalyticPolicy sys π η_max w_max) : LPNSystem nx nu nφ where
  Θ_star := sys.Θ_star
  φ z := sys.φ (z.1, π z.1 + z.2)
  equilibrium := by simpa [Prod.fst_zero, Prod.snd_zero] using hπ.equilibrium_at_zero
  features_linIndep := by
    rw [linearIndependent_iff']; intro s c hc i hi
    refine linearIndependent_iff'.mp sys.features_linIndep s c ?_ i hi
    ext z
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc (z.1, z.2 - π z.1)

/-- Parameter matrix of `sys.toClosedLoop π hπ`. -/
@[simp, grind =] theorem toClosedLoop_Θ_star
    (hπ : IsStabilizingAnalyticPolicy sys π η_max w_max) :
    (sys.toClosedLoop π hπ).Θ_star = sys.Θ_star := by rfl
/-- Feature map evaluation of `sys.toClosedLoop π hπ` at `z`. -/
@[simp, grind =] theorem toClosedLoop_φ_apply (hπ : IsStabilizingAnalyticPolicy sys π η_max w_max)
    (z : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu)) :
    (sys.toClosedLoop π hπ).φ z = sys.φ (z.1, π z.1 + z.2) := by rfl
/-- One-step transition of `sys.toClosedLoop π hπ`. -/
theorem toClosedLoop_step (hπ : IsStabilizingAnalyticPolicy sys π η_max w_max)
    (x : EuclideanSpace ℝ (Fin nx)) (u : EuclideanSpace ℝ (Fin nu))
    (w : EuclideanSpace ℝ (Fin nx)) :
    (sys.toClosedLoop π hπ).step x u w = sys.step x (π x + u) w := by
  simp [step_apply, toClosedLoop_Θ_star, toClosedLoop_φ_apply]

/-- Real-analyticity of the transformed feature map $\tilde{\phi}(x, u) = \phi(x, \pi(x) + u)$. -/
theorem hasRealAnalyticFeatures_toClosedLoop (hφ : HasRealAnalyticFeatures sys.φ)
    (hπ : IsStabilizingAnalyticPolicy sys π η_max w_max) :
    HasRealAnalyticFeatures (sys.toClosedLoop π hπ).φ := by
  rw [hasRealAnalyticFeatures_iff_analyticOnNhd]; intro z _
  let g : EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) →
      EuclideanSpace ℝ (Fin nx) × EuclideanSpace ℝ (Fin nu) := fun p ↦ (p.1, π p.1 + p.2)
  have hfst := (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin nx))
    (EuclideanSpace ℝ (Fin nu))).analyticAt z
  have hsnd := (ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin nx))
    (EuclideanSpace ℝ (Fin nu))).analyticAt z
  have hcomp : AnalyticAt ℝ (sys.φ ∘ g) z :=
    (hφ.analyticOnNhd (g z) trivial).comp (hfst.prod (((hπ.analyticOnNhd z.1 trivial).comp
      hfst).add hsnd))
  have heq : (sys.toClosedLoop π hπ).φ = sys.φ ∘ g := by ext p; simp [g]
  rwa [heq]

/-- Trajectory of `sys.toClosedLoop π hπ` from `x₀` matches `closedLoopTrajectoryFrom`. -/
theorem closedLoopTrajectoryFrom_eq_trajectory_toClosedLoop
    (hπ : IsStabilizingAnalyticPolicy sys π η_max w_max) (x₀ : EuclideanSpace ℝ (Fin nx))
    (w : ℕ → EuclideanSpace ℝ (Fin nx)) (η : ℕ → EuclideanSpace ℝ (Fin nu)) :
    sys.closedLoopTrajectoryFrom π x₀ w η = (sys.toClosedLoop π hπ).trajectory x₀ η w := by
  funext t; induction t with | zero => simp | succ t ih => simp [ih]

/-- Open-loop stability `SatisfiesOpenLoopLISS` of `sys.toClosedLoop π hπ`. -/
theorem satisfiesOpenLoopLISS_toClosedLoop (hπ : IsStabilizingAnalyticPolicy sys π η_max w_max) :
    SatisfiesOpenLoopLISS (sys.toClosedLoop π hπ) η_max w_max := by
  obtain ⟨_, ρ_x, ρ_d, β, γ, hρ_x, hρ_d, hmax, hβ, hγ, hbound⟩ :=
    isStabilizingAnalyticPolicy_iff.mp hπ
  refine satisfiesOpenLoopLISS_iff.mpr ⟨ρ_x, ρ_d, β, γ, hρ_x, hρ_d, hmax, hβ, hγ, fun x₀ η w ↦ ?_⟩
  rw [← sys.closedLoopTrajectoryFrom_eq_trajectory_toClosedLoop π hπ x₀ w η]
  exact hbound x₀ η w

/-- Closed-loop trajectory of `sys` under `π` equals the open-loop trajectory of
`sys.toClosedLoop π hπ`. -/
theorem closedLoopTrajectory_eq_openLoopTrajectory_toClosedLoop
    (hπ : IsStabilizingAnalyticPolicy sys π η_max w_max)
    (w : ℕ → EuclideanSpace ℝ (Fin nx)) (η : ℕ → EuclideanSpace ℝ (Fin nu)) :
    sys.closedLoopTrajectory π w η = (sys.toClosedLoop π hπ).openLoopTrajectory w η := by
  rw [closedLoopTrajectory_def, openLoopTrajectory_def,
    sys.closedLoopTrajectoryFrom_eq_trajectory_toClosedLoop π hπ 0 w η]

/-- Feature evaluations along closed-loop state-action pairs of `sys` match open-loop feature
evaluations of `sys.toClosedLoop π hπ`. -/
theorem φ_closedLoopStateAction_eq_toClosedLoop
    (hπ : IsStabilizingAnalyticPolicy sys π η_max w_max)
    (w : ℕ → EuclideanSpace ℝ (Fin nx)) (η : ℕ → EuclideanSpace ℝ (Fin nu)) (t : ℕ) :
    sys.φ (sys.closedLoopStateAction π w η t) =
      (sys.toClosedLoop π hπ).φ ((sys.toClosedLoop π hπ).openLoopStateAction w η t) := by
  simp [closedLoopStateAction_apply, openLoopStateAction_apply, toClosedLoop_φ_apply,
    sys.closedLoopTrajectory_eq_openLoopTrajectory_toClosedLoop π hπ w η]

/-- Least-squares estimators for the closed-loop trajectory coincide with least-squares estimators
for the equivalent open-loop system `sys.toClosedLoop π hπ`. -/
theorem isLPNLeastSquaresEstimator_closedLoop_iff_toClosedLoop
    (hπ : IsStabilizingAnalyticPolicy sys π η_max w_max)
    (w : ℕ → EuclideanSpace ℝ (Fin nx)) (η : ℕ → EuclideanSpace ℝ (Fin nu))
    (T : ℕ) (Θ_hat : Matrix (Fin nx) (Fin nφ) ℝ) :
    IsLPNLeastSquaresEstimator sys.φ (sys.closedLoopStateAction π w η)
        (sys.closedLoopTrajectory π w η) T Θ_hat ↔
      IsLPNLeastSquaresEstimator (sys.toClosedLoop π hπ).φ
        ((sys.toClosedLoop π hπ).openLoopStateAction w η)
        ((sys.toClosedLoop π hπ).openLoopTrajectory w η) T Θ_hat := by
  have hdesign : lpnDesignMatrix sys.φ (sys.closedLoopStateAction π w η) T =
      lpnDesignMatrix (sys.toClosedLoop π hπ).φ
        ((sys.toClosedLoop π hπ).openLoopStateAction w η) T := by
    ext t j
    exact congrArg (fun u ↦ u.ofLp j) (sys.φ_closedLoopStateAction_eq_toClosedLoop π hπ w η t)
  have hresp : lpnResponseMatrix (sys.closedLoopTrajectory π w η) T =
      lpnResponseMatrix ((sys.toClosedLoop π hπ).openLoopTrajectory w η) T := by
    rw [sys.closedLoopTrajectory_eq_openLoopTrajectory_toClosedLoop π hπ w η]
  simp [isLPNLeastSquaresEstimator_iff, hdesign, hresp]

end LPNSystem

end StabilityAndClosedLoop

/-! ### 6. System Filtration, Noise Independence, and BMSB Characterization -/

section FiltrationAndIndependence

private abbrev noiseHistory {Ω : Type*} {nx nu : ℕ} (w : ℕ → Ω → EuclideanSpace ℝ (Fin nx))
    (η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)) (t : ℕ) : MeasurableSpace Ω :=
  (⨆ s : {s : ℕ // s < t}, MeasurableSpace.comap (w s.1) inferInstance) ⊔
    (⨆ s : {s : ℕ // s ≤ t}, MeasurableSpace.comap (η s.1) inferInstance)

private lemma noiseHistory_mono {Ω : Type*} {nx nu : ℕ} (w : ℕ → Ω → EuclideanSpace ℝ (Fin nx))
    (η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)) : Monotone (noiseHistory w η) :=
  fun _ t₂ hle ↦ sup_le_sup
    (iSup_le fun s ↦ le_iSup_of_le (⟨s.1, lt_of_lt_of_le s.2 hle⟩ : {u : ℕ // u < t₂}) le_rfl)
    (iSup_le fun s ↦ le_iSup_of_le (⟨s.1, s.2.trans hle⟩ : {u : ℕ // u ≤ t₂}) le_rfl)

private lemma noiseHistory_le {Ω : Type*} [m₀ : MeasurableSpace Ω] {nx nu : ℕ}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    (hw : ∀ s, Measurable (w s)) (hη : ∀ s, Measurable (η s)) (t : ℕ) :
    noiseHistory w η t ≤ m₀ :=
  sup_le (iSup_le fun s ↦ (hw s.1).comap_le) (iSup_le fun s ↦ (hη s.1).comap_le)

/-- System filtration generated by $\{w_s : s < t\}$, $\{x_s : s \le t\}$, and
$\{\eta_s : s \le t\}$ intersected with the ambient $\sigma$-algebra `m₀`. -/
def sysFiltration {Ω : Type*} [m₀ : MeasurableSpace Ω] {nx nu : ℕ}
    (x w : ℕ → Ω → EuclideanSpace ℝ (Fin nx))
    (η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)) : Filtration ℕ m₀ where
  seq t := ((⨆ s : {s : ℕ // s < t}, MeasurableSpace.comap (w s.1) inferInstance) ⊔
    (⨆ s : {s : ℕ // s ≤ t}, MeasurableSpace.comap (x s.1) inferInstance) ⊔
    (⨆ s : {s : ℕ // s ≤ t}, MeasurableSpace.comap (η s.1) inferInstance)) ⊓ m₀
  mono' _ t₂ hle := inf_le_inf_right m₀ (sup_le_sup
    (sup_le_sup
      (iSup_le fun s ↦ le_iSup_of_le (⟨s.1, lt_of_lt_of_le s.2 hle⟩ : {u : ℕ // u < t₂}) le_rfl)
      (iSup_le fun s ↦ le_iSup_of_le (⟨s.1, s.2.trans hle⟩ : {u : ℕ // u ≤ t₂}) le_rfl))
    (iSup_le fun s ↦ le_iSup_of_le (⟨s.1, s.2.trans hle⟩ : {u : ℕ // u ≤ t₂}) le_rfl))
  le' _ := inf_le_right

/-- Evaluation of `sysFiltration` at level `t`. -/
@[simp, grind =] theorem sysFiltration_apply {Ω : Type*} [m₀ : MeasurableSpace Ω] {nx nu : ℕ}
    (x w : ℕ → Ω → EuclideanSpace ℝ (Fin nx))
    (η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)) (t : ℕ) :
    sysFiltration x w η t =
      ((⨆ s : {s : ℕ // s < t}, MeasurableSpace.comap (w s.1) inferInstance) ⊔
        (⨆ s : {s : ℕ // s ≤ t}, MeasurableSpace.comap (x s.1) inferInstance) ⊔
        (⨆ s : {s : ℕ // s ≤ t}, MeasurableSpace.comap (η s.1) inferInstance)) ⊓ m₀ := by rfl

/-- When $x$, $w$, and $\eta$ are measurable with respect to `m₀`, `sysFiltration x w η t` is
generated by $\{w_s : s < t\}$, $\{x_s : s \le t\}$, and $\{\eta_s : s \le t\}$. -/
theorem sysFiltration_apply_of_measurable {Ω : Type*} [m₀ : MeasurableSpace Ω] {nx nu : ℕ}
    {x w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    (hx : ∀ s, Measurable (x s)) (hw : ∀ s, Measurable (w s)) (hη : ∀ s, Measurable (η s))
    (t : ℕ) :
    sysFiltration x w η t =
      (⨆ s : {s : ℕ // s < t}, MeasurableSpace.comap (w s.1) inferInstance) ⊔
        (⨆ s : {s : ℕ // s ≤ t}, MeasurableSpace.comap (x s.1) inferInstance) ⊔
        (⨆ s : {s : ℕ // s ≤ t}, MeasurableSpace.comap (η s.1) inferInstance) := by
  rw [sysFiltration_apply, inf_eq_left]
  exact sup_le (sup_le (iSup_le fun s ↦ (hw s.1).comap_le)
    (iSup_le fun s ↦ (hx s.1).comap_le)) (iSup_le fun s ↦ (hη s.1).comap_le)

private lemma measurable_openLoopTrajectory_noiseHistory {Ω : Type*} {nx nu nφ : ℕ}
    (sys : LPNSystem nx nu nφ) (hφ : Measurable sys.φ)
    (w : ℕ → Ω → EuclideanSpace ℝ (Fin nx))
    (η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)) (k : ℕ) :
    Measurable[noiseHistory w η k]
      (fun ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) k) := by
  induction k with
  | zero =>
    simp only [LPNSystem.openLoopTrajectory_zero]
    exact @measurable_const _ _ _ (noiseHistory w η 0) (0 : EuclideanSpace ℝ (Fin nx))
  | succ k ih =>
    have hxk := ih.mono (noiseHistory_mono w η (Nat.le_succ k)) le_rfl
    have hηk : Measurable[noiseHistory w η (k + 1)] (η k) :=
      Measurable.of_comap_le <| (le_iSup
        (fun s : {s : ℕ // s ≤ k + 1} ↦ MeasurableSpace.comap (η s.1) inferInstance)
        ⟨k, Nat.le_succ k⟩).trans le_sup_right
    have hwk : Measurable[noiseHistory w η (k + 1)] (w k) :=
      Measurable.of_comap_le <| (le_iSup
        (fun s : {s : ℕ // s < k + 1} ↦ MeasurableSpace.comap (w s.1) inferInstance)
        ⟨k, Nat.lt_succ_self k⟩).trans le_sup_left
    have hlin : Measurable[noiseHistory w η (k + 1)]
        (fun ω ↦ sys.Θ_star.toEuclideanLin
          (sys.φ (sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) k, η k ω))) :=
      (sys.Θ_star.toEuclideanLin.continuous_of_finiteDimensional.measurable.comp hφ).comp
        (hxk.prodMk hηk)
    have hsum : Measurable[noiseHistory w η (k + 1)]
        (fun ω ↦ sys.Θ_star.toEuclideanLin
          (sys.φ (sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) k, η k ω)) + w k ω) :=
      continuous_add.measurable.comp (hlin.prodMk hwk)
    simpa only [LPNSystem.openLoopTrajectory_succ, LPNSystem.step_apply] using hsum

/-- For the open-loop trajectory $x_t(\omega)$ of an LPN system with measurable feature map $\phi$
and measurable noises $w, \eta$, `sysFiltration x w η t` equals the noise history generated by
$\{w_s : s < t\}$ and $\{\eta_s : s \le t\}$. -/
theorem sysFiltration_eq_noiseHistory {Ω : Type*} [m₀ : MeasurableSpace Ω] {nx nu nφ : ℕ}
    (sys : LPNSystem nx nu nφ) (hφ : Measurable sys.φ)
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    (hw : ∀ s, Measurable (w s)) (hη : ∀ s, Measurable (η s)) (t : ℕ) :
    sysFiltration (fun k ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) k) w η t =
      (⨆ s : {s : ℕ // s < t}, MeasurableSpace.comap (w s.1) inferInstance) ⊔
        (⨆ s : {s : ℕ // s ≤ t}, MeasurableSpace.comap (η s.1) inferInstance) := by
  let x := fun k ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) k
  have hx_nh := measurable_openLoopTrajectory_noiseHistory sys hφ w η
  rw [sysFiltration_apply_of_measurable
    (fun k ↦ (hx_nh k).mono (noiseHistory_le hw hη k) le_rfl) hw hη]
  exact le_antisymm (sup_le (sup_le le_sup_left
      (iSup_le fun s ↦ ((hx_nh s.1).mono (noiseHistory_mono w η s.2) le_rfl).comap_le))
    le_sup_right) (sup_le (le_sup_left.trans le_sup_left) le_sup_right)

private lemma iIndep_sumElim_noise {Ω : Type*} [MeasurableSpace Ω] {nx nu : ℕ}
    {μ : Measure Ω} {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)}
    {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)} {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) :
    ProbabilityTheory.iIndep
      (Sum.elim (fun s : ℕ ↦ MeasurableSpace.comap (w s) inferInstance)
        (fun s : ℕ ↦ MeasurableSpace.comap (η s) inferInstance)) μ := by
  have := h.isProbabilityMeasure
  rw [ProbabilityTheory.iIndep_iff]; intro S f hf
  let Sw : Finset ℕ := S.preimage Sum.inl Sum.inl_injective.injOn
  let Sη : Finset ℕ := S.preimage Sum.inr Sum.inr_injective.injOn
  have hS_eq : S = Sw.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ Sη.map ⟨Sum.inr, Sum.inr_injective⟩ := by
    ext z; cases z <;> simp [Sw, Sη]
  have hdisj : Disjoint (Sw.map ⟨Sum.inl, Sum.inl_injective⟩)
      (Sη.map ⟨Sum.inr, Sum.inr_injective⟩) := by simp [Finset.disjoint_left]
  have hprod : ∏ i ∈ S, μ (f i) =
      (∏ a ∈ Sw, μ (f (Sum.inl a))) * (∏ b ∈ Sη, μ (f (Sum.inr b))) := by
    conv_lhs => rw [hS_eq]
    rw [Finset.prod_union hdisj, Finset.prod_map, Finset.prod_map]; rfl
  have hinter : (⋂ i ∈ S, f i) =
      (⋂ a ∈ Sw, f (Sum.inl a)) ∩ (⋂ b ∈ Sη, f (Sum.inr b)) := by
    ext ω; simp only [Set.mem_iInter, Set.mem_inter_iff]
    refine ⟨fun hω ↦ ⟨fun a ha ↦ hω _ (Finset.mem_preimage.mp ha),
      fun b hb ↦ hω _ (Finset.mem_preimage.mp hb)⟩, fun ⟨h1, h2⟩ z hz ↦ ?_⟩
    cases z with
    | inl a => exact h1 a (Finset.mem_preimage.mpr hz)
    | inr b => exact h2 b (Finset.mem_preimage.mpr hz)
  have hmw : MeasurableSet[MeasurableSpace.comap (fun ω (t : ℕ) ↦ w t ω) inferInstance]
      (⋂ a ∈ Sw, f (Sum.inl a)) := by
    rw [MeasurableSpace.comap_process_pi]
    exact MeasurableSet.biInter Sw.countable_toSet fun a ha ↦
      (le_iSup (fun t : ℕ ↦ MeasurableSpace.comap (w t) inferInstance) a) _
        (hf (Sum.inl a) (Finset.mem_preimage.mp ha))
  have hmη : MeasurableSet[MeasurableSpace.comap (fun ω (t : ℕ) ↦ η t ω) inferInstance]
      (⋂ b ∈ Sη, f (Sum.inr b)) := by
    rw [MeasurableSpace.comap_process_pi]
    exact MeasurableSet.biInter Sη.countable_toSet fun b hb ↦
      (le_iSup (fun t : ℕ ↦ MeasurableSpace.comap (η t) inferInstance) b) _
        (hf (Sum.inr b) (Finset.mem_preimage.mp hb))
  rw [hinter, h.indepFun_w_η.meas_inter hmw hmη, hprod,
    h.iIndepFun_w.meas_biInter (fun a ha ↦ hf (Sum.inl a) (Finset.mem_preimage.mp ha)),
    h.iIndepFun_η.meas_biInter (fun b hb ↦ hf (Sum.inr b) (Finset.mem_preimage.mp hb))]

/-- Under `SatisfiesNoiseAssumptions`, $(x_t, \eta_t)$ is strongly measurable with respect to
`sysFiltration x w η t` whenever $x_t$ is `m₀`-measurable. -/
theorem stronglyMeasurable_stateAction {Ω : Type*} [m₀ : MeasurableSpace Ω] {nx nu : ℕ}
    {μ : Measure Ω} {x w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)}
    {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)} {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max)
    (t : ℕ) (hx : Measurable (x t)) :
    StronglyMeasurable[sysFiltration x w η t] (fun ω ↦ (x t ω, η t ω)) := by
  have hx_m0 : MeasurableSpace.comap (x t) inferInstance ≤ m₀ := hx.comap_le
  have hη_m0 : MeasurableSpace.comap (η t) inferInstance ≤ m₀ := (h.measurable_η t).comap_le
  have hxt : Measurable[sysFiltration x w η t] (x t) := by
    rw [sysFiltration_apply]
    exact Measurable.of_comap_le (le_inf ((le_iSup
      (fun s : {s : ℕ // s ≤ t} ↦ MeasurableSpace.comap (x s.1) inferInstance) ⟨t, le_rfl⟩).trans
      (le_sup_right.trans le_sup_left)) hx_m0)
  have hηt : Measurable[sysFiltration x w η t] (η t) := by
    rw [sysFiltration_apply]
    exact Measurable.of_comap_le (le_inf ((le_iSup
      (fun s : {s : ℕ // s ≤ t} ↦ MeasurableSpace.comap (η s.1) inferInstance) ⟨t, le_rfl⟩).trans
      le_sup_right) hη_m0)
  exact (hxt.prodMk hηt).stronglyMeasurable

/-- Under `SatisfiesNoiseAssumptions`, the open-loop state-action pair $(x_t, \eta_t)$ is strongly
measurable with respect to `sysFiltration x w η t`. -/
theorem stronglyMeasurable_openLoopStateAction {Ω : Type*} [m₀ : MeasurableSpace Ω] {nx nu nφ : ℕ}
    (sys : LPNSystem nx nu nφ) (hφ : Measurable sys.φ)
    {μ : Measure Ω} {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)}
    {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)} {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) (t : ℕ) :
    let x := fun k ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) k
    StronglyMeasurable[sysFiltration x w η t] (fun ω ↦ (x t ω, η t ω)) := by
  intro x
  exact stronglyMeasurable_stateAction h t <|
    (measurable_openLoopTrajectory_noiseHistory sys hφ w η t).mono
      (noiseHistory_le h.measurable_w h.measurable_η t) le_rfl

/-- Under `SatisfiesNoiseAssumptions` and measurable $\phi$, the open-loop feature process
$t \mapsto \phi(x_t, \eta_t)$ is strongly adapted to `sysFiltration x w η`. -/
theorem stronglyAdapted_openLoopFeature {Ω : Type*} [m₀ : MeasurableSpace Ω] {nx nu nφ : ℕ}
    (sys : LPNSystem nx nu nφ) (hφ : Measurable sys.φ)
    {μ : Measure Ω} {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)}
    {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)} {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) :
    let x := fun k ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) k
    StronglyAdapted (sysFiltration x w η) (fun t ω ↦ sys.φ (x t ω, η t ω)) := by
  intro x t
  exact (hφ.comp
    (stronglyMeasurable_openLoopStateAction sys hφ h t).measurable).stronglyMeasurable

/-- Under `SatisfiesNoiseAssumptions`, $w_t$ is strongly measurable with respect to
`sysFiltration x w η (t + 1)`. -/
theorem stronglyMeasurable_w_succ {Ω : Type*} [m₀ : MeasurableSpace Ω] {nx nu : ℕ}
    {μ : Measure Ω} (x : ℕ → Ω → EuclideanSpace ℝ (Fin nx))
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)} {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)}
    {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) (t : ℕ) :
    StronglyMeasurable[sysFiltration x w η (t + 1)] (w t) := by
  have hw_m0 : MeasurableSpace.comap (w t) inferInstance ≤ m₀ := (h.measurable_w t).comap_le
  refine Measurable.stronglyMeasurable ?_
  rw [sysFiltration_apply]
  exact Measurable.of_comap_le (le_inf ((le_iSup
    (fun s : {s : ℕ // s < t + 1} ↦ MeasurableSpace.comap (w s.1) inferInstance)
    ⟨t, Nat.lt_succ_self t⟩).trans (le_sup_left.trans le_sup_left)) hw_m0)

/-- Under `SatisfiesNoiseAssumptions` and measurable $\phi$, the joint transition noise
$(w_t, \eta_{t+1})$ is independent of `sysFiltration x w η t` along the open-loop trajectory. -/
theorem indep_step_noise_sysFiltration {Ω : Type*} [m₀ : MeasurableSpace Ω] {nx nu nφ : ℕ}
    (sys : LPNSystem nx nu nφ) (hφ : Measurable sys.φ)
    {μ : Measure Ω} {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)}
    {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)} {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) (t : ℕ) :
    let x := fun k ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) k
    ProbabilityTheory.Indep
      (MeasurableSpace.comap (fun ω ↦ (w t ω, η (t + 1) ω)) inferInstance)
      (sysFiltration x w η t) μ := by
  intro x
  let M : ℕ ⊕ ℕ → MeasurableSpace Ω :=
    Sum.elim (fun s : ℕ ↦ MeasurableSpace.comap (w s) inferInstance)
      (fun s : ℕ ↦ MeasurableSpace.comap (η s) inferInstance)
  have hM_le : ∀ i, M i ≤ m₀ := by
    rintro (s | s)
    · exact (h.measurable_w s).comap_le
    · exact (h.measurable_η s).comap_le
  let S : Set (ℕ ⊕ ℕ) := {Sum.inl t, Sum.inr (t + 1)}
  let T : Set (ℕ ⊕ ℕ) := (Sum.inl '' {s : ℕ | s < t}) ∪ (Sum.inr '' {s : ℕ | s ≤ t})
  have hST : Disjoint S T := by
    rw [Set.disjoint_left]; rintro z (rfl | rfl) (⟨s, hs, hEq⟩ | ⟨s, hs, hEq⟩)
    · cases hEq; exact lt_irrefl t hs
    · cases hEq
    · cases hEq
    · cases hEq; exact Nat.not_succ_le_self t hs
  refine ProbabilityTheory.indep_of_indep_of_le
    (ProbabilityTheory.indep_iSup_of_disjoint hM_le (iIndep_sumElim_noise h) hST) ?_ ?_
  · have hwt : Measurable[⨆ i ∈ S, M i] (w t) :=
      Measurable.of_comap_le <| le_iSup₂_of_le (Sum.inl t) (by simp [S]) le_rfl
    have hηt : Measurable[⨆ i ∈ S, M i] (η (t + 1)) :=
      Measurable.of_comap_le <| le_iSup₂_of_le (Sum.inr (t + 1)) (by simp [S]) le_rfl
    exact (hwt.prodMk hηt).comap_le
  · rw [sysFiltration_eq_noiseHistory sys hφ h.measurable_w h.measurable_η t]
    exact sup_le
      (iSup_le fun s ↦ le_iSup₂_of_le (Sum.inl s.1) (Or.inl ⟨s.1, s.2, rfl⟩) le_rfl)
      (iSup_le fun s ↦ le_iSup₂_of_le (Sum.inr s.1) (Or.inr ⟨s.1, s.2, rfl⟩) le_rfl)

/-- Under `SatisfiesNoiseAssumptions` and measurable $\phi$, the process noise $w_t$ is
independent of `sysFiltration x w η t` along the open-loop trajectory. -/
theorem indep_w_sysFiltration {Ω : Type*} [m₀ : MeasurableSpace Ω] {nx nu nφ : ℕ}
    (sys : LPNSystem nx nu nφ) (hφ : Measurable sys.φ)
    {μ : Measure Ω} {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)}
    {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)} {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) (t : ℕ) :
    let x := fun k ω ↦ sys.openLoopTrajectory (fun s ↦ w s ω) (fun s ↦ η s ω) k
    ProbabilityTheory.Indep
      (MeasurableSpace.comap (w t) inferInstance) (sysFiltration x w η t) μ := by
  intro x
  refine ProbabilityTheory.indep_of_indep_of_le_left
    (indep_step_noise_sysFiltration sys hφ h t) ?_
  have hp : Measurable[MeasurableSpace.comap (fun ω ↦ (w t ω, η (t + 1) ω)) inferInstance]
      (fun ω ↦ (w t ω, η (t + 1) ω)) := Measurable.of_comap_le le_rfl
  exact (measurable_fst.comp hp).comap_le

/-- Under `SatisfiesNoiseAssumptions`, the joint law of $(w_t, \eta_{t+1})$ equals the product of
the time-zero marginals $(\mu \circ w_0^{-1}) \otimes (\mu \circ \eta_0^{-1})$. -/
theorem map_step_noise_eq_prod {Ω : Type*} [MeasurableSpace Ω] {nx nu : ℕ}
    {μ : Measure Ω} {w : ℕ → Ω → EuclideanSpace ℝ (Fin nx)}
    {η : ℕ → Ω → EuclideanSpace ℝ (Fin nu)} {σ_w σ_η κ_w κ_η w_max η_max : ℝ}
    (h : SatisfiesNoiseAssumptions μ w η σ_w σ_η κ_w κ_η w_max η_max) (t : ℕ) :
    μ.map (fun ω ↦ (w t ω, η (t + 1) ω)) = (μ.map (w 0)).prod (μ.map (η 0)) := by
  have := h.isProbabilityMeasure
  have hind : ProbabilityTheory.IndepFun (w t) (η (t + 1)) μ := by
    rw [ProbabilityTheory.IndepFun_iff_Indep]
    exact (iIndep_sumElim_noise h).indep (by simp : (Sum.inl t : ℕ ⊕ ℕ) ≠ Sum.inr (t + 1))
  rw [hind.map_prod_eq_prod_map_map (h.measurable_w t).aemeasurable
    (h.measurable_η (t + 1)).aemeasurable, h.map_w_eq t, h.map_η_eq (t + 1)]

/-- Specialization of `ProbabilityTheory.IsBlockMartingaleSmallBall` to block length $k = 1$ and
isotropic excitation matrix $\Gamma_{\mathrm{sb}} = s_\phi^2 I_{n_\phi}$ with $s_\phi > 0$. -/
theorem isBlockMartingaleSmallBall_one_smul_one_iff {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {nφ : ℕ} {y : ℕ → Ω → EuclideanSpace ℝ (Fin nφ)} {ℱ : Filtration ℕ m₀} {μ : Measure Ω}
    {s_φ p_φ : ℝ} (hs_φ : 0 < s_φ) :
    ProbabilityTheory.IsBlockMartingaleSmallBall y ℱ μ 1
        ((s_φ ^ 2) • (1 : Matrix (Fin nφ) (Fin nφ) ℝ)) p_φ ↔
      0 < p_φ ∧ p_φ < 1 ∧ StronglyAdapted ℱ y ∧
        ∀ (t : ℕ) (v : EuclideanSpace ℝ (Fin nφ)), ‖v‖ = 1 →
          ∀ᵐ ω ∂μ, p_φ ≤
            (μ[Set.indicator {ω' | s_φ ≤ |⟪v, y (t + 1) ω'⟫_ℝ|}
              (fun _ ↦ (1 : ℝ)) | ℱ t]) ω := by
  rw [ProbabilityTheory.isBlockMartingaleSmallBall_iff]
  have hpd : ((s_φ ^ 2) • (1 : Matrix (Fin nφ) (Fin nφ) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (sq_pos_of_pos hs_φ)
  simp only [zero_lt_one, hpd, true_and, Nat.cast_one, div_one, Finset.Icc_self,
    Finset.sum_singleton, one_mul]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    forall_congr' fun t ↦ forall_congr' fun v ↦ imp_congr_right fun hv ↦ ?_
  have hlin : ((s_φ ^ 2) • (1 : Matrix (Fin nφ) (Fin nφ) ℝ)).toEuclideanLin v =
      (s_φ ^ 2) • v := by
    ext i
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
    simp [Matrix.smul_mulVec, Matrix.one_mulVec]
  have hsqrt : Real.sqrt ⟪v, ((s_φ ^ 2) • (1 : Matrix (Fin nφ) (Fin nφ) ℝ)).toEuclideanLin v⟫_ℝ =
      s_φ := by
    rw [hlin, real_inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one,
      Real.sqrt_sq hs_φ.le]
  simp_rw [hsqrt]

end FiltrationAndIndependence

end Papers.arxiv_2608_29908
