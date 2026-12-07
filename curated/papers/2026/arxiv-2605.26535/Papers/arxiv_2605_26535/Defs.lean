module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahe Huang, Sihan Xu, Sharvaree Vadgama,
   Rose Yu, "Recursive Flow Matching", arXiv:2605.26535 (v1), https://arxiv.org/abs/2605.26535.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Dynamics.Flow.TimeDependent

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Recursive Flow Matching: Core Definitions, Pendulum Scaling, and Objectives

This module formalizes the foundational definitions, physical motivation, multi-scale trajectory
alignment, training objective, Euler inference dynamics, and evaluation metrics of Recursive Flow
Matching (RecFM) from `arXiv:2605.26535v1`.

## Main declarations

* `Papers.arxiv_2605_26535.linearInterpolant`: the optimal-transport linear interpolant
  $x_t = (1 - t) x_0 + t x_1$.
* `Papers.arxiv_2605_26535.targetVelocity`: the conditional ground-truth velocity
  $v^* = x_1 - x_0$.
* `Papers.arxiv_2605_26535.IsSelfConsistentFlowMap`: the semigroup self-consistency condition
  $X_{u,t}(X_{s,u}(x)) = X_{s,t}(x)$ for $0 \le s \le u \le t \le 1$.
* `Papers.arxiv_2605_26535.IsOneStepConsistent`: the one-step consistency condition
  $f(x_t, t) = x_1$ along the linear interpolant.
* `Papers.arxiv_2605_26535.pendulumVelocityStep`, `Papers.arxiv_2605_26535.recursiveScale`,
  `Papers.arxiv_2605_26535.pendulumVelocity`: the wall-bouncing pendulum recurrence
  $v^{(i+1)} = \alpha v^{(i)}$, scale factors $\alpha^{(i)} = \alpha^{i-1}$, and closed-form
  attenuated velocity $v^{(i)} = \alpha^{(i)} v^*$, together with the kinetic-energy loss ratio
  $1 - \alpha^2$.
* `Papers.arxiv_2605_26535.rescaledTime`, `Papers.arxiv_2605_26535.partialTarget`,
  `Papers.arxiv_2605_26535.linearInterpolant_partialTarget_rescaledTime`: rescaled time
  $\tau^{(i)} = t / \alpha^{(i)}$, partial endpoint $x_{\alpha} = (1 - \alpha) x_0 + \alpha x_1$,
  and the shared-spatial-point theorem showing that every rescaled secondary trajectory passes
  through $x_t$ at time $\tau^{(i)}$ with velocity $\alpha^{(i)} (x_1 - x_0)$.
* `Papers.arxiv_2605_26535.trajLoss`, `Papers.arxiv_2605_26535.consLoss`,
  `Papers.arxiv_2605_26535.totalLoss`: the per-scale trajectory supervision loss
  $\mathcal{L}_{\mathrm{traj}}^{(i)}$, cross-scale consistency loss
  $\mathcal{L}_{\mathrm{cons}}^{(i)}$, and total RecFM training objective
  $\mathcal{L}_{\mathrm{total}}$ (`eq:training_objective`).
* `Papers.arxiv_2605_26535.singleStepBackwardEuler`,
  `Papers.arxiv_2605_26535.multiStepBackwardEuler`,
  `Papers.arxiv_2605_26535.forwardEulerStep`,
  `Papers.arxiv_2605_26535.forwardEulerTrajectory`: single-step and multi-step Euler inference
  updates.
* `Papers.arxiv_2605_26535.crps`, `Papers.arxiv_2605_26535.mse`,
  `Papers.arxiv_2605_26535.spreadSkillRatio`,
  `Papers.arxiv_2605_26535.helmholtzWaveEvolution`: forecasting metrics (CRPS, MSE, SSR) and
  the analytical Helmholtz Staircase time-harmonic wave satisfying
  $\partial_t^2 U + \omega^2 U = 0$.

## Source correspondence

* `sec/02background.tex:6-15`: flow matching ODE, conditional flow matching objective, and linear
  optimal-transport interpolant $x_t = (1 - t) x_0 + t x_1$ with velocity $v^* = x_1 - x_0$.
* `sec/02background.tex:20-24`: flow map semigroup condition
  $\mathbf{X}_{u,t}(\mathbf{X}_{s,u}(x)) = \mathbf{X}_{s,t}(x)$ and one-step consistency
  $f_\theta(x_t, t) = x_1$.
* `sec/03method.tex:13-33` (`subsection:wall_bouncing`): 1D wall-bouncing pendulum free
  motion, collision update $v^{(i+1)} = \alpha v^{(i)}$, kinetic energy loss fraction
  $1 - \alpha^2$, and scaling relation $v^{(i)} = \alpha^{(i)} v^*$.
* `sec/03method.tex:44-98` and `sec/alg.tex:1-33` (`alg:train`,
  `eq:training_objective`): recursive trajectory scales $\alpha^{(i)} = \alpha^{i-1}$,
  aligned times $\tau^{(i)} = t / \alpha^{(i)}$, shared spatial point $x_t$, cross-scale
  consistency $\hat{v}^{(i+1)} = \alpha \hat{v}^{(i)}$, training loss
  $\mathcal{L}_{\mathrm{total}}$, and single- and multi-step Euler sampling.
* `sec/05exp.tex:88-107`, `appendix/01dataset.tex:26-37`, `appendix/06physics.tex:8`: CRPS, MSE,
  SSR evaluation metrics, and the Helmholtz Staircase time-dependent solution
  $U(t, x) = u(x) e^{-i \omega t}$ with vanishing wave-equation residual.
-/

public section

namespace Papers.arxiv_2605_26535

open MeasureTheory

/-! ### Section 2: Flow Matching Linear Interpolant and Flow Map Semigroup -/

section FlowMapSemigroup

variable {E : Type*}

/-- A two-parameter flow map $X_{s,t} : E \to E$ satisfies the semigroup self-consistency condition
on $[0, 1]$ if $X_{u,t}(X_{s,u}(x)) = X_{s,t}(x)$ for all $0 \le s \le u \le t \le 1$ and
$x \in E$. -/
def IsSelfConsistentFlowMap (X : ℝ → ℝ → E → E) : Prop :=
  ∀ s u t x, 0 ≤ s → s ≤ u → u ≤ t → t ≤ 1 → X u t (X s u x) = X s t x

theorem isSelfConsistentFlowMap_iff (X : ℝ → ℝ → E → E) :
    IsSelfConsistentFlowMap X ↔
      ∀ s u t x, 0 ≤ s → s ≤ u → u ≤ t → t ≤ 1 → X u t (X s u x) = X s t x := by
  rfl

/-- Any canonical time-dependent ODE flow `TauCeti.timeDependentFlow` satisfies the semigroup
self-consistency condition (`sec/02background.tex:22`). -/
theorem isSelfConsistentFlowMap_timeDependentFlow [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (v : ℝ → E → E) {K : NNReal}
    (hv : LipschitzWith K (TauCeti.timeDependentSuspension v)) :
    IsSelfConsistentFlowMap (TauCeti.timeDependentFlow v hv) := by
  intro s u t x _ _ _ _
  exact TauCeti.timeDependentFlow_trans v hv s u t x

end FlowMapSemigroup

section TargetVelocityAndTrajectoryFlow

variable {E : Type*} [AddCommGroup E]

/-- The conditional ground-truth velocity $v^* = x_1 - x_0$ of the linear interpolant. -/
def targetVelocity (x₀ x₁ : E) : E :=
  x₁ - x₀

theorem targetVelocity_def (x₀ x₁ : E) :
    targetVelocity x₀ x₁ = x₁ - x₀ := by
  rfl

@[simp]
theorem targetVelocity_self (x : E) :
    targetVelocity x x = 0 :=
  sub_self x

/-- Any flow map of the form $X_{s,t}(x) = x + (\psi(t) - \psi(s))$ satisfies the semigroup
self-consistency condition. -/
theorem isSelfConsistentFlowMap_of_trajectory (ψ : ℝ → E) :
    IsSelfConsistentFlowMap (fun s t x ↦ x + (ψ t - ψ s)) := by
  intro s u t x _ _ _ _
  dsimp
  abel

end TargetVelocityAndTrajectoryFlow

section LinearInterpolant

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The optimal-transport linear interpolant $x_t = (1 - t) x_0 + t x_1$ connecting a source point
$x_0$ at $t = 0$ to a target point $x_1$ at $t = 1$. -/
def linearInterpolant (x₀ x₁ : E) (t : ℝ) : E :=
  (1 - t) • x₀ + t • x₁

theorem linearInterpolant_def (x₀ x₁ : E) (t : ℝ) :
    linearInterpolant x₀ x₁ t = (1 - t) • x₀ + t • x₁ := by
  rfl

@[simp]
theorem linearInterpolant_zero (x₀ x₁ : E) :
    linearInterpolant x₀ x₁ 0 = x₀ := by
  simp [linearInterpolant]

@[simp]
theorem linearInterpolant_one (x₀ x₁ : E) :
    linearInterpolant x₀ x₁ 1 = x₁ := by
  simp [linearInterpolant]

@[simp]
theorem linearInterpolant_self (x : E) (t : ℝ) :
    linearInterpolant x x t = x := by
  rw [linearInterpolant, ← add_smul, sub_add_cancel, one_smul]

/-- The linear interpolant decomposes as $x_t = x_0 + t (x_1 - x_0) = x_0 + t v^*$. -/
theorem linearInterpolant_eq_add_smul_targetVelocity (x₀ x₁ : E) (t : ℝ) :
    linearInterpolant x₀ x₁ t = x₀ + t • targetVelocity x₀ x₁ := by
  rw [linearInterpolant, targetVelocity, sub_smul, one_smul, smul_sub]
  abel

/-- The displacement flow map $X_{s,t}(x) = x + (t - s) v$ generated by any constant velocity $v$
satisfies the semigroup self-consistency condition on $[0, 1]$. -/
theorem isSelfConsistentFlowMap_constVelocity (v : E) :
    IsSelfConsistentFlowMap (fun s t x ↦ x + (t - s) • v) := by
  intro s u t x _ _ _ _
  dsimp
  rw [add_assoc, ← add_smul, sub_add_sub_cancel']

/-- A one-step consistency function $f : E \times \mathbb{R} \to E$ is consistent with the linear
interpolant connecting $x_0$ and $x_1$ if $f(x_t, t) = x_1$ for all $t \in [0, 1]$. -/
def IsOneStepConsistent (f : E → ℝ → E) (x₀ x₁ : E) : Prop :=
  ∀ t ∈ Set.Icc (0 : ℝ) 1, f (linearInterpolant x₀ x₁ t) t = x₁

@[simp]
theorem isOneStepConsistent_iff (f : E → ℝ → E) (x₀ x₁ : E) :
    IsOneStepConsistent f x₀ x₁ ↔
      ∀ t ∈ Set.Icc (0 : ℝ) 1, f (linearInterpolant x₀ x₁ t) t = x₁ := by
  rfl

/-- Constructing a one-step consistency function from the exact velocity $v^* = x_1 - x_0$ via the
remaining-time Euler formula $f(x, t) = x + (1 - t) v^*$ yields exact one-step consistency along the
linear interpolant. -/
theorem isOneStepConsistent_of_targetVelocity (x₀ x₁ : E) :
    IsOneStepConsistent (fun x t ↦ x + (1 - t) • targetVelocity x₀ x₁) x₀ x₁ := by
  intro t _
  dsimp
  rw [linearInterpolant_eq_add_smul_targetVelocity, add_assoc, ← add_smul, add_sub_cancel,
    one_smul, targetVelocity, add_sub_cancel]

end LinearInterpolant

section LinearInterpolantDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The time derivative of the linear interpolant $t \mapsto (1 - t) x_0 + t x_1$ at any time
$t \in \mathbb{R}$ is the constant target velocity $v^* = x_1 - x_0$. -/
theorem hasDerivAt_linearInterpolant (x₀ x₁ : E) (t : ℝ) :
    HasDerivAt (linearInterpolant x₀ x₁) (targetVelocity x₀ x₁) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 - s) • x₀) ((-1 : ℝ) • x₀) t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ 1 - s) (0 - 1) t :=
      (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
    rw [zero_sub] at hsub
    exact hsub.smul_const x₀
  have h2 : HasDerivAt (fun s : ℝ ↦ s • x₁) ((1 : ℝ) • x₁) t :=
    (hasDerivAt_id t).smul_const x₁
  have hsum : HasDerivAt (fun s : ℝ ↦ (1 - s) • x₀ + s • x₁) ((-1 : ℝ) • x₀ + (1 : ℝ) • x₁) t :=
    h1.add h2
  have hvel : (-1 : ℝ) • x₀ + (1 : ℝ) • x₁ = targetVelocity x₀ x₁ := by
    rw [neg_one_smul, one_smul, targetVelocity, sub_eq_neg_add]
  rw [hvel] at hsum
  exact hsum

@[simp]
theorem deriv_linearInterpolant (x₀ x₁ : E) (t : ℝ) :
    deriv (linearInterpolant x₀ x₁) t = targetVelocity x₀ x₁ :=
  (hasDerivAt_linearInterpolant x₀ x₁ t).deriv

end LinearInterpolantDeriv

/-! ### Section 3.1: Wall-Bouncing Pendulum Dynamics and Recursive Velocity Scaling -/

/-- A 1D wall-bouncing pendulum trajectory $(x(t), v(t))$ away from the wall travels at constant
speed if $\dot{x}(t) = v(t)$ and $\dot{v}(t) = 0$ on an interval $I$. -/
def IsConstantVelocityPendulumOn (x v : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ t ∈ I, HasDerivAt x (v t) t ∧ HasDerivAt v 0 t

theorem isConstantVelocityPendulumOn_iff (x v : ℝ → ℝ) (I : Set ℝ) :
    IsConstantVelocityPendulumOn x v I ↔
      ∀ t ∈ I, HasDerivAt x (v t) t ∧ HasDerivAt v 0 t := by
  rfl

/-- Any affine position trajectory $x(t) = x_0 + t v_0$ with constant velocity $v(t) = v_0$
satisfies the free pendulum equations $\dot{x}(t) = v(t)$ and $\dot{v}(t) = 0$ everywhere. -/
theorem isConstantVelocityPendulumOn_affine (x₀ v₀ : ℝ) (I : Set ℝ) :
    IsConstantVelocityPendulumOn (fun t ↦ x₀ + t * v₀) (fun _ ↦ v₀) I := by
  intro t _
  refine ⟨?_, hasDerivAt_const t v₀⟩
  have h1 : HasDerivAt (fun _ : ℝ ↦ x₀) 0 t := hasDerivAt_const t x₀
  have h2 : HasDerivAt (fun s : ℝ ↦ s * v₀) (1 * v₀) t := (hasDerivAt_id t).mul_const v₀
  have hsum := h1.add h2
  rwa [zero_add, one_mul] at hsum

/-- Single-bounce velocity attenuation update $v^{(i+1)} = \alpha v^{(i)}$ with velocity retention
coefficient $\alpha \in [0, 1]$. -/
def pendulumVelocityStep (α v : ℝ) : ℝ :=
  α * v

theorem pendulumVelocityStep_def (α v : ℝ) :
    pendulumVelocityStep α v = α * v := by
  rfl

/-- Classical 1D kinetic energy $E = \frac{1}{2} m v^2$ of a pendulum of mass $m$ and speed $v$. -/
noncomputable def pendulumKineticEnergy (m v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * m * v ^ 2

theorem pendulumKineticEnergy_def (m v : ℝ) :
    pendulumKineticEnergy m v = (1 / 2 : ℝ) * m * v ^ 2 := by
  rfl

/-- After a single collision with velocity retention coefficient $\alpha$, the kinetic energy scales
by $\alpha^2$. -/
@[simp]
theorem pendulumKineticEnergy_step (m α v : ℝ) :
    pendulumKineticEnergy m (pendulumVelocityStep α v) = α ^ 2 * pendulumKineticEnergy m v := by
  dsimp [pendulumKineticEnergy, pendulumVelocityStep]
  ring

/-- The kinetic energy lost in a single bounce with velocity retention coefficient $\alpha$ is
exactly the fraction $1 - \alpha^2$ of the pre-collision kinetic energy (`sec/03method.tex:20`). -/
theorem pendulumKineticEnergy_loss_eq (m α v : ℝ) :
    pendulumKineticEnergy m v - pendulumKineticEnergy m (pendulumVelocityStep α v) =
      (1 - α ^ 2) * pendulumKineticEnergy m v := by
  rw [pendulumKineticEnergy_step]
  ring

/-- The 1-indexed recursive scale factor $\alpha^{(i)} = \alpha^{i-1}$ for trajectory level
$i \ge 1$ (with $\alpha^{(1)} = 1$ and $\alpha^{(i+1)} = \alpha^i$). -/
def recursiveScale (α : ℝ) (i : ℕ) : ℝ :=
  α ^ (i - 1)

theorem recursiveScale_def (α : ℝ) (i : ℕ) :
    recursiveScale α i = α ^ (i - 1) := by
  rfl

@[simp]
theorem recursiveScale_one (α : ℝ) :
    recursiveScale α 1 = 1 := by
  simp [recursiveScale]

@[simp]
theorem recursiveScale_two (α : ℝ) :
    recursiveScale α 2 = α := by
  simp [recursiveScale]

theorem recursiveScale_succ_succ (α : ℝ) (k : ℕ) :
    recursiveScale α (k + 2) = α * recursiveScale α (k + 1) := by
  simp [recursiveScale, pow_succ']

/-- For any 1-indexed trajectory level $i \ge 1$, the scale factor satisfies the recurrence
$\alpha^{(i+1)} = \alpha \, \alpha^{(i)}$. -/
theorem recursiveScale_succ_of_pos (α : ℝ) {i : ℕ} (hi : 1 ≤ i) :
    recursiveScale α (i + 1) = α * recursiveScale α i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi
  exact recursiveScale_succ_succ α k

theorem recursiveScale_pos {α : ℝ} (hα : 0 < α) (i : ℕ) :
    0 < recursiveScale α i :=
  pow_pos hα (i - 1)

theorem recursiveScale_nonneg {α : ℝ} (hα : 0 ≤ α) (i : ℕ) :
    0 ≤ recursiveScale α i :=
  pow_nonneg hα (i - 1)

theorem recursiveScale_le_one {α : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (i : ℕ) :
    recursiveScale α i ≤ 1 :=
  pow_le_one₀ hα₀ hα₁

/-- The velocity of the $i$-th attenuated trajectory ($i \ge 1$) defined recursively from primary
velocity $v^*$ by $i - 1$ applications of scalar multiplication by $\alpha$. -/
def pendulumVelocityIter {E : Type*} [SMul ℝ E] (α : ℝ) (vStar : E) (i : ℕ) : E :=
  ((fun v : E ↦ α • v)^[i - 1]) vStar

/-- Closed-form attenuated velocity $v^{(i)} = \alpha^{(i)} v^*$ after $i - 1$ wall bounces. -/
def pendulumVelocity {E : Type*} [SMul ℝ E] (α : ℝ) (vStar : E) (i : ℕ) : E :=
  recursiveScale α i • vStar

theorem pendulumVelocity_def {E : Type*} [SMul ℝ E] (α : ℝ) (vStar : E) (i : ℕ) :
    pendulumVelocity α vStar i = recursiveScale α i • vStar := by
  rfl

@[simp]
theorem pendulumVelocity_one {E : Type*} [AddCommMonoid E] [Module ℝ E] (α : ℝ) (vStar : E) :
    pendulumVelocity α vStar 1 = vStar := by
  simp [pendulumVelocity]

/-- For $i \ge 1$, the attenuated velocity satisfies the collision update rule
$v^{(i+1)} = \alpha v^{(i)}$ (`sec/03method.tex:24`). -/
theorem pendulumVelocity_succ {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (α : ℝ) (vStar : E) {i : ℕ} (hi : 1 ≤ i) :
    pendulumVelocity α vStar (i + 1) = α • pendulumVelocity α vStar i := by
  rw [pendulumVelocity, pendulumVelocity, recursiveScale_succ_of_pos α hi, mul_smul]

/-- The iterated bounce rule `pendulumVelocityIter` coincides with the closed-form scaling
$v^{(i)} = \alpha^{(i)} v^*$ (`sec/03method.tex:31`). -/
theorem pendulumVelocityIter_eq_pendulumVelocity {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (α : ℝ) (vStar : E) (i : ℕ) :
    pendulumVelocityIter α vStar i = pendulumVelocity α vStar i := by
  dsimp [pendulumVelocityIter, pendulumVelocity, recursiveScale]
  generalize i - 1 = k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, ← mul_smul, pow_succ']

/-! ### Section 3.2: RecFM Multi-Scale Trajectory Alignment and Training Objective -/

/-- The aligned rescaled time $\tau^{(i)} = t / \alpha^{(i)}$ for trajectory level $i \ge 1$. -/
noncomputable def rescaledTime (t α : ℝ) (i : ℕ) : ℝ :=
  t / recursiveScale α i

theorem rescaledTime_def (t α : ℝ) (i : ℕ) :
    rescaledTime t α i = t / recursiveScale α i := by
  rfl

@[simp]
theorem rescaledTime_one (t α : ℝ) :
    rescaledTime t α 1 = t := by
  simp [rescaledTime]

@[simp]
theorem rescaledTime_two (t α : ℝ) :
    rescaledTime t α 2 = t / α := by
  simp [rescaledTime]

@[simp]
theorem rescaledTime_mul_recursiveScale {α : ℝ} (hα : α ≠ 0) (t : ℝ) (i : ℕ) :
    rescaledTime t α i * recursiveScale α i = t := by
  dsimp [rescaledTime, recursiveScale]
  exact div_mul_cancel₀ t (pow_ne_zero (i - 1) hα)

@[simp]
theorem recursiveScale_mul_rescaledTime {α : ℝ} (hα : α ≠ 0) (t : ℝ) (i : ℕ) :
    recursiveScale α i * rescaledTime t α i = t := by
  rw [mul_comm, rescaledTime_mul_recursiveScale hα]

/-- When $0 \le t \le \alpha^{(i)}$ and $\alpha > 0$, the rescaled time
$\tau^{(i)} = t / \alpha^{(i)}$ lies in $[0, 1]$ (`sec/03method.tex:53`). -/
theorem rescaledTime_mem_Icc {t α : ℝ} {i : ℕ} (hα : 0 < α)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ recursiveScale α i) :
    rescaledTime t α i ∈ Set.Icc (0 : ℝ) 1 := by
  have hpos : 0 < recursiveScale α i := recursiveScale_pos hα i
  exact ⟨div_nonneg ht₀ hpos.le, (div_le_one hpos).mpr ht₁⟩

/-- The partial target $x_{\alpha} = (1 - \alpha) x_0 + \alpha x_1$ reached at $\tau = 1$ by the
secondary trajectory of scale $\alpha$ (`appendix/08shortcut.tex:23`). -/
def partialTarget {E : Type*} [AddCommGroup E] [Module ℝ E] (x₀ x₁ : E) (α : ℝ) : E :=
  linearInterpolant x₀ x₁ α

theorem partialTarget_def {E : Type*} [AddCommGroup E] [Module ℝ E] (x₀ x₁ : E) (α : ℝ) :
    partialTarget x₀ x₁ α = linearInterpolant x₀ x₁ α := by
  rfl

/-- Interpolating from $x_0$ to the partial target $x_\alpha = (1 - \alpha) x_0 + \alpha x_1$ at
time $\tau$ equals the primary linear interpolant at time $\alpha \tau$:
$(1 - \tau) x_0 + \tau x_\alpha = (1 - \alpha \tau) x_0 + (\alpha \tau) x_1$. -/
theorem linearInterpolant_partialTarget {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ x₁ : E) (α τ : ℝ) :
    linearInterpolant x₀ (partialTarget x₀ x₁ α) τ = linearInterpolant x₀ x₁ (α * τ) := by
  rw [linearInterpolant_eq_add_smul_targetVelocity, partialTarget,
    linearInterpolant_eq_add_smul_targetVelocity,
    linearInterpolant_eq_add_smul_targetVelocity]
  congr 1
  rw [targetVelocity, add_sub_cancel_left, smul_smul, mul_comm, targetVelocity]

/-- **Shared Spatial Point Alignment**: For every recursion level $i \ge 1$ and $\alpha \ne 0$, the
$i$-th secondary trajectory from $x_0$ to $x_{\alpha^{(i)}}$ evaluated at its aligned time
$\tau^{(i)} = t / \alpha^{(i)}$ passes through the exact same spatial point $x_t$ as the primary
trajectory at time $t$ (`sec/03method.tex:54-59`, `appendix/08shortcut.tex:23`). -/
theorem linearInterpolant_partialTarget_rescaledTime {E : Type*} [AddCommGroup E] [Module ℝ E]
    (x₀ x₁ : E) {α : ℝ} (hα : α ≠ 0) (t : ℝ) (i : ℕ) :
    linearInterpolant x₀ (partialTarget x₀ x₁ (recursiveScale α i)) (rescaledTime t α i) =
      linearInterpolant x₀ x₁ t := by
  rw [linearInterpolant_partialTarget, recursiveScale_mul_rescaledTime hα]

/-- The velocity with respect to rescaled time $\tau$ of the secondary trajectory
$\tau \mapsto (1 - \tau) x_0 + \tau x_\alpha = (1 - \alpha \tau) x_0 + \alpha \tau x_1$ is
$\alpha (x_1 - x_0) = \alpha v^*$. -/
theorem hasDerivAt_secondaryInterpolant {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₀ x₁ : E) (α τ : ℝ) :
    HasDerivAt (fun s ↦ linearInterpolant x₀ x₁ (α * s)) (α • targetVelocity x₀ x₁) τ := by
  have h1 : HasDerivAt (linearInterpolant x₀ x₁) (targetVelocity x₀ x₁) (α * τ) :=
    hasDerivAt_linearInterpolant x₀ x₁ (α * τ)
  have h2 : HasDerivAt (fun s : ℝ ↦ α * s) α τ := by
    simpa using (hasDerivAt_id τ).const_mul α
  exact h1.scomp τ h2

/-- A scale-conditioned velocity network $v_\theta(x, t, \alpha)$ mapping a spatial state $x \in E$,
time $t \in \mathbb{R}$, and scale $\alpha \in \mathbb{R}$ to a velocity vector in $E$. -/
abbrev VelocityField (E : Type*) : Type _ :=
  E → ℝ → ℝ → E

/-- The predicted velocity $\hat{v}^{(i)} = v_\theta(x_t, \tau^{(i)}, \alpha^{(i)})$ of the $i$-th
recursive trajectory at the shared spatial state $x_t = (1 - t) x_0 + t x_1$
(`sec/03method.tex:53`, `sec/alg.tex:19`). -/
noncomputable def predictedVelocity {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : VelocityField E) (x₀ x₁ : E) (t α : ℝ) (i : ℕ) : E :=
  v (linearInterpolant x₀ x₁ t) (rescaledTime t α i) (recursiveScale α i)

theorem predictedVelocity_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : VelocityField E) (x₀ x₁ : E) (t α : ℝ) (i : ℕ) :
    predictedVelocity v x₀ x₁ t α i =
      v (linearInterpolant x₀ x₁ t) (rescaledTime t α i) (recursiveScale α i) := by
  rfl

@[simp]
theorem predictedVelocity_one {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : VelocityField E) (x₀ x₁ : E) (t α : ℝ) :
    predictedVelocity v x₀ x₁ t α 1 = v (linearInterpolant x₀ x₁ t) t 1 := by
  simp [predictedVelocity]

/-- A velocity network $v_\theta$ satisfies exact cross-scale consistency on the physical RecFM
domain if $v_\theta(x, t / \alpha, \alpha) = \alpha v_\theta(x, t, 1)$ for all $x \in E$,
$\alpha \in (0, 1]$, and $t \in [0, \alpha]$ (so that the aligned time $\tau = t / \alpha$ lies
in $[0, 1]$; `sec/03method.tex:53-57`, `appendix/02Additional_Proof.tex:12-15`). -/
def IsCrossScaleConsistent {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : VelocityField E) : Prop :=
  ∀ (x : E) (α : ℝ), α ∈ Set.Ioc (0 : ℝ) 1 → ∀ t ∈ Set.Icc (0 : ℝ) α,
    v x (t / α) α = α • v x t 1

theorem isCrossScaleConsistent_iff {E : Type*} [AddCommGroup E] [Module ℝ E]
    (v : VelocityField E) :
    IsCrossScaleConsistent v ↔
      ∀ (x : E) (α : ℝ), α ∈ Set.Ioc (0 : ℝ) 1 → ∀ t ∈ Set.Icc (0 : ℝ) α,
        v x (t / α) α = α • v x t 1 := by
  rfl

/-- Under cross-scale consistency, for $\alpha \in (0, 1]$ and $t \in [0, \alpha^{(i)}]$, the
$i$-th predicted velocity satisfies $\hat{v}^{(i)} = \alpha^{(i)} \hat{v}^{(1)}$. -/
theorem predictedVelocity_eq_smul_one_of_isCrossScaleConsistent
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v : VelocityField E} (hv : IsCrossScaleConsistent v)
    (x₀ x₁ : E) {t α : ℝ} {i : ℕ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) (recursiveScale α i)) :
    predictedVelocity v x₀ x₁ t α i =
      recursiveScale α i • predictedVelocity v x₀ x₁ t α 1 := by
  rw [predictedVelocity, predictedVelocity_one, rescaledTime]
  exact hv (linearInterpolant x₀ x₁ t) (recursiveScale α i)
    ⟨recursiveScale_pos hα.1 i, recursiveScale_le_one hα.1.le hα.2 i⟩ t ht

/-- Under cross-scale consistency, consecutive recursive trajectory predictions satisfy the
wall-bouncing recurrence $\hat{v}^{(i+1)} = \alpha \hat{v}^{(i)}$ for all $i \ge 1$,
$\alpha \in (0, 1]$, and $t \in [0, \alpha^{(i+1)}]$ (`sec/03method.tex:57`). -/
theorem predictedVelocity_succ_of_isCrossScaleConsistent
    {E : Type*} [AddCommGroup E] [Module ℝ E]
    {v : VelocityField E} (hv : IsCrossScaleConsistent v)
    (x₀ x₁ : E) {t α : ℝ} {i : ℕ} (hα : α ∈ Set.Ioc (0 : ℝ) 1)
    (ht : t ∈ Set.Icc (0 : ℝ) (recursiveScale α (i + 1))) (hi : 1 ≤ i) :
    predictedVelocity v x₀ x₁ t α (i + 1) =
      α • predictedVelocity v x₀ x₁ t α i := by
  have hle : recursiveScale α (i + 1) ≤ recursiveScale α i := by
    rw [recursiveScale_succ_of_pos α hi]
    exact mul_le_of_le_one_left (recursiveScale_nonneg hα.1.le i) hα.2
  have hti : t ∈ Set.Icc (0 : ℝ) (recursiveScale α i) := ⟨ht.1, ht.2.trans hle⟩
  rw [predictedVelocity_eq_smul_one_of_isCrossScaleConsistent hv x₀ x₁ hα ht,
    predictedVelocity_eq_smul_one_of_isCrossScaleConsistent hv x₀ x₁ hα hti,
    recursiveScale_succ_of_pos α hi, mul_smul]

section TrainingObjective

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Per-scale trajectory supervision loss
$\mathcal{L}_{\mathrm{traj}}^{(i)} = \|\hat{v}^{(i)} - \alpha^{(i)} v^*\|^2$ for trajectory level
$i \ge 1$ (`sec/03method.tex:79`, `sec/alg.tex:20`). -/
noncomputable def trajLoss (v : VelocityField E) (x₀ x₁ : E) (t α : ℝ) (i : ℕ) : ℝ :=
  ‖predictedVelocity v x₀ x₁ t α i - recursiveScale α i • targetVelocity x₀ x₁‖ ^ 2

theorem trajLoss_def (v : VelocityField E) (x₀ x₁ : E) (t α : ℝ) (i : ℕ) :
    trajLoss v x₀ x₁ t α i =
      ‖predictedVelocity v x₀ x₁ t α i - recursiveScale α i • targetVelocity x₀ x₁‖ ^ 2 := by
  rfl

@[simp]
theorem trajLoss_one (v : VelocityField E) (x₀ x₁ : E) (t α : ℝ) :
    trajLoss v x₀ x₁ t α 1 =
      ‖v (linearInterpolant x₀ x₁ t) t 1 - targetVelocity x₀ x₁‖ ^ 2 := by
  simp [trajLoss]

theorem trajLoss_nonneg (v : VelocityField E) (x₀ x₁ : E) (t α : ℝ) (i : ℕ) :
    0 ≤ trajLoss v x₀ x₁ t α i :=
  sq_nonneg _

/-- Cross-scale consistency loss
$\mathcal{L}_{\mathrm{cons}}^{(i)} = \|\hat{v}^{(i)} - \alpha^{(i)} \hat{v}^{(1)}\|^2$ for
trajectory level $i \ge 2$ (`sec/03method.tex:81`, `sec/alg.tex:24`). -/
noncomputable def consLoss (v : VelocityField E) (x₀ x₁ : E) (t α : ℝ) (i : ℕ) : ℝ :=
  ‖predictedVelocity v x₀ x₁ t α i - recursiveScale α i • predictedVelocity v x₀ x₁ t α 1‖ ^ 2

theorem consLoss_def (v : VelocityField E) (x₀ x₁ : E) (t α : ℝ) (i : ℕ) :
    consLoss v x₀ x₁ t α i =
      ‖predictedVelocity v x₀ x₁ t α i -
        recursiveScale α i • predictedVelocity v x₀ x₁ t α 1‖ ^ 2 := by
  rfl

@[simp]
theorem consLoss_one (v : VelocityField E) (x₀ x₁ : E) (t α : ℝ) :
    consLoss v x₀ x₁ t α 1 = 0 := by
  simp [consLoss]

theorem consLoss_nonneg (v : VelocityField E) (x₀ x₁ : E) (t α : ℝ) (i : ℕ) :
    0 ≤ consLoss v x₀ x₁ t α i :=
  sq_nonneg _

/-- If $v_\theta$ satisfies cross-scale consistency, the consistency loss
$\mathcal{L}_{\mathrm{cons}}^{(i)}$ vanishes at every level $i$ for $\alpha \in (0, 1]$ and
$t \in [0, \alpha^{(i)}]$. -/
theorem consLoss_eq_zero_of_isCrossScaleConsistent {v : VelocityField E}
    (hv : IsCrossScaleConsistent v) (x₀ x₁ : E) {t α : ℝ} {i : ℕ}
    (hα : α ∈ Set.Ioc (0 : ℝ) 1) (ht : t ∈ Set.Icc (0 : ℝ) (recursiveScale α i)) :
    consLoss v x₀ x₁ t α i = 0 := by
  rw [consLoss, predictedVelocity_eq_smul_one_of_isCrossScaleConsistent hv x₀ x₁ hα ht,
    sub_self, norm_zero, sq, zero_mul]

/-- The total Recursive Flow Matching objective at recursion depth $D$ and consistency weight
$\lambda$ (`\label{eq:training_objective}`, `sec/03method.tex:72-83`, `sec/alg.tex:27-28`):
$$\mathcal{L}_{\mathrm{total}} = \sum_{i=1}^D \mathcal{L}_{\mathrm{traj}}^{(i)}
  + \lambda \sum_{i=2}^D \mathcal{L}_{\mathrm{cons}}^{(i)}.$$ -/
noncomputable def totalLoss (v : VelocityField E) (x₀ x₁ : E) (t α lam : ℝ) (D : ℕ) : ℝ :=
  (∑ i ∈ Finset.Icc 1 D, trajLoss v x₀ x₁ t α i) +
    lam * (∑ i ∈ Finset.Icc 2 D, consLoss v x₀ x₁ t α i)

theorem totalLoss_def (v : VelocityField E) (x₀ x₁ : E) (t α lam : ℝ) (D : ℕ) :
    totalLoss v x₀ x₁ t α lam D =
      (∑ i ∈ Finset.Icc 1 D, trajLoss v x₀ x₁ t α i) +
        lam * (∑ i ∈ Finset.Icc 2 D, consLoss v x₀ x₁ t α i) := by
  rfl

/-- At recursion depth $D = 1$, RecFM reduces to the standard primary Flow Matching loss
$\mathcal{L}_{\mathrm{traj}}^{(1)} = \|v_\theta(x_t, t, 1) - (x_1 - x_0)\|^2$
(`appendix/03additional_ablation.tex:22`). -/
@[simp]
theorem totalLoss_depth_one (v : VelocityField E) (x₀ x₁ : E) (t α lam : ℝ) :
    totalLoss v x₀ x₁ t α lam 1 =
      ‖v (linearInterpolant x₀ x₁ t) t 1 - targetVelocity x₀ x₁‖ ^ 2 := by
  have h1 : Finset.Icc (1 : ℕ) 1 = {1} := rfl
  have h2 : Finset.Icc (2 : ℕ) 1 = ∅ := rfl
  rw [totalLoss, h1, h2, Finset.sum_singleton, Finset.sum_empty, mul_zero, add_zero, trajLoss_one]

/-- At recursion depth $D = 2$ (the default RecFM configuration in `sec/05exp.tex:63`), the total
loss decomposes into primary trajectory loss, secondary trajectory loss at scale $\alpha$, and
$\lambda$-weighted cross-scale consistency loss. -/
theorem totalLoss_depth_two (v : VelocityField E) (x₀ x₁ : E) (t α lam : ℝ) :
    totalLoss v x₀ x₁ t α lam 2 =
      trajLoss v x₀ x₁ t α 1 + trajLoss v x₀ x₁ t α 2 + lam * consLoss v x₀ x₁ t α 2 := by
  have h1 : Finset.Icc (1 : ℕ) 2 = {1, 2} := rfl
  have h2 : Finset.Icc (2 : ℕ) 2 = {2} := rfl
  rw [totalLoss, h1, h2, Finset.sum_pair (by decide), Finset.sum_singleton, add_assoc]

/-- For any non-negative consistency weight $\lambda \ge 0$, the total RecFM loss is
non-negative. -/
theorem totalLoss_nonneg (v : VelocityField E) (x₀ x₁ : E) (t α : ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (D : ℕ) :
    0 ≤ totalLoss v x₀ x₁ t α lam D := by
  apply add_nonneg
  · exact Finset.sum_nonneg (fun i _ ↦ trajLoss_nonneg v x₀ x₁ t α i)
  · exact mul_nonneg hlam (Finset.sum_nonneg (fun i _ ↦ consLoss_nonneg v x₀ x₁ t α i))

/-- The consistency loss at level $i$ is bounded above by the primary and $i$-th trajectory
supervision losses via $\mathcal{L}_{\mathrm{cons}}^{(i)} \le 2 \mathcal{L}_{\mathrm{traj}}^{(i)}
+ 2 (\alpha^{(i)})^2 \mathcal{L}_{\mathrm{traj}}^{(1)}$. -/
theorem consLoss_le_two_mul_trajLoss_add (v : VelocityField E) (x₀ x₁ : E) (t α : ℝ) (i : ℕ) :
    consLoss v x₀ x₁ t α i ≤
      2 * trajLoss v x₀ x₁ t α i +
        2 * (recursiveScale α i) ^ 2 * trajLoss v x₀ x₁ t α 1 := by
  dsimp [consLoss, trajLoss]
  set u := predictedVelocity v x₀ x₁ t α i - recursiveScale α i • targetVelocity x₀ x₁
  set w := recursiveScale α i •
    (predictedVelocity v x₀ x₁ t α 1 - recursiveScale α 1 • targetVelocity x₀ x₁)
  have hsub :
      predictedVelocity v x₀ x₁ t α i - recursiveScale α i • predictedVelocity v x₀ x₁ t α 1 =
        u - w := by
    dsimp [u, w]
    rw [recursiveScale_one, one_smul, smul_sub, sub_sub_sub_cancel_right]
  have hnorm : ‖u - w‖ ≤ ‖u‖ + ‖w‖ := norm_sub_le u w
  have hsq : ‖u - w‖ ^ 2 ≤ (‖u‖ + ‖w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hquad : (‖u‖ + ‖w‖) ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    have : 0 ≤ (‖u‖ - ‖w‖) ^ 2 := sq_nonneg _
    linarith
  have hw : ‖w‖ ^ 2 = (recursiveScale α i) ^ 2 *
      ‖predictedVelocity v x₀ x₁ t α 1 -
        recursiveScale α 1 • targetVelocity x₀ x₁‖ ^ 2 := by
    dsimp [w]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [hsub]
  linarith

end TrainingObjective

/-! ### Section 3.2: Single-Step and Multi-Step Euler Inference Sampling -/

section EulerSampling

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Single-step backward Euler generation from $x_1$ at $t = 1$ with step size $h$:
$\hat{x}_0 = x_1 - h \, v_\theta(x_1, 1, 1)$ (`sec/03method.tex:90`). -/
def singleStepBackwardEuler (v : VelocityField E) (x₁ : E) (h : ℝ) : E :=
  x₁ - h • v x₁ 1 1

theorem singleStepBackwardEuler_def (v : VelocityField E) (x₁ : E) (h : ℝ) :
    singleStepBackwardEuler v x₁ h = x₁ - h • v x₁ 1 1 := by
  rfl

/-- Multi-step backward Euler recursion along a time grid $t_0, t_1, \dots, t_K$ with step sizes
$h_k = t_{k-1} - t_k$: $x_{t_k} = x_{t_{k-1}} - h_k v_\theta(x_{t_{k-1}}, t_{k-1}, 1)$
(`sec/03method.tex:96`). -/
def multiStepBackwardEuler (v : VelocityField E) (t : ℕ → ℝ) (x₁ : E) : ℕ → E
  | 0 => x₁
  | k + 1 =>
    let xPrev := multiStepBackwardEuler v t x₁ k
    xPrev - (t k - t (k + 1)) • v xPrev (t k) 1

@[simp]
theorem multiStepBackwardEuler_zero (v : VelocityField E) (t : ℕ → ℝ) (x₁ : E) :
    multiStepBackwardEuler v t x₁ 0 = x₁ := by
  rfl

@[simp]
theorem multiStepBackwardEuler_succ (v : VelocityField E) (t : ℕ → ℝ) (x₁ : E) (k : ℕ) :
    multiStepBackwardEuler v t x₁ (k + 1) =
      multiStepBackwardEuler v t x₁ k -
        (t k - t (k + 1)) • v (multiStepBackwardEuler v t x₁ k) (t k) 1 := by
  rfl

/-- For a 1-step grid $t_0 = 1, t_1 = 0$, multi-step backward Euler coincides with single-step
backward Euler with step size $h = 1$. -/
theorem multiStepBackwardEuler_one_eq_singleStep (v : VelocityField E) (x₁ : E) :
    multiStepBackwardEuler v (fun k ↦ if k = 0 then (1 : ℝ) else 0) x₁ 1 =
      singleStepBackwardEuler v x₁ 1 := by
  simp [singleStepBackwardEuler]

/-- Forward Euler single step of size $h$ at state $x$, time $t$, and scale $\alpha$:
$x' = x + h \, v_\theta(x, t, \alpha)$. -/
def forwardEulerStep (v : VelocityField E) (x : E) (t α h : ℝ) : E :=
  x + h • v x t α

theorem forwardEulerStep_def (v : VelocityField E) (x : E) (t α h : ℝ) :
    forwardEulerStep v x t α h = x + h • v x t α := by
  rfl

/-- Uniform $K$-step forward Euler trajectory $\hat{\psi}_k$ with step size $h$ starting from
$x_0$ at $t = 0$ along the primary trajectory ($\alpha = 1$), defined by
$\hat{\psi}_{k+1} = \hat{\psi}_k + h \, v_\theta(\hat{\psi}_k, k h, 1)$. -/
def forwardEulerTrajectory (v : VelocityField E) (x₀ : E) (h : ℝ) : ℕ → E
  | 0 => x₀
  | k + 1 =>
    let xk := forwardEulerTrajectory v x₀ h k
    xk + h • v xk ((k : ℝ) * h) 1

@[simp]
theorem forwardEulerTrajectory_zero (v : VelocityField E) (x₀ : E) (h : ℝ) :
    forwardEulerTrajectory v x₀ h 0 = x₀ := by
  rfl

@[simp]
theorem forwardEulerTrajectory_succ (v : VelocityField E) (x₀ : E) (h : ℝ) (k : ℕ) :
    forwardEulerTrajectory v x₀ h (k + 1) =
      forwardEulerTrajectory v x₀ h k +
        h • v (forwardEulerTrajectory v x₀ h k) ((k : ℝ) * h) 1 := by
  rfl

/-- When the velocity field is the constant scaled target velocity
$v(x, t, \alpha) = \alpha (x_1 - x_0)$, the $k$-th step of uniform forward Euler with step size $h$
lies exactly on the linear interpolant at time $k h$. -/
theorem forwardEulerTrajectory_constTargetVelocity (x₀ x₁ : E) (h : ℝ) (k : ℕ) :
    forwardEulerTrajectory (fun _ _ α ↦ α • targetVelocity x₀ x₁) x₀ h k =
      linearInterpolant x₀ x₁ ((k : ℝ) * h) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [forwardEulerTrajectory_succ, ih, one_smul,
      linearInterpolant_eq_add_smul_targetVelocity,
      linearInterpolant_eq_add_smul_targetVelocity, add_assoc, ← add_smul]
    push_cast
    ring_nf

end EulerSampling

/-! ### Section 5.2.3 & Appendix A/F: Evaluation Metrics and Helmholtz Staircase Wave Residual -/

/-- The Continuous Ranked Probability Score
$\mathrm{CRPS}(F, y) = \int_{-\infty}^{\infty} (F(z) - \mathbf{1}[z \ge y])^2 \, dz$ of a
cumulative distribution function $F : \mathbb{R} \to \mathbb{R}$ relative to an observation
$y \in \mathbb{R}$ (`sec/05exp.tex:96`). -/
noncomputable def crps (F : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ z : ℝ, (F z - if y ≤ z then (1 : ℝ) else 0) ^ 2

theorem crps_def (F : ℝ → ℝ) (y : ℝ) :
    crps F y = ∫ z : ℝ, (F z - if y ≤ z then (1 : ℝ) else 0) ^ 2 := by
  rfl

/-- The Continuous Ranked Probability Score is always non-negative. -/
theorem crps_nonneg (F : ℝ → ℝ) (y : ℝ) :
    0 ≤ crps F y :=
  integral_nonneg (fun _ ↦ sq_nonneg _)

/-- The CRPS of the ideal degenerate step distribution $F_y(z) = \mathbf{1}[z \ge y]$ concentrated
at the ground-truth observation $y$ is zero. -/
@[simp]
theorem crps_step (y : ℝ) :
    crps (fun z ↦ if y ≤ z then (1 : ℝ) else 0) y = 0 := by
  simp [crps]

/-- Mean Squared Error $\mathrm{MSE} = \frac{1}{S} \sum_{j=0}^{S-1} \|\bar{x}_j - y_j\|^2$ over a
dataset of size $S$ (`sec/05exp.tex:103`). -/
noncomputable def mse {E : Type*} [SeminormedAddCommGroup E] {S : ℕ} (xBar y : Fin S → E) : ℝ :=
  (S : ℝ)⁻¹ * ∑ j : Fin S, ‖xBar j - y j‖ ^ 2

theorem mse_def {E : Type*} [SeminormedAddCommGroup E] {S : ℕ} (xBar y : Fin S → E) :
    mse xBar y = (S : ℝ)⁻¹ * ∑ j : Fin S, ‖xBar j - y j‖ ^ 2 := by
  rfl

theorem mse_nonneg {E : Type*} [SeminormedAddCommGroup E] {S : ℕ} (xBar y : Fin S → E) :
    0 ≤ mse xBar y :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg S)) (Finset.sum_nonneg (fun _ _ ↦ sq_nonneg _))

@[simp]
theorem mse_self {E : Type*} [SeminormedAddCommGroup E] {S : ℕ} (y : Fin S → E) :
    mse y y = 0 := by
  simp [mse]

/-- The Spread-Skill Ratio $\mathrm{SSR} = \mathrm{spread} / \sqrt{\mathrm{MSE}}$ comparing
ensemble spread to the root-mean-square error of the ensemble mean (`sec/05exp.tex:105-107`). -/
noncomputable def spreadSkillRatio (spread mseVal : ℝ) : ℝ :=
  spread / Real.sqrt mseVal

theorem spreadSkillRatio_def (spread mseVal : ℝ) :
    spreadSkillRatio spread mseVal = spread / Real.sqrt mseVal := by
  rfl

/-- When the ensemble spread equals the positive RMSE $\sqrt{\mathrm{MSE}} > 0$, the Spread-Skill
Ratio achieves its perfectly calibrated value of $1$ (`sec/05exp.tex:106`). -/
theorem spreadSkillRatio_eq_one_of_calibrated {mseVal : ℝ} (hmse : 0 < mseVal) :
    spreadSkillRatio (Real.sqrt mseVal) mseVal = 1 :=
  div_self (Real.sqrt_ne_zero'.mpr hmse)

/-- Analytical time-dependent pressure evolution $U(t, x) = u(x) e^{-i \omega t}$ for the Helmholtz
Staircase benchmark (`appendix/01dataset.tex:34`). -/
noncomputable def helmholtzWaveEvolution {X : Type*} (u : X → ℂ) (ω : ℝ) (t : ℝ) (x : X) : ℂ :=
  u x * Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ)))

theorem helmholtzWaveEvolution_def {X : Type*} (u : X → ℂ) (ω : ℝ) (t : ℝ) (x : X) :
    helmholtzWaveEvolution u ω t x =
      u x * Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ))) := by
  rfl

/-- First time derivative $\partial_t U(t, x) = -i \omega U(t, x)$ of the Helmholtz Staircase
time-dependent wave evolution. -/
theorem hasDerivAt_helmholtzWaveEvolution {X : Type*} (u : X → ℂ) (ω : ℝ) (t : ℝ) (x : X) :
    HasDerivAt (fun s : ℝ ↦ helmholtzWaveEvolution u ω s x)
      (-(Complex.I * (ω : ℂ)) * helmholtzWaveEvolution u ω t x) t := by
  have hsmul : HasDerivAt (fun s : ℝ ↦ s • (-(Complex.I * (ω : ℂ))))
      ((1 : ℝ) • (-(Complex.I * (ω : ℂ)))) t :=
    (hasDerivAt_id t).smul_const (-(Complex.I * (ω : ℂ)))
  rw [one_smul] at hsmul
  have hfun : (fun s : ℝ ↦ s • (-(Complex.I * (ω : ℂ)))) =
      (fun s : ℝ ↦ -(Complex.I * (ω : ℂ) * (s : ℂ))) := by
    ext s
    rw [Complex.real_smul]
    ring
  rw [hfun] at hsmul
  have hexp : HasDerivAt (fun s : ℝ ↦ Complex.exp (-(Complex.I * (ω : ℂ) * (s : ℂ))))
      (Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ))) * (-(Complex.I * (ω : ℂ)))) t :=
    HasDerivAt.cexp hsmul
  have htot : HasDerivAt (fun s : ℝ ↦ u x * Complex.exp (-(Complex.I * (ω : ℂ) * (s : ℂ))))
      (u x * (Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ))) * (-(Complex.I * (ω : ℂ))))) t :=
    hexp.const_mul (u x)
  have heq : u x * (Complex.exp (-(Complex.I * (ω : ℂ) * (t : ℂ))) * (-(Complex.I * (ω : ℂ)))) =
      -(Complex.I * (ω : ℂ)) * helmholtzWaveEvolution u ω t x := by
    dsimp [helmholtzWaveEvolution]
    ring
  rw [heq] at htot
  exact htot

/-- The analytical Helmholtz Staircase evolution $U(t, x) = u(x) e^{-i \omega t}$ has identically
zero wave-equation PDE residual $\partial_t^2 U(t, x) + \omega^2 U(t, x) = 0$
(`appendix/06physics.tex:8`). -/
theorem helmholtzWaveEvolution_wave_pde_residual {X : Type*} (u : X → ℂ) (ω : ℝ) (t : ℝ) (x : X) :
    deriv (fun s : ℝ ↦ deriv (fun r : ℝ ↦ helmholtzWaveEvolution u ω r x) s) t +
      ((ω : ℂ) ^ 2) * helmholtzWaveEvolution u ω t x = 0 := by
  have h1 : (fun s : ℝ ↦ deriv (fun r : ℝ ↦ helmholtzWaveEvolution u ω r x) s) =
      fun s : ℝ ↦ -(Complex.I * (ω : ℂ)) * helmholtzWaveEvolution u ω s x := by
    ext s
    exact (hasDerivAt_helmholtzWaveEvolution u ω s x).deriv
  have h2 : HasDerivAt (fun s : ℝ ↦ -(Complex.I * (ω : ℂ)) * helmholtzWaveEvolution u ω s x)
      ((-(Complex.I * (ω : ℂ))) * (-(Complex.I * (ω : ℂ)) * helmholtzWaveEvolution u ω t x)) t :=
    (hasDerivAt_helmholtzWaveEvolution u ω t x).const_mul (-(Complex.I * (ω : ℂ)))
  rw [h1, h2.deriv]
  calc
    (-(Complex.I * (ω : ℂ))) * (-(Complex.I * (ω : ℂ)) * helmholtzWaveEvolution u ω t x) +
        (ω : ℂ) ^ 2 * helmholtzWaveEvolution u ω t x
      = (Complex.I ^ 2 + 1) * (ω : ℂ) ^ 2 * helmholtzWaveEvolution u ω t x := by ring
    _ = 0 := by simp [Complex.I_sq]

end Papers.arxiv_2605_26535

end
