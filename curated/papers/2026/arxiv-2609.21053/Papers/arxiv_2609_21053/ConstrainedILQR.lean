module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Haas-Heger and Jur van den Berg,
   "Square Root Gauss-Newton iLQR", arXiv:2609.21053 (v1), https://arxiv.org/abs/2609.21053v1.
   Original paper copyright (c) 2026 Maximilian Haas-Heger and Jur van den Berg, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import Papers.arxiv_2609_21053.StandardILQR
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.IntermediateValue

/-!
# Constrained Augmented-Lagrangian iLQR and Planar Bimanual Kinematic Closure

Formalization of the constrained trajectory optimization formulation via the augmented Lagrangian
method (Section 5, Eqs. `(31)`–`(36)` and Footnote 5) and the planar
bimanual 3-link manipulator kinematic closure and square-root conditioning scaling properties
(Section 6) of Maximilian Haas-Heger and Jur van den Berg,
*Square Root Gauss-Newton iLQR* (`arXiv:2609.21053v1`):

1. **Constrained trajectory optimization and augmented Lagrangian penalty**:
   - Inequality and equality path-constraint feasibility predicates
     `IsInequalityConstraintFeasible`, `IsEqualityConstraintFeasible`, and
     `IsConstrainedFeasibleTrajectory`.
   - Augmented Lagrangian stage penalties `alStageCost` and `alEqualityStageCost`, outer-loop
     dual multiplier projection `alMultiplierUpdate`, penalty scaling `alPenaltyUpdate`,
     nonnegativity, zero-penalty characterization, and the exact identity
     `alStageCost μ lam g x u = (1 / (2 * μ)) * ‖alMultiplierUpdate μ lam (g x u)‖ ^ 2`.
2. **Active-set matrix, Gauss-Newton constraint linearization, and stacked square-root factors**:
   - Diagonal active-set indicator `activeConstraintMatrix` and augmented constraint Jacobian
     `augConstraintMatrix`.
   - Symmetry, idempotence (`D * D = D` and `Dᵀ * D = D`), and positive semidefiniteness of
     `activeConstraintMatrix` (Footnote 5).
   - Exact nominal value and Fréchet derivative agreement `hasFDerivAt_alGaussNewtonModel` of
     the Gauss-Newton constraint quadratic model off the activation kink.
   - Positive-semidefinite constrained cost matrix `constrainedGaussNewtonCostMatrix` and
     stacked square-root matrices `constrainedSqrtStageStackMatrix` and
     `constrainedSqrtTerminalStackMatrix` satisfying `M_tᵀ * M_t = Q_t` and `M_ℓᵀ * M_ℓ = C_ℓ`.
3. **Planar bimanual 3-link manipulator and square-root conditioning scaling**:
   - Forward kinematics `bimanualLeftTip` and `bimanualRightTip`, discrete-time dynamics
     `bimanualDynamics`, kinematic chain closure constraint `bimanualClosureConstraint`, and
     existence of an exact feasible trajectory over the 60-step horizon via the intermediate
     value theorem.
   - Square-root condition-number scaling `l2CondNumber_cholesky_of_linear_growth` showing that
     linear `O(μ)` growth of `Q(μ).l2CondNumber` yields `O(√μ)` growth for any Cholesky factor
     `U(μ)` satisfying `U(μ)ᵀ * U(μ) = Q(μ)`.

## Main declarations

- `IsInequalityConstraintFeasible`, `IsEqualityConstraintFeasible`,
  `IsConstrainedFeasibleTrajectory`.
- `alStageCost`, `alEqualityStageCost`, `alMultiplierUpdate`, `alPenaltyUpdate`,
  `alStageCost_nonneg`, `alStageCost_eq_zero_iff`, `alStageCost_zero_multiplier`,
  `alMultiplierUpdate_nonneg`, `alStageCost_eq_inv_two_mul_norm_sq_alMultiplierUpdate`,
  `alAugmentedTrajectoryCost`, `alAugmentedTrajectoryCost_eq_add`.
- `activeConstraintMatrix`, `augConstraintMatrix`, `isSymm_activeConstraintMatrix`,
  `activeConstraintMatrix_mul_self`, `transpose_activeConstraintMatrix_mul_self`,
  `posSemidef_activeConstraintMatrix`, `alGaussNewtonModel_self`,
  `hasFDerivAt_alGaussNewtonModel`.
- `constrainedGaussNewtonCostMatrix`, `isSymm_constrainedGaussNewtonCostMatrix`,
  `posSemidef_constrainedGaussNewtonCostMatrix`, `constrainedSqrtStageStackMatrix`,
  `constrainedSqrtTerminalStackMatrix`,
  `transpose_constrainedSqrtStageStackMatrix_mul_self`,
  `transpose_constrainedSqrtTerminalStackMatrix_mul_self`.
- `bimanualDynamics`, `bimanualLeftTip`, `bimanualRightTip`, `bimanualClosureConstraint`,
  `bimanualClosureConstraintVec`, `exists_bimanualClosureConstraint_eq_zero`,
  `exists_feasible_bimanual_closure_trajectory`, `l2CondNumber_cholesky_of_linear_growth`,
  `PosDef.l2CondNumber_upperCholesky_bounds_of_linear`.

## Source correspondence

In `source.tex` (`arXiv:2609.21053v1`):
- Section 5 (`\label{sec:constraints}`,
  Eqs. `\eqref{eq:constrainedproblem}`–`\eqref{eq:lambdaupdate}`, line 406):
  `IsInequalityConstraintFeasible`, `IsEqualityConstraintFeasible`,
  `IsConstrainedFeasibleTrajectory`, `alStageCost`, `alEqualityStageCost`, `alMultiplierUpdate`,
  `alPenaltyUpdate`, `alStageCost_nonneg`, `alStageCost_eq_zero_iff`,
  `alStageCost_zero_multiplier`, `alMultiplierUpdate_nonneg`,
  `alStageCost_eq_inv_two_mul_norm_sq_alMultiplierUpdate`, `alAugmentedTrajectoryCost`.
- Section 5 (`\label{sec:constraints}`,
  Eqs. `\eqref{eq:augmented_cost}`–`\eqref{eq:matrixmconstrained}`, Footnote 5):
  `activeConstraintMatrix`, `augConstraintMatrix`, `isSymm_activeConstraintMatrix`,
  `activeConstraintMatrix_mul_self`, `transpose_activeConstraintMatrix_mul_self`,
  `posSemidef_activeConstraintMatrix`, `alGaussNewtonModel_self`,
  `hasFDerivAt_alGaussNewtonModel`, `constrainedGaussNewtonCostMatrix`,
  `posSemidef_constrainedGaussNewtonCostMatrix`, `constrainedSqrtStageStackMatrix`,
  `constrainedSqrtTerminalStackMatrix`,
  `transpose_constrainedSqrtStageStackMatrix_mul_self`,
  `transpose_constrainedSqrtTerminalStackMatrix_mul_self`.
- Section 6: `bimanualDynamics`, `bimanualLeftTip`,
  `bimanualRightTip`, `bimanualClosureConstraint`, `bimanualClosureConstraintVec`,
  `exists_bimanualClosureConstraint_eq_zero`, `exists_feasible_bimanual_closure_trajectory`,
  `l2CondNumber_cholesky_of_linear_growth`, `PosDef.l2CondNumber_upperCholesky_bounds_of_linear`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Matrix PaperLib Set
open scoped Asymptotics InnerProductSpace Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2609_21053

private abbrev euclidCoordCLM {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : Fin d ↦ ℝ) i

/-! ### 1. Constrained Trajectory Optimization and Augmented Lagrangian Penalty -/

section AugmentedLagrangian

variable {n m p : ℕ}

/-- Componentwise inequality path-constraint feasibility `g_t(x_t, u_t) ≤ 0` for all stages
`0 ≤ t < ℓ`. -/
def IsInequalityConstraintFeasible
    (g : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (ℓ : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ t < ℓ, ∀ i : Fin p, (g t (x t) (u t)).ofLp i ≤ 0

/-- Definitional expansion of `IsInequalityConstraintFeasible`. -/
theorem isInequalityConstraintFeasible_def
    (g : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (ℓ : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    IsInequalityConstraintFeasible g ℓ x u ↔
      ∀ t < ℓ, ∀ i : Fin p, (g t (x t) (u t)).ofLp i ≤ 0 := by
  unfold IsInequalityConstraintFeasible; rfl

/-- Characterization of `IsInequalityConstraintFeasible`. -/
@[simp, grind =]
theorem isInequalityConstraintFeasible_iff
    (g : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (ℓ : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    IsInequalityConstraintFeasible g ℓ x u ↔
      ∀ t < ℓ, ∀ i : Fin p, (g t (x t) (u t)).ofLp i ≤ 0 :=
  isInequalityConstraintFeasible_def g ℓ x u

/-- Equality path-constraint feasibility `h_t(x_t, u_t) = 0` for all stages `0 ≤ t < ℓ`. -/
def IsEqualityConstraintFeasible
    (h : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (ℓ : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ t < ℓ, h t (x t) (u t) = 0

/-- Definitional expansion of `IsEqualityConstraintFeasible`. -/
theorem isEqualityConstraintFeasible_def
    (h : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (ℓ : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    IsEqualityConstraintFeasible h ℓ x u ↔ ∀ t < ℓ, h t (x t) (u t) = 0 := by
  unfold IsEqualityConstraintFeasible; rfl

/-- Characterization of `IsEqualityConstraintFeasible`. -/
@[simp, grind =]
theorem isEqualityConstraintFeasible_iff
    (h : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (ℓ : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    IsEqualityConstraintFeasible h ℓ x u ↔ ∀ t < ℓ, h t (x t) (u t) = 0 :=
  isEqualityConstraintFeasible_def h ℓ x u

/-- Combined dynamics, initial-condition `x 0 = x₀`, and inequality-constraint feasibility for a
trajectory `(x, u)` over horizon `ℓ`. -/
def IsConstrainedFeasibleTrajectory
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (x₀ : EuclideanSpace ℝ (Fin n)) (ℓ : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) : Prop :=
  x 0 = x₀ ∧ IsFeasibleTrajectory f ℓ x u ∧ IsInequalityConstraintFeasible g ℓ x u

/-- Definitional expansion of `IsConstrainedFeasibleTrajectory`. -/
theorem isConstrainedFeasibleTrajectory_def
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (x₀ : EuclideanSpace ℝ (Fin n)) (ℓ : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    IsConstrainedFeasibleTrajectory f g x₀ ℓ x u ↔
      x 0 = x₀ ∧ IsFeasibleTrajectory f ℓ x u ∧ IsInequalityConstraintFeasible g ℓ x u := by
  unfold IsConstrainedFeasibleTrajectory; rfl

/-- Characterization of `IsConstrainedFeasibleTrajectory`. -/
@[simp, grind =]
theorem isConstrainedFeasibleTrajectory_iff
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (g : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (x₀ : EuclideanSpace ℝ (Fin n)) (ℓ : ℕ)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    IsConstrainedFeasibleTrajectory f g x₀ ℓ x u ↔
      x 0 = x₀ ∧ IsFeasibleTrajectory f ℓ x u ∧ IsInequalityConstraintFeasible g ℓ x u :=
  isConstrainedFeasibleTrajectory_def f g x₀ ℓ x u

/-- Augmented Lagrangian stage penalty
`c_t^+(x, u) = (μ / 2) * ‖max(0, λ_t / μ + g_t(x, u))‖²` for inequality constraints
`g_t(x, u) ≤ 0`. -/
def alStageCost (μ : ℝ) (lam : EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (μ / 2 : ℝ) * ∑ i : Fin p, (max (0 : ℝ) (lam.ofLp i / μ + (g x u).ofLp i)) ^ 2

/-- Definitional expansion of `alStageCost`. -/
theorem alStageCost_def (μ : ℝ) (lam : EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    alStageCost μ lam g x u =
      (μ / 2 : ℝ) * ∑ i : Fin p, (max (0 : ℝ) (lam.ofLp i / μ + (g x u).ofLp i)) ^ 2 := by
  unfold alStageCost; rfl

/-- Evaluation of `alStageCost`. -/
@[simp, grind =]
theorem alStageCost_apply (μ : ℝ) (lam : EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    alStageCost μ lam g x u =
      (μ / 2 : ℝ) * ∑ i : Fin p, (max (0 : ℝ) (lam.ofLp i / μ + (g x u).ofLp i)) ^ 2 :=
  alStageCost_def μ lam g x u

/-- Augmented Lagrangian stage penalty
`c_t^+(x, u) = (μ / 2) * ‖λ_t / μ + h_t(x, u)‖²` for equality constraints `h_t(x, u) = 0`. -/
def alEqualityStageCost (μ : ℝ) (lam : EuclideanSpace ℝ (Fin p))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  (μ / 2 : ℝ) * ∑ i : Fin p, (lam.ofLp i / μ + (h x u).ofLp i) ^ 2

/-- Definitional expansion of `alEqualityStageCost`. -/
theorem alEqualityStageCost_def (μ : ℝ) (lam : EuclideanSpace ℝ (Fin p))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    alEqualityStageCost μ lam h x u =
      (μ / 2 : ℝ) * ∑ i : Fin p, (lam.ofLp i / μ + (h x u).ofLp i) ^ 2 := by
  unfold alEqualityStageCost; rfl

/-- Evaluation of `alEqualityStageCost`. -/
@[simp, grind =]
theorem alEqualityStageCost_apply (μ : ℝ) (lam : EuclideanSpace ℝ (Fin p))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    alEqualityStageCost μ lam h x u =
      (μ / 2 : ℝ) * ∑ i : Fin p, (lam.ofLp i / μ + (h x u).ofLp i) ^ 2 :=
  alEqualityStageCost_def μ lam h x u

/-- Outer-loop Lagrange multiplier update `λ_t ← max(0, λ_t + μ g_t(x_t, u_t))` applied
componentwise. -/
def alMultiplierUpdate (μ : ℝ) (lam gVal : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun i ↦ max (0 : ℝ) (lam.ofLp i + μ * gVal.ofLp i)

/-- Definitional expansion of `alMultiplierUpdate`. -/
theorem alMultiplierUpdate_def (μ : ℝ) (lam gVal : EuclideanSpace ℝ (Fin p)) :
    alMultiplierUpdate μ lam gVal =
      WithLp.toLp 2 fun i ↦ max (0 : ℝ) (lam.ofLp i + μ * gVal.ofLp i) := by
  unfold alMultiplierUpdate; rfl

/-- Coordinatewise evaluation of `alMultiplierUpdate`. -/
@[simp, grind =]
theorem alMultiplierUpdate_apply (μ : ℝ) (lam gVal : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    (alMultiplierUpdate μ lam gVal).ofLp i = max (0 : ℝ) (lam.ofLp i + μ * gVal.ofLp i) := by
  rw [alMultiplierUpdate_def]

/-- Outer-loop penalty parameter update `μ ← φ * μ`. -/
def alPenaltyUpdate (φ μ : ℝ) : ℝ := φ * μ

/-- Definitional expansion of `alPenaltyUpdate`. -/
theorem alPenaltyUpdate_def (φ μ : ℝ) : alPenaltyUpdate φ μ = φ * μ := by
  unfold alPenaltyUpdate; rfl

/-- Evaluation of `alPenaltyUpdate`. -/
@[simp, grind =]
theorem alPenaltyUpdate_apply (φ μ : ℝ) : alPenaltyUpdate φ μ = φ * μ :=
  alPenaltyUpdate_def φ μ

/-- Nonnegativity of `alStageCost` for nonnegative penalty parameter `μ ≥ 0`. -/
theorem alStageCost_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (lam : EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    0 ≤ alStageCost μ lam g x u := by
  rw [alStageCost_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For `μ > 0`, `alStageCost μ lam g x u = 0` if and only if every shifted constraint
`λ_i / μ + g_i(x, u)` is nonpositive. -/
theorem alStageCost_eq_zero_iff {μ : ℝ} (hμ : 0 < μ) (lam : EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    alStageCost μ lam g x u = 0 ↔ ∀ i : Fin p, lam.ofLp i / μ + (g x u).ofLp i ≤ 0 := by
  rw [alStageCost_def, mul_eq_zero, or_iff_right (by positivity)]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h i ↦ ?_, fun h i _ ↦ ?_⟩
  · have hi : max (0 : ℝ) (lam.ofLp i / μ + (g x u).ofLp i) = 0 :=
      sq_eq_zero_iff.mp (h i (Finset.mem_univ i))
    exact max_eq_left_iff.mp hi
  · rw [max_eq_left (h i), sq, mul_zero]

/-- At zero Lagrange multiplier `λ = 0`, `alStageCost` reduces to the quadratic exterior penalty
`(μ / 2) * ∑ i, max(0, g_i(x, u))²`. -/
theorem alStageCost_zero_multiplier (μ : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    alStageCost μ 0 g x u = (μ / 2 : ℝ) * ∑ i : Fin p, (max (0 : ℝ) ((g x u).ofLp i)) ^ 2 := by
  simp

/-- Nonnegativity of `alEqualityStageCost` for `μ ≥ 0`. -/
theorem alEqualityStageCost_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (lam : EuclideanSpace ℝ (Fin p))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    0 ≤ alEqualityStageCost μ lam h x u := by
  rw [alEqualityStageCost_def]
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- For `μ > 0`, `alEqualityStageCost μ lam h x u = 0` if and only if `λ_i / μ + h_i(x, u) = 0`
for all `i`. -/
theorem alEqualityStageCost_eq_zero_iff {μ : ℝ} (hμ : 0 < μ) (lam : EuclideanSpace ℝ (Fin p))
    (h : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    alEqualityStageCost μ lam h x u = 0 ↔ ∀ i : Fin p, lam.ofLp i / μ + (h x u).ofLp i = 0 := by
  rw [alEqualityStageCost_def, mul_eq_zero, or_iff_right (by positivity)]
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  exact ⟨fun h0 i ↦ sq_eq_zero_iff.mp (h0 i (Finset.mem_univ i)),
    fun h0 i _ ↦ by rw [h0 i, sq, mul_zero]⟩

/-- Every coordinate of `alMultiplierUpdate μ lam gVal` is nonnegative. -/
theorem alMultiplierUpdate_nonneg (μ : ℝ) (lam gVal : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    0 ≤ (alMultiplierUpdate μ lam gVal).ofLp i :=
  le_max_left _ _

/-- Identity linking the augmented Lagrangian stage cost to the Euclidean norm squared of the
updated multiplier vector `λ^+ = max(0, λ + μ g(x, u))`:
`c_t^+(x, u) = (1 / (2 * μ)) * ‖λ^+‖²` for `μ > 0`. -/
theorem alStageCost_eq_inv_two_mul_norm_sq_alMultiplierUpdate {μ : ℝ} (hμ : 0 < μ)
    (lam : EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    alStageCost μ lam g x u =
      (1 / (2 * μ)) * ‖alMultiplierUpdate μ lam (g x u)‖ ^ 2 := by
  rw [alStageCost_def, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, alMultiplierUpdate_apply]
  have hterm : ∀ i : Fin p,
      max (0 : ℝ) (lam.ofLp i + μ * (g x u).ofLp i) =
        μ * max (0 : ℝ) (lam.ofLp i / μ + (g x u).ofLp i) := by
    intro i
    have hlin : lam.ofLp i + μ * (g x u).ofLp i = μ * (lam.ofLp i / μ + (g x u).ofLp i) := by
      field_simp
    rw [hlin, mul_max_of_nonneg _ _ hμ.le, mul_zero]
  simp_rw [hterm, mul_pow, ← Finset.mul_sum]
  field_simp

/-- Strict penalty growth `μ < φ * μ` when `φ > 1` and `μ > 0`. -/
theorem alPenaltyUpdate_gt {φ μ : ℝ} (hφ : 1 < φ) (hμ : 0 < μ) :
    μ < alPenaltyUpdate φ μ := by
  rw [alPenaltyUpdate_def]
  nlinarith

/-- Total augmented Lagrangian trajectory cost under dynamics `f` summing
`c_t(x_t, u_t) + c_t^+(x_t, u_t)` over `0 ≤ t < ℓ` plus the terminal cost `c_ℓ(x_ℓ)`. -/
def alAugmentedTrajectoryCost
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (c : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (μ : ℝ) (lam : ℕ → EuclideanSpace ℝ (Fin p))
    (cTerm : EuclideanSpace ℝ (Fin n) → ℝ) (ℓ : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  trajectoryCost f (fun t xₜ uₜ ↦ c t xₜ uₜ + alStageCost μ (lam t) (g t) xₜ uₜ) cTerm ℓ x₀ u

/-- Definitional expansion of `alAugmentedTrajectoryCost`. -/
theorem alAugmentedTrajectoryCost_def
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (c : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (μ : ℝ) (lam : ℕ → EuclideanSpace ℝ (Fin p))
    (cTerm : EuclideanSpace ℝ (Fin n) → ℝ) (ℓ : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    alAugmentedTrajectoryCost f c g μ lam cTerm ℓ x₀ u =
      trajectoryCost f
        (fun t xₜ uₜ ↦ c t xₜ uₜ + alStageCost μ (lam t) (g t) xₜ uₜ) cTerm ℓ x₀ u := by
  unfold alAugmentedTrajectoryCost; rfl

/-- Evaluation of `alAugmentedTrajectoryCost`. -/
@[simp, grind =]
theorem alAugmentedTrajectoryCost_apply
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (c : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (μ : ℝ) (lam : ℕ → EuclideanSpace ℝ (Fin p))
    (cTerm : EuclideanSpace ℝ (Fin n) → ℝ) (ℓ : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    alAugmentedTrajectoryCost f c g μ lam cTerm ℓ x₀ u =
      trajectoryCost f (fun t xₜ uₜ ↦ c t xₜ uₜ + alStageCost μ (lam t) (g t) xₜ uₜ) cTerm ℓ x₀ u :=
  alAugmentedTrajectoryCost_def f c g μ lam cTerm ℓ x₀ u

/-- Splitting `alAugmentedTrajectoryCost` into the base `trajectoryCost` plus the sum of
augmented Lagrangian stage penalties along `Dynamics.stateRollout f x₀ u`. -/
theorem alAugmentedTrajectoryCost_eq_add
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (c : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (g : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (μ : ℝ) (lam : ℕ → EuclideanSpace ℝ (Fin p))
    (cTerm : EuclideanSpace ℝ (Fin n) → ℝ) (ℓ : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    alAugmentedTrajectoryCost f c g μ lam cTerm ℓ x₀ u =
      trajectoryCost f c cTerm ℓ x₀ u +
        ∑ t ∈ Finset.range ℓ,
          alStageCost μ (lam t) (g t) (Dynamics.stateRollout f x₀ u t) (u t) := by
  simp only [alAugmentedTrajectoryCost_def, trajectoryCost_def, Finset.sum_add_distrib]
  ring

end AugmentedLagrangian

/-! ### 2. Active-Set Matrix, Gauss-Newton Constraint Model, and Constrained Stacked Matrix -/

section ConstrainedGaussNewton

variable {k n m p : ℕ}

/-- Diagonal active-set indicator matrix `D_t = diag(λ_t / μ + g_t(x*_t, u*_t) > 0) ∈ ℝ^{p × p}`
with diagonal entry `1` for strictly active constraints and `0` otherwise. -/
def activeConstraintMatrix (μ : ℝ) (lam gStar : EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin p) (Fin p) ℝ :=
  Matrix.diagonal fun i ↦ if 0 < lam.ofLp i / μ + gStar.ofLp i then 1 else 0

/-- Definitional expansion of `activeConstraintMatrix`. -/
theorem activeConstraintMatrix_def (μ : ℝ) (lam gStar : EuclideanSpace ℝ (Fin p)) :
    activeConstraintMatrix μ lam gStar =
      Matrix.diagonal fun i ↦ if 0 < lam.ofLp i / μ + gStar.ofLp i then 1 else 0 := by
  unfold activeConstraintMatrix; rfl

/-- Entrywise evaluation of `activeConstraintMatrix`. -/
@[simp, grind =]
theorem activeConstraintMatrix_apply (μ : ℝ) (lam gStar : EuclideanSpace ℝ (Fin p))
    (i j : Fin p) :
    activeConstraintMatrix μ lam gStar i j =
      (Matrix.diagonal fun r ↦ if 0 < lam.ofLp r / μ + gStar.ofLp r then 1 else 0) i j := by
  rw [activeConstraintMatrix_def]

/-- Diagonal entry of `activeConstraintMatrix` for a strictly active constraint. -/
theorem activeConstraintMatrix_diag_active {μ : ℝ} {lam gStar : EuclideanSpace ℝ (Fin p)}
    {i : Fin p} (hi : 0 < lam.ofLp i / μ + gStar.ofLp i) :
    activeConstraintMatrix μ lam gStar i i = 1 := by
  simp [hi]

/-- Diagonal entry of `activeConstraintMatrix` for an inactive constraint. -/
theorem activeConstraintMatrix_diag_inactive {μ : ℝ} {lam gStar : EuclideanSpace ℝ (Fin p)}
    {i : Fin p} (hi : lam.ofLp i / μ + gStar.ofLp i ≤ 0) :
    activeConstraintMatrix μ lam gStar i i = 0 := by
  simp [not_lt.mpr hi]

/-- For `μ > 0`, `activeConstraintMatrix μ lam gStar` coincides with the diagonal indicator of
`0 < λ_i + μ g_i(x*_t, u*_t)`. -/
theorem activeConstraintMatrix_eq_diagonal_mul {μ : ℝ} (hμ : 0 < μ)
    (lam gStar : EuclideanSpace ℝ (Fin p)) :
    activeConstraintMatrix μ lam gStar =
      Matrix.diagonal fun i ↦ if 0 < lam.ofLp i + μ * gStar.ofLp i then 1 else 0 := by
  rw [activeConstraintMatrix_def]
  congr 1
  ext i
  have hiff : 0 < lam.ofLp i / μ + gStar.ofLp i ↔ 0 < lam.ofLp i + μ * gStar.ofLp i := by
    have hmul : μ * (lam.ofLp i / μ + gStar.ofLp i) = lam.ofLp i + μ * gStar.ofLp i := by
      field_simp
    rw [← hmul]
    exact (mul_pos_iff_of_pos_left hμ).symm
  simp only [hiff]

/-- Augmented constraint Jacobian matrix
`G_t = [∇_u g_t, ∇_x g_t, λ_t / μ + g_t] |_{x*_t, u*_t} ∈ ℝ^{p × (m + (n + 1))}`. -/
def augConstraintMatrix
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (μ : ℝ) (lam : EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin n)) (uStar : EuclideanSpace ℝ (Fin m)) :
    Matrix (Fin p) (Fin (m + (n + 1))) ℝ :=
  augResidualMatrix (partialJacobianU g xStar uStar) (partialJacobianX g xStar uStar)
    (fun i ↦ lam.ofLp i / μ + (g xStar uStar).ofLp i)

/-- Definitional expansion of `augConstraintMatrix`. -/
theorem augConstraintMatrix_def
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (μ : ℝ) (lam : EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin n)) (uStar : EuclideanSpace ℝ (Fin m)) :
    augConstraintMatrix g μ lam xStar uStar =
      augResidualMatrix (partialJacobianU g xStar uStar) (partialJacobianX g xStar uStar)
        (fun i ↦ lam.ofLp i / μ + (g xStar uStar).ofLp i) := by
  unfold augConstraintMatrix; rfl

/-- Entrywise evaluation of `augConstraintMatrix`. -/
@[simp, grind =]
theorem augConstraintMatrix_apply
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (μ : ℝ) (lam : EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin n)) (uStar : EuclideanSpace ℝ (Fin m))
    (i : Fin p) (c : Fin (m + (n + 1))) :
    augConstraintMatrix g μ lam xStar uStar i c =
      augResidualMatrix (partialJacobianU g xStar uStar) (partialJacobianX g xStar uStar)
        (fun r ↦ lam.ofLp r / μ + (g xStar uStar).ofLp r) i c := by
  rw [augConstraintMatrix_def]

/-- Action of `augConstraintMatrix g μ lam xStar uStar` on `[δu; δx; α]`. -/
@[simp, grind =]
theorem augConstraintMatrix_mulVec_augControlStateVec
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (μ : ℝ) (lam : EuclideanSpace ℝ (Fin p))
    (xStar δx : EuclideanSpace ℝ (Fin n)) (uStar δu : EuclideanSpace ℝ (Fin m)) (α : ℝ) :
    augConstraintMatrix g μ lam xStar uStar *ᵥ augControlStateVec δu δx α =
      partialJacobianU g xStar uStar *ᵥ δu.ofLp +
        partialJacobianX g xStar uStar *ᵥ δx.ofLp +
        α • (fun i ↦ lam.ofLp i / μ + (g xStar uStar).ofLp i) := by
  rw [augConstraintMatrix_def, augResidualMatrix_mulVec_augControlStateVec]

/-- Footnote 5 (symmetry): `activeConstraintMatrix` is symmetric (`D_tᵀ = D_t`). -/
theorem isSymm_activeConstraintMatrix (μ : ℝ) (lam gStar : EuclideanSpace ℝ (Fin p)) :
    (activeConstraintMatrix μ lam gStar).IsSymm := by
  rw [Matrix.IsSymm, activeConstraintMatrix_def, Matrix.diagonal_transpose]

/-- Footnote 5 (idempotence): `D_t * D_t = D_t`. -/
theorem activeConstraintMatrix_mul_self (μ : ℝ) (lam gStar : EuclideanSpace ℝ (Fin p)) :
    activeConstraintMatrix μ lam gStar * activeConstraintMatrix μ lam gStar =
      activeConstraintMatrix μ lam gStar := by
  rw [activeConstraintMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1
  ext i
  split_ifs <;> norm_num

/-- Footnote 5 (Gram idempotence): `D_tᵀ * D_t = D_t`. -/
theorem transpose_activeConstraintMatrix_mul_self (μ : ℝ) (lam gStar : EuclideanSpace ℝ (Fin p)) :
    (activeConstraintMatrix μ lam gStar)ᵀ * activeConstraintMatrix μ lam gStar =
      activeConstraintMatrix μ lam gStar := by
  rw [(isSymm_activeConstraintMatrix μ lam gStar).eq, activeConstraintMatrix_mul_self]

/-- Positive semidefiniteness of `activeConstraintMatrix`. -/
theorem posSemidef_activeConstraintMatrix (μ : ℝ) (lam gStar : EuclideanSpace ℝ (Fin p)) :
    (activeConstraintMatrix μ lam gStar).PosSemidef := by
  rw [activeConstraintMatrix_def]
  exact Matrix.PosSemidef.diagonal fun i ↦ by split_ifs <;> norm_num

/-- At `(xStar, uStar)`, the Gauss-Newton constraint quadratic model evaluates exactly to
`alStageCost μ lam g xStar uStar`. -/
theorem alGaussNewtonModel_self (μ : ℝ) (lam : EuclideanSpace ℝ (Fin p))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p))
    (xStar : EuclideanSpace ℝ (Fin n)) (uStar : EuclideanSpace ℝ (Fin m)) :
    (μ / 2 : ℝ) *
        (augControlStateVec (0 : EuclideanSpace ℝ (Fin m)) (0 : EuclideanSpace ℝ (Fin n)) 1 ⬝ᵥ
          (((augConstraintMatrix g μ lam xStar uStar)ᵀ *
            activeConstraintMatrix μ lam (g xStar uStar) *
            augConstraintMatrix g μ lam xStar uStar) *ᵥ
            augControlStateVec 0 0 1)) =
      alStageCost μ lam g xStar uStar := by
  rw [← gaussNewtonCostMatrix_def, dotProduct_gaussNewtonCostMatrix_mulVec,
    augConstraintMatrix_mulVec_augControlStateVec, alStageCost_def]
  simp only [WithLp.ofLp_zero, Matrix.mulVec_zero, zero_add, one_smul, activeConstraintMatrix_def,
    Matrix.mulVec_diagonal, dotProduct]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  split_ifs with hpos
  · rw [max_eq_right hpos.le, sq]
    ring
  · rw [max_eq_left (not_lt.mp hpos)]
    ring

private lemma hasFDerivAt_max_zero_sq_comp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℝ} {φ' : E →L[ℝ] ℝ} {z₀ : E}
    (hφ : HasFDerivAt φ φ' z₀) (hne : φ z₀ ≠ 0) :
    HasFDerivAt (fun z ↦ (max (0 : ℝ) (φ z)) ^ 2)
      ((if 0 < φ z₀ then (2 * φ z₀) else 0) • φ') z₀ := by
  rcases lt_trichotomy 0 (φ z₀) with hpos | heq | hneg
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpos h)]
    have hev : (fun z ↦ (max (0 : ℝ) (φ z)) ^ 2) =ᶠ[𝓝 z₀] (fun z ↦ (φ z) ^ 2) := by
      filter_upwards [hφ.continuousAt.eventually (lt_mem_nhds hpos)] with z hz
      rw [max_eq_right hz.le]
    have hsq : HasFDerivAt (fun z ↦ (φ z) ^ 2) ((2 * φ z₀) • φ') z₀ := by
      simpa [sq, Pi.mul_def, two_mul, add_smul] using HasFDerivAt.mul hφ hφ
    exact hsq.congr_of_eventuallyEq hev
  · exact absurd heq.symm hne
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hneg.le))]
    have hev : (fun z ↦ (max (0 : ℝ) (φ z)) ^ 2) =ᶠ[𝓝 z₀] (fun _ ↦ (0 : ℝ)) := by
      filter_upwards [hφ.continuousAt.eventually (gt_mem_nhds hneg)] with z hz
      rw [max_eq_left hz.le, sq, mul_zero]
    rw [zero_smul]
    exact (hasFDerivAt_const (0 : ℝ) z₀).congr_of_eventuallyEq hev

/-- **Exact first-order agreement of the Gauss-Newton augmented Lagrangian cost model**: when
`μ > 0`, `g` is differentiable at `(xStar, uStar)`, and no constraint sits on the activation kink
`λ_i / μ + g_i(xStar, uStar) = 0`, the Gauss-Newton constraint quadratic model has the exact
Fréchet derivative of `Function.uncurry (alStageCost μ lam g)` at `(xStar, uStar)`. -/
theorem hasFDerivAt_alGaussNewtonModel {μ : ℝ} (hμ : 0 < μ) (lam : EuclideanSpace ℝ (Fin p))
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p)}
    {xStar : EuclideanSpace ℝ (Fin n)} {uStar : EuclideanSpace ℝ (Fin m)}
    (hg : DifferentiableAt ℝ (Function.uncurry g) (xStar, uStar))
    (hkink : ∀ i : Fin p, lam.ofLp i / μ + (g xStar uStar).ofLp i ≠ 0) :
    HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        (μ / 2 : ℝ) *
          (augControlStateVec (q.2 - uStar) (q.1 - xStar) 1 ⬝ᵥ
            (((augConstraintMatrix g μ lam xStar uStar)ᵀ *
              activeConstraintMatrix μ lam (g xStar uStar) *
              augConstraintMatrix g μ lam xStar uStar) *ᵥ
              augControlStateVec (q.2 - uStar) (q.1 - xStar) 1)))
      (fderiv ℝ (Function.uncurry (alStageCost μ lam g)) (xStar, uStar))
      (xStar, uStar) := by
  let D := activeConstraintMatrix μ lam (g xStar uStar)
  let G := augConstraintMatrix g μ lam xStar uStar
  let r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin p) :=
    fun x u ↦ WithLp.toLp 2 fun i ↦ lam.ofLp i / μ + (g x u).ofLp i
  have hr_diff : DifferentiableAt ℝ (Function.uncurry r) (xStar, uStar) := by
    have hconst : DifferentiableAt ℝ
        (fun _ : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          WithLp.toLp 2 fun i : Fin p ↦ lam.ofLp i / μ) (xStar, uStar) :=
      differentiableAt_const _
    exact hconst.add hg
  have hjacU : partialJacobianU r xStar uStar = partialJacobianU g xStar uStar := by
    ext i j
    have hlin : (fun u ↦ r xStar u) =
        fun u ↦ (WithLp.toLp 2 fun s : Fin p ↦ lam.ofLp s / μ) + g xStar u := rfl
    rw [partialJacobianU_def, partialJacobianU_def, euclidJacobian_def, euclidJacobian_def,
      hlin, fderiv_const_add]
  have hjacX : partialJacobianX r xStar uStar = partialJacobianX g xStar uStar := by
    ext i j
    have hlin : (fun x ↦ r x uStar) =
        fun x ↦ (WithLp.toLp 2 fun s : Fin p ↦ lam.ofLp s / μ) + g x uStar := rfl
    rw [partialJacobianX_def, partialJacobianX_def, euclidJacobian_def, euclidJacobian_def,
      hlin, fderiv_const_add]
  have hG_eq : G = residualLinearMatrix r xStar uStar := by
    dsimp [G]
    rw [residualLinearMatrix_def, augConstraintMatrix_def, hjacU, hjacX]
  have hD_symm : D.IsSymm := isSymm_activeConstraintMatrix μ lam (g xStar uStar)
  have hmodel_eq :
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        (μ / 2 : ℝ) *
          (augControlStateVec (q.2 - uStar) (q.1 - xStar) 1 ⬝ᵥ
            ((Gᵀ * D * G) *ᵥ augControlStateVec (q.2 - uStar) (q.1 - xStar) 1))) =
      (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
        μ * ((1 / 2 : ℝ) *
          ((residualLinearMatrix r xStar uStar *ᵥ
            augControlStateVec (q.2 - uStar) (q.1 - xStar) 1) ⬝ᵥ
            (D *ᵥ (residualLinearMatrix r xStar uStar *ᵥ
              augControlStateVec (q.2 - uStar) (q.1 - xStar) 1))))) := by
    ext q
    rw [← gaussNewtonCostMatrix_def, dotProduct_gaussNewtonCostMatrix_mulVec, ← hG_eq]
    ring
  have hval0 :
      WithLp.toLp 2 (residualLinearMatrix r xStar uStar *ᵥ
        augControlStateVec (uStar - uStar) (xStar - xStar) 1) = r xStar uStar := by
    ext i
    rw [residualLinearMatrix_mulVec_augControlStateVec]
    simp
  have hlin_fderiv :
      HasFDerivAt
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          WithLp.toLp 2 (residualLinearMatrix r xStar uStar *ᵥ
            augControlStateVec (q.2 - uStar) (q.1 - xStar) 1))
        (fderiv ℝ (Function.uncurry r) (xStar, uStar)) (xStar, uStar) := by
    have hL_eq :
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          WithLp.toLp 2 (residualLinearMatrix r xStar uStar *ᵥ
            augControlStateVec (q.2 - uStar) (q.1 - xStar) 1)) =
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          r xStar uStar + (fderiv ℝ (Function.uncurry r) (xStar, uStar)) (q - (xStar, uStar))) := by
      ext q i
      have hpair : q - (xStar, uStar) = (q.1 - xStar, q.2 - uStar) := rfl
      rw [hpair, fderiv_uncurry_eq_partialJacobian hr_diff,
        residualLinearMatrix_mulVec_augControlStateVec]
      simp [Matrix.toLpLin_apply, add_comm]
    rw [hL_eq]
    simpa using
      ((fderiv ℝ (Function.uncurry r) (xStar, uStar)).hasFDerivAt.comp (xStar, uStar)
        ((hasFDerivAt_id (xStar, uStar)).sub_const (xStar, uStar))).const_add (r xStar uStar)
  have hgn_fderiv :
      HasFDerivAt
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          (1 / 2 : ℝ) *
            ((residualLinearMatrix r xStar uStar *ᵥ
              augControlStateVec (q.2 - uStar) (q.1 - xStar) 1) ⬝ᵥ
              (D *ᵥ (residualLinearMatrix r xStar uStar *ᵥ
                augControlStateVec (q.2 - uStar) (q.1 - xStar) 1))))
        ((innerSL ℝ (WithLp.toLp 2 (D *ᵥ (r xStar uStar).ofLp))).comp
          (fderiv ℝ (Function.uncurry r) (xStar, uStar)))
        (xStar, uStar) := by
    have hcomp := hasFDerivAt_weightedLeastSquares_comp (W := D) hD_symm hlin_fderiv
    have hval0_ofLp :
        (WithLp.toLp 2 (residualLinearMatrix r xStar uStar *ᵥ
          augControlStateVec ((xStar, uStar).2 - uStar) ((xStar, uStar).1 - xStar) 1)).ofLp =
        (r xStar uStar).ofLp := congrArg WithLp.ofLp hval0
    rw [hval0_ofLp] at hcomp
    exact hcomp
  have hal_fderiv :
      HasFDerivAt (Function.uncurry (alStageCost μ lam g))
        (μ • ((innerSL ℝ (WithLp.toLp 2 (D *ᵥ (r xStar uStar).ofLp))).comp
          (fderiv ℝ (Function.uncurry r) (xStar, uStar))))
        (xStar, uStar) := by
    have hcoord : ∀ i : Fin p,
        HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          (Function.uncurry r q).ofLp i)
          ((euclidCoordCLM i).comp (fderiv ℝ (Function.uncurry r) (xStar, uStar)))
          (xStar, uStar) :=
      fun i ↦ (euclidCoordCLM i).hasFDerivAt.comp (xStar, uStar) hr_diff.hasFDerivAt
    have hsum :
        HasFDerivAt (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          ∑ i : Fin p, (max (0 : ℝ) ((Function.uncurry r q).ofLp i)) ^ 2)
          (∑ i : Fin p,
            (if 0 < (r xStar uStar).ofLp i then 2 * (r xStar uStar).ofLp i else 0) •
              ((euclidCoordCLM i).comp (fderiv ℝ (Function.uncurry r) (xStar, uStar))))
          (xStar, uStar) :=
      HasFDerivAt.fun_sum fun i _ ↦ hasFDerivAt_max_zero_sq_comp (hcoord i) (hkink i)
    have hrew : Function.uncurry (alStageCost μ lam g) =
        fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) ↦
          (μ / 2 : ℝ) * ∑ i : Fin p, (max (0 : ℝ) ((Function.uncurry r q).ofLp i)) ^ 2 := by
      ext ⟨x, u⟩
      rfl
    rw [hrew]
    refine (hsum.const_smul (μ / 2 : ℝ)).congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    have hD_mul : D =
        Matrix.diagonal fun i ↦ if 0 < lam.ofLp i + μ * (g xStar uStar).ofLp i then 1 else 0 :=
      activeConstraintMatrix_eq_diagonal_mul hμ lam (g xStar uStar)
    simp only [_root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.comp_apply,
      PiLp.proj_apply, smul_eq_mul, coe_innerSL_apply, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, hD_mul, Matrix.mulVec_diagonal]
    have hdiag : ∀ i : Fin p,
        ((fderiv ℝ (Function.uncurry r) (xStar, uStar)) v).ofLp i *
          ((if 0 < lam.ofLp i + μ * (g xStar uStar).ofLp i then (1 : ℝ) else 0) *
            (r xStar uStar).ofLp i) =
        (1 / 2 : ℝ) *
          ((if 0 < (r xStar uStar).ofLp i then 2 * (r xStar uStar).ofLp i else 0) *
            ((fderiv ℝ (Function.uncurry r) (xStar, uStar)) v).ofLp i) := by
      intro i
      have hri : (r xStar uStar).ofLp i = lam.ofLp i / μ + (g xStar uStar).ofLp i := rfl
      have hiff : 0 < lam.ofLp i + μ * (g xStar uStar).ofLp i ↔
          0 < lam.ofLp i / μ + (g xStar uStar).ofLp i := by
        have hmul : μ * (lam.ofLp i / μ + (g xStar uStar).ofLp i) =
            lam.ofLp i + μ * (g xStar uStar).ofLp i := by field_simp
        rw [← hmul]
        exact mul_pos_iff_of_pos_left hμ
      rw [hri]
      simp only [hiff]
      split_ifs <;> ring
    have hsum_eq :
        ∑ i : Fin p,
          ((fderiv ℝ (Function.uncurry r) (xStar, uStar)) v).ofLp i *
            ((if 0 < lam.ofLp i + μ * (g xStar uStar).ofLp i then (1 : ℝ) else 0) *
              (r xStar uStar).ofLp i) =
        ∑ i : Fin p,
          (1 / 2 : ℝ) *
            ((if 0 < (r xStar uStar).ofLp i then 2 * (r xStar uStar).ofLp i else 0) *
              ((fderiv ℝ (Function.uncurry r) (xStar, uStar)) v).ofLp i) :=
      Finset.sum_congr rfl fun i _ ↦ hdiag i
    rw [hsum_eq, ← Finset.mul_sum]
    ring
  rw [hmodel_eq, hal_fderiv.fderiv]
  exact hgn_fderiv.const_smul μ

/-- Augmented Gauss-Newton stage cost matrix
`C_t = R_tᵀ W_t R_t + μ G_tᵀ D_t G_t ∈ ℝ^{(m + (n + 1)) × (m + (n + 1))}` combining the
base residual cost matrix with the active-constraint penalty matrix. -/
def constrainedGaussNewtonCostMatrix
    (R : Matrix (Fin k) (Fin (m + (n + 1))) ℝ) (W : Matrix (Fin k) (Fin k) ℝ)
    (G : Matrix (Fin p) (Fin (m + (n + 1))) ℝ) (D : Matrix (Fin p) (Fin p) ℝ)
    (μ : ℝ) : Matrix (Fin (m + (n + 1))) (Fin (m + (n + 1))) ℝ :=
  gaussNewtonCostMatrix R W + μ • gaussNewtonCostMatrix G D

/-- Definitional expansion of `constrainedGaussNewtonCostMatrix`. -/
theorem constrainedGaussNewtonCostMatrix_def
    (R : Matrix (Fin k) (Fin (m + (n + 1))) ℝ) (W : Matrix (Fin k) (Fin k) ℝ)
    (G : Matrix (Fin p) (Fin (m + (n + 1))) ℝ) (D : Matrix (Fin p) (Fin p) ℝ)
    (μ : ℝ) :
    constrainedGaussNewtonCostMatrix R W G D μ =
      gaussNewtonCostMatrix R W + μ • gaussNewtonCostMatrix G D := by
  unfold constrainedGaussNewtonCostMatrix; rfl

/-- Entrywise evaluation of `constrainedGaussNewtonCostMatrix`. -/
@[simp, grind =]
theorem constrainedGaussNewtonCostMatrix_apply
    (R : Matrix (Fin k) (Fin (m + (n + 1))) ℝ) (W : Matrix (Fin k) (Fin k) ℝ)
    (G : Matrix (Fin p) (Fin (m + (n + 1))) ℝ) (D : Matrix (Fin p) (Fin p) ℝ)
    (μ : ℝ) (i j : Fin (m + (n + 1))) :
    constrainedGaussNewtonCostMatrix R W G D μ i j =
      (gaussNewtonCostMatrix R W + μ • gaussNewtonCostMatrix G D) i j := by
  rw [constrainedGaussNewtonCostMatrix_def]

/-- Symmetry of `constrainedGaussNewtonCostMatrix` whenever `W` and `D` are symmetric. -/
theorem isSymm_constrainedGaussNewtonCostMatrix
    (R : Matrix (Fin k) (Fin (m + (n + 1))) ℝ) {W : Matrix (Fin k) (Fin k) ℝ}
    (G : Matrix (Fin p) (Fin (m + (n + 1))) ℝ) {D : Matrix (Fin p) (Fin p) ℝ}
    (μ : ℝ) (hW : W.IsSymm) (hD : D.IsSymm) :
    (constrainedGaussNewtonCostMatrix R W G D μ).IsSymm := by
  rw [Matrix.IsSymm, constrainedGaussNewtonCostMatrix_def, Matrix.transpose_add,
    Matrix.transpose_smul, (isSymm_gaussNewtonCostMatrix R hW).eq,
    (isSymm_gaussNewtonCostMatrix G hD).eq]

/-- Positive semidefiniteness of `constrainedGaussNewtonCostMatrix` for `μ ≥ 0`, `W ⪰ 0`,
and `D ⪰ 0`. -/
theorem posSemidef_constrainedGaussNewtonCostMatrix
    (R : Matrix (Fin k) (Fin (m + (n + 1))) ℝ) {W : Matrix (Fin k) (Fin k) ℝ}
    (G : Matrix (Fin p) (Fin (m + (n + 1))) ℝ) {D : Matrix (Fin p) (Fin p) ℝ}
    {μ : ℝ} (hμ : 0 ≤ μ) (hW : W.PosSemidef) (hD : D.PosSemidef) :
    (constrainedGaussNewtonCostMatrix R W G D μ).PosSemidef := by
  rw [constrainedGaussNewtonCostMatrix_def]
  exact (posSemidef_gaussNewtonCostMatrix R hW).add
    ((posSemidef_gaussNewtonCostMatrix G hD).smul hμ)

/-- Positive semidefiniteness of `constrainedGaussNewtonCostMatrix` with
`D = activeConstraintMatrix` for `μ ≥ 0` and `W ⪰ 0`. -/
theorem posSemidef_constrainedGaussNewtonCostMatrix_active
    (R : Matrix (Fin k) (Fin (m + (n + 1))) ℝ) {W : Matrix (Fin k) (Fin k) ℝ}
    (G : Matrix (Fin p) (Fin (m + (n + 1))) ℝ)
    {μ : ℝ} (hμ : 0 ≤ μ) (lam gStar : EuclideanSpace ℝ (Fin p)) (hW : W.PosSemidef) :
    (constrainedGaussNewtonCostMatrix R W G
      (activeConstraintMatrix μ lam gStar) μ).PosSemidef :=
  posSemidef_constrainedGaussNewtonCostMatrix R G hμ hW
    (posSemidef_activeConstraintMatrix μ lam gStar)

/-- Constrained stacked square-root matrix
`M_t = [√W_t R_t; √μ D_t G_t; √S_{t+1} F_t] ∈ ℝ^{(k + (p + (n + 1))) × (m + (n + 1))}`
for the constrained square-root iLQR backward pass. -/
def constrainedSqrtStageStackMatrix
    (Ut : Matrix (Fin k) (Fin k) ℝ) (Rt : Matrix (Fin k) (Fin (m + (n + 1))) ℝ)
    (μ : ℝ) (Gt : Matrix (Fin p) (Fin (m + (n + 1))) ℝ) (Dt : Matrix (Fin p) (Fin p) ℝ)
    (UNext : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (Ft : Matrix (Fin (n + 1)) (Fin (m + (n + 1))) ℝ) :
    Matrix (Fin (k + (p + (n + 1)))) (Fin (m + (n + 1))) ℝ :=
  stackFinRows (Ut * Rt) (stackFinRows (Real.sqrt μ • (Dt * Gt)) (UNext * Ft))

/-- Definitional expansion of `constrainedSqrtStageStackMatrix`. -/
theorem constrainedSqrtStageStackMatrix_def
    (Ut : Matrix (Fin k) (Fin k) ℝ) (Rt : Matrix (Fin k) (Fin (m + (n + 1))) ℝ)
    (μ : ℝ) (Gt : Matrix (Fin p) (Fin (m + (n + 1))) ℝ) (Dt : Matrix (Fin p) (Fin p) ℝ)
    (UNext : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (Ft : Matrix (Fin (n + 1)) (Fin (m + (n + 1))) ℝ) :
    constrainedSqrtStageStackMatrix Ut Rt μ Gt Dt UNext Ft =
      stackFinRows (Ut * Rt) (stackFinRows (Real.sqrt μ • (Dt * Gt)) (UNext * Ft)) := by
  unfold constrainedSqrtStageStackMatrix; rfl

/-- Entrywise evaluation of `constrainedSqrtStageStackMatrix`. -/
@[simp, grind =]
theorem constrainedSqrtStageStackMatrix_apply
    (Ut : Matrix (Fin k) (Fin k) ℝ) (Rt : Matrix (Fin k) (Fin (m + (n + 1))) ℝ)
    (μ : ℝ) (Gt : Matrix (Fin p) (Fin (m + (n + 1))) ℝ) (Dt : Matrix (Fin p) (Fin p) ℝ)
    (UNext : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (Ft : Matrix (Fin (n + 1)) (Fin (m + (n + 1))) ℝ)
    (i : Fin (k + (p + (n + 1)))) (j : Fin (m + (n + 1))) :
    constrainedSqrtStageStackMatrix Ut Rt μ Gt Dt UNext Ft i j =
      stackFinRows (Ut * Rt) (stackFinRows (Real.sqrt μ • (Dt * Gt)) (UNext * Ft)) i j := by
  rw [constrainedSqrtStageStackMatrix_def]

/-- Constrained terminal stacked square-root matrix
`M_ℓ = [√W_ℓ R_ℓ; √μ D_ℓ G_ℓ] ∈ ℝ^{(k + p) × (n + 1)}` initializing the backward pass. -/
def constrainedSqrtTerminalStackMatrix
    (UTerm : Matrix (Fin k) (Fin k) ℝ) (RTerm : Matrix (Fin k) (Fin (n + 1)) ℝ)
    (μ : ℝ) (GTerm : Matrix (Fin p) (Fin (n + 1)) ℝ) (DTerm : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin (k + p)) (Fin (n + 1)) ℝ :=
  stackFinRows (UTerm * RTerm) (Real.sqrt μ • (DTerm * GTerm))

/-- Definitional expansion of `constrainedSqrtTerminalStackMatrix`. -/
theorem constrainedSqrtTerminalStackMatrix_def
    (UTerm : Matrix (Fin k) (Fin k) ℝ) (RTerm : Matrix (Fin k) (Fin (n + 1)) ℝ)
    (μ : ℝ) (GTerm : Matrix (Fin p) (Fin (n + 1)) ℝ) (DTerm : Matrix (Fin p) (Fin p) ℝ) :
    constrainedSqrtTerminalStackMatrix UTerm RTerm μ GTerm DTerm =
      stackFinRows (UTerm * RTerm) (Real.sqrt μ • (DTerm * GTerm)) := by
  unfold constrainedSqrtTerminalStackMatrix; rfl

/-- Entrywise evaluation of `constrainedSqrtTerminalStackMatrix`. -/
@[simp, grind =]
theorem constrainedSqrtTerminalStackMatrix_apply
    (UTerm : Matrix (Fin k) (Fin k) ℝ) (RTerm : Matrix (Fin k) (Fin (n + 1)) ℝ)
    (μ : ℝ) (GTerm : Matrix (Fin p) (Fin (n + 1)) ℝ) (DTerm : Matrix (Fin p) (Fin p) ℝ)
    (i : Fin (k + p)) (j : Fin (n + 1)) :
    constrainedSqrtTerminalStackMatrix UTerm RTerm μ GTerm DTerm i j =
      stackFinRows (UTerm * RTerm) (Real.sqrt μ • (DTerm * GTerm)) i j := by
  rw [constrainedSqrtTerminalStackMatrix_def]

/-- **Constrained stage Gram reconstruction (`Q_t = M_tᵀ * M_t`)**: for `μ ≥ 0`,
`Utᵀ * Ut = Wt`, `Dtᵀ * Dt = Dt`, and `UNextᵀ * UNext = SNext`, the constrained stacked
square-root matrix `M_t` satisfies `M_tᵀ * M_t = Q_t`. -/
theorem transpose_constrainedSqrtStageStackMatrix_mul_self
    {Ut Wt : Matrix (Fin k) (Fin k) ℝ} (Rt : Matrix (Fin k) (Fin (m + (n + 1))) ℝ)
    {μ : ℝ} (hμ : 0 ≤ μ) (Gt : Matrix (Fin p) (Fin (m + (n + 1))) ℝ)
    {Dt : Matrix (Fin p) (Fin p) ℝ}
    {UNext SNext : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (Ft : Matrix (Fin (n + 1)) (Fin (m + (n + 1))) ℝ)
    (hW : Utᵀ * Ut = Wt) (hD : Dtᵀ * Dt = Dt) (hS : UNextᵀ * UNext = SNext) :
    (constrainedSqrtStageStackMatrix Ut Rt μ Gt Dt UNext Ft)ᵀ *
        constrainedSqrtStageStackMatrix Ut Rt μ Gt Dt UNext Ft =
      actionValueMatrix (constrainedGaussNewtonCostMatrix Rt Wt Gt Dt μ) Ft SNext := by
  rw [constrainedSqrtStageStackMatrix_def, transpose_stackFinRows_mul_self,
    transpose_stackFinRows_mul_self, actionValueMatrix_def,
    constrainedGaussNewtonCostMatrix_def, gaussNewtonCostMatrix_def, gaussNewtonCostMatrix_def]
  have h1 : (Ut * Rt)ᵀ * (Ut * Rt) = Rtᵀ * Wt * Rt := by
    calc (Ut * Rt)ᵀ * (Ut * Rt) = Rtᵀ * (Utᵀ * Ut) * Rt := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = Rtᵀ * Wt * Rt := by rw [hW]
  have h2 : (Real.sqrt μ • (Dt * Gt))ᵀ * (Real.sqrt μ • (Dt * Gt)) = μ • (Gtᵀ * Dt * Gt) := by
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hμ]
    congr 1
    calc (Dt * Gt)ᵀ * (Dt * Gt) = Gtᵀ * (Dtᵀ * Dt) * Gt := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = Gtᵀ * Dt * Gt := by rw [hD]
  have h3 : (UNext * Ft)ᵀ * (UNext * Ft) = Ftᵀ * SNext * Ft := by
    calc (UNext * Ft)ᵀ * (UNext * Ft) = Ftᵀ * (UNextᵀ * UNext) * Ft := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = Ftᵀ * SNext * Ft := by rw [hS]
  rw [h1, h2, h3, add_assoc]

/-- Specialization of `transpose_constrainedSqrtStageStackMatrix_mul_self` to
`Dt = activeConstraintMatrix μ lam gStar`, discharging `Dtᵀ * Dt = Dt` via Footnote 5. -/
theorem transpose_constrainedSqrtStageStackMatrix_mul_self_active
    {Ut Wt : Matrix (Fin k) (Fin k) ℝ} (Rt : Matrix (Fin k) (Fin (m + (n + 1))) ℝ)
    {μ : ℝ} (hμ : 0 ≤ μ) (lam gStar : EuclideanSpace ℝ (Fin p))
    (Gt : Matrix (Fin p) (Fin (m + (n + 1))) ℝ)
    {UNext SNext : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (Ft : Matrix (Fin (n + 1)) (Fin (m + (n + 1))) ℝ)
    (hW : Utᵀ * Ut = Wt) (hS : UNextᵀ * UNext = SNext) :
    (constrainedSqrtStageStackMatrix Ut Rt μ Gt
        (activeConstraintMatrix μ lam gStar) UNext Ft)ᵀ *
      constrainedSqrtStageStackMatrix Ut Rt μ Gt
        (activeConstraintMatrix μ lam gStar) UNext Ft =
      actionValueMatrix
        (constrainedGaussNewtonCostMatrix Rt Wt Gt (activeConstraintMatrix μ lam gStar) μ)
        Ft SNext :=
  transpose_constrainedSqrtStageStackMatrix_mul_self Rt hμ Gt Ft hW
    (transpose_activeConstraintMatrix_mul_self μ lam gStar) hS

/-- **Constrained terminal Gram reconstruction (`C_ℓ = M_ℓᵀ * M_ℓ`)**: for `μ ≥ 0`,
`UTermᵀ * UTerm = WTerm`, and `DTermᵀ * DTerm = DTerm`, the terminal stacked square-root matrix
`M_ℓ` satisfies `M_ℓᵀ * M_ℓ = R_ℓᵀ W_ℓ R_ℓ + μ G_ℓᵀ D_ℓ G_ℓ`. -/
theorem transpose_constrainedSqrtTerminalStackMatrix_mul_self
    {UTerm WTerm : Matrix (Fin k) (Fin k) ℝ} (RTerm : Matrix (Fin k) (Fin (n + 1)) ℝ)
    {μ : ℝ} (hμ : 0 ≤ μ) (GTerm : Matrix (Fin p) (Fin (n + 1)) ℝ)
    {DTerm : Matrix (Fin p) (Fin p) ℝ}
    (hW : UTermᵀ * UTerm = WTerm) (hD : DTermᵀ * DTerm = DTerm) :
    (constrainedSqrtTerminalStackMatrix UTerm RTerm μ GTerm DTerm)ᵀ *
        constrainedSqrtTerminalStackMatrix UTerm RTerm μ GTerm DTerm =
      gaussNewtonCostMatrix RTerm WTerm + μ • gaussNewtonCostMatrix GTerm DTerm := by
  rw [constrainedSqrtTerminalStackMatrix_def, transpose_stackFinRows_mul_self,
    gaussNewtonCostMatrix_def, gaussNewtonCostMatrix_def]
  have h1 : (UTerm * RTerm)ᵀ * (UTerm * RTerm) = RTermᵀ * WTerm * RTerm := by
    calc (UTerm * RTerm)ᵀ * (UTerm * RTerm) = RTermᵀ * (UTermᵀ * UTerm) * RTerm := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = RTermᵀ * WTerm * RTerm := by rw [hW]
  have h2 : (Real.sqrt μ • (DTerm * GTerm))ᵀ * (Real.sqrt μ • (DTerm * GTerm)) =
      μ • (GTermᵀ * DTerm * GTerm) := by
    rw [transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Real.mul_self_sqrt hμ]
    congr 1
    calc (DTerm * GTerm)ᵀ * (DTerm * GTerm) = GTermᵀ * (DTermᵀ * DTerm) * GTerm := by
          simp only [transpose_mul, Matrix.mul_assoc]
      _ = GTermᵀ * DTerm * GTerm := by rw [hD]
  rw [h1, h2]

end ConstrainedGaussNewton

/-! ### 3. Planar Bimanual 3-Link Manipulator Closure and Conditioning Scaling -/

section BimanualAndConditioning

/-- Discrete-time joint-velocity integrator dynamics `x_{t+1} = x_t + 0.05 * u_t` (`Δt = 1/20`)
for the 6-DOF planar bimanual 3-link manipulator (`n = 6`, `m = 6`). -/
def bimanualDynamics (x u : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 6) :=
  x + (1 / 20 : ℝ) • u

/-- Definitional expansion of `bimanualDynamics`. -/
theorem bimanualDynamics_def (x u : EuclideanSpace ℝ (Fin 6)) :
    bimanualDynamics x u = x + (1 / 20 : ℝ) • u := by
  unfold bimanualDynamics; rfl

/-- Coordinatewise evaluation of `bimanualDynamics`. -/
@[simp, grind =]
theorem bimanualDynamics_apply (x u : EuclideanSpace ℝ (Fin 6)) (i : Fin 6) :
    (bimanualDynamics x u).ofLp i = x.ofLp i + (1 / 20 : ℝ) * u.ofLp i := by
  simp [bimanualDynamics_def]

/-- Planar forward kinematics `(x_L, y_L)` of the left 3-link arm with base at `(-0.5, 0)` and
equal link lengths `l = 0.4` under relative joint angles `(x_0, x_1, x_2)`. -/
def bimanualLeftTip (x : EuclideanSpace ℝ (Fin 6)) : ℝ × ℝ :=
  let θ₁ := x.ofLp 0
  let θ₂ := x.ofLp 0 + x.ofLp 1
  let θ₃ := x.ofLp 0 + x.ofLp 1 + x.ofLp 2
  (-(1 / 2 : ℝ) + (4 / 10 : ℝ) * (Real.cos θ₁ + Real.cos θ₂ + Real.cos θ₃),
    (4 / 10 : ℝ) * (Real.sin θ₁ + Real.sin θ₂ + Real.sin θ₃))

/-- Definitional expansion of `bimanualLeftTip`. -/
theorem bimanualLeftTip_def (x : EuclideanSpace ℝ (Fin 6)) :
    bimanualLeftTip x =
      (-(1 / 2 : ℝ) + (4 / 10 : ℝ) *
        (Real.cos (x.ofLp 0) + Real.cos (x.ofLp 0 + x.ofLp 1) +
          Real.cos (x.ofLp 0 + x.ofLp 1 + x.ofLp 2)),
       (4 / 10 : ℝ) *
        (Real.sin (x.ofLp 0) + Real.sin (x.ofLp 0 + x.ofLp 1) +
          Real.sin (x.ofLp 0 + x.ofLp 1 + x.ofLp 2))) := by
  unfold bimanualLeftTip; rfl

/-- Evaluation of `bimanualLeftTip`. -/
@[simp, grind =]
theorem bimanualLeftTip_apply (x : EuclideanSpace ℝ (Fin 6)) :
    bimanualLeftTip x =
      (-(1 / 2 : ℝ) + (4 / 10 : ℝ) *
        (Real.cos (x.ofLp 0) + Real.cos (x.ofLp 0 + x.ofLp 1) +
          Real.cos (x.ofLp 0 + x.ofLp 1 + x.ofLp 2)),
       (4 / 10 : ℝ) *
        (Real.sin (x.ofLp 0) + Real.sin (x.ofLp 0 + x.ofLp 1) +
          Real.sin (x.ofLp 0 + x.ofLp 1 + x.ofLp 2))) :=
  bimanualLeftTip_def x

/-- Planar forward kinematics `(x_R, y_R)` of the right 3-link arm with base at `(0.5, 0)` and
equal link lengths `l = 0.4` under relative joint angles `(x_3, x_4, x_5)`. -/
def bimanualRightTip (x : EuclideanSpace ℝ (Fin 6)) : ℝ × ℝ :=
  let θ₄ := x.ofLp 3
  let θ₅ := x.ofLp 3 + x.ofLp 4
  let θ₆ := x.ofLp 3 + x.ofLp 4 + x.ofLp 5
  ((1 / 2 : ℝ) + (4 / 10 : ℝ) * (Real.cos θ₄ + Real.cos θ₅ + Real.cos θ₆),
    (4 / 10 : ℝ) * (Real.sin θ₄ + Real.sin θ₅ + Real.sin θ₆))

/-- Definitional expansion of `bimanualRightTip`. -/
theorem bimanualRightTip_def (x : EuclideanSpace ℝ (Fin 6)) :
    bimanualRightTip x =
      ((1 / 2 : ℝ) + (4 / 10 : ℝ) *
        (Real.cos (x.ofLp 3) + Real.cos (x.ofLp 3 + x.ofLp 4) +
          Real.cos (x.ofLp 3 + x.ofLp 4 + x.ofLp 5)),
       (4 / 10 : ℝ) *
        (Real.sin (x.ofLp 3) + Real.sin (x.ofLp 3 + x.ofLp 4) +
          Real.sin (x.ofLp 3 + x.ofLp 4 + x.ofLp 5))) := by
  unfold bimanualRightTip; rfl

/-- Evaluation of `bimanualRightTip`. -/
@[simp, grind =]
theorem bimanualRightTip_apply (x : EuclideanSpace ℝ (Fin 6)) :
    bimanualRightTip x =
      ((1 / 2 : ℝ) + (4 / 10 : ℝ) *
        (Real.cos (x.ofLp 3) + Real.cos (x.ofLp 3 + x.ofLp 4) +
          Real.cos (x.ofLp 3 + x.ofLp 4 + x.ofLp 5)),
       (4 / 10 : ℝ) *
        (Real.sin (x.ofLp 3) + Real.sin (x.ofLp 3 + x.ofLp 4) +
          Real.sin (x.ofLp 3 + x.ofLp 4 + x.ofLp 5))) :=
  bimanualRightTip_def x

/-- Scalar kinematic chain closure residual `‖p_R(x) - p_L(x)‖² - 0.3²` enforcing that the two
end-effectors maintain the rigid-object grasp separation `0.3` (`(±0.15, 0)` body offsets). -/
def bimanualClosureConstraint (x : EuclideanSpace ℝ (Fin 6)) : ℝ :=
  ((bimanualRightTip x).1 - (bimanualLeftTip x).1) ^ 2 +
    ((bimanualRightTip x).2 - (bimanualLeftTip x).2) ^ 2 - (3 / 10 : ℝ) ^ 2

/-- Definitional expansion of `bimanualClosureConstraint`. -/
theorem bimanualClosureConstraint_def (x : EuclideanSpace ℝ (Fin 6)) :
    bimanualClosureConstraint x =
      ((bimanualRightTip x).1 - (bimanualLeftTip x).1) ^ 2 +
        ((bimanualRightTip x).2 - (bimanualLeftTip x).2) ^ 2 - (3 / 10 : ℝ) ^ 2 := by
  unfold bimanualClosureConstraint; rfl

/-- Evaluation of `bimanualClosureConstraint`. -/
@[simp, grind =]
theorem bimanualClosureConstraint_apply (x : EuclideanSpace ℝ (Fin 6)) :
    bimanualClosureConstraint x =
      ((bimanualRightTip x).1 - (bimanualLeftTip x).1) ^ 2 +
        ((bimanualRightTip x).2 - (bimanualLeftTip x).2) ^ 2 - (3 / 10 : ℝ) ^ 2 :=
  bimanualClosureConstraint_def x

/-- Single-component `EuclideanSpace ℝ (Fin 1)` kinematic closure constraint map `g(x, u)` for
`IsEqualityConstraintFeasible`. -/
def bimanualClosureConstraintVec
    (x _u : EuclideanSpace ℝ (Fin 6)) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ ↦ bimanualClosureConstraint x

/-- Definitional expansion of `bimanualClosureConstraintVec`. -/
theorem bimanualClosureConstraintVec_def
    (x u : EuclideanSpace ℝ (Fin 6)) :
    bimanualClosureConstraintVec x u =
      WithLp.toLp 2 fun _ ↦ bimanualClosureConstraint x := by
  unfold bimanualClosureConstraintVec; rfl

/-- Coordinatewise evaluation of `bimanualClosureConstraintVec`. -/
@[simp, grind =]
theorem bimanualClosureConstraintVec_apply
    (x u : EuclideanSpace ℝ (Fin 6)) (i : Fin 1) :
    (bimanualClosureConstraintVec x u).ofLp i = bimanualClosureConstraint x := by
  rw [bimanualClosureConstraintVec_def]

private def bimanualSymmetricRay (θ : ℝ) : EuclideanSpace ℝ (Fin 6) :=
  WithLp.toLp 2 ![θ, 0, 0, Real.pi - θ, 0, 0]

private lemma bimanualClosureConstraint_symmetricRay (θ : ℝ) :
    bimanualClosureConstraint (bimanualSymmetricRay θ) =
      (1 - (24 / 10 : ℝ) * Real.cos θ) ^ 2 - (3 / 10 : ℝ) ^ 2 := by
  have h0 : (bimanualSymmetricRay θ).ofLp 0 = θ := rfl
  have h1 : (bimanualSymmetricRay θ).ofLp 1 = 0 := rfl
  have h2 : (bimanualSymmetricRay θ).ofLp 2 = 0 := rfl
  have h3 : (bimanualSymmetricRay θ).ofLp 3 = Real.pi - θ := rfl
  have h4 : (bimanualSymmetricRay θ).ofLp 4 = 0 := rfl
  have h5 : (bimanualSymmetricRay θ).ofLp 5 = 0 := rfl
  rw [bimanualClosureConstraint_def, bimanualRightTip_def, bimanualLeftTip_def,
    h0, h1, h2, h3, h4, h5]
  simp only [add_zero, Real.cos_pi_sub, Real.sin_pi_sub]
  ring

/-- **Existence of an exact closed-chain bimanual configuration**: there exists a joint state
`x₀ : EuclideanSpace ℝ (Fin 6)` satisfying `bimanualClosureConstraint x₀ = 0` (end-effector
separation `0.3`). -/
theorem exists_bimanualClosureConstraint_eq_zero :
    ∃ x₀ : EuclideanSpace ℝ (Fin 6), bimanualClosureConstraint x₀ = 0 := by
  let φ : ℝ → ℝ := fun θ ↦ bimanualClosureConstraint (bimanualSymmetricRay θ)
  have hcont : ContinuousOn φ (Set.Icc 0 (Real.pi / 3)) := by
    have hφ : φ = fun θ ↦ (1 - (24 / 10 : ℝ) * Real.cos θ) ^ 2 - (3 / 10 : ℝ) ^ 2 :=
      funext bimanualClosureConstraint_symmetricRay
    rw [hφ]
    fun_prop
  have h0 : φ 0 = 187 / 100 := by
    dsimp [φ]
    rw [bimanualClosureConstraint_symmetricRay, Real.cos_zero]
    norm_num
  have hpi3 : φ (Real.pi / 3) = -1 / 20 := by
    dsimp [φ]
    rw [bimanualClosureConstraint_symmetricRay, Real.cos_pi_div_three]
    norm_num
  have hmem : (0 : ℝ) ∈ Set.Icc (φ (Real.pi / 3)) (φ 0) := by
    rw [h0, hpi3]
    constructor <;> norm_num
  obtain ⟨θ, _, hθ⟩ := intermediate_value_Icc' (by positivity) hcont hmem
  exact ⟨bimanualSymmetricRay θ, hθ⟩

/-- **Non-degenerate joint satisfiability over the 60-step bimanual horizon**: there exist an
initial state `x₀` and control sequence `u` whose rollout under `bimanualDynamics` satisfies
`IsFeasibleTrajectory` and `IsEqualityConstraintFeasible` for `bimanualClosureConstraintVec`
at every stage `t < 60`. -/
theorem exists_feasible_bimanual_closure_trajectory :
    ∃ (x₀ : EuclideanSpace ℝ (Fin 6)) (u : ℕ → EuclideanSpace ℝ (Fin 6)),
      IsFeasibleTrajectory (fun _ x uₜ ↦ bimanualDynamics x uₜ) 60
          (Dynamics.stateRollout (fun _ x uₜ ↦ bimanualDynamics x uₜ) x₀ u) u ∧
        IsEqualityConstraintFeasible (fun _ x uₜ ↦ bimanualClosureConstraintVec x uₜ) 60
          (Dynamics.stateRollout (fun _ x uₜ ↦ bimanualDynamics x uₜ) x₀ u) u := by
  obtain ⟨x₀, hx₀⟩ := exists_bimanualClosureConstraint_eq_zero
  refine ⟨x₀, fun _ ↦ 0,
    isFeasibleTrajectory_stateRollout (fun _ x uₜ ↦ bimanualDynamics x uₜ) 60 x₀ (fun _ ↦ 0),
    fun t _ ↦ ?_⟩
  have hroll : ∀ s : ℕ,
      Dynamics.stateRollout (fun _ x uₜ ↦ bimanualDynamics x uₜ) x₀ (fun _ ↦ 0) s = x₀ := by
    intro s
    induction s with
    | zero => rfl
    | succ s ih =>
      rw [Dynamics.stateRollout_succ, ih, bimanualDynamics_def, smul_zero, add_zero]
  ext i
  rw [hroll t, bimanualClosureConstraintVec_apply, hx₀, WithLp.ofLp_zero, Pi.zero_apply]

/-- **Square-root condition-number scaling under linear `O(μ)` growth**: if a positive-definite
matrix `Q` satisfies `c₁ * μ ≤ Q.l2CondNumber` and `Q.l2CondNumber ≤ c₂ * μ` (`0 < c₁`, `0 < μ`),
then any Cholesky/Gram factor `U` with `Uᵀ * U = Q` satisfies `√c₁ * √μ ≤ U.l2CondNumber` and
`U.l2CondNumber ≤ √c₂ * √μ`. -/
theorem l2CondNumber_cholesky_of_linear_growth {d : ℕ}
    {Q U : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) (hU : Uᵀ * U = Q)
    {c₁ c₂ μ : ℝ} (hc₁ : 0 < c₁) (hμ : 0 < μ)
    (hlower : c₁ * μ ≤ Q.l2CondNumber) (hupper : Q.l2CondNumber ≤ c₂ * μ) :
    Real.sqrt c₁ * Real.sqrt μ ≤ U.l2CondNumber ∧
      U.l2CondNumber ≤ Real.sqrt c₂ * Real.sqrt μ := by
  rw [l2CondNumber_eq_sqrt_of_transpose_mul_self_eq hQ hU]
  refine ⟨?_, ?_⟩
  · calc Real.sqrt c₁ * Real.sqrt μ = Real.sqrt (c₁ * μ) := (Real.sqrt_mul hc₁.le μ).symm
      _ ≤ Real.sqrt Q.l2CondNumber := Real.sqrt_le_sqrt hlower
  · have hc₂ : 0 ≤ c₂ := by
      by_contra hneg
      push Not at hneg
      have hpos : 0 < c₁ * μ := mul_pos hc₁ hμ
      have hlt : c₂ * μ < 0 := mul_neg_of_neg_of_pos hneg hμ
      linarith
    calc Real.sqrt Q.l2CondNumber ≤ Real.sqrt (c₂ * μ) := Real.sqrt_le_sqrt hupper
      _ = Real.sqrt c₂ * Real.sqrt μ := Real.sqrt_mul hc₂ μ

/-- Specialization of `l2CondNumber_cholesky_of_linear_growth` to the canonical upper-triangular
Cholesky factor `PosDef.upperCholesky hQ`. -/
theorem PosDef.l2CondNumber_upperCholesky_bounds_of_linear {d : ℕ}
    {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef)
    {c₁ c₂ μ : ℝ} (hc₁ : 0 < c₁) (hμ : 0 < μ)
    (hlower : c₁ * μ ≤ Q.l2CondNumber) (hupper : Q.l2CondNumber ≤ c₂ * μ) :
    Real.sqrt c₁ * Real.sqrt μ ≤ (PosDef.upperCholesky hQ).l2CondNumber ∧
      (PosDef.upperCholesky hQ).l2CondNumber ≤ Real.sqrt c₂ * Real.sqrt μ :=
  l2CondNumber_cholesky_of_linear_growth hQ (PosDef.transpose_upperCholesky_mul_self hQ)
    hc₁ hμ hlower hupper

end BimanualAndConditioning

end Papers.arxiv_2609_21053
