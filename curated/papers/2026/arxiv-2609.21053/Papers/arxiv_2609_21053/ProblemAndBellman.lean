module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maximilian Haas-Heger and Jur van den Berg,
   "Square Root Gauss-Newton iLQR", arXiv:2609.21053 (v1), https://arxiv.org/abs/2609.21053v1.
   Original paper copyright (c) 2026 Maximilian Haas-Heger and Jur van den Berg, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors or copyright holders is implied. See README.md. -/

public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Analysis.Matrix.Order

/-!
# Nonlinear Trajectory Optimization, Gauss-Newton Least-Squares Costs, and Bellman Equations

Formalization of Section 2 (Problem Formulation, Eqs. `(1)`–`(7)`) and Section 4.3 Footnote 4
(cancellation-free stacked square-root residual cost differences) of Maximilian Haas-Heger and
Jur van den Berg, *Square Root Gauss-Newton iLQR* (`arXiv:2609.21053v1`), on canonical
`EuclideanSpace ℝ (Fin d)` and `Matrix` carriers:

1. **Finite-horizon nonlinear trajectory cost and feasible trajectories**: `trajectoryCost` along
   `Dynamics.stateRollout`, causal control congruence, tail-splitting recursion, and the dynamics
   feasibility predicate `IsFeasibleTrajectory`.
2. **Weighted least-squares (Gauss-Newton) stage, terminal, and trajectory costs**:
   `weightedLeastSquaresCost`, `gaussNewtonStageCost`, `gaussNewtonTerminalCost`,
   `gaussNewtonTrajectoryCost` (supporting stage-varying residual dimensions `k : ℕ → ℕ` and
   terminal dimension `kTerm : ℕ`), `gaussNewtonUniformTrajectoryCost`, positive-(semi)definite
   nonnegativity and strict positivity, square-root factor `‖U r‖²` representations, stacked
   square-root residual vectors `gaussNewtonStackedResidual`, and Footnote 4's cancellation-free
   inner-product cost-difference identities (`half_norm_sq_sub_half_norm_sq` and
   `gaussNewtonTrajectoryCost_sub_eq_half_inner`).
3. **Bellman dynamic programming equations, optimality, and uniqueness**: closed-loop rollout
   `policyRollout` and feedback controls `policyControls`, backward cost-to-go
   `bellmanValueOfPolicy` and action-value `bellmanActionValue`, `IsLeast` stagewise and
   trajectory-level Bellman optimality, and characterization of optimal control sequences under
   unique stagewise minimizers.
4. **Non-degenerate two-dimensional two-step benchmark**: coupled `Fin 2` discrete-time integrator
   with positive-definite Gauss-Newton weights verifying Bellman optimality, uniqueness, strict
   improvement over zero control, and cancellation-free cost differences.

## Main declarations

- `trajectoryCost`, `trajectoryCost_def`,
  `trajectoryCost_zero`, `trajectoryCost_succ`,
  `trajectoryCost_congr`, `trajectoryCost_congr_control`,
  `trajectoryCost_eq_add_tail`.
- `IsFeasibleTrajectory`, `isFeasibleTrajectory_def`,
  `isFeasibleTrajectory_iff`, `isFeasibleTrajectory_stateRollout`,
  `IsFeasibleTrajectory.eq_stateRollout_of_le`,
  `IsFeasibleTrajectory.trajectoryCost_eq`.
- `weightedLeastSquaresCost`, `weightedLeastSquaresCost_def`,
  `weightedLeastSquaresCost_eq_inner`, `weightedLeastSquaresCost_zero`,
  `zero_weightedLeastSquaresCost`, `weightedLeastSquaresCost_nonneg`,
  `weightedLeastSquaresCost_nonneg_of_posDef`,
  `weightedLeastSquaresCost_eq_zero_iff`,
  `weightedLeastSquaresCost_pos_iff`,
  `weightedLeastSquaresCost_eq_half_norm_sq`,
  `half_norm_sq_sub_half_norm_sq`,
  `weightedLeastSquaresCost_sub_eq_half_inner`.
- `gaussNewtonStageCost`, `gaussNewtonTerminalCost`,
  `gaussNewtonTrajectoryCost`, `gaussNewtonUniformTrajectoryCost`,
  `gaussNewtonStackedResidual`,
  `gaussNewtonTrajectoryCost_eq_half_norm_sq`,
  `gaussNewtonTrajectoryCost_eq_half_norm_sq_stackedResidual`,
  `gaussNewtonTrajectoryCost_sub_eq_half_inner_stackedResidual`,
  `gaussNewtonTrajectoryCost_sub_eq_half_inner`,
  `gaussNewtonUniformTrajectoryCost_eq_half_norm_sq`,
  `gaussNewtonUniformTrajectoryCost_sub_eq_half_inner`.
- `policyRollout`, `policyControls`,
  `stateRollout_policyControls`, `isFeasibleTrajectory_policyRollout`,
  `bellmanActionValue`, `bellmanValueOfPolicy`,
  `bellmanValueOfPolicy_self`, `bellmanValueOfPolicy_of_lt`,
  `trajectoryCost_policyControls_eq_bellmanValueOfPolicy_zero`,
  `isLeast_bellmanActionValue`,
  `bellmanValueOfPolicy_zero_le_trajectoryCost`,
  `trajectoryCost_policyControls_le`,
  `isLeast_trajectoryCost`,
  `trajectoryCost_eq_bellmanValueOfPolicy_zero_iff`,
  `trajectoryCost_eq_bellmanValueOfPolicy_zero_iff_of_eq`.
- `coupledTwoStepDynamics`, `coupledTwoStepPolicy`,
  `isLeast_coupledTwoStep_trajectoryCost`,
  `coupledTwoStep_trajectoryCost_eq_optimal_iff`,
  `coupledTwoStep_benchmark_summary`.

## Source correspondence

In `source.tex` (`arXiv:2609.21053v1`):
- Section 2, discrete-time dynamics and total trajectory cost: `trajectoryCost`,
  `trajectoryCost_def`,
  `trajectoryCost_zero`, `trajectoryCost_succ`,
  `trajectoryCost_congr_control`, `trajectoryCost_eq_add_tail`,
  `IsFeasibleTrajectory`, `isFeasibleTrajectory_stateRollout`,
  `IsFeasibleTrajectory.eq_stateRollout_of_le`,
  `IsFeasibleTrajectory.trajectoryCost_eq`.
- Section 2, Gauss-Newton weighted least-squares running and terminal costs:
  `weightedLeastSquaresCost`, `weightedLeastSquaresCost_nonneg`,
  `weightedLeastSquaresCost_nonneg_of_posDef`,
  `weightedLeastSquaresCost_eq_zero_iff`,
  `weightedLeastSquaresCost_pos_iff`,
  `weightedLeastSquaresCost_eq_half_norm_sq`, `gaussNewtonStageCost`,
  `gaussNewtonTerminalCost`, `gaussNewtonTrajectoryCost`,
  `gaussNewtonUniformTrajectoryCost`,
  `gaussNewtonTrajectoryCost_eq_half_norm_sq`.
- Section 4.3, Footnote 4 (stacked square-root residual norms and cancellation-free cost-difference
  formula `j(α) - j* = (1/2) (j(α) + j*) · (j(α) - j*)`):
  `half_norm_sq_sub_half_norm_sq`,
  `weightedLeastSquaresCost_sub_eq_half_inner`,
  `gaussNewtonStackedResidual`,
  `gaussNewtonTrajectoryCost_eq_half_norm_sq_stackedResidual`,
  `gaussNewtonTrajectoryCost_sub_eq_half_inner_stackedResidual`,
  `gaussNewtonTrajectoryCost_sub_eq_half_inner`,
  `gaussNewtonUniformTrajectoryCost_sub_eq_half_inner`.
- Section 2, Bellman value recursion, action-value function, and optimal
  feedback policy:
  `policyRollout`, `policyControls`,
  `stateRollout_policyControls`, `bellmanActionValue`,
  `bellmanValueOfPolicy`, `bellmanValueOfPolicy_self`,
  `bellmanValueOfPolicy_of_lt`,
  `trajectoryCost_policyControls_eq_bellmanValueOfPolicy_zero`,
  `isLeast_bellmanActionValue`,
  `bellmanValueOfPolicy_zero_le_trajectoryCost`,
  `isLeast_trajectoryCost`,
  `trajectoryCost_eq_bellmanValueOfPolicy_zero_iff`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Matrix PaperLib Set WithLp
open scoped InnerProductSpace

namespace Papers.arxiv_2609_21053

/-! ### Section 1: Nonlinear trajectory total cost and feasible trajectories -/

private lemma stateRollout_succ_shift {S U : Type*} (f : ℕ → S → U → S) (x₀ : S) (u : ℕ → U)
    (t : ℕ) :
    Dynamics.stateRollout f x₀ u (t + 1) =
      Dynamics.stateRollout (fun s ↦ f (s + 1)) (f 0 x₀ (u 0)) (fun s ↦ u (s + 1)) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Dynamics.stateRollout_succ (k := t + 1), ih, Dynamics.stateRollout_succ]

section TrajectoryCostDefs

variable {n m : ℕ}
  (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
  (c : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
  (cTerm : EuclideanSpace ℝ (Fin n) → ℝ)

/-- Total finite-horizon cost of a control sequence `u` from initial state `x₀` over `ℓ` steps
under discrete-time nonlinear dynamics `f`, stage costs `c`, and terminal cost `cTerm`:
`cTerm x_ℓ + ∑_{t = 0}^{ℓ - 1} c_t(x_t, u_t)` where `x_t = Dynamics.stateRollout f x₀ u t`. -/
def trajectoryCost (ℓ : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  cTerm (Dynamics.stateRollout f x₀ u ℓ) +
    ∑ t ∈ Finset.range ℓ, c t (Dynamics.stateRollout f x₀ u t) (u t)

/-- Definitional expansion of `trajectoryCost`. -/
theorem trajectoryCost_def (ℓ : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    trajectoryCost f c cTerm ℓ x₀ u =
      cTerm (Dynamics.stateRollout f x₀ u ℓ) +
        ∑ t ∈ Finset.range ℓ, c t (Dynamics.stateRollout f x₀ u t) (u t) := rfl

@[simp, grind =]
lemma trajectoryCost_zero (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    trajectoryCost f c cTerm 0 x₀ u = cTerm x₀ := by
  simp [trajectoryCost]

/-- One-step horizon extension formula for `trajectoryCost` at `ℓ + 1`. -/
theorem trajectoryCost_succ (ℓ : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    trajectoryCost f c cTerm (ℓ + 1) x₀ u =
      cTerm (Dynamics.stateRollout f x₀ u (ℓ + 1)) +
        ((∑ t ∈ Finset.range ℓ, c t (Dynamics.stateRollout f x₀ u t) (u t)) +
          c ℓ (Dynamics.stateRollout f x₀ u ℓ) (u ℓ)) := by
  rw [trajectoryCost_def, Finset.sum_range_succ]

/-- Forward dynamic-programming split of `trajectoryCost` at step `0`:
over `ℓ' + 1` steps, the total cost equals `c 0 x₀ (u 0)` plus the `ℓ'`-step tail `trajectoryCost`
from `f 0 x₀ (u 0)` under shifted dynamics, stage costs, and controls. -/
theorem trajectoryCost_eq_add_tail (ℓ' : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    trajectoryCost f c cTerm (ℓ' + 1) x₀ u =
      c 0 x₀ (u 0) +
        trajectoryCost (fun t ↦ f (t + 1)) (fun t ↦ c (t + 1)) cTerm ℓ'
          (f 0 x₀ (u 0)) (fun t ↦ u (t + 1)) := by
  rw [trajectoryCost_def, trajectoryCost_def, Finset.sum_range_succ', Dynamics.stateRollout_zero,
    stateRollout_succ_shift]
  have hsum :
      (∑ t ∈ Finset.range ℓ', c (t + 1) (Dynamics.stateRollout f x₀ u (t + 1)) (u (t + 1))) =
        ∑ t ∈ Finset.range ℓ',
          c (t + 1)
            (Dynamics.stateRollout (fun s ↦ f (s + 1)) (f 0 x₀ (u 0)) (fun s ↦ u (s + 1)) t)
            (u (t + 1)) :=
    Finset.sum_congr rfl fun t _ ↦ by rw [stateRollout_succ_shift]
  rw [hsum]
  ring

end TrajectoryCostDefs

section TrajectoryCostCongr

variable {n m : ℕ}

/-- Causal congruence of `trajectoryCost` in dynamics, stage costs, terminal cost,
and controls on `0 ≤ t < ℓ`. -/
theorem trajectoryCost_congr
    {f₁ f₂ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {c₁ c₂ : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {cTerm₁ cTerm₂ : EuclideanSpace ℝ (Fin n) → ℝ} {ℓ : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin m)}
    (hf : ∀ t < ℓ, f₁ t = f₂ t) (hc : ∀ t < ℓ, c₁ t = c₂ t) (hcTerm : cTerm₁ = cTerm₂)
    (hu : ∀ t < ℓ, u₁ t = u₂ t) :
    trajectoryCost f₁ c₁ cTerm₁ ℓ x₀ u₁ = trajectoryCost f₂ c₂ cTerm₂ ℓ x₀ u₂ := by
  rw [trajectoryCost_def, trajectoryCost_def, hcTerm, Dynamics.stateRollout_congr hf hu]
  congr 1
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  have htℓ : t < ℓ := Finset.mem_range.mp ht
  rw [hc t htℓ, hu t htℓ,
    Dynamics.stateRollout_congr (fun s hs ↦ hf s (lt_trans hs htℓ))
      (fun s hs ↦ hu s (lt_trans hs htℓ))]

/-- Causal control congruence of `trajectoryCost`: the total cost over horizon `ℓ`
depends only on control inputs `u t` for `t < ℓ`. -/
theorem trajectoryCost_congr_control
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {c : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
    {cTerm : EuclideanSpace ℝ (Fin n) → ℝ} {ℓ : ℕ} {x₀ : EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin m)} (hu : ∀ t < ℓ, u₁ t = u₂ t) :
    trajectoryCost f c cTerm ℓ x₀ u₁ = trajectoryCost f c cTerm ℓ x₀ u₂ :=
  trajectoryCost_congr (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) rfl hu

/-- Predicate asserting that `(x, u)` satisfies the discrete-time dynamics constraint
`x (t + 1) = f t (x t) (u t)` on `0 ≤ t < ℓ`. -/
def IsFeasibleTrajectory
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (ℓ : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∀ t < ℓ, x (t + 1) = f t (x t) (u t)

/-- Definitional unfolding of `IsFeasibleTrajectory`. -/
theorem isFeasibleTrajectory_def
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (ℓ : ℕ) (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    IsFeasibleTrajectory f ℓ x u = (∀ t < ℓ, x (t + 1) = f t (x t) (u t)) := rfl

@[simp, grind =]
lemma isFeasibleTrajectory_iff
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {ℓ : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {u : ℕ → EuclideanSpace ℝ (Fin m)} :
    IsFeasibleTrajectory f ℓ x u ↔ ∀ t < ℓ, x (t + 1) = f t (x t) (u t) := Iff.rfl

/-- `Dynamics.stateRollout f x₀ u` is a feasible trajectory over every horizon `ℓ`. -/
theorem isFeasibleTrajectory_stateRollout
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (ℓ : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    IsFeasibleTrajectory f ℓ (Dynamics.stateRollout f x₀ u) u :=
  fun _ _ ↦ rfl

/-- Every feasible trajectory `(x, u)` over horizon `ℓ` agrees with
`Dynamics.stateRollout f (x 0) u` at all stages `t ≤ ℓ`. -/
theorem IsFeasibleTrajectory.eq_stateRollout_of_le
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {ℓ : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin n)} {u : ℕ → EuclideanSpace ℝ (Fin m)}
    (h : IsFeasibleTrajectory f ℓ x u) {t : ℕ} (ht : t ≤ ℓ) :
    x t = Dynamics.stateRollout f (x 0) u t :=
  Dynamics.eq_stateRollout_of_lt rfl h ht

/-- Along any feasible trajectory `(x, u)` starting at `x 0 = x₀`, the constrained sum
`cTerm (x ℓ) + ∑ t ∈ Finset.range ℓ, c t (x t) (u t)` equals `trajectoryCost f c cTerm ℓ x₀ u`. -/
theorem IsFeasibleTrajectory.trajectoryCost_eq
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    (c : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
    (cTerm : EuclideanSpace ℝ (Fin n) → ℝ) {ℓ : ℕ} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    {x₀ : EuclideanSpace ℝ (Fin n)} {u : ℕ → EuclideanSpace ℝ (Fin m)}
    (hx : IsFeasibleTrajectory f ℓ x u) (hx₀ : x 0 = x₀) :
    cTerm (x ℓ) + (∑ t ∈ Finset.range ℓ, c t (x t) (u t)) =
      trajectoryCost f c cTerm ℓ x₀ u := by
  rw [trajectoryCost_def, ← hx₀, hx.eq_stateRollout_of_le le_rfl]
  congr 1
  exact Finset.sum_congr rfl fun t ht ↦ by
    rw [hx.eq_stateRollout_of_le (Finset.mem_range.mp ht).le]

end TrajectoryCostCongr

/-! ### Section 2: Weighted least-squares (Gauss-Newton) costs and cancellation-free differences -/

section WeightedLeastSquares

/-- Weighted least-squares quadratic form `(1 / 2) * rᵀ W r` on `EuclideanSpace ℝ (Fin k)` for a
weight matrix `W : Matrix (Fin k) (Fin k) ℝ`. -/
def weightedLeastSquaresCost {k : ℕ} (W : Matrix (Fin k) (Fin k) ℝ)
    (r : EuclideanSpace ℝ (Fin k)) : ℝ :=
  (1 / 2 : ℝ) * (r.ofLp ⬝ᵥ (W *ᵥ r.ofLp))

/-- Definitional formula for `weightedLeastSquaresCost`. -/
theorem weightedLeastSquaresCost_def {k : ℕ} (W : Matrix (Fin k) (Fin k) ℝ)
    (r : EuclideanSpace ℝ (Fin k)) :
    weightedLeastSquaresCost W r = (1 / 2 : ℝ) * (r.ofLp ⬝ᵥ (W *ᵥ r.ofLp)) := rfl

/-- Euclidean inner-product representation of `weightedLeastSquaresCost`:
`weightedLeastSquaresCost W r = (1 / 2) * ⟪r, W.toEuclideanLin r⟫_ℝ`. -/
theorem weightedLeastSquaresCost_eq_inner {k : ℕ} (W : Matrix (Fin k) (Fin k) ℝ)
    (r : EuclideanSpace ℝ (Fin k)) :
    weightedLeastSquaresCost W r = (1 / 2 : ℝ) * ⟪r, W.toEuclideanLin r⟫_ℝ := by
  rw [weightedLeastSquaresCost_def, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct_comm]

@[simp, grind =]
lemma weightedLeastSquaresCost_zero {k : ℕ} (W : Matrix (Fin k) (Fin k) ℝ) :
    weightedLeastSquaresCost W 0 = 0 := by
  simp [weightedLeastSquaresCost]

@[simp, grind =]
lemma zero_weightedLeastSquaresCost {k : ℕ} (r : EuclideanSpace ℝ (Fin k)) :
    weightedLeastSquaresCost (0 : Matrix (Fin k) (Fin k) ℝ) r = 0 := by
  simp [weightedLeastSquaresCost]

/-- If `W` is positive semidefinite, `weightedLeastSquaresCost W r` is nonnegative for all `r`. -/
theorem weightedLeastSquaresCost_nonneg {k : ℕ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hW : W.PosSemidef) (r : EuclideanSpace ℝ (Fin k)) :
    0 ≤ weightedLeastSquaresCost W r := by
  rw [weightedLeastSquaresCost_def]
  have hquad : 0 ≤ r.ofLp ⬝ᵥ (W *ᵥ r.ofLp) := by
    simpa only [star_trivial] using hW.dotProduct_mulVec_nonneg r.ofLp
  positivity

/-- If `W` is positive definite, `weightedLeastSquaresCost W r` is nonnegative for all `r`. -/
theorem weightedLeastSquaresCost_nonneg_of_posDef {k : ℕ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hW : W.PosDef) (r : EuclideanSpace ℝ (Fin k)) :
    0 ≤ weightedLeastSquaresCost W r :=
  weightedLeastSquaresCost_nonneg hW.posSemidef r

/-- For positive-definite `W`, `weightedLeastSquaresCost W r = 0` if and only if `r = 0`. -/
theorem weightedLeastSquaresCost_eq_zero_iff {k : ℕ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hW : W.PosDef) {r : EuclideanSpace ℝ (Fin k)} :
    weightedLeastSquaresCost W r = 0 ↔ r = 0 := by
  refine ⟨fun h ↦ ?_, fun hr ↦ by simp [hr]⟩
  rw [weightedLeastSquaresCost_def, mul_eq_zero] at h
  have hdot : star r.ofLp ⬝ᵥ (W *ᵥ r.ofLp) = 0 := by
    simpa only [star_trivial] using h.resolve_left (by norm_num)
  have hWr : W *ᵥ r.ofLp = 0 := hW.posSemidef.dotProduct_mulVec_zero_iff.mp hdot
  have hr₀ : r.ofLp = 0 := hW.mulVec_injective (by simpa using hWr)
  exact WithLp.ofLp_injective 2 hr₀

/-- For positive-definite `W`, `weightedLeastSquaresCost W r` is strictly positive iff `r ≠ 0`. -/
theorem weightedLeastSquaresCost_pos_iff {k : ℕ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hW : W.PosDef) {r : EuclideanSpace ℝ (Fin k)} :
    0 < weightedLeastSquaresCost W r ↔ r ≠ 0 := by
  rw [lt_iff_le_and_ne, ne_comm, Ne, weightedLeastSquaresCost_eq_zero_iff hW]
  exact ⟨fun h ↦ h.2, fun hr ↦ ⟨weightedLeastSquaresCost_nonneg_of_posDef hW r, hr⟩⟩

/-- **Square-root factor norm identity**: if `Uᵀ * U = W` (for `U : Matrix (Fin p) (Fin k) ℝ`,
in particular square `p = k`), then
`weightedLeastSquaresCost W r = (1 / 2) * ‖U.toEuclideanLin r‖ ^ 2`. -/
theorem weightedLeastSquaresCost_eq_half_norm_sq {k p : ℕ} {W : Matrix (Fin k) (Fin k) ℝ}
    {U : Matrix (Fin p) (Fin k) ℝ} (hU : Uᵀ * U = W) (r : EuclideanSpace ℝ (Fin k)) :
    weightedLeastSquaresCost W r = (1 / 2 : ℝ) * ‖U.toEuclideanLin r‖ ^ 2 := by
  rw [weightedLeastSquaresCost_eq_inner, ← hU, ← real_inner_self_eq_norm_sq]
  congr 1
  have hadj := Matrix.toEuclideanLin_conjTranspose_eq_adjoint U
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hadj
  rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  change ⟪r, Uᵀ.toEuclideanLin (U.toEuclideanLin r)⟫_ℝ = _
  rw [hadj, LinearMap.adjoint_inner_right]

/-- **Cancellation-free half-squared-norm difference identity**: in any real inner product space,
`(1 / 2) * ‖j₁‖ ^ 2 - (1 / 2) * ‖j₂‖ ^ 2 = (1 / 2) * ⟪j₁ + j₂, j₁ - j₂⟫_ℝ`. -/
theorem half_norm_sq_sub_half_norm_sq {E : Type*} [SeminormedAddCommGroup E]
    [InnerProductSpace ℝ E] (j₁ j₂ : E) :
    (1 / 2 : ℝ) * ‖j₁‖ ^ 2 - (1 / 2 : ℝ) * ‖j₂‖ ^ 2 =
      (1 / 2 : ℝ) * ⟪j₁ + j₂, j₁ - j₂⟫_ℝ := by
  rw [inner_add_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, real_inner_comm j₂ j₁]
  ring

/-- Cancellation-free difference of two `weightedLeastSquaresCost` values under `Uᵀ * U = W`. -/
theorem weightedLeastSquaresCost_sub_eq_half_inner {k p : ℕ} {W : Matrix (Fin k) (Fin k) ℝ}
    {U : Matrix (Fin p) (Fin k) ℝ} (hU : Uᵀ * U = W) (r₁ r₂ : EuclideanSpace ℝ (Fin k)) :
    weightedLeastSquaresCost W r₁ - weightedLeastSquaresCost W r₂ =
      (1 / 2 : ℝ) *
        ⟪U.toEuclideanLin r₁ + U.toEuclideanLin r₂,
          U.toEuclideanLin r₁ - U.toEuclideanLin r₂⟫_ℝ := by
  rw [weightedLeastSquaresCost_eq_half_norm_sq hU r₁,
    weightedLeastSquaresCost_eq_half_norm_sq hU r₂, half_norm_sq_sub_half_norm_sq]

/-- Gauss-Newton weighted least-squares stage cost `(1 / 2) * r(x, u)ᵀ W r(x, u)`. -/
def gaussNewtonStageCost {n m k : ℕ} (W : Matrix (Fin k) (Fin k) ℝ)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  weightedLeastSquaresCost W (r x u)

/-- Curried definitional identity for `gaussNewtonStageCost`. -/
theorem gaussNewtonStageCost_def {n m k : ℕ} (W : Matrix (Fin k) (Fin k) ℝ)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)) :
    gaussNewtonStageCost W r = fun x u ↦ weightedLeastSquaresCost W (r x u) := rfl

@[simp, grind =]
lemma gaussNewtonStageCost_apply {n m k : ℕ} (W : Matrix (Fin k) (Fin k) ℝ)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    gaussNewtonStageCost W r x u = weightedLeastSquaresCost W (r x u) := rfl

/-- Nonnegativity of `gaussNewtonStageCost` for positive-semidefinite `W`. -/
theorem gaussNewtonStageCost_nonneg {n m k : ℕ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hW : W.PosSemidef)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    0 ≤ gaussNewtonStageCost W r x u :=
  weightedLeastSquaresCost_nonneg hW (r x u)

/-- Nonnegativity of `gaussNewtonStageCost` for positive-definite `W`. -/
theorem gaussNewtonStageCost_nonneg_of_posDef {n m k : ℕ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hW : W.PosDef)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin m)) :
    0 ≤ gaussNewtonStageCost W r x u :=
  weightedLeastSquaresCost_nonneg_of_posDef hW (r x u)

/-- Gauss-Newton weighted least-squares terminal cost `(1 / 2) * rTerm(x)ᵀ WTerm rTerm(x)`. -/
def gaussNewtonTerminalCost {n k : ℕ} (W : Matrix (Fin k) (Fin k) ℝ)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  weightedLeastSquaresCost W (r x)

/-- Curried definitional identity for `gaussNewtonTerminalCost`. -/
theorem gaussNewtonTerminalCost_def {n k : ℕ} (W : Matrix (Fin k) (Fin k) ℝ)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)) :
    gaussNewtonTerminalCost W r = fun x ↦ weightedLeastSquaresCost W (r x) := rfl

@[simp, grind =]
lemma gaussNewtonTerminalCost_apply {n k : ℕ} (W : Matrix (Fin k) (Fin k) ℝ)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) :
    gaussNewtonTerminalCost W r x = weightedLeastSquaresCost W (r x) := rfl

/-- Nonnegativity of `gaussNewtonTerminalCost` for positive-semidefinite `W`. -/
theorem gaussNewtonTerminalCost_nonneg {n k : ℕ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hW : W.PosSemidef) (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ gaussNewtonTerminalCost W r x :=
  weightedLeastSquaresCost_nonneg hW (r x)

/-- Nonnegativity of `gaussNewtonTerminalCost` for positive-definite `W`. -/
theorem gaussNewtonTerminalCost_nonneg_of_posDef {n k : ℕ} {W : Matrix (Fin k) (Fin k) ℝ}
    (hW : W.PosDef) (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ gaussNewtonTerminalCost W r x :=
  weightedLeastSquaresCost_nonneg_of_posDef hW (r x)

end WeightedLeastSquares

section GaussNewtonTrajectoryDefs

variable {n m : ℕ} {k : ℕ → ℕ} {kTerm : ℕ}
  (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
  (W : ∀ t, Matrix (Fin (k t)) (Fin (k t)) ℝ)
  (r : ∀ t, EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (k t)))
  (WTerm : Matrix (Fin kTerm) (Fin kTerm) ℝ)
  (rTerm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin kTerm))

/-- Total Gauss-Newton weighted least-squares trajectory cost over `ℓ` stages with stage-dependent
residual dimensions `k : ℕ → ℕ` and terminal residual dimension `kTerm : ℕ`. -/
def gaussNewtonTrajectoryCost (ℓ : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  trajectoryCost f (fun t ↦ gaussNewtonStageCost (W t) (r t))
    (gaussNewtonTerminalCost WTerm rTerm) ℓ x₀ u

/-- Definitional bridge from `gaussNewtonTrajectoryCost` to `trajectoryCost`. -/
theorem gaussNewtonTrajectoryCost_def (ℓ : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    gaussNewtonTrajectoryCost f W r WTerm rTerm ℓ x₀ u =
      trajectoryCost f (fun t ↦ gaussNewtonStageCost (W t) (r t))
        (gaussNewtonTerminalCost WTerm rTerm) ℓ x₀ u := rfl

/-- Sum expansion of `gaussNewtonTrajectoryCost` via `weightedLeastSquaresCost`. -/
theorem gaussNewtonTrajectoryCost_eq_sum (ℓ : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    gaussNewtonTrajectoryCost f W r WTerm rTerm ℓ x₀ u =
      weightedLeastSquaresCost WTerm (rTerm (Dynamics.stateRollout f x₀ u ℓ)) +
        ∑ t ∈ Finset.range ℓ,
          weightedLeastSquaresCost (W t) (r t (Dynamics.stateRollout f x₀ u t) (u t)) := rfl

@[simp, grind =]
lemma gaussNewtonTrajectoryCost_zero (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    gaussNewtonTrajectoryCost f W r WTerm rTerm 0 x₀ u =
      weightedLeastSquaresCost WTerm (rTerm x₀) := by
  simp [gaussNewtonTrajectoryCost]

/-- One-step horizon extension formula for `gaussNewtonTrajectoryCost` at `ℓ + 1`. -/
theorem gaussNewtonTrajectoryCost_succ (ℓ : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    gaussNewtonTrajectoryCost f W r WTerm rTerm (ℓ + 1) x₀ u =
      weightedLeastSquaresCost WTerm (rTerm (Dynamics.stateRollout f x₀ u (ℓ + 1))) +
        ((∑ t ∈ Finset.range ℓ,
            weightedLeastSquaresCost (W t) (r t (Dynamics.stateRollout f x₀ u t) (u t))) +
          weightedLeastSquaresCost (W ℓ) (r ℓ (Dynamics.stateRollout f x₀ u ℓ) (u ℓ))) :=
  trajectoryCost_succ f (fun t ↦ gaussNewtonStageCost (W t) (r t))
    (gaussNewtonTerminalCost WTerm rTerm) ℓ x₀ u

end GaussNewtonTrajectoryDefs

section GaussNewtonStackedDefs

variable {n m : ℕ} {k p : ℕ → ℕ} {kTerm pTerm : ℕ}
  (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
  (U : ∀ t, Matrix (Fin (p t)) (Fin (k t)) ℝ)
  (r : ∀ t, EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (k t)))
  (UTerm : Matrix (Fin pTerm) (Fin kTerm) ℝ)
  (rTerm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin kTerm))

/-- Stacked `L²` square-root residual vector `j(u)` pairing the terminal weighted residual
`UTerm rTerm(x_ℓ)` with `t ↦ U_t r_t(x_t, u_t)` in the Euclidean `L²` product space. -/
def gaussNewtonStackedResidual (ℓ : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    WithLp 2 (EuclideanSpace ℝ (Fin pTerm) ×
      PiLp 2 (fun t : Fin ℓ ↦ EuclideanSpace ℝ (Fin (p t.val)))) :=
  WithLp.toLp 2
    (UTerm.toEuclideanLin (rTerm (Dynamics.stateRollout f x₀ u ℓ)),
      WithLp.toLp 2 fun t : Fin ℓ ↦
        (U t.val).toEuclideanLin (r t.val (Dynamics.stateRollout f x₀ u t.val) (u t.val)))

/-- Definitional unfolding of `gaussNewtonStackedResidual`. -/
theorem gaussNewtonStackedResidual_def (ℓ : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    gaussNewtonStackedResidual f U r UTerm rTerm ℓ x₀ u =
      WithLp.toLp 2
        (UTerm.toEuclideanLin (rTerm (Dynamics.stateRollout f x₀ u ℓ)),
          WithLp.toLp 2 fun t : Fin ℓ ↦
            (U t.val).toEuclideanLin (r t.val (Dynamics.stateRollout f x₀ u t.val) (u t.val))) :=
  rfl

@[simp, grind =]
lemma gaussNewtonStackedResidual_fst (ℓ : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    (gaussNewtonStackedResidual f U r UTerm rTerm ℓ x₀ u).fst =
      UTerm.toEuclideanLin (rTerm (Dynamics.stateRollout f x₀ u ℓ)) := rfl

@[simp, grind =]
lemma gaussNewtonStackedResidual_snd_apply (ℓ : ℕ) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) (t : Fin ℓ) :
    (gaussNewtonStackedResidual f U r UTerm rTerm ℓ x₀ u).snd t =
      (U t.val).toEuclideanLin (r t.val (Dynamics.stateRollout f x₀ u t.val) (u t.val)) := rfl

end GaussNewtonStackedDefs

section GaussNewtonTrajectoryLemmas

variable {n m : ℕ} {k p : ℕ → ℕ} {kTerm pTerm : ℕ}
  {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
  {W : ∀ t, Matrix (Fin (k t)) (Fin (k t)) ℝ}
  {U : ∀ t, Matrix (Fin (p t)) (Fin (k t)) ℝ}
  {r : ∀ t, EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (k t))}
  {WTerm : Matrix (Fin kTerm) (Fin kTerm) ℝ}
  {UTerm : Matrix (Fin pTerm) (Fin kTerm) ℝ}
  {rTerm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin kTerm)}
  {ℓ : ℕ}

/-- Causal control congruence of `gaussNewtonTrajectoryCost` on `0 ≤ t < ℓ`. -/
theorem gaussNewtonTrajectoryCost_congr_control {x₀ : EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin m)} (hu : ∀ t < ℓ, u₁ t = u₂ t) :
    gaussNewtonTrajectoryCost f W r WTerm rTerm ℓ x₀ u₁ =
      gaussNewtonTrajectoryCost f W r WTerm rTerm ℓ x₀ u₂ :=
  trajectoryCost_congr_control hu

/-- Nonnegativity of `gaussNewtonTrajectoryCost` when all active stage weights `W t`
(`t < ℓ`) and terminal weight `WTerm` are positive semidefinite. -/
theorem gaussNewtonTrajectoryCost_nonneg (hW : ∀ t < ℓ, (W t).PosSemidef)
    (hWTerm : WTerm.PosSemidef) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    0 ≤ gaussNewtonTrajectoryCost f W r WTerm rTerm ℓ x₀ u := by
  rw [gaussNewtonTrajectoryCost_eq_sum]
  exact add_nonneg (weightedLeastSquaresCost_nonneg hWTerm _)
    (Finset.sum_nonneg fun t ht ↦ weightedLeastSquaresCost_nonneg (hW t (Finset.mem_range.mp ht)) _)

/-- Nonnegativity of `gaussNewtonTrajectoryCost` when all active stage weights `W t`
(`t < ℓ`) and terminal weight `WTerm` are positive definite. -/
theorem gaussNewtonTrajectoryCost_nonneg_of_posDef (hW : ∀ t < ℓ, (W t).PosDef)
    (hWTerm : WTerm.PosDef) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    0 ≤ gaussNewtonTrajectoryCost f W r WTerm rTerm ℓ x₀ u :=
  gaussNewtonTrajectoryCost_nonneg (fun t ht ↦ (hW t ht).posSemidef) hWTerm.posSemidef x₀ u

/-- **Trajectory square-root factor norm identity**: if `(U t)ᵀ * U t = W t` for all `t < ℓ` and
`UTermᵀ * UTerm = WTerm`, then `gaussNewtonTrajectoryCost` equals `(1 / 2)` times
`‖UTerm rTerm(x_ℓ)‖² + ∑_{t < ℓ} ‖U_t r_t(x_t, u_t)‖²`. -/
theorem gaussNewtonTrajectoryCost_eq_half_norm_sq (hU : ∀ t < ℓ, (U t)ᵀ * U t = W t)
    (hUTerm : UTermᵀ * UTerm = WTerm) (x₀ : EuclideanSpace ℝ (Fin n))
    (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    gaussNewtonTrajectoryCost f W r WTerm rTerm ℓ x₀ u =
      (1 / 2 : ℝ) *
        (‖UTerm.toEuclideanLin (rTerm (Dynamics.stateRollout f x₀ u ℓ))‖ ^ 2 +
          ∑ t ∈ Finset.range ℓ,
            ‖(U t).toEuclideanLin (r t (Dynamics.stateRollout f x₀ u t) (u t))‖ ^ 2) := by
  rw [gaussNewtonTrajectoryCost_eq_sum, weightedLeastSquaresCost_eq_half_norm_sq hUTerm]
  have hsum :
      (∑ t ∈ Finset.range ℓ,
          weightedLeastSquaresCost (W t) (r t (Dynamics.stateRollout f x₀ u t) (u t))) =
        (1 / 2 : ℝ) *
          ∑ t ∈ Finset.range ℓ,
            ‖(U t).toEuclideanLin (r t (Dynamics.stateRollout f x₀ u t) (u t))‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht ↦
      weightedLeastSquaresCost_eq_half_norm_sq (hU t (Finset.mem_range.mp ht)) _
  rw [hsum, mul_add]

/-- Under `(U t)ᵀ * U t = W t` (`t < ℓ`) and `UTermᵀ * UTerm = WTerm`,
`gaussNewtonTrajectoryCost` equals `(1 / 2) * ‖gaussNewtonStackedResidual ... u‖ ^ 2`. -/
theorem gaussNewtonTrajectoryCost_eq_half_norm_sq_stackedResidual
    (hU : ∀ t < ℓ, (U t)ᵀ * U t = W t) (hUTerm : UTermᵀ * UTerm = WTerm)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    gaussNewtonTrajectoryCost f W r WTerm rTerm ℓ x₀ u =
      (1 / 2 : ℝ) * ‖gaussNewtonStackedResidual f U r UTerm rTerm ℓ x₀ u‖ ^ 2 := by
  rw [gaussNewtonTrajectoryCost_eq_half_norm_sq hU hUTerm]
  congr 1
  have hfst : (gaussNewtonStackedResidual f U r UTerm rTerm ℓ x₀ u).fst =
      UTerm.toEuclideanLin (rTerm (Dynamics.stateRollout f x₀ u ℓ)) := rfl
  have hsnd : ‖(gaussNewtonStackedResidual f U r UTerm rTerm ℓ x₀ u).snd‖ ^ 2 =
      ∑ t ∈ Finset.range ℓ,
        ‖(U t).toEuclideanLin (r t (Dynamics.stateRollout f x₀ u t) (u t))‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, ← Fin.sum_univ_eq_sum_range]
    rfl
  rw [WithLp.prod_norm_sq_eq_of_L2, hfst, hsnd]

/-- Stacked-vector cancellation-free trajectory cost-difference formula:
`j(u₁) - j(u₂) = (1 / 2) * ⟪j_stack(u₁) + j_stack(u₂), j_stack(u₁) - j_stack(u₂)⟫_ℝ`. -/
theorem gaussNewtonTrajectoryCost_sub_eq_half_inner_stackedResidual
    (hU : ∀ t < ℓ, (U t)ᵀ * U t = W t) (hUTerm : UTermᵀ * UTerm = WTerm)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin m)) :
    gaussNewtonTrajectoryCost f W r WTerm rTerm ℓ x₀ u₁ -
        gaussNewtonTrajectoryCost f W r WTerm rTerm ℓ x₀ u₂ =
      (1 / 2 : ℝ) *
        ⟪gaussNewtonStackedResidual f U r UTerm rTerm ℓ x₀ u₁ +
            gaussNewtonStackedResidual f U r UTerm rTerm ℓ x₀ u₂,
          gaussNewtonStackedResidual f U r UTerm rTerm ℓ x₀ u₁ -
            gaussNewtonStackedResidual f U r UTerm rTerm ℓ x₀ u₂⟫_ℝ := by
  rw [gaussNewtonTrajectoryCost_eq_half_norm_sq_stackedResidual hU hUTerm x₀ u₁,
    gaussNewtonTrajectoryCost_eq_half_norm_sq_stackedResidual hU hUTerm x₀ u₂,
    half_norm_sq_sub_half_norm_sq]

/-- **Trajectory-level cancellation-free cost-difference formula**: under `(U t)ᵀ * U t = W t`
(`t < ℓ`) and `UTermᵀ * UTerm = WTerm`, the difference of Gauss-Newton trajectory costs between
controls `u₁` and `u₂` equals `(1 / 2)` times the terminal sum-against-difference inner product
plus the stagewise sum of `⟪U_t r_t(x₁ t, u₁ t) + U_t r_t(x₂ t, u₂ t),
U_t r_t(x₁ t, u₁ t) - U_t r_t(x₂ t, u₂ t)⟫_ℝ`. -/
theorem gaussNewtonTrajectoryCost_sub_eq_half_inner (hU : ∀ t < ℓ, (U t)ᵀ * U t = W t)
    (hUTerm : UTermᵀ * UTerm = WTerm) (x₀ : EuclideanSpace ℝ (Fin n))
    (u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin m)) :
    gaussNewtonTrajectoryCost f W r WTerm rTerm ℓ x₀ u₁ -
        gaussNewtonTrajectoryCost f W r WTerm rTerm ℓ x₀ u₂ =
      (1 / 2 : ℝ) *
        (⟪UTerm.toEuclideanLin (rTerm (Dynamics.stateRollout f x₀ u₁ ℓ)) +
              UTerm.toEuclideanLin (rTerm (Dynamics.stateRollout f x₀ u₂ ℓ)),
            UTerm.toEuclideanLin (rTerm (Dynamics.stateRollout f x₀ u₁ ℓ)) -
              UTerm.toEuclideanLin (rTerm (Dynamics.stateRollout f x₀ u₂ ℓ))⟫_ℝ +
          ∑ t ∈ Finset.range ℓ,
            ⟪(U t).toEuclideanLin (r t (Dynamics.stateRollout f x₀ u₁ t) (u₁ t)) +
                (U t).toEuclideanLin (r t (Dynamics.stateRollout f x₀ u₂ t) (u₂ t)),
              (U t).toEuclideanLin (r t (Dynamics.stateRollout f x₀ u₁ t) (u₁ t)) -
                (U t).toEuclideanLin (r t (Dynamics.stateRollout f x₀ u₂ t) (u₂ t))⟫_ℝ) := by
  rw [gaussNewtonTrajectoryCost_eq_sum, gaussNewtonTrajectoryCost_eq_sum, add_sub_add_comm,
    weightedLeastSquaresCost_sub_eq_half_inner hUTerm, ← Finset.sum_sub_distrib]
  have hsum :
      (∑ t ∈ Finset.range ℓ,
          (weightedLeastSquaresCost (W t) (r t (Dynamics.stateRollout f x₀ u₁ t) (u₁ t)) -
            weightedLeastSquaresCost (W t) (r t (Dynamics.stateRollout f x₀ u₂ t) (u₂ t)))) =
        (1 / 2 : ℝ) *
          ∑ t ∈ Finset.range ℓ,
            ⟪(U t).toEuclideanLin (r t (Dynamics.stateRollout f x₀ u₁ t) (u₁ t)) +
                (U t).toEuclideanLin (r t (Dynamics.stateRollout f x₀ u₂ t) (u₂ t)),
              (U t).toEuclideanLin (r t (Dynamics.stateRollout f x₀ u₁ t) (u₁ t)) -
                (U t).toEuclideanLin (r t (Dynamics.stateRollout f x₀ u₂ t) (u₂ t))⟫_ℝ := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun t ht ↦
      weightedLeastSquaresCost_sub_eq_half_inner (hU t (Finset.mem_range.mp ht)) _ _
  rw [hsum, ← mul_add]

end GaussNewtonTrajectoryLemmas

section GaussNewtonUniform

variable {n m k : ℕ}

/-- Uniform-dimension specialization of `gaussNewtonTrajectoryCost` in which every
running and terminal residual vector takes values in `EuclideanSpace ℝ (Fin k)`. -/
def gaussNewtonUniformTrajectoryCost
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (W : ℕ → Matrix (Fin k) (Fin k) ℝ)
    (r : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (WTerm : Matrix (Fin k) (Fin k) ℝ)
    (rTerm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (ℓ : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) : ℝ :=
  gaussNewtonTrajectoryCost (k := fun _ ↦ k) f W r WTerm rTerm ℓ x₀ u

/-- Definitional unfolding of `gaussNewtonUniformTrajectoryCost`. -/
theorem gaussNewtonUniformTrajectoryCost_def
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (W : ℕ → Matrix (Fin k) (Fin k) ℝ)
    (r : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (WTerm : Matrix (Fin k) (Fin k) ℝ)
    (rTerm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)) :
    gaussNewtonUniformTrajectoryCost f W r WTerm rTerm =
      gaussNewtonTrajectoryCost (k := fun _ ↦ k) f W r WTerm rTerm := rfl

@[simp, grind =]
lemma gaussNewtonUniformTrajectoryCost_apply
    (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
    (W : ℕ → Matrix (Fin k) (Fin k) ℝ)
    (r : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k))
    (WTerm : Matrix (Fin k) (Fin k) ℝ)
    (rTerm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k))
    (ℓ : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    gaussNewtonUniformTrajectoryCost f W r WTerm rTerm ℓ x₀ u =
      gaussNewtonTrajectoryCost (k := fun _ ↦ k) f W r WTerm rTerm ℓ x₀ u := rfl

/-- Uniform-dimension specialization of `gaussNewtonTrajectoryCost_eq_half_norm_sq`
for square factors `U : ℕ → Matrix (Fin k) (Fin k) ℝ` and `UTerm : Matrix (Fin k) (Fin k) ℝ`. -/
theorem gaussNewtonUniformTrajectoryCost_eq_half_norm_sq
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {W U : ℕ → Matrix (Fin k) (Fin k) ℝ}
    {r : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    {WTerm UTerm : Matrix (Fin k) (Fin k) ℝ}
    {rTerm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {ℓ : ℕ} (hU : ∀ t < ℓ, (U t)ᵀ * U t = W t) (hUTerm : UTermᵀ * UTerm = WTerm)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    gaussNewtonUniformTrajectoryCost f W r WTerm rTerm ℓ x₀ u =
      (1 / 2 : ℝ) *
        (‖UTerm.toEuclideanLin (rTerm (Dynamics.stateRollout f x₀ u ℓ))‖ ^ 2 +
          ∑ t ∈ Finset.range ℓ,
            ‖(U t).toEuclideanLin (r t (Dynamics.stateRollout f x₀ u t) (u t))‖ ^ 2) :=
  gaussNewtonTrajectoryCost_eq_half_norm_sq (k := fun _ ↦ k) (p := fun _ ↦ k) hU hUTerm x₀ u

/-- Uniform-dimension specialization of `gaussNewtonTrajectoryCost_sub_eq_half_inner`
for square factors `U : ℕ → Matrix (Fin k) (Fin k) ℝ` and `UTerm : Matrix (Fin k) (Fin k) ℝ`. -/
theorem gaussNewtonUniformTrajectoryCost_sub_eq_half_inner
    {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
    {W U : ℕ → Matrix (Fin k) (Fin k) ℝ}
    {r : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin k)}
    {WTerm UTerm : Matrix (Fin k) (Fin k) ℝ}
    {rTerm : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)}
    {ℓ : ℕ} (hU : ∀ t < ℓ, (U t)ᵀ * U t = W t) (hUTerm : UTermᵀ * UTerm = WTerm)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin m)) :
    gaussNewtonUniformTrajectoryCost f W r WTerm rTerm ℓ x₀ u₁ -
        gaussNewtonUniformTrajectoryCost f W r WTerm rTerm ℓ x₀ u₂ =
      (1 / 2 : ℝ) *
        (⟪UTerm.toEuclideanLin (rTerm (Dynamics.stateRollout f x₀ u₁ ℓ)) +
              UTerm.toEuclideanLin (rTerm (Dynamics.stateRollout f x₀ u₂ ℓ)),
            UTerm.toEuclideanLin (rTerm (Dynamics.stateRollout f x₀ u₁ ℓ)) -
              UTerm.toEuclideanLin (rTerm (Dynamics.stateRollout f x₀ u₂ ℓ))⟫_ℝ +
          ∑ t ∈ Finset.range ℓ,
            ⟪(U t).toEuclideanLin (r t (Dynamics.stateRollout f x₀ u₁ t) (u₁ t)) +
                (U t).toEuclideanLin (r t (Dynamics.stateRollout f x₀ u₂ t) (u₂ t)),
              (U t).toEuclideanLin (r t (Dynamics.stateRollout f x₀ u₁ t) (u₁ t)) -
                (U t).toEuclideanLin (r t (Dynamics.stateRollout f x₀ u₂ t) (u₂ t))⟫_ℝ) :=
  gaussNewtonTrajectoryCost_sub_eq_half_inner (k := fun _ ↦ k) (p := fun _ ↦ k) hU hUTerm x₀ u₁ u₂

end GaussNewtonUniform

/-! ### Section 3: Bellman dynamic programming equations, optimality, and uniqueness -/

section PolicyRolloutDefs

variable {n m : ℕ}
  (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
  (π : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))

/-- Closed-loop state trajectory `t ↦ x_t` induced by feedback policy `π` from initial state `x₀`:
`x_0 = x₀` and `x_{t + 1} = f t x_t (π t x_t)`. -/
def policyRollout (x₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | t + 1 => f t (policyRollout x₀ t) (π t (policyRollout x₀ t))

/-- Structural `Nat.rec` characterization of `policyRollout`. -/
theorem policyRollout_def (x₀ : EuclideanSpace ℝ (Fin n)) :
    policyRollout f π x₀ = Nat.rec x₀ (fun t xt ↦ f t xt (π t xt)) := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp only [policyRollout, ih]

@[simp, grind =]
lemma policyRollout_zero (x₀ : EuclideanSpace ℝ (Fin n)) :
    policyRollout f π x₀ 0 = x₀ := rfl

@[simp, grind =]
lemma policyRollout_succ (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    policyRollout f π x₀ (t + 1) =
      f t (policyRollout f π x₀ t) (π t (policyRollout f π x₀ t)) := rfl

/-- Time-shift recursion for `policyRollout` after step `0`. -/
theorem policyRollout_succ_shift (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    policyRollout f π x₀ (t + 1) =
      policyRollout (fun s ↦ f (s + 1)) (fun s ↦ π (s + 1)) (f 0 x₀ (π 0 x₀)) t := by
  induction t with
  | zero => rfl
  | succ t ih => rw [policyRollout_succ (t := t + 1), ih, policyRollout_succ]

/-- Open-loop control sequence `t ↦ π t (policyRollout f π x₀ t)` generated along the closed-loop
rollout of feedback policy `π` from initial state `x₀`. -/
def policyControls (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) : EuclideanSpace ℝ (Fin m) :=
  π t (policyRollout f π x₀ t)

/-- Curried definitional identity for `policyControls`. -/
theorem policyControls_def (x₀ : EuclideanSpace ℝ (Fin n)) :
    policyControls f π x₀ = fun t ↦ π t (policyRollout f π x₀ t) := rfl

@[simp, grind =]
lemma policyControls_apply (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    policyControls f π x₀ t = π t (policyRollout f π x₀ t) := rfl

/-- Time-shift identity for `policyControls` after step `0`. -/
theorem policyControls_succ_shift (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    policyControls f π x₀ (t + 1) =
      policyControls (fun s ↦ f (s + 1)) (fun s ↦ π (s + 1)) (f 0 x₀ (π 0 x₀)) t := by
  rw [policyControls_apply, policyControls_apply, policyRollout_succ_shift]

/-- Rolling out `Dynamics.stateRollout` under `policyControls f π x₀` reproduces the closed-loop
trajectory `policyRollout f π x₀`. -/
@[simp, grind =]
theorem stateRollout_policyControls (x₀ : EuclideanSpace ℝ (Fin n)) :
    Dynamics.stateRollout f x₀ (policyControls f π x₀) = policyRollout f π x₀ := by
  funext t
  induction t with
  | zero => rfl
  | succ t ih => simp [ih]

/-- `(policyRollout f π x₀, policyControls f π x₀)` satisfies the dynamics constraint over `ℓ`. -/
theorem isFeasibleTrajectory_policyRollout (ℓ : ℕ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsFeasibleTrajectory f ℓ (policyRollout f π x₀) (policyControls f π x₀) :=
  fun _ _ ↦ rfl

end PolicyRolloutDefs

section BellmanActionValueDefs

variable {n m : ℕ}
  (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
  (c : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
  (vNext : EuclideanSpace ℝ (Fin n) → ℝ)

/-- Bellman action-value function `q_t(x, u) = c_t(x, u) + vNext (f_t(x, u))` combining immediate
stage cost `c t x u` with next-stage cost-to-go `vNext` evaluated at `f t x u`. -/
def bellmanActionValue (t : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) : ℝ :=
  c t x u + vNext (f t x u)

/-- Curried definitional identity for `bellmanActionValue`. -/
theorem bellmanActionValue_def (t : ℕ) :
    bellmanActionValue f c vNext t = fun x u ↦ c t x u + vNext (f t x u) := rfl

@[simp, grind =]
lemma bellmanActionValue_apply (t : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    bellmanActionValue f c vNext t x u = c t x u + vNext (f t x u) := rfl

end BellmanActionValueDefs

section BellmanValueDefs

variable {n m : ℕ}
  (f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n))
  (c : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ)
  (cTerm : EuclideanSpace ℝ (Fin n) → ℝ)
  (π : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))

/-- Backward cost-to-go (value function) `v_t(x)` along feedback policy `π` over horizon `ℓ`:
for `t < ℓ`, `c t x (π t x) + v_{t + 1}(f t x (π t x))`, and for `ℓ ≤ t`, `cTerm x`. -/
def bellmanValueOfPolicy (ℓ t : ℕ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if _ : t < ℓ then
    c t x (π t x) + bellmanValueOfPolicy ℓ (t + 1) (f t x (π t x))
  else
    cTerm x
termination_by ℓ - t

/-- Unfolding characterization of `bellmanValueOfPolicy`. -/
theorem bellmanValueOfPolicy_def (ℓ t : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    bellmanValueOfPolicy f c cTerm π ℓ t x =
      if t < ℓ then
        c t x (π t x) + bellmanValueOfPolicy f c cTerm π ℓ (t + 1) (f t x (π t x))
      else
        cTerm x := by
  rw [bellmanValueOfPolicy]
  split_ifs <;> rfl

end BellmanValueDefs

section BellmanOptimality

variable {n m : ℕ}
  {f : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin n)}
  {c : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ}
  {cTerm : EuclideanSpace ℝ (Fin n) → ℝ}
  {π : ℕ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}

/-- For `ℓ ≤ t`, `bellmanValueOfPolicy` equals the terminal cost `cTerm x`. -/
theorem bellmanValueOfPolicy_of_le {ℓ t : ℕ} (ht : ℓ ≤ t) (x : EuclideanSpace ℝ (Fin n)) :
    bellmanValueOfPolicy f c cTerm π ℓ t x = cTerm x := by
  rw [bellmanValueOfPolicy_def]
  split_ifs with h
  · exact absurd h (not_lt_of_ge ht)
  · rfl

/-- Backward Bellman policy-evaluation equation `v_t(x) = q_t(x, π_t(x))` for `t < ℓ`. -/
theorem bellmanValueOfPolicy_of_lt {ℓ t : ℕ} (ht : t < ℓ) (x : EuclideanSpace ℝ (Fin n)) :
    bellmanValueOfPolicy f c cTerm π ℓ t x =
      bellmanActionValue f c (bellmanValueOfPolicy f c cTerm π ℓ (t + 1)) t x (π t x) := by
  rw [bellmanValueOfPolicy_def, bellmanActionValue_apply]
  split_ifs
  rfl

variable (f c cTerm π) in
/-- Terminal Bellman boundary condition `v_ℓ(x) = c_ℓ(x)` at `t = ℓ`. -/
@[simp, grind =]
theorem bellmanValueOfPolicy_self (ℓ : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    bellmanValueOfPolicy f c cTerm π ℓ ℓ x = cTerm x :=
  bellmanValueOfPolicy_of_le le_rfl x

variable (f c cTerm π) in
/-- Time-shift invariance of `bellmanValueOfPolicy` between `(ℓ, t)` on shifted data
and `(ℓ + 1, t + 1)` on unshifted data. -/
theorem bellmanValueOfPolicy_succ_shift (ℓ t : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    bellmanValueOfPolicy (fun s ↦ f (s + 1)) (fun s ↦ c (s + 1)) cTerm
        (fun s ↦ π (s + 1)) ℓ t x =
      bellmanValueOfPolicy f c cTerm π (ℓ + 1) (t + 1) x := by
  suffices ∀ d t x, ℓ - t = d →
      bellmanValueOfPolicy (fun s ↦ f (s + 1)) (fun s ↦ c (s + 1)) cTerm
          (fun s ↦ π (s + 1)) ℓ t x =
        bellmanValueOfPolicy f c cTerm π (ℓ + 1) (t + 1) x from
    this (ℓ - t) t x rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro t x hd
    by_cases ht : t < ℓ
    · have ht1 : t + 1 < ℓ + 1 := Nat.succ_lt_succ ht
      rw [bellmanValueOfPolicy_of_lt ht, bellmanValueOfPolicy_of_lt ht1,
        bellmanActionValue_apply, bellmanActionValue_apply,
        ih (ℓ - (t + 1)) (by omega) (t + 1) (f (t + 1) x (π (t + 1) x)) rfl]
    · have ht1 : ℓ + 1 ≤ t + 1 := by omega
      rw [bellmanValueOfPolicy_of_le (le_of_not_gt ht), bellmanValueOfPolicy_of_le ht1]

private lemma bellmanActionValue_tail_eq (ℓ t : ℕ) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin m)) :
    bellmanActionValue (fun s ↦ f (s + 1)) (fun s ↦ c (s + 1))
        (bellmanValueOfPolicy (fun s ↦ f (s + 1)) (fun s ↦ c (s + 1)) cTerm
          (fun s ↦ π (s + 1)) ℓ (t + 1)) t x u =
      bellmanActionValue f c
        (bellmanValueOfPolicy f c cTerm π (ℓ + 1) (t + 2)) (t + 1) x u := by
  simp only [bellmanActionValue_apply, bellmanValueOfPolicy_succ_shift]

variable (f c cTerm π) in
/-- **Policy evaluation identity**: the trajectory cost of executing `policyControls f π x₀`
over horizon `ℓ` from `x₀` equals `bellmanValueOfPolicy f c cTerm π ℓ 0 x₀`. -/
theorem trajectoryCost_policyControls_eq_bellmanValueOfPolicy_zero (ℓ : ℕ)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    trajectoryCost f c cTerm ℓ x₀ (policyControls f π x₀) =
      bellmanValueOfPolicy f c cTerm π ℓ 0 x₀ := by
  induction ℓ generalizing f c π x₀ with
  | zero => simp
  | succ ℓ ih =>
    rw [trajectoryCost_eq_add_tail, policyControls_apply, policyRollout_zero]
    have hctrl :
        (fun t ↦ policyControls f π x₀ (t + 1)) =
          policyControls (fun t ↦ f (t + 1)) (fun t ↦ π (t + 1)) (f 0 x₀ (π 0 x₀)) := by
      funext t
      exact policyControls_succ_shift f π x₀ t
    rw [hctrl, ih, bellmanValueOfPolicy_succ_shift,
      bellmanValueOfPolicy_of_lt (Nat.zero_lt_succ ℓ), bellmanActionValue_apply]

/-- **Stagewise Bellman optimality (`IsLeast`)**: if `π t x` minimizes
`bellmanActionValue f c (bellmanValueOfPolicy f c cTerm π ℓ (t + 1)) t x` at stage `t < ℓ` and
state `x`, then `bellmanValueOfPolicy f c cTerm π ℓ t x` is the least element of the range of that
action-value function. -/
theorem isLeast_bellmanActionValue {ℓ t : ℕ} {x : EuclideanSpace ℝ (Fin n)} (ht : t < ℓ)
    (hOpt : ∀ u,
      bellmanActionValue f c (bellmanValueOfPolicy f c cTerm π ℓ (t + 1)) t x (π t x) ≤
        bellmanActionValue f c (bellmanValueOfPolicy f c cTerm π ℓ (t + 1)) t x u) :
    IsLeast
      (Set.range (bellmanActionValue f c (bellmanValueOfPolicy f c cTerm π ℓ (t + 1)) t x))
      (bellmanValueOfPolicy f c cTerm π ℓ t x) := by
  refine ⟨⟨π t x, (bellmanValueOfPolicy_of_lt ht x).symm⟩, ?_⟩
  rintro _ ⟨u, rfl⟩
  rw [bellmanValueOfPolicy_of_lt ht x]
  exact hOpt u

/-- **Bellman verification lower bound**: if `π t x` minimizes the Bellman action-value function
`q_t(x, ·)` for every `t < ℓ` and state `x`, then `bellmanValueOfPolicy f c cTerm π ℓ 0 x₀` bounds
`trajectoryCost f c cTerm ℓ x₀ u` below for every open-loop control sequence `u`. -/
theorem bellmanValueOfPolicy_zero_le_trajectoryCost {ℓ : ℕ}
    (hOpt : ∀ t < ℓ, ∀ x u,
      bellmanActionValue f c (bellmanValueOfPolicy f c cTerm π ℓ (t + 1)) t x (π t x) ≤
        bellmanActionValue f c (bellmanValueOfPolicy f c cTerm π ℓ (t + 1)) t x u)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    bellmanValueOfPolicy f c cTerm π ℓ 0 x₀ ≤ trajectoryCost f c cTerm ℓ x₀ u := by
  induction ℓ generalizing f c π x₀ u with
  | zero => simp
  | succ ℓ ih =>
    have htail := ih (f := fun s ↦ f (s + 1)) (c := fun s ↦ c (s + 1))
      (π := fun s ↦ π (s + 1))
      (fun t ht x v ↦ by
        rw [bellmanActionValue_tail_eq, bellmanActionValue_tail_eq]
        exact hOpt (t + 1) (Nat.succ_lt_succ ht) x v)
      (f 0 x₀ (u 0)) (fun s ↦ u (s + 1))
    rw [bellmanValueOfPolicy_succ_shift] at htail
    have hstep0 := hOpt 0 (Nat.zero_lt_succ ℓ) x₀ (u 0)
    rw [bellmanValueOfPolicy_of_lt (Nat.zero_lt_succ ℓ), trajectoryCost_eq_add_tail]
    exact hstep0.trans (by rw [bellmanActionValue_apply]; gcongr)

/-- If `π` satisfies stagewise Bellman optimality on `0 ≤ t < ℓ`, then `policyControls f π x₀`
achieves a total trajectory cost less than or equal to every control sequence `u`. -/
theorem trajectoryCost_policyControls_le {ℓ : ℕ}
    (hOpt : ∀ t < ℓ, ∀ x u,
      bellmanActionValue f c (bellmanValueOfPolicy f c cTerm π ℓ (t + 1)) t x (π t x) ≤
        bellmanActionValue f c (bellmanValueOfPolicy f c cTerm π ℓ (t + 1)) t x u)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    trajectoryCost f c cTerm ℓ x₀ (policyControls f π x₀) ≤
      trajectoryCost f c cTerm ℓ x₀ u := by
  rw [trajectoryCost_policyControls_eq_bellmanValueOfPolicy_zero]
  exact bellmanValueOfPolicy_zero_le_trajectoryCost hOpt x₀ u

/-- **Global Bellman optimality (`IsLeast`)**: if `π t x` minimizes `q_t(x, ·)` for every `t < ℓ`
and `x`, then `bellmanValueOfPolicy f c cTerm π ℓ 0 x₀` is the least achievable total cost in
`Set.range (trajectoryCost f c cTerm ℓ x₀)`. -/
theorem isLeast_trajectoryCost {ℓ : ℕ}
    (hOpt : ∀ t < ℓ, ∀ x u,
      bellmanActionValue f c (bellmanValueOfPolicy f c cTerm π ℓ (t + 1)) t x (π t x) ≤
        bellmanActionValue f c (bellmanValueOfPolicy f c cTerm π ℓ (t + 1)) t x u)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    IsLeast (Set.range (trajectoryCost f c cTerm ℓ x₀))
      (bellmanValueOfPolicy f c cTerm π ℓ 0 x₀) := by
  refine ⟨⟨policyControls f π x₀,
    trajectoryCost_policyControls_eq_bellmanValueOfPolicy_zero f c cTerm π ℓ x₀⟩, ?_⟩
  rintro _ ⟨u, rfl⟩
  exact bellmanValueOfPolicy_zero_le_trajectoryCost hOpt x₀ u

/-- **Bellman uniqueness characterization**: if for every `t < ℓ` and state `x`, `π t x` is the
unique global minimizer of `q_t(x, ·)` (`q_t(x, u) ≤ q_t(x, π_t(x)) → u = π_t(x)`), then a control
sequence `u` attains the optimal cost `bellmanValueOfPolicy f c cTerm π ℓ 0 x₀` if and only if
`u t = policyControls f π x₀ t` for all `t < ℓ`. -/
theorem trajectoryCost_eq_bellmanValueOfPolicy_zero_iff {ℓ : ℕ}
    (hUniq : ∀ t < ℓ, ∀ x u,
      bellmanActionValue f c (bellmanValueOfPolicy f c cTerm π ℓ (t + 1)) t x u ≤
        bellmanActionValue f c (bellmanValueOfPolicy f c cTerm π ℓ (t + 1)) t x (π t x) →
        u = π t x)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    trajectoryCost f c cTerm ℓ x₀ u = bellmanValueOfPolicy f c cTerm π ℓ 0 x₀ ↔
      ∀ t < ℓ, u t = policyControls f π x₀ t := by
  refine ⟨fun hCost ↦ ?_, fun hu ↦ ?_⟩
  · induction ℓ generalizing f c π x₀ u with
    | zero => intro _ ht; omega
    | succ ℓ ih =>
      have hOpt : ∀ t < ℓ + 1, ∀ x v,
          bellmanActionValue f c (bellmanValueOfPolicy f c cTerm π (ℓ + 1) (t + 1)) t x (π t x) ≤
            bellmanActionValue f c (bellmanValueOfPolicy f c cTerm π (ℓ + 1) (t + 1)) t x v :=
        fun t ht x v ↦ by
          rcases le_total
            (bellmanActionValue f c (bellmanValueOfPolicy f c cTerm π (ℓ + 1) (t + 1)) t x (π t x))
            (bellmanActionValue f c (bellmanValueOfPolicy f c cTerm π (ℓ + 1) (t + 1)) t x v) with
            hle | hge
          · exact hle
          · rw [hUniq t ht x v hge]
      have hUniqTail : ∀ t < ℓ, ∀ x v,
          bellmanActionValue (fun s ↦ f (s + 1)) (fun s ↦ c (s + 1))
            (bellmanValueOfPolicy (fun s ↦ f (s + 1)) (fun s ↦ c (s + 1)) cTerm
              (fun s ↦ π (s + 1)) ℓ (t + 1)) t x v ≤
          bellmanActionValue (fun s ↦ f (s + 1)) (fun s ↦ c (s + 1))
            (bellmanValueOfPolicy (fun s ↦ f (s + 1)) (fun s ↦ c (s + 1)) cTerm
              (fun s ↦ π (s + 1)) ℓ (t + 1)) t x (π (t + 1) x) →
          v = π (t + 1) x := fun t ht x v hle ↦ by
        rw [bellmanActionValue_tail_eq, bellmanActionValue_tail_eq] at hle
        exact hUniq (t + 1) (Nat.succ_lt_succ ht) x v hle
      have htail_le := bellmanValueOfPolicy_zero_le_trajectoryCost
        (f := fun s ↦ f (s + 1)) (c := fun s ↦ c (s + 1)) (π := fun s ↦ π (s + 1))
        (fun t ht x v ↦ by
          rw [bellmanActionValue_tail_eq, bellmanActionValue_tail_eq]
          exact hOpt (t + 1) (Nat.succ_lt_succ ht) x v)
        (f 0 x₀ (u 0)) (fun s ↦ u (s + 1))
      have htail_shift := bellmanValueOfPolicy_succ_shift f c cTerm π ℓ 0 (f 0 x₀ (u 0))
      have hv0 : bellmanValueOfPolicy f c cTerm π (ℓ + 1) 0 x₀ =
          bellmanActionValue f c (bellmanValueOfPolicy f c cTerm π (ℓ + 1) 1) 0 x₀ (π 0 x₀) :=
        bellmanValueOfPolicy_of_lt (Nat.zero_lt_succ ℓ) x₀
      have hcost_split :
          trajectoryCost f c cTerm (ℓ + 1) x₀ u =
            bellmanActionValue f c (bellmanValueOfPolicy f c cTerm π (ℓ + 1) 1) 0 x₀ (u 0) +
              (trajectoryCost (fun s ↦ f (s + 1)) (fun s ↦ c (s + 1)) cTerm ℓ
                  (f 0 x₀ (u 0)) (fun s ↦ u (s + 1)) -
                bellmanValueOfPolicy (fun s ↦ f (s + 1)) (fun s ↦ c (s + 1)) cTerm
                  (fun s ↦ π (s + 1)) ℓ 0 (f 0 x₀ (u 0))) := by
        rw [trajectoryCost_eq_add_tail, bellmanActionValue_apply, htail_shift]
        ring
      have hq0_le :
          bellmanActionValue f c (bellmanValueOfPolicy f c cTerm π (ℓ + 1) 1) 0 x₀ (u 0) ≤
            bellmanActionValue f c (bellmanValueOfPolicy f c cTerm π (ℓ + 1) 1) 0 x₀ (π 0 x₀) := by
        linarith
      have hu0 : u 0 = π 0 x₀ := hUniq 0 (Nat.zero_lt_succ ℓ) x₀ (u 0) hq0_le
      have hq0_eq :
          bellmanActionValue f c (bellmanValueOfPolicy f c cTerm π (ℓ + 1) 1) 0 x₀ (u 0) =
            bellmanValueOfPolicy f c cTerm π (ℓ + 1) 0 x₀ := by
        rw [hu0, hv0]
      have htail_eq :
          trajectoryCost (fun s ↦ f (s + 1)) (fun s ↦ c (s + 1)) cTerm ℓ
              (f 0 x₀ (u 0)) (fun s ↦ u (s + 1)) =
            bellmanValueOfPolicy (fun s ↦ f (s + 1)) (fun s ↦ c (s + 1)) cTerm
              (fun s ↦ π (s + 1)) ℓ 0 (f 0 x₀ (u 0)) := by
        linarith
      have htail_ctrl := ih hUniqTail (f 0 x₀ (u 0)) (fun s ↦ u (s + 1)) htail_eq
      intro t ht
      cases t with
      | zero => simpa using hu0
      | succ s =>
        rw [htail_ctrl s (Nat.lt_of_succ_lt_succ ht), hu0, ← policyControls_succ_shift]
  · rw [trajectoryCost_congr_control hu,
      trajectoryCost_policyControls_eq_bellmanValueOfPolicy_zero]

/-- Equality-form variant of `trajectoryCost_eq_bellmanValueOfPolicy_zero_iff` under
stagewise Bellman optimality and uniqueness of equal-value stage minimizers. -/
theorem trajectoryCost_eq_bellmanValueOfPolicy_zero_iff_of_eq {ℓ : ℕ}
    (hOpt : ∀ t < ℓ, ∀ x u,
      bellmanActionValue f c (bellmanValueOfPolicy f c cTerm π ℓ (t + 1)) t x (π t x) ≤
        bellmanActionValue f c (bellmanValueOfPolicy f c cTerm π ℓ (t + 1)) t x u)
    (hEq : ∀ t < ℓ, ∀ x u,
      bellmanActionValue f c (bellmanValueOfPolicy f c cTerm π ℓ (t + 1)) t x u =
        bellmanActionValue f c (bellmanValueOfPolicy f c cTerm π ℓ (t + 1)) t x (π t x) →
        u = π t x)
    (x₀ : EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    trajectoryCost f c cTerm ℓ x₀ u = bellmanValueOfPolicy f c cTerm π ℓ 0 x₀ ↔
      ∀ t < ℓ, u t = policyControls f π x₀ t :=
  trajectoryCost_eq_bellmanValueOfPolicy_zero_iff
    (fun t ht x v hle ↦ hEq t ht x v (le_antisymm hle (hOpt t ht x v))) x₀ u

end BellmanOptimality

/-! ### Section 4: Non-degenerate two-dimensional two-step (`Fin 2`, `ℓ = 2`) benchmark -/

section CoupledTwoStepBenchmark

/-- Coupled two-dimensional discrete-time integrator dynamics on `EuclideanSpace ℝ (Fin 2)`:
`x_{t + 1} = (x_0 + x_1 + u_0, x_1 + u_1)` with non-diagonal state coupling matrix
`[[1, 1], [0, 1]]` and full two-channel control actuation. -/
def coupledTwoStepDynamics :
    ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun _ x u ↦ WithLp.toLp 2 ![x 0 + x 1 + u 0, x 1 + u 1]

/-- Definitional unfolding of `coupledTwoStepDynamics`. -/
theorem coupledTwoStepDynamics_def :
    coupledTwoStepDynamics =
      fun _ x u ↦ WithLp.toLp 2 ![x 0 + x 1 + u 0, x 1 + u 1] := rfl

@[simp, grind =]
lemma coupledTwoStepDynamics_apply_zero (t : ℕ) (x u : EuclideanSpace ℝ (Fin 2)) :
    coupledTwoStepDynamics t x u 0 = x 0 + x 1 + u 0 := rfl

@[simp, grind =]
lemma coupledTwoStepDynamics_apply_one (t : ℕ) (x u : EuclideanSpace ℝ (Fin 2)) :
    coupledTwoStepDynamics t x u 1 = x 1 + u 1 := rfl

/-- Exact Bellman-optimal feedback policy for the two-step (`ℓ = 2`) coupled `Fin 2` Gauss-Newton
system with unit weight matrices `1 : Matrix (Fin 2) (Fin 2) ℝ`, control residuals `r_t(x, u) = u`,
and terminal state residual `r_2(x) = x`:
`π_0(x) = (-(3 x_0 + 5 x_1) / 11, -(2 x_0 + 7 x_1) / 11)` and
`π_1(x) = (-(x_0 + x_1) / 2, -x_1 / 2)`. -/
def coupledTwoStepPolicy : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0, x => WithLp.toLp 2 ![-(3 * x 0 + 5 * x 1) / 11, -(2 * x 0 + 7 * x 1) / 11]
  | _, x => WithLp.toLp 2 ![-(x 0 + x 1) / 2, -x 1 / 2]

/-- Definitional characterization of `coupledTwoStepPolicy`. -/
theorem coupledTwoStepPolicy_def (t : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    coupledTwoStepPolicy t x =
      match t with
      | 0 => WithLp.toLp 2 ![-(3 * x 0 + 5 * x 1) / 11, -(2 * x 0 + 7 * x 1) / 11]
      | _ + 1 => WithLp.toLp 2 ![-(x 0 + x 1) / 2, -x 1 / 2] := by
  cases t <;> rfl

@[simp, grind =]
lemma coupledTwoStepPolicy_zero_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    coupledTwoStepPolicy 0 x 0 = -(3 * x 0 + 5 * x 1) / 11 := rfl

@[simp, grind =]
lemma coupledTwoStepPolicy_zero_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    coupledTwoStepPolicy 0 x 1 = -(2 * x 0 + 7 * x 1) / 11 := rfl

@[simp, grind =]
lemma coupledTwoStepPolicy_succ_apply_zero (t : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    coupledTwoStepPolicy (t + 1) x 0 = -(x 0 + x 1) / 2 := rfl

@[simp, grind =]
lemma coupledTwoStepPolicy_succ_apply_one (t : ℕ) (x : EuclideanSpace ℝ (Fin 2)) :
    coupledTwoStepPolicy (t + 1) x 1 = -x 1 / 2 := rfl

private abbrev benchW : Matrix (Fin 2) (Fin 2) ℝ := 1
private abbrev benchStage : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun _ ↦ gaussNewtonStageCost benchW (fun _ u ↦ u)
private abbrev benchTerm : EuclideanSpace ℝ (Fin 2) → ℝ := gaussNewtonTerminalCost benchW id

private lemma weightedLeastSquaresCost_one_fin2 (r : EuclideanSpace ℝ (Fin 2)) :
    weightedLeastSquaresCost benchW r = (1 / 2 : ℝ) * (r 0 ^ 2 + r 1 ^ 2) := by
  rw [weightedLeastSquaresCost_def]
  simp [Fin.sum_univ_two, dotProduct]
  ring

private lemma coupledTwoStep_value_one (x : EuclideanSpace ℝ (Fin 2)) :
    bellmanValueOfPolicy coupledTwoStepDynamics benchStage benchTerm coupledTwoStepPolicy 2 1 x =
      (1 / 4 : ℝ) * (x 0 + x 1) ^ 2 + (1 / 4 : ℝ) * x 1 ^ 2 := by
  rw [bellmanValueOfPolicy_of_lt (by omega : 1 < 2), bellmanActionValue_apply,
    bellmanValueOfPolicy_self]
  dsimp only [benchStage, benchTerm]
  rw [gaussNewtonStageCost_apply, gaussNewtonTerminalCost_apply,
    weightedLeastSquaresCost_one_fin2, weightedLeastSquaresCost_one_fin2]
  simp only [id_eq, coupledTwoStepDynamics_apply_zero, coupledTwoStepDynamics_apply_one,
    coupledTwoStepPolicy_succ_apply_zero 0, coupledTwoStepPolicy_succ_apply_one 0]
  ring

private lemma coupledTwoStep_q1_completion (x u : EuclideanSpace ℝ (Fin 2)) :
    bellmanActionValue coupledTwoStepDynamics benchStage
        (bellmanValueOfPolicy coupledTwoStepDynamics benchStage benchTerm
          coupledTwoStepPolicy 2 2) 1 x u -
      bellmanActionValue coupledTwoStepDynamics benchStage
        (bellmanValueOfPolicy coupledTwoStepDynamics benchStage benchTerm
          coupledTwoStepPolicy 2 2) 1 x (coupledTwoStepPolicy 1 x) =
      (u 0 - coupledTwoStepPolicy 1 x 0) ^ 2 + (u 1 - coupledTwoStepPolicy 1 x 1) ^ 2 := by
  simp only [bellmanActionValue_apply, bellmanValueOfPolicy_self, gaussNewtonStageCost_apply,
    gaussNewtonTerminalCost_apply, id_eq, weightedLeastSquaresCost_one_fin2,
    coupledTwoStepDynamics_apply_zero, coupledTwoStepDynamics_apply_one,
    coupledTwoStepPolicy_succ_apply_zero 0, coupledTwoStepPolicy_succ_apply_one 0]
  ring

private lemma coupledTwoStep_q0_completion (x u : EuclideanSpace ℝ (Fin 2)) :
    bellmanActionValue coupledTwoStepDynamics benchStage
        (bellmanValueOfPolicy coupledTwoStepDynamics benchStage benchTerm
          coupledTwoStepPolicy 2 1) 0 x u -
      bellmanActionValue coupledTwoStepDynamics benchStage
        (bellmanValueOfPolicy coupledTwoStepDynamics benchStage benchTerm
          coupledTwoStepPolicy 2 1) 0 x (coupledTwoStepPolicy 0 x) =
      (3 / 4 : ℝ) *
          ((u 0 - coupledTwoStepPolicy 0 x 0) + (1 / 3 : ℝ) * (u 1 - coupledTwoStepPolicy 0 x 1)) ^
            2 +
        (11 / 12 : ℝ) * (u 1 - coupledTwoStepPolicy 0 x 1) ^ 2 := by
  simp only [bellmanActionValue_apply, coupledTwoStep_value_one, gaussNewtonStageCost_apply,
    weightedLeastSquaresCost_one_fin2, coupledTwoStepDynamics_apply_zero,
    coupledTwoStepDynamics_apply_one, coupledTwoStepPolicy_zero_apply_zero,
    coupledTwoStepPolicy_zero_apply_one]
  ring

private lemma coupledTwoStep_unique_minimizer :
    ∀ t < 2, ∀ x u,
      bellmanActionValue coupledTwoStepDynamics benchStage
        (bellmanValueOfPolicy coupledTwoStepDynamics benchStage benchTerm
          coupledTwoStepPolicy 2 (t + 1)) t x u ≤
      bellmanActionValue coupledTwoStepDynamics benchStage
        (bellmanValueOfPolicy coupledTwoStepDynamics benchStage benchTerm
          coupledTwoStepPolicy 2 (t + 1)) t x (coupledTwoStepPolicy t x) →
      u = coupledTwoStepPolicy t x := by
  intro t ht x u hle
  have hdiff_le := sub_nonpos.mpr hle
  obtain rfl | rfl : t = 0 ∨ t = 1 := by omega
  · rw [coupledTwoStep_q0_completion] at hdiff_le
    have hsq1 : 0 ≤ ((u 0 - coupledTwoStepPolicy 0 x 0) +
        (1 / 3 : ℝ) * (u 1 - coupledTwoStepPolicy 0 x 1)) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (u 1 - coupledTwoStepPolicy 0 x 1) ^ 2 := sq_nonneg _
    have hu1 : u 1 - coupledTwoStepPolicy 0 x 1 = 0 := sq_eq_zero_iff.mp (by nlinarith)
    have hu01 : (u 0 - coupledTwoStepPolicy 0 x 0) +
        (1 / 3 : ℝ) * (u 1 - coupledTwoStepPolicy 0 x 1) = 0 := sq_eq_zero_iff.mp (by nlinarith)
    ext i; revert i; rw [Fin.forall_fin_two]
    exact ⟨by linarith, by linarith⟩
  · rw [coupledTwoStep_q1_completion] at hdiff_le
    have hsq0 : 0 ≤ (u 0 - coupledTwoStepPolicy 1 x 0) ^ 2 := sq_nonneg _
    have hsq1 : 0 ≤ (u 1 - coupledTwoStepPolicy 1 x 1) ^ 2 := sq_nonneg _
    have hu0 : u 0 - coupledTwoStepPolicy 1 x 0 = 0 := sq_eq_zero_iff.mp (by nlinarith)
    have hu1 : u 1 - coupledTwoStepPolicy 1 x 1 = 0 := sq_eq_zero_iff.mp (by nlinarith)
    ext i; revert i; rw [Fin.forall_fin_two]
    exact ⟨by linarith, by linarith⟩

/-- **Global Bellman optimality on the coupled `Fin 2`, `ℓ = 2` Gauss-Newton benchmark**:
for every initial state `x₀`, `bellmanValueOfPolicy ... 2 0 x₀` is the least achievable cost of
`gaussNewtonUniformTrajectoryCost` over all control sequences `u : ℕ → EuclideanSpace ℝ (Fin 2)`. -/
theorem isLeast_coupledTwoStep_trajectoryCost (x₀ : EuclideanSpace ℝ (Fin 2)) :
    IsLeast
      (Set.range (gaussNewtonUniformTrajectoryCost coupledTwoStepDynamics
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ _ u ↦ u)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) id 2 x₀))
      (bellmanValueOfPolicy coupledTwoStepDynamics
        (fun _ ↦ gaussNewtonStageCost (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ u ↦ u))
        (gaussNewtonTerminalCost (1 : Matrix (Fin 2) (Fin 2) ℝ) id)
        coupledTwoStepPolicy 2 0 x₀) := by
  refine isLeast_trajectoryCost (fun t ht x u ↦ ?_) x₀
  rcases le_total
    (bellmanActionValue coupledTwoStepDynamics benchStage
      (bellmanValueOfPolicy coupledTwoStepDynamics benchStage benchTerm
        coupledTwoStepPolicy 2 (t + 1)) t x (coupledTwoStepPolicy t x))
    (bellmanActionValue coupledTwoStepDynamics benchStage
      (bellmanValueOfPolicy coupledTwoStepDynamics benchStage benchTerm
        coupledTwoStepPolicy 2 (t + 1)) t x u) with hle | hge
  · exact hle
  · rw [coupledTwoStep_unique_minimizer t ht x u hge]

/-- **Unique optimal control characterization on the coupled `Fin 2`, `ℓ = 2` benchmark**:
a control sequence `u` achieves the optimal two-step Gauss-Newton cost from `x₀` if and only if
`u 0` and `u 1` coincide with `policyControls coupledTwoStepDynamics coupledTwoStepPolicy x₀`. -/
theorem coupledTwoStep_trajectoryCost_eq_optimal_iff (x₀ : EuclideanSpace ℝ (Fin 2))
    (u : ℕ → EuclideanSpace ℝ (Fin 2)) :
    gaussNewtonUniformTrajectoryCost coupledTwoStepDynamics
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ _ v ↦ v)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) id 2 x₀ u =
      bellmanValueOfPolicy coupledTwoStepDynamics
        (fun _ ↦ gaussNewtonStageCost (1 : Matrix (Fin 2) (Fin 2) ℝ) (fun _ v ↦ v))
        (gaussNewtonTerminalCost (1 : Matrix (Fin 2) (Fin 2) ℝ) id)
        coupledTwoStepPolicy 2 0 x₀ ↔
      ∀ t < 2, u t = policyControls coupledTwoStepDynamics coupledTwoStepPolicy x₀ t :=
  trajectoryCost_eq_bellmanValueOfPolicy_zero_iff coupledTwoStep_unique_minimizer x₀ u

/-- End-to-end concrete verification at initial state `x₀ = (1, 1)` on `EuclideanSpace ℝ (Fin 2)`:
the weight matrix `1 : Matrix (Fin 2) (Fin 2) ℝ` is positive definite, the optimal two-step cost is
`25 / 22`, the uncontrolled cost (`u = 0`) is `5`, and the stacked square-root inner-product
difference equals `-85 / 22`. -/
theorem coupledTwoStep_benchmark_summary :
    let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    let uOpt := policyControls coupledTwoStepDynamics coupledTwoStepPolicy x₀
    let uZero : ℕ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
    (1 : Matrix (Fin 2) (Fin 2) ℝ).PosDef ∧
      gaussNewtonUniformTrajectoryCost coupledTwoStepDynamics
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ _ v ↦ v)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) id 2 x₀ uOpt = 25 / 22 ∧
      gaussNewtonUniformTrajectoryCost coupledTwoStepDynamics
        (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ _ v ↦ v)
        (1 : Matrix (Fin 2) (Fin 2) ℝ) id 2 x₀ uZero = 5 ∧
      (1 / 2 : ℝ) *
        ⟪gaussNewtonStackedResidual (k := fun _ ↦ 2) (p := fun _ ↦ 2) coupledTwoStepDynamics
            (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ _ v ↦ v)
            (1 : Matrix (Fin 2) (Fin 2) ℝ) id 2 x₀ uOpt +
          gaussNewtonStackedResidual (k := fun _ ↦ 2) (p := fun _ ↦ 2) coupledTwoStepDynamics
            (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ _ v ↦ v)
            (1 : Matrix (Fin 2) (Fin 2) ℝ) id 2 x₀ uZero,
          gaussNewtonStackedResidual (k := fun _ ↦ 2) (p := fun _ ↦ 2) coupledTwoStepDynamics
            (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ _ v ↦ v)
            (1 : Matrix (Fin 2) (Fin 2) ℝ) id 2 x₀ uOpt -
          gaussNewtonStackedResidual (k := fun _ ↦ 2) (p := fun _ ↦ 2) coupledTwoStepDynamics
            (fun _ ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ)) (fun _ _ v ↦ v)
            (1 : Matrix (Fin 2) (Fin 2) ℝ) id 2 x₀ uZero⟫_ℝ = -85 / 22 := by
  intro x₀ uOpt uZero
  have hU : ∀ t < 2, benchWᵀ * benchW = benchW := fun _ _ ↦ by simp [benchW]
  have hUTerm : benchWᵀ * benchW = benchW := by simp [benchW]
  have hOptCost :
      gaussNewtonUniformTrajectoryCost coupledTwoStepDynamics (fun _ ↦ benchW) (fun _ _ v ↦ v)
          benchW id 2 x₀ uOpt = 25 / 22 := by
    rw [gaussNewtonUniformTrajectoryCost_apply, gaussNewtonTrajectoryCost_def,
      trajectoryCost_policyControls_eq_bellmanValueOfPolicy_zero,
      bellmanValueOfPolicy_of_lt (by omega : 0 < 2), bellmanActionValue_apply,
      coupledTwoStep_value_one, gaussNewtonStageCost_apply, weightedLeastSquaresCost_one_fin2]
    simp only [x₀, coupledTwoStepDynamics_apply_zero, coupledTwoStepDynamics_apply_one,
      coupledTwoStepPolicy_zero_apply_zero, coupledTwoStepPolicy_zero_apply_one]
    change (1 / 2 : ℝ) *
        ((-(3 * (1 : ℝ) + 5 * 1) / 11) ^ 2 + (-(2 * (1 : ℝ) + 7 * 1) / 11) ^ 2) +
      ((1 / 4 : ℝ) * ((1 + 1 + -(3 * (1 : ℝ) + 5 * 1) / 11) +
          (1 + -(2 * (1 : ℝ) + 7 * 1) / 11)) ^ 2 +
        (1 / 4 : ℝ) * (1 + -(2 * (1 : ℝ) + 7 * 1) / 11) ^ 2) = 25 / 22
    norm_num
  have hZeroCost :
      gaussNewtonUniformTrajectoryCost coupledTwoStepDynamics (fun _ ↦ benchW) (fun _ _ v ↦ v)
          benchW id 2 x₀ uZero = 5 := by
    rw [gaussNewtonUniformTrajectoryCost_apply, gaussNewtonTrajectoryCost_eq_sum,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [uZero, weightedLeastSquaresCost_zero, id_eq, weightedLeastSquaresCost_one_fin2,
      Dynamics.stateRollout_succ, Dynamics.stateRollout_zero, coupledTwoStepDynamics_apply_zero,
      coupledTwoStepDynamics_apply_one, PiLp.zero_apply, add_zero]
    change (1 / 2 : ℝ) * (((1 : ℝ) + 1 + 1) ^ 2 + (1 : ℝ) ^ 2) = 5
    norm_num
  refine ⟨Matrix.PosDef.one, hOptCost, hZeroCost, ?_⟩
  rw [← gaussNewtonTrajectoryCost_sub_eq_half_inner_stackedResidual hU hUTerm x₀ uOpt uZero,
    ← gaussNewtonUniformTrajectoryCost_apply, ← gaussNewtonUniformTrajectoryCost_apply,
    hOptCost, hZeroCost]
  norm_num

end CoupledTwoStepBenchmark

end Papers.arxiv_2609_21053
