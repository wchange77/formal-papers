module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hailin Xu, Hongxia Wang, Renmin Han,
   and Huanshui Zhang, "A novel algorithm for optimizing bundle adjustment in image sequence
   alignment", arXiv:2411.06343 (v2, 2025-04-01), https://arxiv.org/abs/2411.06343v2.
   Original paper copyright (c) 2024-2025 Hailin Xu, Hongxia Wang, Renmin Han, and Huanshui
   Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0, Disclaimer of Warranties and Limitation of Liability).
   Modifications: mathematical models, algorithms, and proofs translated and formalized in
   Lean 4; no endorsement by the original authors or licensors is implied.
   See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Splitting
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.Matrix.PosDef

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Convex.Deriv

/-!
# Discrete-Time Optimal Control Reformulation and Explicit OCA Direction Recurrence

This module formalizes the first half of Section 3.2 (*Optimal control algorithm*,
Equations (11)–(22) and Algorithm 2) of Hailin Xu, Hongxia Wang, Renmin Han, and Huanshui Zhang,
*A novel algorithm for optimizing bundle adjustment in image sequence alignment*
(`arXiv:2411.06343v2`), under standard Lean axioms:

1. **Discrete-time state rollout (`Papers.arxiv_2411_06343.ocpState`)**: additive parameter
   trajectory
   `x_k = x₀ + ∑_{j < k} d_j` for `k ∈ {0, …, N + 1}` on `EuclideanSpace ℝ (Fin n)`, one-step
   transition equation `x_{k + 1} = x_k + d_k`, and equivalence with `Dynamics.stateRollout`.
2. **Optimal control performance index, Pontryagin costate, and global convex optimality
   (`Papers.arxiv_2411_06343.ocpObjective`, `Papers.arxiv_2411_06343.literalOCPObjective`,
   `Papers.arxiv_2411_06343.ocpCostate`)**:
   - Full-horizon performance index `ocpObjective` penalizing all control increments
     `k ∈ {0, …, N}` versus the literally printed index `literalOCPObjective` summing over
     `1 ≤ k ≤ N`.
   - Backward Pontryagin costate `ocpCostate`, terminal boundary value, and backward difference
     equation.
   - Necessary stationarity (`ocp_optimal_controller`, `ocp_implicit_iteration`) at any local
     minimizer of `ocpObjective` for differentiable `f` and positive definite `R`.
   - Strict convexity (`strictConvexOn_ocpObjective`), exact equivalence between global optimality
     and the Pontryagin controller (`forall_ocpObjective_le_iff`), and existence and uniqueness of
     the global optimal control sequence (`existsUnique_ocpObjective_min`) when `f` is convex and
     differentiable and `R` is positive definite.
3. **Backward-to-forward Taylor telescoping and explicit OCA direction recurrence
   (`Papers.arxiv_2411_06343.ocaIterMatrix`, `Papers.arxiv_2411_06343.ocaDir`,
   `Papers.arxiv_2411_06343.repairedTaylorBackward`)**:
   - Stationary iteration matrix `ocaIterMatrix R H = (R + H)⁻¹ * R`, bridged to
     `Matrix.splittingIterMatrix (R + H) R` and `Matrix.IsMatrixSplitting`.
   - Explicit forward direction recurrence `ocaDir R H g` and repaired frozen-point backward
     Taylor sequence `repairedTaylorBackward R H g N`, proving one-step backward reduction
     (`repairedTaylorBackward_step`) and exact index-reversal equivalence
     `repairedTaylorBackward R H g N (N - j) = ocaDir R H g j`
     (`repairedTaylorBackward_sub_eq_ocaDir`) whenever `IsUnit (R + H)`.
   - Exact geometric-series and quasi-Newton closed-form identities (`ocaDir_eq_geom_sum`,
     `mul_ocaDir_eq_one_sub_pow`, `ocaDir_eq_one_sub_pow_mul_inv`).

## Main declarations

- `Papers.arxiv_2411_06343.ocpState`, `Papers.arxiv_2411_06343.ocpState_def`,
  `Papers.arxiv_2411_06343.ocpState_zero`, `Papers.arxiv_2411_06343.ocpState_succ`,
  `Papers.arxiv_2411_06343.ocpState_eq_stateRollout`.
- `Papers.arxiv_2411_06343.ocpObjective`, `Papers.arxiv_2411_06343.ocpObjective_def`,
  `Papers.arxiv_2411_06343.literalOCPObjective`,
  `Papers.arxiv_2411_06343.literalOCPObjective_def`,
  `Papers.arxiv_2411_06343.ocpObjective_eq_add_literalOCPObjective`.
- `Papers.arxiv_2411_06343.ocpCostate`, `Papers.arxiv_2411_06343.ocpCostate_def`,
  `Papers.arxiv_2411_06343.ocpCostate_last`, `Papers.arxiv_2411_06343.ocpCostate_succ`,
  `Papers.arxiv_2411_06343.ocpCostate_castSucc`.
- `Papers.arxiv_2411_06343.ocp_optimal_controller`,
  `Papers.arxiv_2411_06343.ocp_optimal_controller_costate`,
  `Papers.arxiv_2411_06343.ocp_implicit_iteration`,
  `Papers.arxiv_2411_06343.strictConvexOn_ocpObjective`,
  `Papers.arxiv_2411_06343.forall_ocpObjective_le_iff`,
  `Papers.arxiv_2411_06343.existsUnique_ocpObjective_min`.
- `Papers.arxiv_2411_06343.literalOCPObjective_counterexample_quadratic`,
  `Papers.arxiv_2411_06343.literalOCPObjective_not_bddBelow_linear`.
- `Papers.arxiv_2411_06343.ocaIterMatrix`, `Papers.arxiv_2411_06343.ocaIterMatrix_def`,
  `Papers.arxiv_2411_06343.ocaIterMatrix_eq_splittingIterMatrix`,
  `Papers.arxiv_2411_06343.isMatrixSplitting_oca`.
- `Papers.arxiv_2411_06343.ocaDir`, `Papers.arxiv_2411_06343.ocaDir_def`,
  `Papers.arxiv_2411_06343.ocaDir_zero`,
  `Papers.arxiv_2411_06343.ocaDir_succ`, `Papers.arxiv_2411_06343.ocaDir_zero_grad`,
  `Papers.arxiv_2411_06343.ocaDir_eq_splittingStep_iterate`.
- `Papers.arxiv_2411_06343.repairedTaylorBackward`,
  `Papers.arxiv_2411_06343.repairedTaylorBackward_def`,
  `Papers.arxiv_2411_06343.repairedTaylorBackward_self`,
  `Papers.arxiv_2411_06343.repairedTaylorBackward_of_le`,
  `Papers.arxiv_2411_06343.repairedTaylorBackward_of_lt`,
  `Papers.arxiv_2411_06343.repairedTaylorBackward_step`,
  `Papers.arxiv_2411_06343.repairedTaylorBackward_sub_eq_ocaDir`.
- `Papers.arxiv_2411_06343.literal_eq18_scalar_value_counterexample`,
  `Papers.arxiv_2411_06343.literal_eq19_lower_limit_counterexample`.
- `Papers.arxiv_2411_06343.ocaDir_eq_geom_sum`,
  `Papers.arxiv_2411_06343.mul_ocaDir_eq_one_sub_pow`,
  `Papers.arxiv_2411_06343.ocaDir_eq_one_sub_pow_mul_inv`.

## Source correspondence

In `main.tex`, Section 3.2 (lines 241–331):
- `\label{OP}`, Equations (11)–(13) (lines 241–259): `ocpState`, `ocpState_zero`,
  `ocpState_succ`, `ocpState_eq_stateRollout`.
- `\label{OCP}`, Equations (14)–(16) (lines 261–280): `ocpObjective`,
  `literalOCPObjective`, `ocpCostate`, `ocp_optimal_controller`, `ocp_implicit_iteration`,
  `strictConvexOn_ocpObjective`, `forall_ocpObjective_le_iff`, `existsUnique_ocpObjective_min`.
- `\label{taysum}`, Equations (17)–(22), and Algorithm 2 (lines 283–331): `ocaIterMatrix`,
  `ocaDir`, `repairedTaylorBackward`, `repairedTaylorBackward_step`,
  `repairedTaylorBackward_sub_eq_ocaDir`, `ocaDir_eq_geom_sum`, `mul_ocaDir_eq_one_sub_pow`,
  `ocaDir_eq_one_sub_pow_mul_inv`.

## Formalization Notes

Three minor indexing and typographical discrepancies in Equations (14) and (18)–(19) of
`arXiv:2411.06343v2` are documented via counterexamples alongside their intended formulations:
- In Equation (14) (`\label{OCP}`, line 264), the stage sum is printed as `\sum_{k=1}^{N}` (while
  minimizing subscript `u`), omitting the `k = 0` control penalty `(1 / 2) d_0^\top R d_0`. Under
  `literalOCPObjective`, `d_0` is unpenalized: on smooth strongly convex `f(x) = (1 / 2) ‖x‖^2`
  with `R = 1` and `x₀ ≠ 0`, the unique global minimizer sets `d_0 = -x₀` and `x_1 = x_2 = 0`,
  violating Equation (15) at `k = 0` (`literalOCPObjective_counterexample_quadratic`); and on
  smooth convex `f(x) = x_0`, `literalOCPObjective` is unbounded below whereas `ocpObjective`
  (summing from `k = 0`) admits a unique global minimizer
  (`literalOCPObjective_not_bddBelow_linear`).
- In Equation (18) (line 286), `d_N(x_k) = [R + H(x_k)]^{-1} f(x_N)` prints the scalar objective
  value `f(x_N)` instead of the gradient vector `\nabla f(x_N)` (evaluated at `x_k` in the frozen
  scheme); for `n = 1` on `f(x) = (1 / 2) x_0^2 + 1` at its global minimizer `x = 0` with `R = 1`,
  this yields `1 / 2 ≠ 0 = ocaDir 1 1 (\nabla f(0)) 0`
  (`literal_eq18_scalar_value_counterexample`).
- In Equation (19) (`\label{taysum}`, line 287), the summation lower limit is printed as
  `i = k + 1` rather than `i = l + 1`; for `N = 2, k = 0, l = 1` with positive scalars `R, H` and
  nonzero gradient `g`, summing from `i = 1` disagrees with `ocaDir` both by direct evaluation and
  as an implicit linear equation (`literal_eq19_lower_limit_counterexample`), whereas summing over
  `i ∈ Ioc l N` telescopes exactly to `ocaDir` (`repairedTaylorBackward_sub_eq_ocaDir`).
-/

@[expose] public section

open Matrix PaperLib Set
open scoped BigOperators Gradient Topology

namespace Papers.arxiv_2411_06343

/-! ### 1. Discrete-time LTI state rollout -/

section StateRollout

/-- Discrete-time additive parameter trajectory `x_k = x₀ + ∑_{j < k} d_j` for `k ∈ {0, …, N + 1}`
generated from initial state `x₀` by control increments
`d : Fin (N + 1) → EuclideanSpace ℝ (Fin n)`. -/
noncomputable def ocpState {n N : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (d : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (k : Fin (N + 2)) :
    EuclideanSpace ℝ (Fin n) :=
  x₀ + ∑ j : Fin (N + 1), if (j : ℕ) < (k : ℕ) then d j else 0

/-- Definitional formula for `Papers.arxiv_2411_06343.ocpState`. -/
theorem ocpState_def {n N : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (d : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (k : Fin (N + 2)) :
    ocpState x₀ d k = x₀ + ∑ j : Fin (N + 1), if (j : ℕ) < (k : ℕ) then d j else 0 :=
  rfl

/-- At initial index `0`, `ocpState x₀ d 0` equals `x₀`. -/
@[simp, grind =]
theorem ocpState_zero {n N : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (d : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) :
    ocpState x₀ d 0 = x₀ := by
  simp [ocpState_def]

/-- One-step additive state transition `ocpState x₀ d k.succ = ocpState x₀ d k.castSucc + d k`. -/
@[simp, grind =]
theorem ocpState_succ {n N : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (d : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (k : Fin (N + 1)) :
    ocpState x₀ d k.succ = ocpState x₀ d k.castSucc + d k := by
  rw [ocpState_def, ocpState_def, add_assoc]
  congr 1
  have hsplit : ∀ j : Fin (N + 1),
      (if (j : ℕ) < (k.succ : ℕ) then d j else 0) =
        (if (j : ℕ) < (k.castSucc : ℕ) then d j else 0) + (if j = k then d j else 0) := by
    intro j
    rw [Fin.val_succ, Fin.val_castSucc]
    rcases lt_trichotomy (j : ℕ) (k : ℕ) with hlt | heq | hgt
    · have hjlt : (j : ℕ) < (k : ℕ) + 1 := by omega
      have hjne : j ≠ k := fun h ↦ by subst h; exact lt_irrefl _ hlt
      simp [hlt, hjlt, hjne]
    · have hjk : j = k := Fin.ext heq
      subst hjk
      simp
    · have hnlt1 : ¬ ((j : ℕ) < (k : ℕ) + 1) := by omega
      have hnlt0 : ¬ ((j : ℕ) < (k : ℕ)) := by omega
      have hjne : j ≠ k := fun h ↦ by subst h; exact lt_irrefl _ hgt
      simp [hnlt1, hnlt0, hjne]
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

/-- Equivalence between `Papers.arxiv_2411_06343.ocpState` and `Dynamics.stateRollout` under
additive
transition dynamics `(x, u) ↦ x + u` and zero-extended control sequence. -/
theorem ocpState_eq_stateRollout {n N : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (d : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (k : Fin (N + 2)) :
    ocpState x₀ d k =
      Dynamics.stateRollout (fun _ x u ↦ x + u) x₀
        (fun j ↦ if h : j < N + 1 then d ⟨j, h⟩ else 0) k := by
  refine Fin.induction ?_ ?_ k
  · rw [ocpState_zero, Fin.val_zero, Dynamics.stateRollout_zero]
  · intro m ih
    rw [ocpState_succ, ih, Fin.val_succ, Fin.val_castSucc, Dynamics.stateRollout_succ]
    simp [m.isLt]

end StateRollout

/-! ### 2. Optimal control performance index, Pontryagin stationarity, and convex optimality -/

section OptimalControl

/-- Full-horizon discrete-time optimal control performance index
`∑_{k = 0}^N (f(x_k) + (1 / 2) d_kᵀ R d_k) + f(x_{N + 1})` along `ocpState x₀ d`. -/
noncomputable def ocpObjective {n N : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (d : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ k : Fin (N + 1),
    (f (ocpState x₀ d k.castSucc) + (1 / 2 : ℝ) * ((d k).ofLp ⬝ᵥ (R *ᵥ (d k).ofLp)))) +
    f (ocpState x₀ d (Fin.last (N + 1)))

/-- Definitional formula for `Papers.arxiv_2411_06343.ocpObjective`. -/
theorem ocpObjective_def {n N : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (d : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) :
    ocpObjective f R x₀ d =
      (∑ k : Fin (N + 1),
        (f (ocpState x₀ d k.castSucc) + (1 / 2 : ℝ) * ((d k).ofLp ⬝ᵥ (R *ᵥ (d k).ofLp)))) +
        f (ocpState x₀ d (Fin.last (N + 1))) :=
  rfl

/-- Stage-truncated performance index summing stage costs and quadratic control penalties only over
`k ∈ {1, …, N}` (`0 < (k : ℕ)`) together with terminal cost `f(x_{N + 1})`. -/
noncomputable def literalOCPObjective {n N : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (d : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ 0 < (k : ℕ)),
    (f (ocpState x₀ d k.castSucc) + (1 / 2 : ℝ) * ((d k).ofLp ⬝ᵥ (R *ᵥ (d k).ofLp)))) +
    f (ocpState x₀ d (Fin.last (N + 1)))

/-- Definitional formula for `Papers.arxiv_2411_06343.literalOCPObjective`. -/
theorem literalOCPObjective_def {n N : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (d : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) :
    literalOCPObjective f R x₀ d =
      (∑ k ∈ Finset.univ.filter (fun k : Fin (N + 1) ↦ 0 < (k : ℕ)),
        (f (ocpState x₀ d k.castSucc) + (1 / 2 : ℝ) * ((d k).ofLp ⬝ᵥ (R *ᵥ (d k).ofLp)))) +
        f (ocpState x₀ d (Fin.last (N + 1))) :=
  rfl

/-- Decomposition separating the `k = 0` initial state cost `f x₀` and initial control penalty
`(1 / 2) * ((d 0).ofLp ⬝ᵥ (R *ᵥ (d 0).ofLp))` from `literalOCPObjective`. -/
theorem ocpObjective_eq_add_literalOCPObjective {n N : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (d : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) :
    ocpObjective f R x₀ d =
      f x₀ + (1 / 2 : ℝ) * ((d 0).ofLp ⬝ᵥ (R *ᵥ (d 0).ofLp)) +
        literalOCPObjective f R x₀ d := by
  rw [ocpObjective_def, literalOCPObjective_def]
  have huniv : (Finset.univ : Finset (Fin (N + 1))) =
      insert 0 (Finset.univ.filter (fun k : Fin (N + 1) ↦ 0 < (k : ℕ))) := by
    ext k
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter, true_and, true_iff]
    rcases Nat.eq_zero_or_pos (k : ℕ) with hk | hk
    · exact Or.inl (Fin.ext hk)
    · exact Or.inr hk
  have hnotmem : (0 : Fin (N + 1)) ∉ Finset.univ.filter (fun k : Fin (N + 1) ↦ 0 < (k : ℕ)) := by
    simp
  conv_lhs => rw [huniv, Finset.sum_insert hnotmem]
  have hcast0 : (0 : Fin (N + 1)).castSucc = (0 : Fin (N + 2)) := rfl
  rw [hcast0, ocpState_zero]
  ring

/-- Backward Pontryagin costate `λ_k = ∑_{i = max(k, 1)}^{N + 1} ∇f(x_i)` along a trajectory
`x : Fin (N + 2) → EuclideanSpace ℝ (Fin n)`. -/
noncomputable def ocpCostate {n N : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Fin (N + 2) → EuclideanSpace ℝ (Fin n)) (k : Fin (N + 2)) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) ↦ (k : ℕ) ≤ (i : ℕ) ∧ 0 < (i : ℕ)),
    gradient f (x i)

/-- Definitional formula for `Papers.arxiv_2411_06343.ocpCostate`. -/
theorem ocpCostate_def {n N : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Fin (N + 2) → EuclideanSpace ℝ (Fin n)) (k : Fin (N + 2)) :
    ocpCostate f x k =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) ↦ (k : ℕ) ≤ (i : ℕ) ∧ 0 < (i : ℕ)),
        gradient f (x i) :=
  rfl

/-- Terminal costate boundary condition `ocpCostate f x (Fin.last (N + 1)) = ∇f(x_{N + 1})`. -/
@[simp, grind =]
theorem ocpCostate_last {n N : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Fin (N + 2) → EuclideanSpace ℝ (Fin n)) :
    ocpCostate f x (Fin.last (N + 1)) = gradient f (x (Fin.last (N + 1))) := by
  rw [ocpCostate_def]
  have hflt : Finset.univ.filter
      (fun i : Fin (N + 2) ↦ ((Fin.last (N + 1) : Fin (N + 2)) : ℕ) ≤ (i : ℕ) ∧ 0 < (i : ℕ)) =
      {Fin.last (N + 1)} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    refine ⟨fun ⟨hle, _⟩ ↦ Fin.ext ?_, fun hi ↦ ?_⟩
    · have hi_lt : (i : ℕ) < N + 2 := i.isLt
      have hlast : ((Fin.last (N + 1) : Fin (N + 2)) : ℕ) = N + 1 := Fin.val_last (N + 1)
      omega
    · subst hi
      simp
  rw [hflt, Finset.sum_singleton]

/-- Identification of `ocpCostate f x k.succ` with the tail gradient sum over
`(k : ℕ) < (i : ℕ)`. -/
theorem ocpCostate_succ {n N : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Fin (N + 2) → EuclideanSpace ℝ (Fin n)) (k : Fin (N + 1)) :
    ocpCostate f x k.succ =
      ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) ↦ (k : ℕ) < (i : ℕ)), gradient f (x i) := by
  rw [ocpCostate_def]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]
  omega

/-- Backward Pontryagin costate difference equation: for `0 < (k : ℕ)`,
`ocpCostate f x k.castSucc = gradient f (x k.castSucc) + ocpCostate f x k.succ`. -/
theorem ocpCostate_castSucc {n N : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : Fin (N + 2) → EuclideanSpace ℝ (Fin n)) {k : Fin (N + 1)} (hk : 0 < (k : ℕ)) :
    ocpCostate f x k.castSucc = gradient f (x k.castSucc) + ocpCostate f x k.succ := by
  rw [ocpCostate_def, ocpCostate_def]
  have hset : Finset.univ.filter
      (fun i : Fin (N + 2) ↦ (k.castSucc : ℕ) ≤ (i : ℕ) ∧ 0 < (i : ℕ)) =
      insert k.castSucc
        (Finset.univ.filter (fun i : Fin (N + 2) ↦ (k.succ : ℕ) ≤ (i : ℕ) ∧ 0 < (i : ℕ))) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_castSucc, Fin.val_succ]
    refine ⟨fun ⟨hle, hpos⟩ ↦ ?_, fun h ↦ ?_⟩
    · rcases eq_or_lt_of_le hle with heq | hlt
      · exact Or.inl (Fin.ext heq.symm)
      · exact Or.inr ⟨by omega, hpos⟩
    · rcases h with rfl | ⟨hle, hpos⟩
      · exact ⟨le_rfl, hk⟩
      · exact ⟨by omega, hpos⟩
  have hnotmem : k.castSucc ∉
      Finset.univ.filter (fun i : Fin (N + 2) ↦ (k.succ : ℕ) ≤ (i : ℕ) ∧ 0 < (i : ℕ)) := by
    simp [Fin.val_castSucc, Fin.val_succ]
  rw [hset, Finset.sum_insert hnotmem]

private lemma ocpObjective_eq_sum_state_add_ctrl {n N : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (x₀ : EuclideanSpace ℝ (Fin n))
    (d : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) :
    ocpObjective f R x₀ d =
      (∑ i : Fin (N + 2), f (ocpState x₀ d i)) +
        ∑ k : Fin (N + 1), (1 / 2 : ℝ) * ((d k).ofLp ⬝ᵥ (R *ᵥ (d k).ofLp)) := by
  rw [ocpObjective_def, Finset.sum_add_distrib, add_right_comm,
    ← Fin.sum_univ_castSucc (fun i ↦ f (ocpState x₀ d i))]

private lemma ocpState_line {n N : ℕ} (x₀ : EuclideanSpace ℝ (Fin n))
    (d v : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) (t : ℝ) (i : Fin (N + 2)) :
    ocpState x₀ (d + t • v) i =
      ocpState x₀ d i + t • ∑ j : Fin (N + 1), if (j : ℕ) < (i : ℕ) then v j else 0 := by
  rw [ocpState_def, ocpState_def, Finset.smul_sum, add_assoc, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : (j : ℕ) < (i : ℕ) <;> simp [hj]

private lemma inner_eq_ofLp_dotProduct {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)) :
    inner ℝ x y = x.ofLp ⬝ᵥ y.ofLp := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

private lemma hasDerivAt_quad_half {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian)
    (u w : Fin n → ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * ((u + t • w) ⬝ᵥ (R *ᵥ (u + t • w))))
      ((R *ᵥ u) ⬝ᵥ w) 0 := by
  have hsymm : u ⬝ᵥ (R *ᵥ w) = (R *ᵥ u) ⬝ᵥ w := by
    have hRt : Rᵀ = R := hR.eq
    rw [dotProduct_mulVec, ← mulVec_transpose, hRt, dotProduct_comm]
  have hexpand : (fun t : ℝ ↦ (1 / 2 : ℝ) * ((u + t • w) ⬝ᵥ (R *ᵥ (u + t • w)))) =
      fun t : ℝ ↦ (1 / 2 : ℝ) * (u ⬝ᵥ (R *ᵥ u)) + t * ((R *ᵥ u) ⬝ᵥ w) +
        (1 / 2 : ℝ) * (w ⬝ᵥ (R *ᵥ w)) * (t * t) := by
    ext t
    simp only [mulVec_add, mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul]
    rw [hsymm, dotProduct_comm w (R *ᵥ u)]
    ring
  rw [hexpand]
  have h1 : HasDerivAt (fun _ : ℝ ↦ (1 / 2 : ℝ) * (u ⬝ᵥ (R *ᵥ u))) 0 (0 : ℝ) :=
    hasDerivAt_const (0 : ℝ) _
  have h2 : HasDerivAt (fun t : ℝ ↦ t * ((R *ᵥ u) ⬝ᵥ w))
      ((1 : ℝ) * ((R *ᵥ u) ⬝ᵥ w)) (0 : ℝ) :=
    (hasDerivAt_id (0 : ℝ)).mul_const ((R *ᵥ u) ⬝ᵥ w)
  have h3 : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * (w ⬝ᵥ (R *ᵥ w)) * (t * t))
      ((1 / 2 : ℝ) * (w ⬝ᵥ (R *ᵥ w)) * ((1 : ℝ) * 0 + 0 * 1)) (0 : ℝ) :=
    ((hasDerivAt_id (0 : ℝ)).mul (hasDerivAt_id (0 : ℝ))).const_mul
      ((1 / 2 : ℝ) * (w ⬝ᵥ (R *ᵥ w)))
  convert (h1.fun_add h2).fun_add h3 using 1
  ring

private lemma hasDerivAt_ocpObjective_line {n N : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Differentiable ℝ f) {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian)
    (x₀ : EuclideanSpace ℝ (Fin n)) (d v : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) :
    HasDerivAt (fun t : ℝ ↦ ocpObjective f R x₀ (d + t • v))
      (∑ k : Fin (N + 1),
        ((R *ᵥ (d k).ofLp +
          ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) ↦ (k : ℕ) < (i : ℕ)),
            (gradient f (ocpState x₀ d i)).ofLp) ⬝ᵥ (v k).ofLp)) 0 := by
  have hfun : (fun t : ℝ ↦ ocpObjective f R x₀ (d + t • v)) =
      (fun t : ℝ ↦ (∑ i : Fin (N + 2), f (ocpState x₀ (d + t • v) i)) +
        ∑ k : Fin (N + 1),
          (1 / 2 : ℝ) * (((d + t • v) k).ofLp ⬝ᵥ (R *ᵥ ((d + t • v) k).ofLp))) := by
    ext t
    exact ocpObjective_eq_sum_state_add_ctrl f R x₀ (d + t • v)
  rw [hfun]
  let w : Fin (N + 2) → EuclideanSpace ℝ (Fin n) :=
    fun i ↦ ∑ j : Fin (N + 1), if (j : ℕ) < (i : ℕ) then v j else 0
  have hstate_i : ∀ i : Fin (N + 2),
      HasDerivAt (fun t : ℝ ↦ f (ocpState x₀ (d + t • v) i))
        ((gradient f (ocpState x₀ d i)).ofLp ⬝ᵥ (w i).ofLp) 0 := by
    intro i
    have hline : (fun t : ℝ ↦ f (ocpState x₀ (d + t • v) i)) =
        fun t : ℝ ↦ f (ocpState x₀ d i + t • w i) := by
      ext t
      rw [ocpState_line]
    rw [hline]
    have haff : HasDerivAt (fun t : ℝ ↦ ocpState x₀ d i + t • w i) ((1 : ℝ) • w i) (0 : ℝ) :=
      ((hasDerivAt_id (0 : ℝ)).smul_const (w i)).const_add (ocpState x₀ d i)
    rw [one_smul] at haff
    have hf_at : HasFDerivAt f (fderiv ℝ f (ocpState x₀ d i))
        (ocpState x₀ d i + (0 : ℝ) • w i) := by
      simpa using (hf (ocpState x₀ d i)).hasFDerivAt
    have hcomp := hf_at.comp_hasDerivAt (0 : ℝ) haff
    have hval : (fderiv ℝ f (ocpState x₀ d i)) (w i) =
        (gradient f (ocpState x₀ d i)).ofLp ⬝ᵥ (w i).ofLp := by
      rw [← inner_gradient_left, inner_eq_ofLp_dotProduct]
    rwa [Function.comp_def, hval] at hcomp
  have hstate : HasDerivAt (fun t : ℝ ↦ ∑ i : Fin (N + 2), f (ocpState x₀ (d + t • v) i))
      (∑ i : Fin (N + 2), (gradient f (ocpState x₀ d i)).ofLp ⬝ᵥ (w i).ofLp) 0 :=
    HasDerivAt.fun_sum fun i _ ↦ hstate_i i
  have hctrl : HasDerivAt
      (fun t : ℝ ↦ ∑ k : Fin (N + 1),
        (1 / 2 : ℝ) * (((d + t • v) k).ofLp ⬝ᵥ (R *ᵥ ((d + t • v) k).ofLp)))
      (∑ k : Fin (N + 1), (R *ᵥ (d k).ofLp) ⬝ᵥ (v k).ofLp) 0 :=
    HasDerivAt.fun_sum fun k _ ↦ hasDerivAt_quad_half hR (d k).ofLp (v k).ofLp
  have hswap : (∑ i : Fin (N + 2), (gradient f (ocpState x₀ d i)).ofLp ⬝ᵥ (w i).ofLp) +
      (∑ k : Fin (N + 1), (R *ᵥ (d k).ofLp) ⬝ᵥ (v k).ofLp) =
      ∑ k : Fin (N + 1),
        ((R *ᵥ (d k).ofLp +
          ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) ↦ (k : ℕ) < (i : ℕ)),
            (gradient f (ocpState x₀ d i)).ofLp) ⬝ᵥ (v k).ofLp) := by
    have h1 : (∑ i : Fin (N + 2), (gradient f (ocpState x₀ d i)).ofLp ⬝ᵥ (w i).ofLp) =
        ∑ k : Fin (N + 1),
          (∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) ↦ (k : ℕ) < (i : ℕ)),
            (gradient f (ocpState x₀ d i)).ofLp) ⬝ᵥ (v k).ofLp := by
      have hw : ∀ i : Fin (N + 2),
          (w i).ofLp = ∑ k : Fin (N + 1), if (k : ℕ) < (i : ℕ) then (v k).ofLp else 0 := by
        intro i
        ext idx
        simp only [w, WithLp.ofLp_sum, Finset.sum_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hk : (k : ℕ) < (i : ℕ) <;> simp [hk]
      simp_rw [hw, dotProduct_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [sum_dotProduct, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hki : (k : ℕ) < (i : ℕ) <;> simp [hki]
    rw [h1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [add_dotProduct, add_comm]
  rw [← hswap]
  exact hstate.fun_add hctrl

/-- **Pontryagin necessary optimality condition for `ocpObjective`**: if `f` is differentiable,
`R` is positive definite, and `d` is a local minimizer of `ocpObjective f R x₀`, then every
control step satisfies `d_k = -R⁻¹ ∑_{i = k + 1}^{N + 1} ∇f(x_i)`. -/
theorem ocp_optimal_controller {n N : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Differentiable ℝ f) {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin n)} {d : Fin (N + 1) → EuclideanSpace ℝ (Fin n)}
    (hmin : IsLocalMin (ocpObjective f R x₀) d) (k : Fin (N + 1)) :
    (d k).ofLp =
      -(R⁻¹ *ᵥ ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) ↦ (k : ℕ) < (i : ℕ)),
        (gradient f (ocpState x₀ d i)).ofLp) := by
  let gsum : Fin n → ℝ :=
    ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) ↦ (k : ℕ) < (i : ℕ)),
      (gradient f (ocpState x₀ d i)).ofLp
  let z : Fin n → ℝ := R *ᵥ (d k).ofLp + gsum
  have hz_orth : ∀ u : EuclideanSpace ℝ (Fin n), z ⬝ᵥ u.ofLp = 0 := by
    intro u
    let v : Fin (N + 1) → EuclideanSpace ℝ (Fin n) := Function.update 0 k u
    let γ : ℝ → Fin (N + 1) → EuclideanSpace ℝ (Fin n) := fun t ↦ d + t • v
    have hcont : Continuous γ := by
      refine continuous_pi fun j ↦ ?_
      simp only [γ, Pi.add_apply, Pi.smul_apply]
      fun_prop
    have hγ0 : γ 0 = d := by simp [γ]
    have hmin' : IsLocalMin (ocpObjective f R x₀) (γ 0) := hγ0.symm ▸ hmin
    have hloc : IsLocalMin (fun t : ℝ ↦ ocpObjective f R x₀ (d + t • v)) 0 :=
      hmin'.comp_continuous hcont.continuousAt
    have hderiv := hasDerivAt_ocpObjective_line hf hR.isHermitian x₀ d v
    have hzero := hloc.hasDerivAt_eq_zero hderiv
    have hsum_eq : (∑ m : Fin (N + 1),
        ((R *ᵥ (d m).ofLp +
          ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) ↦ (m : ℕ) < (i : ℕ)),
            (gradient f (ocpState x₀ d i)).ofLp) ⬝ᵥ (v m).ofLp)) = z ⬝ᵥ u.ofLp := by
      rw [Finset.sum_eq_single k]
      · simp [v, z, gsum]
      · intro m _ hmk
        simp [v, hmk]
      · intro hk_not
        exact absurd (Finset.mem_univ k) hk_not
    rwa [hsum_eq] at hzero
  have hz_self : z ⬝ᵥ z = 0 := hz_orth (WithLp.toLp 2 z)
  have hz : z = 0 := dotProduct_self_eq_zero.mp hz_self
  have hRd : R *ᵥ (d k).ofLp = -gsum := eq_neg_of_add_eq_zero_left hz
  have hdet : IsUnit R.det := R.isUnit_iff_isUnit_det.mp hR.isUnit
  calc
    (d k).ofLp = (R⁻¹ * R) *ᵥ (d k).ofLp := by rw [nonsing_inv_mul R hdet, one_mulVec]
    _ = R⁻¹ *ᵥ (R *ᵥ (d k).ofLp) := (mulVec_mulVec _ _ _).symm
    _ = R⁻¹ *ᵥ (-gsum) := by rw [hRd]
    _ = -(R⁻¹ *ᵥ gsum) := by rw [mulVec_neg]

/-- Costate form of the Pontryagin optimal controller: at a local minimizer `d` of
`ocpObjective f R x₀`, `(d k).ofLp = -(R⁻¹ *ᵥ (ocpCostate f (ocpState x₀ d) k.succ).ofLp)`. -/
theorem ocp_optimal_controller_costate {n N : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Differentiable ℝ f) {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin n)} {d : Fin (N + 1) → EuclideanSpace ℝ (Fin n)}
    (hmin : IsLocalMin (ocpObjective f R x₀) d) (k : Fin (N + 1)) :
    (d k).ofLp = -(R⁻¹ *ᵥ (ocpCostate f (ocpState x₀ d) k.succ).ofLp) := by
  rw [ocp_optimal_controller hf hR hmin k, ocpCostate_succ]
  congr 2
  ext idx
  simp

/-- **Implicit optimal control iteration**: at any local minimizer `d` of `ocpObjective f R x₀`
with differentiable `f` and positive definite `R`, the trajectory `x = ocpState x₀ d` satisfies
`x_{k + 1} = x_k - R⁻¹ ∑_{i = k + 1}^{N + 1} ∇f(x_i)` for every `k : Fin (N + 1)`. -/
theorem ocp_implicit_iteration {n N : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : Differentiable ℝ f) {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    {x₀ : EuclideanSpace ℝ (Fin n)} {d : Fin (N + 1) → EuclideanSpace ℝ (Fin n)}
    (hmin : IsLocalMin (ocpObjective f R x₀) d) (k : Fin (N + 1)) :
    (ocpState x₀ d k.succ).ofLp =
      (ocpState x₀ d k.castSucc).ofLp -
        R⁻¹ *ᵥ ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) ↦ (k : ℕ) < (i : ℕ)),
          (gradient f (ocpState x₀ d i)).ofLp := by
  rw [ocpState_succ, WithLp.ofLp_add, ocp_optimal_controller hf hR hmin k, sub_eq_add_neg]

private lemma quad_convex_combo_sub {n : ℕ} {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.IsHermitian)
    (u w : Fin n → ℝ) {a b : ℝ} (hab : a + b = 1) :
    a * ((1 / 2 : ℝ) * (u ⬝ᵥ (R *ᵥ u))) + b * ((1 / 2 : ℝ) * (w ⬝ᵥ (R *ᵥ w))) -
      (1 / 2 : ℝ) * ((a • u + b • w) ⬝ᵥ (R *ᵥ (a • u + b • w))) =
      (1 / 2 : ℝ) * a * b * ((u - w) ⬝ᵥ (R *ᵥ (u - w))) := by
  have hRt : Rᵀ = R := hR.eq
  have hsymm : u ⬝ᵥ (R *ᵥ w) = w ⬝ᵥ (R *ᵥ u) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hRt, dotProduct_comm]
  simp only [mulVec_add, mulVec_smul, mulVec_sub, add_dotProduct, sub_dotProduct,
    dotProduct_add, dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [hsymm]
  have hb : b = 1 - a := by linarith
  subst hb
  ring

/-- **Strict convexity of `ocpObjective`**: whenever `f` is convex on `Set.univ` and `R` is
positive definite, `ocpObjective f R x₀` is strictly convex on `Set.univ`. -/
theorem strictConvexOn_ocpObjective {n N : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ConvexOn ℝ Set.univ f) {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    (x₀ : EuclideanSpace ℝ (Fin n)) :
    StrictConvexOn ℝ Set.univ (ocpObjective (N := N) f R x₀) := by
  refine ⟨convex_univ, fun d₁ _ d₂ _ hdne a b ha hb hab ↦ ?_⟩
  rw [ocpObjective_eq_sum_state_add_ctrl, ocpObjective_eq_sum_state_add_ctrl,
    ocpObjective_eq_sum_state_add_ctrl]
  have hstate_le : (∑ i : Fin (N + 2), f (ocpState x₀ (a • d₁ + b • d₂) i)) ≤
      a * (∑ i : Fin (N + 2), f (ocpState x₀ d₁ i)) +
        b * (∑ i : Fin (N + 2), f (ocpState x₀ d₂ i)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have haff : ocpState x₀ (a • d₁ + b • d₂) i =
        a • ocpState x₀ d₁ i + b • ocpState x₀ d₂ i := by
      rw [ocpState_def, ocpState_def, ocpState_def, smul_add, smul_add,
        add_add_add_comm, ← add_smul, hab, one_smul, Finset.smul_sum, Finset.smul_sum,
        ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      by_cases hj : (j : ℕ) < (i : ℕ) <;> simp [hj]
    rw [haff]
    simpa [smul_eq_mul] using hf.2 (mem_univ _) (mem_univ _) ha.le hb.le hab
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.mp hdne
  have hctrl_lt : (∑ k : Fin (N + 1),
      (1 / 2 : ℝ) * (((a • d₁ + b • d₂) k).ofLp ⬝ᵥ (R *ᵥ ((a • d₁ + b • d₂) k).ofLp))) <
      a * (∑ k : Fin (N + 1), (1 / 2 : ℝ) * ((d₁ k).ofLp ⬝ᵥ (R *ᵥ (d₁ k).ofLp))) +
        b * (∑ k : Fin (N + 1), (1 / 2 : ℝ) * ((d₂ k).ofLp ⬝ᵥ (R *ᵥ (d₂ k).ofLp))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_lt_sum (fun k _ ↦ ?_) ⟨k₀, Finset.mem_univ k₀, ?_⟩
    · have hsub := quad_convex_combo_sub hR.isHermitian (d₁ k).ofLp (d₂ k).ofLp hab
      have hnn : 0 ≤ ((d₁ k).ofLp - (d₂ k).ofLp) ⬝ᵥ (R *ᵥ ((d₁ k).ofLp - (d₂ k).ofLp)) := by
        simpa using hR.posSemidef.re_dotProduct_nonneg ((d₁ k).ofLp - (d₂ k).ofLp)
      have hprod : 0 ≤ (1 / 2 : ℝ) * a * b *
          (((d₁ k).ofLp - (d₂ k).ofLp) ⬝ᵥ (R *ᵥ ((d₁ k).ofLp - (d₂ k).ofLp))) :=
        mul_nonneg (by positivity) hnn
      simp only [Pi.add_apply, Pi.smul_apply, WithLp.ofLp_add, WithLp.ofLp_smul]
      linarith
    · have hsub := quad_convex_combo_sub hR.isHermitian (d₁ k₀).ofLp (d₂ k₀).ofLp hab
      have hdiff_ne : (d₁ k₀).ofLp - (d₂ k₀).ofLp ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hk₀ (WithLp.ofLp_injective 2 h)
      have hpos : 0 < ((d₁ k₀).ofLp - (d₂ k₀).ofLp) ⬝ᵥ (R *ᵥ ((d₁ k₀).ofLp - (d₂ k₀).ofLp)) := by
        simpa using hR.re_dotProduct_pos hdiff_ne
      have hprod : 0 < (1 / 2 : ℝ) * a * b *
          (((d₁ k₀).ofLp - (d₂ k₀).ofLp) ⬝ᵥ (R *ᵥ ((d₁ k₀).ofLp - (d₂ k₀).ofLp))) :=
        mul_pos (by positivity) hpos
      simp only [Pi.add_apply, Pi.smul_apply, WithLp.ofLp_add, WithLp.ofLp_smul]
      linarith
  simp only [smul_eq_mul]
  linarith

/-- **Global convex optimality equivalence**: when `f` is differentiable and convex on `Set.univ`
and `R` is positive definite, a control sequence `d` globally minimizes `ocpObjective f R x₀` if
and only if `d` satisfies the Pontryagin optimal controller equation for every `k : Fin (N + 1)`. -/
theorem forall_ocpObjective_le_iff {n N : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_conv : ConvexOn ℝ Set.univ f)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef)
    (x₀ : EuclideanSpace ℝ (Fin n)) (d : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) :
    (∀ d' : Fin (N + 1) → EuclideanSpace ℝ (Fin n),
      ocpObjective f R x₀ d ≤ ocpObjective f R x₀ d') ↔
      ∀ k : Fin (N + 1),
        (d k).ofLp =
          -(R⁻¹ *ᵥ ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) ↦ (k : ℕ) < (i : ℕ)),
            (gradient f (ocpState x₀ d i)).ofLp) := by
  refine ⟨fun hglob k ↦ ocp_optimal_controller hf_diff hR
    ((isMinOn_univ_iff.mpr hglob).isLocalMin Filter.univ_mem) k, fun hstat d' ↦ ?_⟩
  let v := d' - d
  let φ : ℝ → ℝ := fun t ↦ ocpObjective f R x₀ (d + t • v)
  have hobj_conv : ConvexOn ℝ Set.univ (ocpObjective (N := N) f R x₀) :=
    (strictConvexOn_ocpObjective hf_conv hR x₀).convexOn
  have hφ_conv : ConvexOn ℝ Set.univ φ := by
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    dsimp only [φ]
    have hlin : d + (a • t₁ + b • t₂) • v = a • (d + t₁ • v) + b • (d + t₂ • v) := by
      ext k idx
      simp only [Pi.add_apply, Pi.smul_apply, WithLp.ofLp_add, WithLp.ofLp_smul, smul_eq_mul]
      have hb' : b = 1 - a := by linarith
      subst hb'
      ring
    rw [hlin]
    exact hobj_conv.2 (mem_univ (d + t₁ • v)) (mem_univ (d + t₂ • v)) ha hb hab
  have hdet : IsUnit R.det := R.isUnit_iff_isUnit_det.mp hR.isUnit
  have hderiv : HasDerivAt φ 0 0 := by
    have hd := hasDerivAt_ocpObjective_line hf_diff hR.isHermitian x₀ d v
    have hsum0 : (∑ k : Fin (N + 1),
        ((R *ᵥ (d k).ofLp +
          ∑ i ∈ Finset.univ.filter (fun i : Fin (N + 2) ↦ (k : ℕ) < (i : ℕ)),
            (gradient f (ocpState x₀ d i)).ofLp) ⬝ᵥ (v k).ofLp)) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [hstat k, mulVec_neg, mulVec_mulVec, mul_nonsing_inv R hdet, one_mulVec,
        neg_add_cancel, zero_dotProduct]
    rwa [hsum0] at hd
  have hslope := hφ_conv.le_slope_of_hasDerivWithinAt (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    zero_lt_one hderiv.hasDerivWithinAt
  rw [slope_def_field] at hslope
  have h0 : φ 0 = ocpObjective f R x₀ d := by simp [φ]
  have h1 : φ 1 = ocpObjective f R x₀ d' := by simp [φ, v]
  linarith

private lemma exists_pos_quad_lower_bound {n : ℕ} (hn : 0 < n) {R : Matrix (Fin n) (Fin n) ℝ}
    (hR : R.PosDef) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ u : EuclideanSpace ℝ (Fin n), μ * ‖u‖ ^ 2 ≤ u.ofLp ⬝ᵥ (R *ᵥ u.ofLp) := by
  let S : Set (EuclideanSpace ℝ (Fin n)) := Metric.sphere 0 1
  let e₀ : EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.single ⟨0, hn⟩ (1 : ℝ)
  have he₀ : e₀ ∈ S := by simp [S, e₀]
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  let q : EuclideanSpace ℝ (Fin n) → ℝ := fun u ↦ u.ofLp ⬝ᵥ (R *ᵥ u.ofLp)
  have hq_cont : Continuous q := by
    simp only [q, dotProduct, mulVec]
    fun_prop
  obtain ⟨u₀, hu₀_mem, hu₀_min⟩ := hS_comp.exists_isMinOn ⟨e₀, he₀⟩ hq_cont.continuousOn
  have hu₀_norm : ‖u₀‖ = 1 := by simpa [S] using hu₀_mem
  have hu₀_ne : u₀.ofLp ≠ 0 := fun h ↦ by
    have : u₀ = 0 := WithLp.ofLp_injective 2 h
    simp [this] at hu₀_norm
  have hμ_pos : 0 < q u₀ := by simpa [q] using hR.re_dotProduct_pos hu₀_ne
  refine ⟨q u₀, hμ_pos, fun u ↦ ?_⟩
  by_cases hu : u = 0
  · subst hu
    simp [q]
  · have hnorm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let u_unit : EuclideanSpace ℝ (Fin n) := ‖u‖⁻¹ • u
    have hu_unit_mem : u_unit ∈ S := by
      simp [S, u_unit, norm_smul, hnorm_pos.ne']
    have hle : q u₀ ≤ q u_unit := hu₀_min hu_unit_mem
    have hscale : q u_unit = (‖u‖ ^ 2)⁻¹ * q u := by
      simp only [q, u_unit, WithLp.ofLp_smul, mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul]
      ring
    rw [hscale] at hle
    have hsq_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos hnorm_pos
    have hmul := mul_le_mul_of_nonneg_left hle hsq_pos.le
    calc
      q u₀ * ‖u‖ ^ 2 = ‖u‖ ^ 2 * q u₀ := mul_comm _ _
      _ ≤ ‖u‖ ^ 2 * ((‖u‖ ^ 2)⁻¹ * q u) := hmul
      _ = q u := by field_simp [hsq_pos.ne']

private lemma convex_differentiable_subgradient_lower_bound {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_diff : Differentiable ℝ f)
    (hf_conv : ConvexOn ℝ Set.univ f) (x₀ y : EuclideanSpace ℝ (Fin n)) :
    f x₀ - ‖gradient f x₀‖ * ‖y - x₀‖ ≤ f y := by
  let ψ : ℝ → ℝ := fun t ↦ f (x₀ + t • (y - x₀))
  have hψ_conv : ConvexOn ℝ Set.univ ψ := by
    refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
    dsimp only [ψ]
    have hlin : x₀ + (a • t₁ + b • t₂) • (y - x₀) =
        a • (x₀ + t₁ • (y - x₀)) + b • (x₀ + t₂ • (y - x₀)) := by
      ext idx
      simp only [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_sub, Pi.add_apply,
        Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      have hb' : b = 1 - a := by linarith
      subst hb'
      ring
    rw [hlin]
    exact hf_conv.2 (mem_univ (x₀ + t₁ • (y - x₀))) (mem_univ (x₀ + t₂ • (y - x₀))) ha hb hab
  have haff : HasDerivAt (fun t : ℝ ↦ x₀ + t • (y - x₀)) ((1 : ℝ) • (y - x₀)) (0 : ℝ) :=
    ((hasDerivAt_id (0 : ℝ)).smul_const (y - x₀)).const_add x₀
  rw [one_smul] at haff
  have hf_at : HasFDerivAt f (fderiv ℝ f x₀) (x₀ + (0 : ℝ) • (y - x₀)) := by
    simpa using (hf_diff x₀).hasFDerivAt
  have hderiv : HasDerivAt ψ (inner ℝ (gradient f x₀) (y - x₀)) 0 := by
    have hc := hf_at.comp_hasDerivAt (0 : ℝ) haff
    rwa [Function.comp_def, ← inner_gradient_left] at hc
  have hslope := hψ_conv.le_slope_of_hasDerivWithinAt (mem_univ (0 : ℝ)) (mem_univ (1 : ℝ))
    zero_lt_one hderiv.hasDerivWithinAt
  rw [slope_def_field] at hslope
  have h0 : ψ 0 = f x₀ := by simp [ψ]
  have h1 : ψ 1 = f y := by simp [ψ]
  have hcs : -inner ℝ (gradient f x₀) (y - x₀) ≤ ‖gradient f x₀‖ * ‖y - x₀‖ := by
    simpa [inner_neg_left] using real_inner_le_norm (-gradient f x₀) (y - x₀)
  linarith

private lemma continuous_sum_univ {X α ι : Type*} [TopologicalSpace X] [Fintype ι]
    [AddCommMonoid α] [TopologicalSpace α] [ContinuousAdd α]
    {F : ι → X → α} (hF : ∀ i : ι, Continuous (F i)) :
    Continuous (fun x ↦ ∑ i : ι, F i x) := by
  classical
  have haux : ∀ s : Finset ι, Continuous (fun x ↦ ∑ i ∈ s, F i x) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      have heq : (fun x ↦ ∑ i ∈ insert a s, F i x) = fun x ↦ F a x + ∑ i ∈ s, F i x := by
        ext x; exact Finset.sum_insert ha
      rw [heq]
      exact (hF a).add ih
  exact haux Finset.univ

/-- **Existence and uniqueness of the global optimal control sequence**: when `f` is differentiable
and convex on `Set.univ` and `R` is positive definite, `ocpObjective f R x₀` admits a unique global
minimizer `d : Fin (N + 1) → EuclideanSpace ℝ (Fin n)`. -/
theorem existsUnique_ocpObjective_min {n N : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_diff : Differentiable ℝ f) (hf_conv : ConvexOn ℝ Set.univ f)
    {R : Matrix (Fin n) (Fin n) ℝ} (hR : R.PosDef) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ∃! d : Fin (N + 1) → EuclideanSpace ℝ (Fin n),
      ∀ d' : Fin (N + 1) → EuclideanSpace ℝ (Fin n),
        ocpObjective f R x₀ d ≤ ocpObjective f R x₀ d' := by
  have hstrict := strictConvexOn_ocpObjective (N := N) hf_conv hR x₀
  have huniq : ∀ d₁ d₂ : Fin (N + 1) → EuclideanSpace ℝ (Fin n),
      (∀ d' : Fin (N + 1) → EuclideanSpace ℝ (Fin n),
        ocpObjective f R x₀ d₁ ≤ ocpObjective f R x₀ d') →
      (∀ d' : Fin (N + 1) → EuclideanSpace ℝ (Fin n),
        ocpObjective f R x₀ d₂ ≤ ocpObjective f R x₀ d') → d₁ = d₂ := by
    intro d₁ d₂ hd₁ hd₂
    by_contra hne
    have hmid := hstrict.2 (mem_univ d₁) (mem_univ d₂) hne
      (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num) (by norm_num)
    simp only [smul_eq_mul] at hmid
    have hle₁ := hd₁ ((1 / 2 : ℝ) • d₁ + (1 / 2 : ℝ) • d₂)
    have hle₂ := hd₂ ((1 / 2 : ℝ) • d₁ + (1 / 2 : ℝ) • d₂)
    linarith
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsub : Subsingleton (Fin (N + 1) → EuclideanSpace ℝ (Fin 0)) := inferInstance
    refine ⟨0, fun d' ↦ by rw [hsub.elim 0 d'], fun d _ ↦ hsub.elim d 0⟩
  · obtain ⟨μ, hμ_pos, hμ_le⟩ := exists_pos_quad_lower_bound hn hR
    have hcont : Continuous (ocpObjective (N := N) f R x₀) := by
      have hstate_cont : ∀ i : Fin (N + 2),
          Continuous (fun d : Fin (N + 1) → EuclideanSpace ℝ (Fin n) ↦
            f (ocpState x₀ d i)) := by
        intro i
        refine hf_diff.continuous.comp ?_
        simp only [ocpState_def]
        refine continuous_const.add (continuous_sum_univ fun j ↦ ?_)
        by_cases hj : (j : ℕ) < (i : ℕ)
        · simp only [hj, ↓reduceIte]
          exact continuous_apply j
        · simp only [hj, ↓reduceIte]
          exact continuous_const
      have hctrl_cont : ∀ k : Fin (N + 1),
          Continuous (fun d : Fin (N + 1) → EuclideanSpace ℝ (Fin n) ↦
            (1 / 2 : ℝ) * ((d k).ofLp ⬝ᵥ (R *ᵥ (d k).ofLp))) := by
        intro k
        have hq : Continuous (fun u : EuclideanSpace ℝ (Fin n) ↦
            (1 / 2 : ℝ) * (u.ofLp ⬝ᵥ (R *ᵥ u.ofLp))) := by
          simp only [dotProduct, mulVec]
          fun_prop
        exact hq.comp (continuous_apply k)
      have hsum_eq : ocpObjective (N := N) f R x₀ =
          fun d ↦ (∑ i : Fin (N + 2), f (ocpState x₀ d i)) +
            ∑ k : Fin (N + 1), (1 / 2 : ℝ) * ((d k).ofLp ⬝ᵥ (R *ᵥ (d k).ofLp)) :=
        funext fun d ↦ ocpObjective_eq_sum_state_add_ctrl f R x₀ d
      rw [hsum_eq]
      exact (continuous_sum_univ hstate_cont).add (continuous_sum_univ hctrl_cont)
    let C₁ : ℝ := (N + 2 : ℝ) * ‖gradient f x₀‖
    let C₀ : ℝ := (N + 2 : ℝ) * f x₀ - (N + 1 : ℝ) * (C₁ ^ 2 / μ)
    have hcoercive : ∀ d : Fin (N + 1) → EuclideanSpace ℝ (Fin n),
        C₀ + (μ / 4) * ‖d‖ ^ 2 ≤ ocpObjective f R x₀ d := by
      intro d
      rw [ocpObjective_eq_sum_state_add_ctrl]
      have hstate_lb : (N + 2 : ℝ) * f x₀ - C₁ * (∑ k : Fin (N + 1), ‖d k‖) ≤
          ∑ i : Fin (N + 2), f (ocpState x₀ d i) := by
        have hi : ∀ i : Fin (N + 2),
            f x₀ - ‖gradient f x₀‖ * (∑ k : Fin (N + 1), ‖d k‖) ≤ f (ocpState x₀ d i) := by
          intro i
          have hsubg := convex_differentiable_subgradient_lower_bound hf_diff hf_conv
            x₀ (ocpState x₀ d i)
          have hnorm_le : ‖ocpState x₀ d i - x₀‖ ≤ ∑ k : Fin (N + 1), ‖d k‖ := by
            rw [ocpState_def, add_sub_cancel_left]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
            by_cases hk : (k : ℕ) < (i : ℕ) <;> simp [hk]
          have hmul := mul_le_mul_of_nonneg_left hnorm_le (norm_nonneg (gradient f x₀))
          linarith
        have hsum := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin (N + 2)) _ ↦ hi i
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, Nat.cast_add, Nat.cast_ofNat, ← mul_assoc] at hsum
        exact hsum
      have hctrl_lb : (μ / 2) * (∑ k : Fin (N + 1), ‖d k‖ ^ 2) ≤
          ∑ k : Fin (N + 1), (1 / 2 : ℝ) * ((d k).ofLp ⬝ᵥ (R *ᵥ (d k).ofLp)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ ↦ by linarith [hμ_le (d k)]
      have hcomp_sq : ∀ k : Fin (N + 1),
          (μ / 4) * ‖d k‖ ^ 2 - C₁ ^ 2 / μ ≤ (μ / 2) * ‖d k‖ ^ 2 - C₁ * ‖d k‖ := by
        intro k
        have hdiv := div_nonneg (sq_nonneg ((μ / 2) * ‖d k‖ - C₁)) hμ_pos.le
        have hid : ((μ / 2) * ‖d k‖ - C₁) ^ 2 / μ =
            (μ / 4) * ‖d k‖ ^ 2 - C₁ * ‖d k‖ + C₁ ^ 2 / μ := by field_simp [hμ_pos.ne']; ring
        linarith
      have hsum_sq := Finset.sum_le_sum (s := Finset.univ) fun (k : Fin (N + 1)) _ ↦ hcomp_sq k
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hsum_sq
      obtain ⟨k_max, _, hk_max⟩ :=
        Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k : Fin (N + 1) ↦ ‖d k‖)
      have hnorm_d : ‖d‖ ≤ ‖d k_max‖ := by
        rw [pi_norm_le_iff_of_nonneg (norm_nonneg (d k_max))]; intro k
        linarith [Finset.le_sup' (fun j : Fin (N + 1) ↦ ‖d j‖) (Finset.mem_univ k)]
      have hnorm_sq : ‖d‖ ^ 2 ≤ ∑ k : Fin (N + 1), ‖d k‖ ^ 2 :=
        (pow_le_pow_left₀ (norm_nonneg d) hnorm_d 2).trans
          (Finset.single_le_sum (fun k _ ↦ sq_nonneg ‖d k‖) (Finset.mem_univ k_max))
      have hmul_norm := mul_le_mul_of_nonneg_left hnorm_sq (by positivity : 0 ≤ μ / 4)
      dsimp only [C₀]; linarith
    let val₀ : ℝ := ocpObjective (N := N) f R x₀ 0
    let B : ℝ := max 0 (4 * (max 0 (val₀ - C₀)) / μ + 1)
    have hB_nn : 0 ≤ B := le_max_left _ _
    have hB_gt : 4 * (max 0 (val₀ - C₀)) / μ + 1 ≤ B := le_max_right _ _
    have h0_mem : (0 : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) ∈ Metric.closedBall 0 B := by
      simp [hB_nn]
    obtain ⟨d_opt, _, hd_min⟩ :=
      (isCompact_closedBall (0 : Fin (N + 1) → EuclideanSpace ℝ (Fin n)) B).exists_isMinOn
        ⟨0, h0_mem⟩ hcont.continuousOn
    have hd_glob : ∀ d' : Fin (N + 1) → EuclideanSpace ℝ (Fin n),
        ocpObjective f R x₀ d_opt ≤ ocpObjective f R x₀ d' := by
      intro d'
      by_cases hd'_mem : d' ∈ Metric.closedBall 0 B
      · exact hd_min hd'_mem
      · have hnorm_gt : B < ‖d'‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hd'_mem
        have hB_ge_one : 1 ≤ B := by
          linarith [show 0 ≤ 4 * (max 0 (val₀ - C₀)) / μ by positivity]
        have hsq_gt : B ≤ ‖d'‖ ^ 2 := by nlinarith
        have hval₀_le : val₀ ≤ C₀ + (μ / 4) * ‖d'‖ ^ 2 := by
          have h1 : val₀ - C₀ ≤ max 0 (val₀ - C₀) := le_max_right _ _
          have h2 : (μ / 4) * (4 * (max 0 (val₀ - C₀)) / μ + 1) =
              max 0 (val₀ - C₀) + μ / 4 := by field_simp [hμ_pos.ne']
          have h3 : (μ / 4) * (4 * (max 0 (val₀ - C₀)) / μ + 1) ≤ (μ / 4) * ‖d'‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (hB_gt.trans hsq_gt) (by positivity)
          linarith
        exact (hd_min h0_mem).trans (hval₀_le.trans (hcoercive d'))
    exact ⟨d_opt, hd_glob, fun d hd ↦ huniq d d_opt hd hd_glob⟩

/-! ### Discrepancy counterexamples for stage-truncated `literalOCPObjective` -/

/-- On smooth strongly convex `f(x) = (1 / 2) * ‖x‖ ^ 2` on `EuclideanSpace ℝ (Fin 1)` with
`N = 1`, `R = 1`, and any `x₀ ≠ 0`, `literalOCPObjective f 1 x₀` has the unique global minimizer
`d 0 = -x₀`, `d 1 = 0`, at which `ocpState x₀ d 1 = 0` and `ocpState x₀ d 2 = 0`, so `(d 0).ofLp`
violates the Pontryagin optimal controller formula at `k = 0`. -/
theorem literalOCPObjective_counterexample_quadratic {x₀ : EuclideanSpace ℝ (Fin 1)}
    (hx₀ : x₀ ≠ 0) :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2
    let d : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun k ↦ if k = 0 then -x₀ else 0
    ContDiff ℝ (⊤ : ℕ∞) f ∧
      (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef ∧
      d 0 = -x₀ ∧ d 1 = 0 ∧
      ocpState x₀ d 1 = 0 ∧ ocpState x₀ d 2 = 0 ∧
      (∀ d' : Fin 2 → EuclideanSpace ℝ (Fin 1),
        literalOCPObjective f 1 x₀ d ≤ literalOCPObjective f 1 x₀ d') ∧
      (∀ d' : Fin 2 → EuclideanSpace ℝ (Fin 1),
        (∀ d'' : Fin 2 → EuclideanSpace ℝ (Fin 1),
          literalOCPObjective f 1 x₀ d' ≤ literalOCPObjective f 1 x₀ d'') → d' = d) ∧
      (d 0).ofLp ≠
        -((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *ᵥ
          ∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ 0 < (i : ℕ)),
            (gradient f (ocpState x₀ d i)).ofLp) := by
  intro f d
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hf_eq : f = fun x ↦ (1 / 2 : ℝ) * (L x) ^ 2 := by
    ext x; simp [f, L, EuclideanSpace.norm_sq_eq]
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f := hf_eq ▸ contDiff_const.mul (L.contDiff.pow 2)
  have hd0 : d 0 = -x₀ := by simp [d]
  have hd1 : d 1 = 0 := by simp [d]
  have hx1 : ocpState x₀ d 1 = 0 := by
    change ocpState x₀ d (0 : Fin 2).succ = 0
    rw [ocpState_succ]; change ocpState x₀ d 0 + d 0 = 0
    rw [ocpState_zero, hd0, add_neg_cancel]
  have hx2 : ocpState x₀ d 2 = 0 := by
    change ocpState x₀ d (1 : Fin 2).succ = 0
    rw [ocpState_succ]; change ocpState x₀ d 1 + d 1 = 0
    rw [hx1, hd1, add_zero]
  have hflt1 : Finset.univ.filter (fun k : Fin 2 ↦ 0 < (k : ℕ)) = {1} := by
    ext k; fin_cases k <;> simp
  have hlit_eval : ∀ d' : Fin 2 → EuclideanSpace ℝ (Fin 1),
      literalOCPObjective f 1 x₀ d' =
        (1 / 2 : ℝ) * ‖ocpState x₀ d' 1‖ ^ 2 + (1 / 2 : ℝ) * ((d' 1) 0) ^ 2 +
          (1 / 2 : ℝ) * ‖ocpState x₀ d' 2‖ ^ 2 := by
    intro d'
    rw [literalOCPObjective_def, hflt1, Finset.sum_singleton]
    have hlast : (Fin.last 2 : Fin 3) = 2 := rfl
    have hcs1 : ((1 : Fin 2).castSucc : Fin 3) = 1 := rfl
    rw [hlast, hcs1]
    have hdot : (d' 1).ofLp ⬝ᵥ ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ (d' 1).ofLp) =
        ((d' 1) 0) ^ 2 := by simp [one_mulVec, dotProduct, sq]
    rw [hdot]
  have hd_val : literalOCPObjective f 1 x₀ d = 0 := by rw [hlit_eval d, hx1, hx2, hd1]; simp
  have hd_min : ∀ d' : Fin 2 → EuclideanSpace ℝ (Fin 1),
      literalOCPObjective f 1 x₀ d ≤ literalOCPObjective f 1 x₀ d' :=
    fun d' ↦ by rw [hd_val, hlit_eval d']; positivity
  have hd_uniq : ∀ d' : Fin 2 → EuclideanSpace ℝ (Fin 1),
      (∀ d'' : Fin 2 → EuclideanSpace ℝ (Fin 1),
        literalOCPObjective f 1 x₀ d' ≤ literalOCPObjective f 1 x₀ d'') → d' = d := by
    intro d' hd'
    have hle0 : literalOCPObjective f 1 x₀ d' ≤ 0 := hd_val ▸ hd' d
    rw [hlit_eval d'] at hle0
    have hnn1 : 0 ≤ (1 / 2 : ℝ) * ‖ocpState x₀ d' 1‖ ^ 2 := by positivity
    have hnn2 : 0 ≤ (1 / 2 : ℝ) * ((d' 1) 0) ^ 2 := by positivity
    have hnn3 : 0 ≤ (1 / 2 : ℝ) * ‖ocpState x₀ d' 2‖ ^ 2 := by positivity
    have hstate1 : ocpState x₀ d' 1 = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : ‖ocpState x₀ d' 1‖ ^ 2 = 0))
    have hd'1 : d' 1 = 0 := by
      ext i; fin_cases i; exact sq_eq_zero_iff.mp (by linarith : ((d' 1) 0) ^ 2 = 0)
    have hd'0 : d' 0 = -x₀ := by
      have hs : ocpState x₀ d' (0 : Fin 2).succ = 0 := hstate1
      rw [ocpState_succ] at hs; change ocpState x₀ d' 0 + d' 0 = 0 at hs
      rw [ocpState_zero] at hs; exact eq_neg_of_add_eq_zero_right hs
    funext k; fin_cases k
    · exact hd'0.trans hd0.symm
    · exact hd'1.trans hd1.symm
  have hgrad0 : gradient f 0 = 0 := by
    have hmin0 : IsLocalMin f 0 :=
      (isMinOn_univ_iff.mpr fun x ↦ by dsimp only [f]; simp).isLocalMin Filter.univ_mem
    rw [gradient, hmin0.fderiv_eq_zero, map_zero]
  have hflt3 : Finset.univ.filter (fun i : Fin 3 ↦ 0 < (i : ℕ)) = {1, 2} := by
    ext i; fin_cases i <;> simp
  have hne : (d 0).ofLp ≠
      -((1 : Matrix (Fin 1) (Fin 1) ℝ)⁻¹ *ᵥ
        ∑ i ∈ Finset.univ.filter (fun i : Fin 3 ↦ 0 < (i : ℕ)),
          (gradient f (ocpState x₀ d i)).ofLp) := by
    rw [hflt3, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), hx1, hx2, hgrad0]
    simp only [WithLp.ofLp_zero, add_zero, mulVec_zero, neg_zero, hd0, WithLp.ofLp_neg,
      neg_ne_zero]
    exact fun h ↦ hx₀ (WithLp.ofLp_injective 2 h)
  exact ⟨hf_smooth, PosDef.one, hd0, hd1, hx1, hx2, hd_min, hd_uniq, hne⟩

/-- For smooth convex `f(x) = x 0` on `EuclideanSpace ℝ (Fin 1)` with `N = 1`, `R = 1`, and
`x₀ = 0`, `literalOCPObjective f 1 0` is unbounded below (so no global optimal controller exists),
whereas `ocpObjective f 1 0` admits a unique global minimizer. -/
theorem literalOCPObjective_not_bddBelow_linear :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ x 0
    Differentiable ℝ f ∧ ConvexOn ℝ Set.univ f ∧
      ¬ BddBelow (Set.range (literalOCPObjective (N := 1) f 1 0)) ∧
      (¬ ∃ d : Fin 2 → EuclideanSpace ℝ (Fin 1),
        ∀ d' : Fin 2 → EuclideanSpace ℝ (Fin 1),
          literalOCPObjective f 1 0 d ≤ literalOCPObjective f 1 0 d') ∧
      (∃! d : Fin 2 → EuclideanSpace ℝ (Fin 1),
        ∀ d' : Fin 2 → EuclideanSpace ℝ (Fin 1),
          ocpObjective f 1 0 d ≤ ocpObjective f 1 0 d') := by
  intro f
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hf_eq : f = L := rfl
  have hf_diff : Differentiable ℝ f := hf_eq ▸ L.differentiable
  have hf_conv : ConvexOn ℝ Set.univ f := hf_eq ▸ L.toLinearMap.convexOn convex_univ
  have hnot_bdd : ¬ BddBelow (Set.range (literalOCPObjective (N := 1) f 1 0)) := by
    rintro ⟨m, hm⟩
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ m / 2 - 1)
    let d_t : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun k ↦ if k = 0 then u else 0
    have hflt1 : Finset.univ.filter (fun k : Fin 2 ↦ 0 < (k : ℕ)) = {1} := by
      ext k; fin_cases k <;> simp
    have hx1 : ocpState 0 d_t 1 = u := by
      change ocpState 0 d_t (0 : Fin 2).succ = u
      rw [ocpState_succ]; change ocpState 0 d_t 0 + d_t 0 = u; simp [d_t]
    have hx2 : ocpState 0 d_t 2 = u := by
      change ocpState 0 d_t (1 : Fin 2).succ = u
      rw [ocpState_succ]; change ocpState 0 d_t 1 + d_t 1 = u; simp [hx1, d_t]
    have hval : literalOCPObjective f 1 0 d_t = m - 2 := by
      rw [literalOCPObjective_def, hflt1, Finset.sum_singleton]
      have hlast : (Fin.last 2 : Fin 3) = 2 := rfl
      have hcs1 : ((1 : Fin 2).castSucc : Fin 3) = 1 := rfl
      have hd1 : d_t 1 = 0 := by simp [d_t]
      rw [hlast, hcs1, hx1, hx2, hd1]
      simp only [WithLp.ofLp_zero, mulVec_zero, dotProduct_zero, mul_zero, add_zero]
      change (m / 2 - 1) + (m / 2 - 1) = m - 2; ring
    linarith [hm ⟨d_t, rfl⟩]
  have hno_min : ¬ ∃ d : Fin 2 → EuclideanSpace ℝ (Fin 1),
      ∀ d' : Fin 2 → EuclideanSpace ℝ (Fin 1),
        literalOCPObjective f 1 0 d ≤ literalOCPObjective f 1 0 d' := by
    rintro ⟨d, hd⟩
    exact hnot_bdd ⟨literalOCPObjective f 1 0 d, by rintro _ ⟨d', rfl⟩; exact hd d'⟩
  exact ⟨hf_diff, hf_conv, hnot_bdd, hno_min,
    existsUnique_ocpObjective_min (N := 1) hf_diff hf_conv PosDef.one 0⟩

end OptimalControl

/-! ### 3. Backward-to-forward Taylor telescoping and explicit OCA direction recurrence -/

section OCADirection

/-- Stationary iteration matrix `(R + H)⁻¹ * R` of the inner OCA direction recurrence. -/
noncomputable def ocaIterMatrix {n : ℕ} (R H : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  (R + H)⁻¹ * R

/-- Definitional formula for `Papers.arxiv_2411_06343.ocaIterMatrix`. -/
theorem ocaIterMatrix_def {n : ℕ} (R H : Matrix (Fin n) (Fin n) ℝ) :
    ocaIterMatrix R H = (R + H)⁻¹ * R :=
  rfl

/-- `Papers.arxiv_2411_06343.ocaIterMatrix R H` coincides with `Matrix.splittingIterMatrix (R + H)
R`. -/
theorem ocaIterMatrix_eq_splittingIterMatrix {n : ℕ} (R H : Matrix (Fin n) (Fin n) ℝ) :
    ocaIterMatrix R H = Matrix.splittingIterMatrix (R + H) R := by
  rw [ocaIterMatrix_def, Matrix.splittingIterMatrix_def]

/-- Whenever `IsUnit (R + H)`, the pair `(R + H, R)` forms a nonsingular matrix splitting of `H`. -/
theorem isMatrixSplitting_oca {n : ℕ} {R H : Matrix (Fin n) (Fin n) ℝ} (hRH : IsUnit (R + H)) :
    H.IsMatrixSplitting (R + H) R := by
  rw [Matrix.isMatrixSplitting_def]
  exact ⟨hRH, (add_sub_cancel_left R H).symm⟩

/-- Explicit forward OCA search-direction recurrence at frozen Hessian `H`, control weight `R`,
and gradient vector `g`: `ocaDir R H g 0 = (R + H)⁻¹ *ᵥ g` and
`ocaDir R H g (j + 1) = (R + H)⁻¹ *ᵥ (g + R *ᵥ ocaDir R H g j)`. -/
noncomputable def ocaDir {n : ℕ} (R H : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) :
    ℕ → (Fin n → ℝ)
  | 0 => (R + H)⁻¹ *ᵥ g
  | j + 1 => (R + H)⁻¹ *ᵥ (g + R *ᵥ ocaDir R H g j)

/-- Structural `Nat.rec` characterization of `Papers.arxiv_2411_06343.ocaDir`. -/
theorem ocaDir_def {n : ℕ} (R H : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) :
    ocaDir R H g =
      Nat.rec ((R + H)⁻¹ *ᵥ g) (fun _ d ↦ (R + H)⁻¹ *ᵥ (g + R *ᵥ d)) := by
  funext j
  induction j with
  | zero => rfl
  | succ j ih => simp only [ocaDir, ih]

/-- Initial OCA search direction `ocaDir R H g 0 = (R + H)⁻¹ *ᵥ g`. -/
@[simp, grind =]
theorem ocaDir_zero {n : ℕ} (R H : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) :
    ocaDir R H g 0 = (R + H)⁻¹ *ᵥ g :=
  rfl

/-- One-step forward OCA search-direction recurrence
`ocaDir R H g (j + 1) = (R + H)⁻¹ *ᵥ (g + R *ᵥ ocaDir R H g j)`. -/
@[simp, grind =]
theorem ocaDir_succ {n : ℕ} (R H : Matrix (Fin n) (Fin n) ℝ) (g : Fin n → ℝ) (j : ℕ) :
    ocaDir R H g (j + 1) = (R + H)⁻¹ *ᵥ (g + R *ᵥ ocaDir R H g j) :=
  rfl

/-- At a stationary point (`g = 0`), every OCA search direction vanishes. -/
@[simp, grind =]
theorem ocaDir_zero_grad {n : ℕ} (R H : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    ocaDir R H 0 j = 0 := by
  induction j with
  | zero => simp
  | succ j ih => simp [ih]

/-- Identification of `ocaDir R H g j` with `(j + 1)` stationary splitting iterations
`(Matrix.splittingStep (R + H) R g)^[j + 1] 0` starting from `0`. -/
theorem ocaDir_eq_splittingStep_iterate {n : ℕ} (R H : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) (j : ℕ) :
    ocaDir R H g j = (Matrix.splittingStep (R + H) R g)^[j + 1] 0 := by
  induction j with
  | zero => simp [Matrix.splittingStep_def]
  | succ j ih =>
    rw [Function.iterate_succ_apply' _ (j + 1) 0, ← ih, Matrix.splittingStep_def,
      ocaDir_succ, add_comm g]

/-- Repaired frozen-point backward Taylor sequence on horizon `N`:
`repairedTaylorBackward R H g N l = (R + H)⁻¹ *ᵥ g` for `N ≤ l`, and
`repairedTaylorBackward R H g N l =
(R + H)⁻¹ *ᵥ (g + ∑ i ∈ Finset.Ioc l N, (g - H *ᵥ repairedTaylorBackward R H g N i))`
for `l < N`. -/
noncomputable def repairedTaylorBackward {n : ℕ} (R H : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) (N : ℕ) (l : ℕ) : Fin n → ℝ :=
  if l < N then
    (R + H)⁻¹ *ᵥ (g + ∑ i ∈ (Finset.Ioc l N).attach,
      (g - H *ᵥ repairedTaylorBackward R H g N i.1))
  else
    (R + H)⁻¹ *ᵥ g
termination_by N - l
decreasing_by
  have hi := Finset.mem_Ioc.mp i.2
  omega

/-- Piecewise unfolding formula for `Papers.arxiv_2411_06343.repairedTaylorBackward`. -/
theorem repairedTaylorBackward_def {n : ℕ} (R H : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) (N l : ℕ) :
    repairedTaylorBackward R H g N l =
      if l < N then
        (R + H)⁻¹ *ᵥ (g + ∑ i ∈ Finset.Ioc l N,
          (g - H *ᵥ repairedTaylorBackward R H g N i))
      else
        (R + H)⁻¹ *ᵥ g := by
  rw [repairedTaylorBackward]
  split_ifs with hl
  · rw [Finset.sum_attach (Finset.Ioc l N)
      (fun j ↦ g - H *ᵥ repairedTaylorBackward R H g N j)]
  · rfl

/-- Terminal value `repairedTaylorBackward R H g N l = (R + H)⁻¹ *ᵥ g` for `N ≤ l`. -/
theorem repairedTaylorBackward_of_le {n : ℕ} (R H : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) {N l : ℕ} (hl : N ≤ l) :
    repairedTaylorBackward R H g N l = (R + H)⁻¹ *ᵥ g := by
  rw [repairedTaylorBackward_def]; split_ifs with h; · omega
  rfl

/-- Terminal value `repairedTaylorBackward R H g N N = (R + H)⁻¹ *ᵥ g`. -/
@[simp, grind =]
theorem repairedTaylorBackward_self {n : ℕ} (R H : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) (N : ℕ) :
    repairedTaylorBackward R H g N N = (R + H)⁻¹ *ᵥ g :=
  repairedTaylorBackward_of_le R H g le_rfl

/-- Backward Taylor summation formula for `l < N`:
`repairedTaylorBackward R H g N l =
(R + H)⁻¹ *ᵥ (g + ∑ i ∈ Finset.Ioc l N, (g - H *ᵥ repairedTaylorBackward R H g N i))`. -/
theorem repairedTaylorBackward_of_lt {n : ℕ} (R H : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) {N l : ℕ} (hl : l < N) :
    repairedTaylorBackward R H g N l =
      (R + H)⁻¹ *ᵥ (g + ∑ i ∈ Finset.Ioc l N,
        (g - H *ᵥ repairedTaylorBackward R H g N i)) := by
  rw [repairedTaylorBackward_def]; split_ifs; rfl

/-- **One-step backward telescoping identity**: whenever `IsUnit (R + H)` and `l < N`,
`repairedTaylorBackward R H g N l =
(R + H)⁻¹ *ᵥ (g + R *ᵥ repairedTaylorBackward R H g N (l + 1))`. -/
theorem repairedTaylorBackward_step {n : ℕ} {R H : Matrix (Fin n) (Fin n) ℝ}
    (hRH : IsUnit (R + H)) (g : Fin n → ℝ) {N l : ℕ} (hl : l < N) :
    repairedTaylorBackward R H g N l =
      (R + H)⁻¹ *ᵥ (g + R *ᵥ repairedTaylorBackward R H g N (l + 1)) := by
  have hdet : IsUnit (R + H).det := (R + H).isUnit_iff_isUnit_det.mp hRH
  rw [repairedTaylorBackward_of_lt R H g hl]
  congr 1
  have hle : l + 1 ≤ N := hl
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hIoc : Finset.Ioc l N = {N} := by
      ext i
      simp only [Finset.mem_Ioc, Finset.mem_singleton]
      omega
    rw [heq, hIoc, Finset.sum_singleton, repairedTaylorBackward_self]
    have hmul : (R + H) *ᵥ ((R + H)⁻¹ *ᵥ g) = g := by
      rw [mulVec_mulVec, mul_nonsing_inv (R + H) hdet, one_mulVec]
    rw [add_mulVec] at hmul
    ext idx
    have hidx := congr_fun hmul idx
    simp only [Pi.add_apply, Pi.sub_apply] at hidx ⊢
    linarith
  · have hIoc : Finset.Ioc l N = insert (l + 1) (Finset.Ioc (l + 1) N) := by
      ext i
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnotmem : l + 1 ∉ Finset.Ioc (l + 1) N := by simp
    rw [hIoc, Finset.sum_insert hnotmem]
    have hnext := repairedTaylorBackward_of_lt R H g hlt
    have hmul : (R + H) *ᵥ repairedTaylorBackward R H g N (l + 1) =
        g + ∑ i ∈ Finset.Ioc (l + 1) N, (g - H *ᵥ repairedTaylorBackward R H g N i) := by
      rw [hnext, mulVec_mulVec, mul_nonsing_inv (R + H) hdet, one_mulVec]
    rw [add_mulVec] at hmul
    ext idx
    have hidx := congr_fun hmul idx
    simp only [Pi.add_apply, Pi.sub_apply] at hidx ⊢
    linarith

/-- **Exact backward-to-forward index-reversal equivalence**: whenever `IsUnit (R + H)`,
`repairedTaylorBackward R H g N (N - j) = ocaDir R H g j` for all `j ≤ N`. -/
theorem repairedTaylorBackward_sub_eq_ocaDir {n : ℕ} {R H : Matrix (Fin n) (Fin n) ℝ}
    (hRH : IsUnit (R + H)) (g : Fin n → ℝ) {N j : ℕ} (hj : j ≤ N) :
    repairedTaylorBackward R H g N (N - j) = ocaDir R H g j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hlt : N - (j + 1) < N := by omega
    have hsucc : N - (j + 1) + 1 = N - j := by omega
    rw [repairedTaylorBackward_step hRH g hlt, hsucc, ih (by omega), ocaDir_succ]

/-! ### Closed-form geometric-series and quasi-Newton identities for `ocaDir` -/

/-- **Geometric-series closed form for `ocaDir`**: for all `R`, `H`, `g`, and `j`,
`ocaDir R H g j = (∑ s ∈ Finset.range (j + 1), ocaIterMatrix R H ^ s) *ᵥ ((R + H)⁻¹ *ᵥ g)`. -/
theorem ocaDir_eq_geom_sum {n : ℕ} (R H : Matrix (Fin n) (Fin n) ℝ)
    (g : Fin n → ℝ) (j : ℕ) :
    ocaDir R H g j =
      (∑ s ∈ Finset.range (j + 1), ocaIterMatrix R H ^ s) *ᵥ ((R + H)⁻¹ *ᵥ g) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      ocaDir R H g (j + 1)
        = (R + H)⁻¹ *ᵥ g + ocaIterMatrix R H *ᵥ ocaDir R H g j := by
          rw [ocaDir_succ, mulVec_add, mulVec_mulVec, ocaIterMatrix_def]
      _ = (1 + ocaIterMatrix R H * ∑ s ∈ Finset.range (j + 1), ocaIterMatrix R H ^ s) *ᵥ
            ((R + H)⁻¹ *ᵥ g) := by
          rw [ih, mulVec_mulVec, add_mulVec, one_mulVec]
      _ = (∑ s ∈ Finset.range (j + 2), ocaIterMatrix R H ^ s) *ᵥ ((R + H)⁻¹ *ᵥ g) := by
          congr 1
          rw [Finset.sum_range_succ' (fun s ↦ ocaIterMatrix R H ^ s) (j + 1),
            Matrix.mul_sum, pow_zero, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun s _ ↦ (pow_succ' _ s).symm

private lemma matrix_mul_pow_mul_self {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (s : ℕ) :
    (A * B) ^ s * A = A * (B * A) ^ s := by
  induction s with
  | zero => simp
  | succ s ih =>
    calc
      (A * B) ^ (s + 1) * A = (A * B) ^ s * (A * B) * A := by rw [pow_succ]
      _ = ((A * B) ^ s * A) * (B * A) := by simp only [Matrix.mul_assoc]
      _ = (A * (B * A) ^ s) * (B * A) := by rw [ih]
      _ = A * (B * A) ^ (s + 1) := by rw [Matrix.mul_assoc, ← pow_succ]

private lemma one_sub_mul_geom_sum_matrix {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    (1 - T) * (∑ s ∈ Finset.range (j + 1), T ^ s) = 1 - T ^ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, Matrix.mul_add, ih, Matrix.sub_mul, Matrix.one_mul, ← pow_succ']
    abel

private lemma geom_sum_mul_one_sub_matrix {n : ℕ} (T : Matrix (Fin n) (Fin n) ℝ) (j : ℕ) :
    (∑ s ∈ Finset.range (j + 1), T ^ s) * (1 - T) = 1 - T ^ (j + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, Matrix.add_mul, ih, Matrix.mul_sub, Matrix.mul_one, ← pow_succ]
    abel

/-- **Residual contraction identity for `ocaDir`**: whenever `IsUnit (R + H)`,
`H *ᵥ ocaDir R H g j = (1 - (R * (R + H)⁻¹) ^ (j + 1)) *ᵥ g`. -/
theorem mul_ocaDir_eq_one_sub_pow {n : ℕ} {R H : Matrix (Fin n) (Fin n) ℝ}
    (hRH : IsUnit (R + H)) (g : Fin n → ℝ) (j : ℕ) :
    H *ᵥ ocaDir R H g j = (1 - (R * (R + H)⁻¹) ^ (j + 1)) *ᵥ g := by
  have hdet : IsUnit (R + H).det := (R + H).isUnit_iff_isUnit_det.mp hRH
  have hHRH : H * (R + H)⁻¹ = 1 - R * (R + H)⁻¹ := by
    have hmul : R * (R + H)⁻¹ + H * (R + H)⁻¹ = 1 := by
      rw [← Matrix.add_mul, mul_nonsing_inv (R + H) hdet]
    exact eq_sub_of_add_eq' hmul
  rw [ocaDir_eq_geom_sum, mulVec_mulVec, mulVec_mulVec]
  congr 1
  rw [Matrix.mul_assoc, Finset.sum_mul, ocaIterMatrix_def]
  simp_rw [matrix_mul_pow_mul_self ((R + H)⁻¹) R]
  rw [← Matrix.mul_sum, ← Matrix.mul_assoc, hHRH, one_sub_mul_geom_sum_matrix]

/-- **Quasi-Newton geometric-series identity for `ocaDir`**: whenever `IsUnit (R + H)` and
`IsUnit H`, `ocaDir R H g j = (1 - ocaIterMatrix R H ^ (j + 1)) *ᵥ (H⁻¹ *ᵥ g)`. -/
theorem ocaDir_eq_one_sub_pow_mul_inv {n : ℕ} {R H : Matrix (Fin n) (Fin n) ℝ}
    (hRH : IsUnit (R + H)) (hH : IsUnit H) (g : Fin n → ℝ) (j : ℕ) :
    ocaDir R H g j = (1 - ocaIterMatrix R H ^ (j + 1)) *ᵥ (H⁻¹ *ᵥ g) := by
  have hdetRH : IsUnit (R + H).det := (R + H).isUnit_iff_isUnit_det.mp hRH
  have hdetH : IsUnit H.det := H.isUnit_iff_isUnit_det.mp hH
  have hone_sub : (1 - ocaIterMatrix R H) * H⁻¹ = (R + H)⁻¹ := by
    have hmul : ocaIterMatrix R H + (R + H)⁻¹ * H = 1 := by
      rw [ocaIterMatrix_def, ← Matrix.mul_add, nonsing_inv_mul (R + H) hdetRH]
    have hsub : 1 - ocaIterMatrix R H = (R + H)⁻¹ * H := (eq_sub_of_add_eq' hmul).symm
    rw [hsub, Matrix.mul_assoc, mul_nonsing_inv H hdetH, Matrix.mul_one]
  calc
    ocaDir R H g j
      = (∑ s ∈ Finset.range (j + 1), ocaIterMatrix R H ^ s) *ᵥ
          (((1 - ocaIterMatrix R H) * H⁻¹) *ᵥ g) := by
        rw [ocaDir_eq_geom_sum, hone_sub]
    _ = (((∑ s ∈ Finset.range (j + 1), ocaIterMatrix R H ^ s) *
          (1 - ocaIterMatrix R H)) * H⁻¹) *ᵥ g := by
        rw [mulVec_mulVec, Matrix.mul_assoc]
    _ = (1 - ocaIterMatrix R H ^ (j + 1)) *ᵥ (H⁻¹ *ᵥ g) := by
        rw [geom_sum_mul_one_sub_matrix, mulVec_mulVec]

/-! ### Discrepancy counterexamples for literal terminal and summation formulas -/

/-- One-dimensional smooth strongly convex counterexample `f(x) = (1 / 2) * (x 0) ^ 2 + 1` at its
global minimizer `x = 0` with Hessian `H = 1` and weight `R = 1`: replacing `∇f(0)` by the scalar
value `f(0) = 1` in `(R + H)⁻¹ f(0)` yields `1 / 2`, whereas `ocaDir 1 1 (∇f(0)).ofLp 0 = 0`. -/
theorem literal_eq18_scalar_value_counterexample :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ (1 / 2 : ℝ) * (x 0) ^ 2 + 1
    let R : Matrix (Fin 1) (Fin 1) ℝ := 1
    let H : Matrix (Fin 1) (Fin 1) ℝ := 1
    ContDiff ℝ (⊤ : ℕ∞) f ∧
      (∀ x, f 0 ≤ f x) ∧
      R.PosDef ∧ H.PosDef ∧
      (((R + H)⁻¹ *ᵥ fun _ : Fin 1 ↦ f 0) 0 = (1 / 2 : ℝ)) ∧
      ocaDir R H (gradient f 0).ofLp 0 0 = 0 ∧
      ((R + H)⁻¹ *ᵥ fun _ : Fin 1 ↦ f 0) ≠ ocaDir R H (gradient f 0).ofLp 0 := by
  intro f R H
  let L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := EuclideanSpace.proj 0
  have hf_smooth : ContDiff ℝ (⊤ : ℕ∞) f :=
    (contDiff_const.mul (L.contDiff.pow 2)).add contDiff_const
  have hf_min : ∀ x, f 0 ≤ f x := fun x ↦ by
    dsimp only [f]
    have h0 : ((0 : EuclideanSpace ℝ (Fin 1)) 0) = 0 := rfl
    rw [h0]
    nlinarith [sq_nonneg (x 0)]
  have hgrad0 : gradient f 0 = 0 := by
    have hloc : IsLocalMin f 0 := (isMinOn_univ_iff.mpr hf_min).isLocalMin Filter.univ_mem
    rw [gradient, hloc.fderiv_eq_zero, map_zero]
  have hRH_inv : (R + H)⁻¹ = (1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i; fin_cases j
    simp [R, H]
    norm_num
  have hscalar : ((R + H)⁻¹ *ᵥ fun _ : Fin 1 ↦ f 0) 0 = (1 / 2 : ℝ) := by
    have hf0 : f 0 = 1 := by
      dsimp only [f]
      have h0 : ((0 : EuclideanSpace ℝ (Fin 1)) 0) = 0 := rfl
      rw [h0]
      norm_num
    rw [hRH_inv, hf0]
    simp [smul_mulVec, one_mulVec]
  have hoca0 : ocaDir R H (gradient f 0).ofLp 0 0 = 0 := by
    rw [hgrad0, WithLp.ofLp_zero, ocaDir_zero_grad]
    rfl
  have hne : ((R + H)⁻¹ *ᵥ fun _ : Fin 1 ↦ f 0) ≠ ocaDir R H (gradient f 0).ofLp 0 := by
    intro heq
    have h := congr_fun heq 0
    rw [hscalar, hoca0] at h
    norm_num at h
  exact ⟨hf_smooth, hf_min, PosDef.one, PosDef.one, hscalar, hoca0, hne⟩

/-- For `N = 2`, `k = 0`, `l = 1` on `Fin 1` with positive scalar matrices `R = r • 1` (`0 < r`),
`H = h • 1` (`0 < h`), and nonzero gradient `g ≠ 0`:
1. `repairedTaylorBackward R H g 2 1` (summing over `i ∈ Ioc 1 2 = {2}`) equals `ocaDir R H g 1`;
2. Summing from `i = k + 1 = 1` (`i ∈ Ioc 0 2 = {1, 2}`) fails for `d_i = ocaDir R H g (2 - i)` and
   its unique implicit linear solution `d₁_lit` also satisfies `d₁_lit ≠ ocaDir R H g 1`. -/
theorem literal_eq19_lower_limit_counterexample {r h : ℝ} (hr : 0 < r) (hh : 0 < h)
    {g : Fin 1 → ℝ} (hg : g ≠ 0) :
    let R : Matrix (Fin 1) (Fin 1) ℝ := r • 1
    let H : Matrix (Fin 1) (Fin 1) ℝ := h • 1
    R.PosDef ∧ H.PosDef ∧
      repairedTaylorBackward R H g 2 1 = ocaDir R H g 1 ∧
      ocaDir R H g 1 ≠
        (R + H)⁻¹ *ᵥ (g + ∑ i ∈ Finset.Ioc 0 2, (g - H *ᵥ ocaDir R H g (2 - i))) ∧
      ∃! d₁ : Fin 1 → ℝ,
        d₁ = (R + H)⁻¹ *ᵥ
          (g + ((g - H *ᵥ d₁) + (g - H *ᵥ ocaDir R H g 0))) ∧
        d₁ ≠ ocaDir R H g 1 := by
  intro R H
  have hR_pd : R.PosDef := (PosDef.one (n := Fin 1) (R := ℝ)).smul hr
  have hH_pd : H.PosDef := (PosDef.one (n := Fin 1) (R := ℝ)).smul hh
  have hRH_pd : (R + H).PosDef := hR_pd.add hH_pd
  have hRH_unit : IsUnit (R + H) := hRH_pd.isUnit
  have hdetRH : IsUnit (R + H).det := (R + H).isUnit_iff_isUnit_det.mp hRH_unit
  have hrep : repairedTaylorBackward R H g 2 1 = ocaDir R H g 1 :=
    repairedTaylorBackward_sub_eq_ocaDir hRH_unit g (N := 2) (j := 1) (by decide)
  have hg0 : g 0 ≠ 0 := fun hz ↦ hg (funext fun i ↦ by fin_cases i; exact hz)
  have hRH_inv : (R + H)⁻¹ = (r + h)⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i; fin_cases j
    simp only [R, H, Matrix.add_mul, smul_mul_smul_comm, Matrix.add_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    have hrh_ne : r + h ≠ 0 := by linarith
    field_simp [hrh_ne]
  have hres_ne : g - H *ᵥ ocaDir R H g 1 ≠ 0 := by
    intro hzero
    have h1 : H *ᵥ ocaDir R H g 1 = g := (sub_eq_zero.mp hzero).symm
    rw [mul_ocaDir_eq_one_sub_pow hRH_unit g 1] at h1
    have h0 := congr_fun h1 0
    have hmat : ((1 - (R * (R + H)⁻¹) ^ 2) *ᵥ g) 0 =
        (1 - (r * (r + h)⁻¹) ^ 2) * g 0 := by
      rw [hRH_inv]
      simp only [R, sq, sub_mulVec, one_mulVec, smul_mulVec, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.one_mul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hmat] at h0
    have hrh_pos : 0 < r + h := by linarith
    have hsq_pos : 0 < (r * (r + h)⁻¹) ^ 2 := sq_pos_of_pos (mul_pos hr (inv_pos.mpr hrh_pos))
    have hprod_zero : (r * (r + h)⁻¹) ^ 2 * g 0 = 0 := by linarith
    exact (mul_ne_zero hsq_pos.ne' hg0) hprod_zero
  have hIoc02 : Finset.Ioc 0 2 = ({1, 2} : Finset ℕ) := by decide
  have hIoc12 : Finset.Ioc 1 2 = ({2} : Finset ℕ) := by decide
  have hne_eval : ocaDir R H g 1 ≠
      (R + H)⁻¹ *ᵥ (g + ∑ i ∈ Finset.Ioc 0 2, (g - H *ᵥ ocaDir R H g (2 - i))) := by
    intro heq
    have hmul := congr_arg ((R + H) *ᵥ ·) heq
    rw [mulVec_mulVec, mul_nonsing_inv (R + H) hdetRH, one_mulVec] at hmul
    have hrep_eq := repairedTaylorBackward_of_lt R H g (N := 2) (l := 1) (by decide)
    rw [hrep, hIoc12, Finset.sum_singleton, repairedTaylorBackward_self,
      show (R + H)⁻¹ *ᵥ g = ocaDir R H g 0 from rfl] at hrep_eq
    have hmul_rep := congr_arg ((R + H) *ᵥ ·) hrep_eq
    rw [mulVec_mulVec, mul_nonsing_inv (R + H) hdetRH, one_mulVec] at hmul_rep
    rw [hIoc02, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)] at hmul
    change (R + H) *ᵥ ocaDir R H g 1 =
      g + ((g - H *ᵥ ocaDir R H g 1) + (g - H *ᵥ ocaDir R H g 0)) at hmul
    have hextra : g - H *ᵥ ocaDir R H g 1 = 0 := by
      ext idx
      have h1 := congr_fun hmul idx
      have h2 := congr_fun hmul_rep idx
      simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at h1 h2 ⊢
      linarith
    exact hres_ne hextra
  let M2 : Matrix (Fin 1) (Fin 1) ℝ := R + (2 : ℝ) • H
  have hM2_pd : M2.PosDef := hR_pd.add (hH_pd.smul (by norm_num : (0 : ℝ) < 2))
  have hdetM2 : IsUnit M2.det := M2.isUnit_iff_isUnit_det.mp hM2_pd.isUnit
  let rhs : Fin 1 → ℝ := g + (g + (g - H *ᵥ ocaDir R H g 0))
  let d₁_lit : Fin 1 → ℝ := M2⁻¹ *ᵥ rhs
  have himp_iff : ∀ d₁ : Fin 1 → ℝ,
      d₁ = (R + H)⁻¹ *ᵥ (g + ((g - H *ᵥ d₁) + (g - H *ᵥ ocaDir R H g 0))) ↔ d₁ = d₁_lit := by
    intro d₁
    refine ⟨fun hd₁ ↦ ?_, fun hd₁ ↦ ?_⟩
    · have hmul := congr_arg ((R + H) *ᵥ ·) hd₁
      rw [mulVec_mulVec, mul_nonsing_inv (R + H) hdetRH, one_mulVec] at hmul
      have hM2_eq : M2 *ᵥ d₁ = rhs := by
        ext idx
        have h1 := congr_fun hmul idx
        simp only [M2, rhs, add_mulVec, smul_mulVec, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul] at h1 ⊢
        linarith
      calc
        d₁ = (M2⁻¹ * M2) *ᵥ d₁ := by rw [nonsing_inv_mul M2 hdetM2, one_mulVec]
        _ = M2⁻¹ *ᵥ (M2 *ᵥ d₁) := (mulVec_mulVec _ _ _).symm
        _ = d₁_lit := by rw [hM2_eq]
    · subst hd₁
      have hM2_eq : M2 *ᵥ d₁_lit = rhs := by
        dsimp only [d₁_lit]
        rw [mulVec_mulVec, mul_nonsing_inv M2 hdetM2, one_mulVec]
      have hRH_eq : (R + H) *ᵥ d₁_lit =
          g + ((g - H *ᵥ d₁_lit) + (g - H *ᵥ ocaDir R H g 0)) := by
        ext idx
        have h1 := congr_fun hM2_eq idx
        simp only [M2, rhs, add_mulVec, smul_mulVec, Pi.add_apply, Pi.sub_apply,
          Pi.smul_apply, smul_eq_mul] at h1 ⊢
        linarith
      calc
        d₁_lit = ((R + H)⁻¹ * (R + H)) *ᵥ d₁_lit := by
          rw [nonsing_inv_mul (R + H) hdetRH, one_mulVec]
        _ = (R + H)⁻¹ *ᵥ ((R + H) *ᵥ d₁_lit) := (mulVec_mulVec _ _ _).symm
        _ = (R + H)⁻¹ *ᵥ (g + ((g - H *ᵥ d₁_lit) + (g - H *ᵥ ocaDir R H g 0))) := by
          rw [hRH_eq]
  have hd₁_lit_ne : d₁_lit ≠ ocaDir R H g 1 := by
    intro heq
    have himp := (himp_iff (ocaDir R H g 1)).mpr heq.symm
    apply hne_eval
    rw [hIoc02, Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]
    exact himp
  refine ⟨hR_pd, hH_pd, hrep, hne_eval, d₁_lit, ⟨(himp_iff d₁_lit).mpr rfl, hd₁_lit_ne⟩, ?_⟩
  rintro d₁ ⟨hd₁, _⟩
  exact (himp_iff d₁).mp hd₁

end OCADirection

end Papers.arxiv_2411_06343
