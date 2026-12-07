module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Navid Noroozi, "Distributed Multi-Step Model Predictive Control for Consensus",
arXiv:2602.14714 (v1), https://arxiv.org/abs/2602.14714. Original paper copyright (c) 2026 Navid
Noroozi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Probability.SelfNormalized.RidgeEllipsoid
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2602_14714.Preliminaries
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Multi-Step Model Predictive Control Formulation and Impossibility of RI Strictness

This module formalizes the nonlinear discrete-time multi-agent dynamics, finite-step feedback
control laws, local multi-step optimal control problem (OCP), one-step convex-hull monotonicity,
and the unit-square impossibility counterexample for *Distributed Multi-Step Model Predictive
Control for Consensus* (Navid Noroozi, `arXiv:2602.14714`):

1. **Multi-agent dynamics and $\mathcal{K}$-boundedness**: `extendControl`, `agentRollout`,
   `IsKBounded`, and the single-integrator witness `isKBounded_add_linear`.
2. **Admissible finite-step feedback control laws and finite-step CLF decay**:
   `IsAdmissibleFiniteStepControlLaw`, `closedLoopOuter`, `TracksBarycenterAsymptotically`,
   `TracksBarycenterInnerTime`, repaired one-outer-step decay theorems, and formal counterexamples
   documenting the barycenter quantifier and time-index discrepancies.
3. **Local multi-step OCP, terminal sets, and hull monotonicity**: `ocpCost` (using canonical
   `Matrix.quadNormSq` from `PaperLib.Probability.SelfNormalized.RidgeEllipsoid`),
   `IsOCPFeasible`, `feasibleTerminalSet`, `IsOCPPrimaryOptimal`, `primaryOptimalTerminalSet`,
   `IsDMPCFeasibleTrajectory`, and one-step monotonicity of `globalHull` and `disagreementDiam`.
4. **Impossibility of concluding RI strictness from the local OCP**: explicit four-agent
   unit-square counterexample in $\mathbb{R}^2$ under the complete jointly connected graph
   `(⊤ : SimpleGraph (Fin 4)).toDigraph`.

## Main declarations

- `Dynamics.extendControl`, `Dynamics.agentRollout`, `Dynamics.agentRollout_congr`,
  `Dynamics.IsKBounded`, `Dynamics.isKBounded_add_linear`.
- `Dynamics.IsAdmissibleFiniteStepControlLaw`, `Dynamics.closedLoopOuter`,
  `Dynamics.closedLoopOuter_mem`, `Dynamics.TracksBarycenterAsymptotically`,
  `Dynamics.TracksBarycenterInnerTime`, `Dynamics.not_forall_timeVarying_barycenter_tracking`,
  `Dynamics.fsCLF_decay_outer_index`, `Dynamics.fsCLF_decay_inner_index`,
  `Dynamics.exists_counterexample_prop_fsCLF`.
- `Dynamics.continuous_quadNormSq`, `Dynamics.quadNormSq_eq_zero_iff_of_posDef`,
  `Dynamics.ocpCost`, `Dynamics.IsOCPFeasible`, `Dynamics.isOCPFeasible_of_afcl`,
  `Dynamics.feasibleTerminalSet`, `Dynamics.feasibleTerminalSet_subset_hull`,
  `Dynamics.IsOCPPrimaryOptimal`, `Dynamics.primaryOptimalTerminalSet`,
  `Dynamics.primaryOptimalTerminalSet_subset_feasibleTerminalSet`,
  `Dynamics.IsDMPCFeasibleTrajectory`, `Dynamics.globalHull_subset_of_forall_mem_localHull`,
  `Dynamics.disagreementDiam_le_of_forall_mem_localHull`,
  `Dynamics.disagreementDiam_antitone_of_isDMPCFeasibleTrajectory`.
- `Dynamics.impossibilityInitState`, `Dynamics.impossibilityInputSet`,
  `Dynamics.impossibilityAlpha`, `Dynamics.localHull_impossibilityInitState`,
  `Dynamics.localBarycenter_impossibilityInitState`,
  `Dynamics.impossibilityTerminal_notMem_intrinsicInterior`,
  `Dynamics.impossibilityTerminal_mem_intrinsicFrontier`,
  `Dynamics.impossibilityStep0_isOCPFeasible`, `Dynamics.impossibility_ri_strictness_from_ocp`.

## Source correspondence

- Section 3: `Dynamics.agentRollout`,
  `Dynamics.IsKBounded`, `Dynamics.isKBounded_add_linear`.
- Section 3.2:
  `Dynamics.IsAdmissibleFiniteStepControlLaw`, `Dynamics.closedLoopOuter`,
  `Dynamics.TracksBarycenterAsymptotically`, `Dynamics.TracksBarycenterInnerTime`,
  `Dynamics.fsCLF_decay_outer_index`, `Dynamics.fsCLF_decay_inner_index`,
  `Dynamics.exists_counterexample_prop_fsCLF`.
- Section 5: `Matrix.quadNormSq`, `Dynamics.ocpCost`, `Dynamics.IsOCPFeasible`,
  `Dynamics.IsOCPPrimaryOptimal`, `Dynamics.IsDMPCFeasibleTrajectory`,
  `Dynamics.globalHull_subset_of_forall_mem_localHull`,
  `Dynamics.disagreementDiam_le_of_forall_mem_localHull`,
  `Dynamics.disagreementDiam_antitone_of_isDMPCFeasibleTrajectory`.
- Section 6: `Dynamics.impossibilityInitState`,
  `Dynamics.impossibility_ri_strictness_from_ocp`.
- Section 7: `Dynamics.feasibleTerminalSet`,
  `Dynamics.primaryOptimalTerminalSet`.

## Formalization notes

1. **Barycenter quantifier in `\label{def:barycenter-tracking}`**:
   Quantifying `‖x_i(jM) - \bar z_i(j)‖ ≤ β_i(‖x_i(0) - \bar z_i(0)‖, j)` over all arbitrary
   time-varying sequences `j ↦ \bar z_i(j) ∈ \bar Z_i` is unsatisfiable whenever `X_i ∩ \bar Z_i`
   contains a point distinct from some point of `\bar Z_i`
   (`Dynamics.not_forall_timeVarying_barycenter_tracking`), because `x_i(M)` depends only on
   `(x_i(0), \bar z_i(0))` and not on `\bar z_i(1)`. Holding the setpoint constant (`c ∈ \bar Z_i`)
   is well-posed and still implies one-outer-step decay along arbitrary time-varying barycenters.
2. **Time-index scaling in `\label{prop:fsCLF}` (`\label{eq:asymp-estimate}` vs
   `\label{eq:M-decay}`)**: Because `\label{eq:asymp-estimate}` evaluates `β` at the outer index
   `j` rather than the inner time `jM`, one outer step (`j = 1`) yields `β(·, 1)`
   (`Dynamics.fsCLF_decay_outer_index`), not `β(·, M)`. For `M ≥ 2`, `β(r, M) < r` does not imply
   `\label{eq:M-decay}` with `α(·) = β(·, M)` (`Dynamics.exists_counterexample_prop_fsCLF`).
   Indexing `β` by the inner time `jM` (`Dynamics.TracksBarycenterInnerTime`) recovers
   `\label{eq:M-decay}` verbatim (`Dynamics.fsCLF_decay_inner_index`).
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2602_14714

namespace Dynamics

/-! ## 1. Discrete-Time Multi-Agent Dynamics and $\mathcal{K}$-Boundedness -/

section AgentDynamics

variable {d m M : ℕ}

/-- Extends a finite-horizon input sequence `u : Fin M → ℝᵐ` by zero beyond step `M - 1`. -/
def extendControl (u : Fin M → EuclideanSpace ℝ (Fin m)) (k : ℕ) : EuclideanSpace ℝ (Fin m) :=
  if h : k < M then u ⟨k, h⟩ else 0
theorem extendControl_def (u : Fin M → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    extendControl u k = if h : k < M then u ⟨k, h⟩ else 0 := rfl
@[simp] theorem extendControl_of_lt (u : Fin M → EuclideanSpace ℝ (Fin m)) {k : ℕ}
    (hk : k < M) : extendControl u k = u ⟨k, hk⟩ := by simp [extendControl, hk]
theorem extendControl_of_ge (u : Fin M → EuclideanSpace ℝ (Fin m)) {k : ℕ}
    (hk : M ≤ k) : extendControl u k = 0 := by simp [extendControl, not_lt.2 hk]

/-- The open-loop state rollout of a discrete-time agent `x(k + 1) = g(x(k), u(k))` initialized
at `x₀` under input sequence `u`. -/
def agentRollout
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | k + 1 => g (agentRollout g x₀ u k) (u k)
theorem agentRollout_def
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    agentRollout g x₀ u 0 = x₀ ∧
      ∀ k, agentRollout g x₀ u (k + 1) = g (agentRollout g x₀ u k) (u k) := ⟨rfl, fun _ ↦ rfl⟩
@[simp] theorem agentRollout_zero
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (u : ℕ → EuclideanSpace ℝ (Fin m)) :
    agentRollout g x₀ u 0 = x₀ := rfl
@[simp] theorem agentRollout_succ
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    agentRollout g x₀ u (k + 1) = g (agentRollout g x₀ u k) (u k) := rfl

/-- Two input sequences agreeing strictly before step `k` produce the same rollout state at step
`k`. -/
theorem agentRollout_congr
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin d)) {u v : ℕ → EuclideanSpace ℝ (Fin m)} {k : ℕ}
    (h : ∀ t < k, u t = v t) : agentRollout g x₀ u k = agentRollout g x₀ v k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [agentRollout_succ]
    rw [ih (fun t ht ↦ h t (Nat.lt_succ_of_lt ht)), h k (Nat.lt_succ_self k)]

/-- Rollout of the single-integrator dynamics `g x u = x + u` under a constant input `c`. -/
theorem agentRollout_add_const (x₀ c : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    agentRollout (fun x u ↦ x + u) x₀ (fun _ ↦ c) k = x₀ + (k : ℝ) • c := by
  induction k with
  | zero => simp
  | succ k ih => simp only [agentRollout_succ, ih, Nat.cast_succ, add_smul, one_smul, add_assoc]

/-- The dynamics map `g : ℝᵈ × ℝᵐ → ℝᵈ` is $\mathcal{K}$-bounded on `(X, U)` if it is continuous,
locally Lipschitz on `ℝᵈ × ℝᵐ`, and satisfies `‖g x u‖ ≤ κ₁ ‖x‖ + κ₂ ‖u‖` on `X × U` for some
class $\mathcal{K}_\infty$ functions `κ₁, κ₂`. -/
def IsKBounded
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (X : Set (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin m))) : Prop :=
  Continuous (Function.uncurry g) ∧
    (∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m),
      ∃ K, ∃ s ∈ 𝓝 p, LipschitzOnWith K (Function.uncurry g) s) ∧
    ∃ κ₁ κ₂, ODE.IsClassKInf κ₁ ∧ ODE.IsClassKInf κ₂ ∧
      ∀ x ∈ X, ∀ u ∈ U, ‖g x u‖ ≤ κ₁ ‖x‖ + κ₂ ‖u‖
theorem isKBounded_def
    (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
    (X : Set (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin m))) :
    IsKBounded g X U =
      (Continuous (Function.uncurry g) ∧
        (∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m),
          ∃ K, ∃ s ∈ 𝓝 p, LipschitzOnWith K (Function.uncurry g) s) ∧
        ∃ κ₁ κ₂, ODE.IsClassKInf κ₁ ∧ ODE.IsClassKInf κ₂ ∧
          ∀ x ∈ X, ∀ u ∈ U, ‖g x u‖ ≤ κ₁ ‖x‖ + κ₂ ‖u‖) := rfl
@[simp] theorem isKBounded_iff
    {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
    {X : Set (EuclideanSpace ℝ (Fin d))} {U : Set (EuclideanSpace ℝ (Fin m))} :
    IsKBounded g X U ↔
      Continuous (Function.uncurry g) ∧
        (∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin m),
          ∃ K, ∃ s ∈ 𝓝 p, LipschitzOnWith K (Function.uncurry g) s) ∧
        ∃ κ₁ κ₂, ODE.IsClassKInf κ₁ ∧ ODE.IsClassKInf κ₂ ∧
          ∀ x ∈ X, ∀ u ∈ U, ‖g x u‖ ≤ κ₁ ‖x‖ + κ₂ ‖u‖ := Iff.rfl

/-- The single-integrator dynamics `(x, u) ↦ x + u` is $\mathcal{K}$-bounded on arbitrary
constraint sets `(X, U)`. -/
theorem isKBounded_add_linear (X U : Set (EuclideanSpace ℝ (Fin d))) :
    IsKBounded (fun x u : EuclideanSpace ℝ (Fin d) ↦ x + u) X U := by
  have hlip : LipschitzWith 2 (Function.uncurry (fun x u : EuclideanSpace ℝ (Fin d) ↦ x + u)) := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    have h1 : dist a.1 b.1 ≤ dist a b := le_max_left _ _
    have h2 : dist a.2 b.2 ≤ dist a b := le_max_right _ _
    have hadd : dist (a.1 + a.2) (b.1 + b.2) ≤ dist a.1 b.1 + dist a.2 b.2 :=
      dist_add_add_le a.1 a.2 b.1 b.2
    change dist (a.1 + a.2) (b.1 + b.2) ≤ (2 : ℝ) * dist a b
    linarith
  exact ⟨continuous_add, fun _ ↦ ⟨2, univ, Filter.univ_mem, hlip.lipschitzOnWith⟩,
    fun r ↦ 1 * r, fun r ↦ 1 * r, ODE.isClassKInf_mul_left zero_lt_one,
    ODE.isClassKInf_mul_left zero_lt_one,
    fun x _ u _ ↦ by simpa only [one_mul] using norm_add_le x u⟩

end AgentDynamics

/-! ## 2. Admissible Finite-Step Feedback Control Laws and Finite-Step CLF Decay -/

section FiniteStepCLF

variable {d m : ℕ}
  (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
  (X Zbar : Set (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin m))) (M : ℕ)
  (q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin M → EuclideanSpace ℝ (Fin m))

/-- A map `q : ℝᵈ → ℝᵈ → Fin M → ℝᵐ` is an admissible finite-step feedback control law if for
every `x ∈ X` and `zbar ∈ Zbar`, the `M`-step input sequence `q x zbar` stays in `U` and keeps
the resulting open-loop states at steps `1, ..., M` in `X`. -/
def IsAdmissibleFiniteStepControlLaw : Prop :=
  ∀ x ∈ X, ∀ zbar ∈ Zbar, (∀ k : Fin M, q x zbar k ∈ U) ∧
    ∀ k : Fin M, agentRollout g x (extendControl (q x zbar)) (k.val + 1) ∈ X
theorem isAdmissibleFiniteStepControlLaw_def :
    IsAdmissibleFiniteStepControlLaw g X Zbar U M q =
      (∀ x ∈ X, ∀ zbar ∈ Zbar, (∀ k : Fin M, q x zbar k ∈ U) ∧
        ∀ k : Fin M, agentRollout g x (extendControl (q x zbar)) (k.val + 1) ∈ X) := rfl

/-- The outer-sampled closed-loop trajectory `j ↦ x(jM)` obtained by repeatedly applying the
`M`-step feedback law `q` against the barycenter sequence `zbar`. -/
def closedLoopOuter (x₀ : EuclideanSpace ℝ (Fin d))
    (zbar : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | j + 1 => agentRollout g (closedLoopOuter x₀ zbar j)
      (extendControl (q (closedLoopOuter x₀ zbar j) (zbar j))) M
theorem closedLoopOuter_def (x₀ : EuclideanSpace ℝ (Fin d))
    (zbar : ℕ → EuclideanSpace ℝ (Fin d)) :
    closedLoopOuter g M q x₀ zbar 0 = x₀ ∧
      ∀ j, closedLoopOuter g M q x₀ zbar (j + 1) =
        agentRollout g (closedLoopOuter g M q x₀ zbar j)
          (extendControl (q (closedLoopOuter g M q x₀ zbar j) (zbar j))) M := ⟨rfl, fun _ ↦ rfl⟩
@[simp] theorem closedLoopOuter_zero (x₀ : EuclideanSpace ℝ (Fin d))
    (zbar : ℕ → EuclideanSpace ℝ (Fin d)) : closedLoopOuter g M q x₀ zbar 0 = x₀ := rfl
@[simp] theorem closedLoopOuter_succ (x₀ : EuclideanSpace ℝ (Fin d))
    (zbar : ℕ → EuclideanSpace ℝ (Fin d)) (j : ℕ) :
    closedLoopOuter g M q x₀ zbar (j + 1) =
      agentRollout g (closedLoopOuter g M q x₀ zbar j)
        (extendControl (q (closedLoopOuter g M q x₀ zbar j) (zbar j))) M := rfl

/-- Asymptotic barycenter tracking with outer-step index `j`: `q` is an admissible finite-step
feedback control law and for every `x₀ ∈ X` and constant setpoint `c ∈ Zbar`, the outer-sampled
error satisfies `‖x(jM) - c‖ ≤ β ‖x₀ - c‖ j` for a class $\mathcal{KL}$ function `β`. -/
def TracksBarycenterAsymptotically (β : ℝ → ℝ → ℝ) : Prop :=
  IsAdmissibleFiniteStepControlLaw g X Zbar U M q ∧ IsClassKL β ∧
    ∀ x₀ ∈ X, ∀ c ∈ Zbar, ∀ j : ℕ, ‖closedLoopOuter g M q x₀ (fun _ ↦ c) j - c‖ ≤ β ‖x₀ - c‖ j
theorem tracksBarycenterAsymptotically_def (β : ℝ → ℝ → ℝ) :
    TracksBarycenterAsymptotically g X Zbar U M q β =
      (IsAdmissibleFiniteStepControlLaw g X Zbar U M q ∧ IsClassKL β ∧
        ∀ x₀ ∈ X, ∀ c ∈ Zbar, ∀ j : ℕ,
          ‖closedLoopOuter g M q x₀ (fun _ ↦ c) j - c‖ ≤ β ‖x₀ - c‖ j) := rfl

/-- Asymptotic barycenter tracking with inner-time index `jM`: `q` is an admissible finite-step
feedback control law and for every `x₀ ∈ X` and constant setpoint `c ∈ Zbar`, the outer-sampled
error satisfies `‖x(jM) - c‖ ≤ β ‖x₀ - c‖ (j * M)` for a class $\mathcal{KL}$ function `β`. -/
def TracksBarycenterInnerTime (β : ℝ → ℝ → ℝ) : Prop :=
  IsAdmissibleFiniteStepControlLaw g X Zbar U M q ∧ IsClassKL β ∧
    ∀ x₀ ∈ X, ∀ c ∈ Zbar, ∀ j : ℕ,
      ‖closedLoopOuter g M q x₀ (fun _ ↦ c) j - c‖ ≤ β ‖x₀ - c‖ ((j * M : ℕ) : ℝ)
theorem tracksBarycenterInnerTime_def (β : ℝ → ℝ → ℝ) :
    TracksBarycenterInnerTime g X Zbar U M q β =
      (IsAdmissibleFiniteStepControlLaw g X Zbar U M q ∧ IsClassKL β ∧
        ∀ x₀ ∈ X, ∀ c ∈ Zbar, ∀ j : ℕ,
          ‖closedLoopOuter g M q x₀ (fun _ ↦ c) j - c‖ ≤ β ‖x₀ - c‖ ((j * M : ℕ) : ℝ)) := rfl

end FiniteStepCLF

section FiniteStepCLFLemmas

variable {d m : ℕ}
  {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
  {X Zbar : Set (EuclideanSpace ℝ (Fin d))} {U : Set (EuclideanSpace ℝ (Fin m))} {M : ℕ}
  {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin M → EuclideanSpace ℝ (Fin m)}
  {β : ℝ → ℝ → ℝ}

@[simp] theorem isAdmissibleFiniteStepControlLaw_iff :
    IsAdmissibleFiniteStepControlLaw g X Zbar U M q ↔
      ∀ x ∈ X, ∀ zbar ∈ Zbar, (∀ k : Fin M, q x zbar k ∈ U) ∧
        ∀ k : Fin M, agentRollout g x (extendControl (q x zbar)) (k.val + 1) ∈ X := Iff.rfl
@[simp] theorem tracksBarycenterAsymptotically_iff :
    TracksBarycenterAsymptotically g X Zbar U M q β ↔
      IsAdmissibleFiniteStepControlLaw g X Zbar U M q ∧ IsClassKL β ∧
        ∀ x₀ ∈ X, ∀ c ∈ Zbar, ∀ j : ℕ,
          ‖closedLoopOuter g M q x₀ (fun _ ↦ c) j - c‖ ≤ β ‖x₀ - c‖ j := Iff.rfl
@[simp] theorem tracksBarycenterInnerTime_iff :
    TracksBarycenterInnerTime g X Zbar U M q β ↔
      IsAdmissibleFiniteStepControlLaw g X Zbar U M q ∧ IsClassKL β ∧
        ∀ x₀ ∈ X, ∀ c ∈ Zbar, ∀ j : ℕ,
          ‖closedLoopOuter g M q x₀ (fun _ ↦ c) j - c‖ ≤ β ‖x₀ - c‖ ((j * M : ℕ) : ℝ) := Iff.rfl

/-- Under an admissible finite-step feedback control law, the outer-sampled closed-loop trajectory
remains in `X` for every outer time `j`. -/
theorem closedLoopOuter_mem (hq : IsAdmissibleFiniteStepControlLaw g X Zbar U M q)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X)
    {zbar : ℕ → EuclideanSpace ℝ (Fin d)} (hzbar : ∀ j, zbar j ∈ Zbar) (j : ℕ) :
    closedLoopOuter g M q x₀ zbar j ∈ X := by
  induction j with
  | zero => exact hx₀
  | succ j ih =>
    cases M with
    | zero => simpa only [closedLoopOuter_succ, agentRollout_zero] using ih
    | succ M' => exact (hq _ ih (zbar j) (hzbar j)).2 ⟨M', Nat.lt_succ_self M'⟩

/-- Quantifying the asymptotic tracking bound `‖x(jM) - zbar j‖ ≤ β ‖x₀ - zbar 0‖ j` over all
arbitrary time-varying sequences `zbar : ℕ → ℝᵈ` in `Zbar` is impossible whenever `X ∩ Zbar`
contains a point `a` distinct from some `b ∈ Zbar`, because `x(M)` depends only on `(x₀, zbar 0)`
and not on `zbar 1`. -/
theorem not_forall_timeVarying_barycenter_tracking (hβ : IsClassKL β)
    {a b : EuclideanSpace ℝ (Fin d)} (haX : a ∈ X) (haZ : a ∈ Zbar) (hbZ : b ∈ Zbar)
    (hab : a ≠ b) :
    ¬ ∀ x₀ ∈ X, ∀ zbar : ℕ → EuclideanSpace ℝ (Fin d), (∀ j, zbar j ∈ Zbar) →
        ∀ j : ℕ, ‖closedLoopOuter g M q x₀ zbar j - zbar j‖ ≤ β ‖x₀ - zbar 0‖ j := by
  intro hall
  let zbar₁ : ℕ → EuclideanSpace ℝ (Fin d) := fun _ ↦ a
  let zbar₂ : ℕ → EuclideanSpace ℝ (Fin d) := fun j ↦ if j = 0 then a else b
  have hz₂ : ∀ j, zbar₂ j ∈ Zbar := fun j ↦ by
    dsimp only [zbar₂]; split_ifs <;> [exact haZ; exact hbZ]
  have h1 := hall a haX zbar₁ (fun _ ↦ haZ) 1
  have h2 := hall a haX zbar₂ hz₂ 1
  have hβ0 : β 0 1 = 0 := hβ.map_zero zero_le_one
  have ha_eq : agentRollout g a (extendControl (q a a)) M = a := by
    simp only [zbar₁, closedLoopOuter_succ, closedLoopOuter_zero, sub_self, norm_zero,
      Nat.cast_one, hβ0] at h1
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h1)
  have hb_eq : agentRollout g a (extendControl (q a a)) M = b := by
    simp only [zbar₂, closedLoopOuter_succ, closedLoopOuter_zero, ↓reduceIte, one_ne_zero,
      sub_self, norm_zero, Nat.cast_one, hβ0] at h2
    exact sub_eq_zero.1 (norm_le_zero_iff.1 h2)
  exact hab (ha_eq.symm.trans hb_eq)

/-- Repaired finite-step CLF decay under outer-step indexing: for any (possibly time-varying)
barycenter sequence `zbar` in `Zbar` and any outer time `j`, one outer step reduces the distance
to `zbar j` by `β(·, 1)`. -/
theorem fsCLF_decay_outer_index (htrack : TracksBarycenterAsymptotically g X Zbar U M q β)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X)
    {zbar : ℕ → EuclideanSpace ℝ (Fin d)} (hzbar : ∀ j, zbar j ∈ Zbar) (j : ℕ) :
    ‖closedLoopOuter g M q x₀ zbar (j + 1) - zbar j‖ ≤
      β ‖closedLoopOuter g M q x₀ zbar j - zbar j‖ 1 := by
  have hx_j := closedLoopOuter_mem htrack.1 hx₀ hzbar j
  simpa only [closedLoopOuter_succ, closedLoopOuter_zero, Nat.cast_one] using
    htrack.2.2 (closedLoopOuter g M q x₀ zbar j) hx_j (zbar j) (hzbar j) 1

/-- Repaired finite-step CLF decay under inner-time indexing `jM`: for any (possibly time-varying)
barycenter sequence `zbar` in `Zbar` and any outer time `j`, one outer step satisfies the decay
bound with `α(·) = β(·, M)`. -/
theorem fsCLF_decay_inner_index (htrack : TracksBarycenterInnerTime g X Zbar U M q β)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ X)
    {zbar : ℕ → EuclideanSpace ℝ (Fin d)} (hzbar : ∀ j, zbar j ∈ Zbar) (j : ℕ) :
    ‖closedLoopOuter g M q x₀ zbar (j + 1) - zbar j‖ ≤
      β ‖closedLoopOuter g M q x₀ zbar j - zbar j‖ M := by
  have hx_j := closedLoopOuter_mem htrack.1 hx₀ hzbar j
  simpa only [closedLoopOuter_succ, closedLoopOuter_zero, one_mul] using
    htrack.2.2 (closedLoopOuter g M q x₀ zbar j) hx_j (zbar j) (hzbar j) 1

end FiniteStepCLFLemmas

/-- Counterexample showing that outer-step tracking `TracksBarycenterAsymptotically` together with
`IsKBounded` and `∀ r > 0, β r M < r` does not imply the one-outer-step decay bound with
`α(·) = β(·, M)` when `M ≥ 2`. Witnessed by the 1D single integrator with `M = 4`, constant
feedback `q x c _ = -(1 / 8) • (x - c)`, and `β r s = 3 * 2 ^ (-s) * r`. -/
theorem exists_counterexample_prop_fsCLF :
    ∃ (g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (X Zbar U : Set (EuclideanSpace ℝ (Fin 1))) (M : ℕ)
      (q : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        Fin M → EuclideanSpace ℝ (Fin 1))
      (β : ℝ → ℝ → ℝ),
      0 < M ∧ IsKBounded g X U ∧ TracksBarycenterAsymptotically g X Zbar U M q β ∧
      (∀ r > 0, β r M < r) ∧
      ∃ x₀ ∈ X, ∃ c ∈ Zbar, β ‖x₀ - c‖ M < ‖closedLoopOuter g M q x₀ (fun _ ↦ c) 1 - c‖ := by
  let g : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x u ↦ x + u
  let q : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
      Fin 4 → EuclideanSpace ℝ (Fin 1) := fun x c _ ↦ (-(1 / 8 : ℝ)) • (x - c)
  let β : ℝ → ℝ → ℝ := fun r s ↦ 3 * (2 : ℝ) ^ (-s) * r
  have hβ_KL : IsClassKL β := by
    refine ⟨fun t _ ↦ (ODE.isClassKInf_mul_left (mul_pos (by norm_num)
      (Real.rpow_pos_of_pos (by norm_num) (-t)))).isClassK, fun s _ ↦ ?_⟩
    have hneg : Tendsto (fun t : ℝ ↦ Real.log 2 * -t) atTop atBot :=
      Tendsto.const_mul_atBot (Real.log_pos (by norm_num)) tendsto_neg_atTop_atBot
    have hrpow : Tendsto (fun t : ℝ ↦ (2 : ℝ) ^ (-t)) atTop (𝓝 0) := by
      have hfun : (fun t : ℝ ↦ (2 : ℝ) ^ (-t)) = fun t : ℝ ↦ Real.exp (Real.log 2 * -t) :=
        funext fun t ↦ Real.rpow_def_of_pos (by norm_num) (-t)
      rw [hfun]; exact Real.tendsto_exp_atBot.comp hneg
    simpa only [mul_zero, zero_mul] using (hrpow.const_mul (3 : ℝ)).mul_const s
  have hstep : ∀ x c : EuclideanSpace ℝ (Fin 1),
      agentRollout g x (extendControl (q x c)) 4 - c = (1 / 2 : ℝ) • (x - c) := fun x c ↦ by
    rw [agentRollout_congr g x (v := fun _ ↦ (-(1 / 8 : ℝ)) • (x - c))
      (fun t ht ↦ by simp [extendControl_of_lt, ht, q]), agentRollout_add_const]
    ext i; simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; norm_num; ring
  have houter : ∀ x₀ c : EuclideanSpace ℝ (Fin 1), ∀ j : ℕ,
      closedLoopOuter g 4 q x₀ (fun _ ↦ c) j - c = (1 / 2 : ℝ) ^ j • (x₀ - c) := fun x₀ c j ↦ by
    induction j with
    | zero => simp
    | succ j ih => rw [closedLoopOuter_succ, hstep, ih, smul_smul, pow_succ']
  have hrpow_nat : ∀ j : ℕ, (2 : ℝ) ^ (-(j : ℝ)) = (1 / 2 : ℝ) ^ j := fun j ↦ by
    rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
  have h4 : (2 : ℝ) ^ (-((4 : ℕ) : ℝ)) = 1 / 16 := by rw [hrpow_nat 4]; norm_num
  refine ⟨g, univ, univ, univ, 4, q, β, by decide, isKBounded_add_linear univ univ, ?_, ?_, ?_⟩
  · refine ⟨fun _ _ _ _ ↦ ⟨fun _ ↦ trivial, fun _ ↦ trivial⟩, hβ_KL, fun x₀ _ c _ j ↦ ?_⟩
    rw [houter, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    dsimp only [β]; rw [hrpow_nat j]
    linarith [show 0 ≤ (1 / 2 : ℝ) ^ j * ‖x₀ - c‖ by positivity]
  · intro r hr; dsimp only [β]; rw [h4]; linarith
  · let x₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    refine ⟨x₀, trivial, 0, trivial, ?_⟩
    have hx₀_norm : ‖x₀‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, PiLp.norm_sq_eq_of_L2]; simp [x₀]
    rw [sub_zero, houter x₀ 0 1, sub_zero, pow_one, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num), hx₀_norm]
    dsimp only [β]; rw [h4]; norm_num

/-! ## 3. Local Multi-Step OCP, Terminal Sets, and One-Step Hull Monotonicity -/

section QuadNorm

variable {n : ℕ}

/-- For a positive definite matrix `P`, `Matrix.quadNormSq P v = 0` iff `v = 0`. -/
theorem quadNormSq_eq_zero_iff_of_posDef {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {v : EuclideanSpace ℝ (Fin n)} : Matrix.quadNormSq P v = 0 ↔ v = 0 :=
  ⟨fun h0 ↦ by_contra fun hv ↦ (Matrix.quadNormSq_pos_of_posDef hP hv).ne' h0,
    fun h ↦ h ▸ Matrix.quadNormSq_zero_right P⟩

/-- The quadratic form `v ↦ Matrix.quadNormSq P v` is continuous on `EuclideanSpace ℝ (Fin n)`. -/
theorem continuous_quadNormSq (P : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (Matrix.quadNormSq P) := by
  have heq : Matrix.quadNormSq P =
      fun v : EuclideanSpace ℝ (Fin n) ↦ dotProduct v.ofLp (Matrix.mulVec P v.ofLp) :=
    funext fun v ↦ Matrix.quadNormSq_def P v
  rw [heq]
  simp only [dotProduct, Matrix.mulVec]
  fun_prop

end QuadNorm

section LocalOCP

variable {d m : ℕ}
  (g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
  (X : Set (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin m)))
  (Q : Matrix (Fin d) (Fin d) ℝ) (R : Matrix (Fin m) (Fin m) ℝ)
  (α : ℝ → ℝ) (M : ℕ) (z_init zbar : EuclideanSpace ℝ (Fin d))
  (u_prev : EuclideanSpace ℝ (Fin m)) (C : Set (EuclideanSpace ℝ (Fin d)))

/-- Primary stage-cost objective `J_i` of the local multi-step OCP over horizon `M`, using
`u_prev` as the prior control `u_i(-1)` for the `k = 0` input-increment penalty. -/
def ocpCost (u : Fin M → EuclideanSpace ℝ (Fin m)) : ℝ :=
  ∑ k : Fin M, (Matrix.quadNormSq Q (agentRollout g z_init (extendControl u) k.val - zbar) +
    Matrix.quadNormSq R (u k - if h : 0 < k.val then u ⟨k.val - 1, by omega⟩ else u_prev))
theorem ocpCost_def (u : Fin M → EuclideanSpace ℝ (Fin m)) :
    ocpCost g Q R M z_init zbar u_prev u =
      ∑ k : Fin M, (Matrix.quadNormSq Q (agentRollout g z_init (extendControl u) k.val - zbar) +
        Matrix.quadNormSq R (u k - if h : 0 < k.val then u ⟨k.val - 1, by omega⟩ else u_prev)) :=
  rfl

/-- Feasibility predicate for a finite-horizon input sequence `u : Fin M → ℝᵐ` in the local
multi-step OCP: intermediate states stay in `X`, inputs stay in `U`, the terminal state `x(M)`
lies in `X ∩ C`, and `‖x(M) - zbar‖ ≤ α ‖z_init - zbar‖`. -/
def IsOCPFeasible (u : Fin M → EuclideanSpace ℝ (Fin m)) : Prop :=
  (∀ k : Fin M, agentRollout g z_init (extendControl u) k.val ∈ X ∧ u k ∈ U) ∧
    agentRollout g z_init (extendControl u) M ∈ X ∩ C ∧
    ‖agentRollout g z_init (extendControl u) M - zbar‖ ≤ α ‖z_init - zbar‖
theorem isOCPFeasible_def (u : Fin M → EuclideanSpace ℝ (Fin m)) :
    IsOCPFeasible g X U α M z_init zbar C u =
      ((∀ k : Fin M, agentRollout g z_init (extendControl u) k.val ∈ X ∧ u k ∈ U) ∧
        agentRollout g z_init (extendControl u) M ∈ X ∩ C ∧
        ‖agentRollout g z_init (extendControl u) M - zbar‖ ≤ α ‖z_init - zbar‖) := rfl

/-- The set of terminal states `x(M)` reachable by OCP-feasible `M`-step input sequences. -/
def feasibleTerminalSet : Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ | ∃ u : Fin M → EuclideanSpace ℝ (Fin m),
    IsOCPFeasible g X U α M z_init zbar C u ∧ agentRollout g z_init (extendControl u) M = ξ}
theorem feasibleTerminalSet_def :
    feasibleTerminalSet g X U α M z_init zbar C =
      {ξ | ∃ u : Fin M → EuclideanSpace ℝ (Fin m),
        IsOCPFeasible g X U α M z_init zbar C u ∧
          agentRollout g z_init (extendControl u) M = ξ} := rfl

/-- Every feasible terminal state belongs to the terminal convex-hull constraint set `C`. -/
theorem feasibleTerminalSet_subset_hull : feasibleTerminalSet g X U α M z_init zbar C ⊆ C := by
  rintro ξ ⟨u, hu, rfl⟩; exact hu.2.1.2

/-- Every feasible terminal state belongs to the state constraint set `X`. -/
theorem feasibleTerminalSet_subset_state : feasibleTerminalSet g X U α M z_init zbar C ⊆ X := by
  rintro ξ ⟨u, hu, rfl⟩; exact hu.2.1.1

/-- An input sequence `u : Fin M → ℝᵐ` is primary-optimal for the local OCP if it is feasible and
minimizes `ocpCost` over all feasible input sequences. -/
def IsOCPPrimaryOptimal (u : Fin M → EuclideanSpace ℝ (Fin m)) : Prop :=
  IsOCPFeasible g X U α M z_init zbar C u ∧ ∀ u', IsOCPFeasible g X U α M z_init zbar C u' →
    ocpCost g Q R M z_init zbar u_prev u ≤ ocpCost g Q R M z_init zbar u_prev u'
theorem isOCPPrimaryOptimal_def (u : Fin M → EuclideanSpace ℝ (Fin m)) :
    IsOCPPrimaryOptimal g X U Q R α M z_init zbar u_prev C u =
      (IsOCPFeasible g X U α M z_init zbar C u ∧ ∀ u', IsOCPFeasible g X U α M z_init zbar C u' →
        ocpCost g Q R M z_init zbar u_prev u ≤ ocpCost g Q R M z_init zbar u_prev u') := rfl

/-- The set of terminal states `x(M)` realized by primary-optimal solutions of the local OCP. -/
def primaryOptimalTerminalSet : Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ | ∃ u : Fin M → EuclideanSpace ℝ (Fin m),
    IsOCPPrimaryOptimal g X U Q R α M z_init zbar u_prev C u ∧
      agentRollout g z_init (extendControl u) M = ξ}
theorem primaryOptimalTerminalSet_def :
    primaryOptimalTerminalSet g X U Q R α M z_init zbar u_prev C =
      {ξ | ∃ u : Fin M → EuclideanSpace ℝ (Fin m),
        IsOCPPrimaryOptimal g X U Q R α M z_init zbar u_prev C u ∧
          agentRollout g z_init (extendControl u) M = ξ} := rfl

/-- Every primary-optimal terminal state is a feasible terminal state. -/
theorem primaryOptimalTerminalSet_subset_feasibleTerminalSet :
    primaryOptimalTerminalSet g X U Q R α M z_init zbar u_prev C ⊆
      feasibleTerminalSet g X U α M z_init zbar C := by
  rintro ξ ⟨u, hu, rfl⟩; exact ⟨u, hu.1, rfl⟩

/-- Every primary-optimal terminal state belongs to the terminal convex-hull constraint set `C`. -/
theorem primaryOptimalTerminalSet_subset_hull :
    primaryOptimalTerminalSet g X U Q R α M z_init zbar u_prev C ⊆ C :=
  (primaryOptimalTerminalSet_subset_feasibleTerminalSet g X U Q R α M z_init zbar u_prev C).trans
    (feasibleTerminalSet_subset_hull g X U α M z_init zbar C)

end LocalOCP

section LocalOCPLemmas

variable {d m : ℕ}
  {g : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
  {X Zbar : Set (EuclideanSpace ℝ (Fin d))} {U : Set (EuclideanSpace ℝ (Fin m))}
  {Q : Matrix (Fin d) (Fin d) ℝ} {R : Matrix (Fin m) (Fin m) ℝ}
  {α : ℝ → ℝ} {M : ℕ} {z_init zbar : EuclideanSpace ℝ (Fin d)}
  {u_prev : EuclideanSpace ℝ (Fin m)} {C : Set (EuclideanSpace ℝ (Fin d))}

@[simp] theorem isOCPFeasible_iff {u : Fin M → EuclideanSpace ℝ (Fin m)} :
    IsOCPFeasible g X U α M z_init zbar C u ↔
      (∀ k : Fin M, agentRollout g z_init (extendControl u) k.val ∈ X ∧ u k ∈ U) ∧
        agentRollout g z_init (extendControl u) M ∈ X ∩ C ∧
        ‖agentRollout g z_init (extendControl u) M - zbar‖ ≤ α ‖z_init - zbar‖ := Iff.rfl
@[simp] theorem mem_feasibleTerminalSet_iff {ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ feasibleTerminalSet g X U α M z_init zbar C ↔
      ∃ u : Fin M → EuclideanSpace ℝ (Fin m),
        IsOCPFeasible g X U α M z_init zbar C u ∧
          agentRollout g z_init (extendControl u) M = ξ := Iff.rfl
@[simp] theorem isOCPPrimaryOptimal_iff {u : Fin M → EuclideanSpace ℝ (Fin m)} :
    IsOCPPrimaryOptimal g X U Q R α M z_init zbar u_prev C u ↔
      IsOCPFeasible g X U α M z_init zbar C u ∧
        ∀ u', IsOCPFeasible g X U α M z_init zbar C u' →
          ocpCost g Q R M z_init zbar u_prev u ≤ ocpCost g Q R M z_init zbar u_prev u' := Iff.rfl
@[simp] theorem mem_primaryOptimalTerminalSet_iff {ξ : EuclideanSpace ℝ (Fin d)} :
    ξ ∈ primaryOptimalTerminalSet g X U Q R α M z_init zbar u_prev C ↔
      ∃ u : Fin M → EuclideanSpace ℝ (Fin m),
        IsOCPPrimaryOptimal g X U Q R α M z_init zbar u_prev C u ∧
          agentRollout g z_init (extendControl u) M = ξ := Iff.rfl

/-- When `Q` and `R` are positive definite, the primary OCP stage cost is nonnegative. -/
theorem ocpCost_nonneg_of_posDef (hQ : Q.PosDef) (hR : R.PosDef)
    (u : Fin M → EuclideanSpace ℝ (Fin m)) : 0 ≤ ocpCost g Q R M z_init zbar u_prev u :=
  Finset.sum_nonneg fun _ _ ↦
    add_nonneg (Matrix.quadNormSq_nonneg_of_posSemidef hQ.posSemidef _)
      (Matrix.quadNormSq_nonneg_of_posSemidef hR.posSemidef _)

/-- An admissible finite-step feedback control law produces an OCP-feasible input sequence whenever
its terminal state satisfies the hull inclusion and contraction constraints. -/
theorem isOCPFeasible_of_afcl
    {q : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → Fin M → EuclideanSpace ℝ (Fin m)}
    (hq : IsAdmissibleFiniteStepControlLaw g X Zbar U M q)
    (hz : z_init ∈ X) (hzbar : zbar ∈ Zbar)
    (hC : agentRollout g z_init (extendControl (q z_init zbar)) M ∈ C)
    (hα : ‖agentRollout g z_init (extendControl (q z_init zbar)) M - zbar‖ ≤ α ‖z_init - zbar‖) :
    IsOCPFeasible g X U α M z_init zbar C (q z_init zbar) := by
  obtain ⟨hU, hX⟩ := hq z_init hz zbar hzbar
  refine ⟨fun k ↦ ⟨?_, hU k⟩, ⟨?_, hC⟩, hα⟩
  · cases hk : k.val with
    | zero => simpa only [agentRollout_zero] using hz
    | succ k' => exact hX ⟨k', by omega⟩
  · cases M with
    | zero => simpa only [agentRollout_zero] using hz
    | succ M' => exact hX ⟨M', Nat.lt_succ_self M'⟩

end LocalOCPLemmas

section DMPCTrajectory

variable {ℓ d m : ℕ} (G : ℕ → _root_.Digraph (Fin ℓ))
  (g : Fin ℓ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d))
  (X : Fin ℓ → Set (EuclideanSpace ℝ (Fin d))) (U : Fin ℓ → Set (EuclideanSpace ℝ (Fin m)))
  (α : Fin ℓ → ℝ → ℝ) (M : ℕ) (z : ℕ → AgentState ℓ d)
  (u : ℕ → Fin ℓ → Fin M → EuclideanSpace ℝ (Fin m))

/-- A multi-agent outer trajectory `z : ℕ → AgentState ℓ d` together with `M`-step input sequences
`u` is a feasible distributed multi-step MPC trajectory if at every outer time `j` and every agent
`i`, `u j i` is feasible for agent `i`'s local OCP and rolls `z j i` forward to `z (j + 1) i`. -/
def IsDMPCFeasibleTrajectory : Prop :=
  ∀ j : ℕ, ∀ i : Fin ℓ, IsOCPFeasible (g i) (X i) (U i) (α i) M (z j i)
    (localBarycenter (G j) (z j) i) (localHull (G j) (z j) i) (u j i) ∧
    z (j + 1) i = agentRollout (g i) (z j i) (extendControl (u j i)) M
theorem isDMPCFeasibleTrajectory_def :
    IsDMPCFeasibleTrajectory G g X U α M z u =
      (∀ j : ℕ, ∀ i : Fin ℓ, IsOCPFeasible (g i) (X i) (U i) (α i) M (z j i)
        (localBarycenter (G j) (z j) i) (localHull (G j) (z j) i) (u j i) ∧
        z (j + 1) i = agentRollout (g i) (z j i) (extendControl (u j i)) M) := rfl

end DMPCTrajectory

section DMPCTrajectoryLemmas

variable {ℓ d m : ℕ} {G : ℕ → _root_.Digraph (Fin ℓ)}
  {g : Fin ℓ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d)}
  {X : Fin ℓ → Set (EuclideanSpace ℝ (Fin d))} {U : Fin ℓ → Set (EuclideanSpace ℝ (Fin m))}
  {α : Fin ℓ → ℝ → ℝ} {M : ℕ} {z : ℕ → AgentState ℓ d}
  {u : ℕ → Fin ℓ → Fin M → EuclideanSpace ℝ (Fin m)}

@[simp] theorem isDMPCFeasibleTrajectory_iff :
    IsDMPCFeasibleTrajectory G g X U α M z u ↔
      ∀ j : ℕ, ∀ i : Fin ℓ, IsOCPFeasible (g i) (X i) (U i) (α i) M (z j i)
        (localBarycenter (G j) (z j) i) (localHull (G j) (z j) i) (u j i) ∧
        z (j + 1) i = agentRollout (g i) (z j i) (extendControl (u j i)) M := Iff.rfl

/-- If every agent's next state belongs to its local neighbor hull, then the global convex hull is
nested (`H(z') ⊆ H(z)`). -/
theorem globalHull_subset_of_forall_mem_localHull (D : _root_.Digraph (Fin ℓ))
    {z₀ z₁ : AgentState ℓ d} (h : ∀ i : Fin ℓ, z₁ i ∈ localHull D z₀ i) :
    globalHull z₁ ⊆ globalHull z₀ := by
  rw [globalHull_def]
  refine convexHull_min ?_ (convex_globalHull z₀)
  rintro _ ⟨i, rfl⟩; exact localHull_subset_globalHull D z₀ i (h i)

/-- One-step hull monotonicity: if every agent's next state belongs to its local neighbor hull, then
the disagreement diameter does not increase (`V(z') ≤ V(z)`). -/
theorem disagreementDiam_le_of_forall_mem_localHull (D : _root_.Digraph (Fin ℓ))
    {z₀ z₁ : AgentState ℓ d} (h : ∀ i : Fin ℓ, z₁ i ∈ localHull D z₀ i) :
    disagreementDiam z₁ ≤ disagreementDiam z₀ := by
  rw [disagreementDiam_def, disagreementDiam_def]
  exact Metric.diam_mono (globalHull_subset_of_forall_mem_localHull D h)
    (isCompact_globalHull z₀).isBounded

/-- Along any feasible distributed multi-step MPC trajectory, the disagreement diameter is
nonincreasing. -/
theorem disagreementDiam_antitone_of_isDMPCFeasibleTrajectory
    (htraj : IsDMPCFeasibleTrajectory G g X U α M z u) :
    Antitone (fun j ↦ disagreementDiam (z j)) := by
  refine antitone_nat_of_succ_le fun j ↦
    disagreementDiam_le_of_forall_mem_localHull (G j) fun i ↦ ?_
  obtain ⟨hfeas, hnext⟩ := htraj j i
  rw [hnext]; exact hfeas.2.1.2

end DMPCTrajectoryLemmas

/-! ## 4. Impossibility of Concluding RI Strictness from the Local OCP -/

private def vec2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![a, b]
private lemma vec2_zero (a b : ℝ) : vec2 a b 0 = a := rfl
private lemma vec2_one (a b : ℝ) : vec2 a b 1 = b := rfl
private lemma vec2_sub (a b c d : ℝ) : vec2 a b - vec2 c d = vec2 (a - c) (b - d) := by
  ext i; fin_cases i <;> rfl
private lemma norm_vec2 (a b : ℝ) : ‖vec2 a b‖ = Real.sqrt (a ^ 2 + b ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two, vec2]

/-- The four-agent unit-square initial configuration `{(0, 0), (0, 1), (1, 0), (1, 1)}` in
`AgentState 4 2`. -/
def impossibilityInitState : AgentState 4 2 :=
  WithLp.toLp 2 fun i : Fin 4 ↦
    match i with
    | ⟨0, _⟩ => WithLp.toLp 2 ![0, 0] | ⟨1, _⟩ => WithLp.toLp 2 ![0, 1]
    | ⟨2, _⟩ => WithLp.toLp 2 ![1, 0] | ⟨3, _⟩ => WithLp.toLp 2 ![1, 1]
theorem impossibilityInitState_def :
    impossibilityInitState =
      WithLp.toLp 2 fun i : Fin 4 ↦
        match i with
        | ⟨0, _⟩ => WithLp.toLp 2 ![0, 0] | ⟨1, _⟩ => WithLp.toLp 2 ![0, 1]
        | ⟨2, _⟩ => WithLp.toLp 2 ![1, 0] | ⟨3, _⟩ => WithLp.toLp 2 ![1, 1] := rfl

/-- The compact box input constraint set `[-1, 1]²` in `EuclideanSpace ℝ (Fin 2)`. -/
def impossibilityInputSet : Set (EuclideanSpace ℝ (Fin 2)) := {u | ∀ a : Fin 2, |u a| ≤ 1}
theorem impossibilityInputSet_def :
    impossibilityInputSet = {u : EuclideanSpace ℝ (Fin 2) | ∀ a : Fin 2, |u a| ≤ 1} := rfl
@[simp] theorem mem_impossibilityInputSet_iff {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ impossibilityInputSet ↔ ∀ a : Fin 2, |u a| ≤ 1 := Iff.rfl

/-- The strict contraction function `α(r) = (9 / 10) * r` used in the impossibility
counterexample. -/
noncomputable def impossibilityAlpha (r : ℝ) : ℝ := (9 / 10 : ℝ) * r
theorem impossibilityAlpha_def (r : ℝ) : impossibilityAlpha r = (9 / 10 : ℝ) * r := rfl

/-- The contraction `impossibilityAlpha` belongs to class $\mathcal{K}_\infty$ and satisfies
`α r < r` for all `r > 0`. -/
theorem isClassKInf_impossibilityAlpha :
    ODE.IsClassKInf impossibilityAlpha ∧ ∀ r > 0, impossibilityAlpha r < r :=
  ⟨ODE.isClassKInf_mul_left (by norm_num), fun r hr ↦ by rw [impossibilityAlpha_def]; linarith⟩

private lemma closedInNeighbors_top_toDigraph_four (i : Fin 4) :
    let _ := Classical.decRel (⊤ : SimpleGraph (Fin 4)).toDigraph.Adj
    (⊤ : SimpleGraph (Fin 4)).toDigraph.closedInNeighbors i = Finset.univ := by
  classical
  ext k
  simp only [_root_.Digraph.mem_closedInNeighbors_iff, SimpleGraph.toDigraph_adj,
    SimpleGraph.top_adj, Finset.mem_univ, iff_true]
  exact eq_or_ne k i

/-- Under the complete loopless graph on `4` agents, every agent's local neighbor hull for
`impossibilityInitState` is the unit square `[0, 1]²`. -/
theorem localHull_impossibilityInitState (i : Fin 4) :
    localHull (⊤ : SimpleGraph (Fin 4)).toDigraph impossibilityInitState i =
      {x : EuclideanSpace ℝ (Fin 2) | x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 1} := by
  classical
  let S : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ∈ Icc 0 1 ∧ x 1 ∈ Icc 0 1}
  have hS_conv : Convex ℝ S := fun x hx y hy a b ha hb hab ↦ by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
      nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2, hy.1.1, hy.1.2, hy.2.1, hy.2.2]
  apply Subset.antisymm
  · rw [localHull_def]; refine convexHull_min ?_ hS_conv
    rintro _ ⟨k, -, rfl⟩; fin_cases k <;> simp [impossibilityInitState]
  · intro x hx
    set s : ℝ := x 0; set t : ℝ := x 1
    let w : Fin 4 → ℝ := fun k ↦ match k with
      | ⟨0, _⟩ => (1 - s) * (1 - t) | ⟨1, _⟩ => (1 - s) * t
      | ⟨2, _⟩ => s * (1 - t) | ⟨3, _⟩ => s * t
    have hw_nonneg : ∀ k ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w k := fun k _ ↦ by
      fin_cases k <;> dsimp only [w] <;> nlinarith [hx.1.1, hx.1.2, hx.2.1, hx.2.2]
    have hw_sum : ∑ k : Fin 4, w k = 1 := by rw [Fin.sum_univ_four]; dsimp only [w]; ring
    have hx_eq : ∑ k : Fin 4, w k • impossibilityInitState k = x := by
      ext c; rw [Fin.sum_univ_four]; fin_cases c <;> simp [w, impossibilityInitState, s, t] <;> ring
    rw [← hx_eq]
    refine (convex_localHull (⊤ : SimpleGraph (Fin 4)).toDigraph impossibilityInitState i).sum_mem
      hw_nonneg hw_sum fun k _ ↦ mem_localHull_of_mem_closedInNeighbors _ _ ?_
    rw [closedInNeighbors_top_toDigraph_four]; exact Finset.mem_univ k

/-- Under the complete loopless graph on `4` agents, every agent's local barycenter for
`impossibilityInitState` is `(1 / 2, 1 / 2)`. -/
theorem localBarycenter_impossibilityInitState (i : Fin 4) :
    localBarycenter (⊤ : SimpleGraph (Fin 4)).toDigraph impossibilityInitState i =
      WithLp.toLp 2 ![1 / 2, 1 / 2] := by
  classical
  rw [localBarycenter_def, closedInNeighbors_top_toDigraph_four]
  ext c; rw [Finset.card_univ, Fintype.card_fin]
  simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four]
  fin_cases c <;> simp [impossibilityInitState] <;> norm_num

private lemma vec2_mem_localHull (i : Fin 4) {a b : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    vec2 a b ∈ localHull (⊤ : SimpleGraph (Fin 4)).toDigraph impossibilityInitState i := by
  rw [localHull_impossibilityInitState]
  exact ⟨⟨by simpa [vec2_zero] using ha0, by simpa [vec2_zero] using ha1⟩,
    ⟨by simpa [vec2_one] using hb0, by simpa [vec2_one] using hb1⟩⟩

/-- The boundary point `(0, 1 / 2)` does not lie in the intrinsic interior of the unit-square
local neighbor hull. -/
theorem impossibilityTerminal_notMem_intrinsicInterior (i : Fin 4) :
    WithLp.toLp 2 ![0, 1 / 2] ∉ intrinsicInterior ℝ
      (localHull (⊤ : SimpleGraph (Fin 4)).toDigraph impossibilityInitState i) := by
  intro hmem
  let proj₀ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] ℝ :=
    (EuclideanSpace.proj (0 : Fin 2)).toLinearMap.toAffineMap
  have hnonneg : ∀ y ∈ localHull (⊤ : SimpleGraph (Fin 4)).toDigraph impossibilityInitState i,
      0 ≤ proj₀ y := fun y hy ↦ by rw [localHull_impossibilityInitState] at hy; exact hy.1.1
  have h1 : proj₀ (vec2 1 0) = 0 :=
    TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hnonneg hmem rfl
      (vec2_mem_localHull i zero_le_one le_rfl le_rfl zero_le_one)
  norm_num [proj₀, vec2] at h1

/-- The boundary point `(0, 1 / 2)` lies on the intrinsic frontier of the unit-square local
neighbor hull. -/
theorem impossibilityTerminal_mem_intrinsicFrontier (i : Fin 4) :
    WithLp.toLp 2 ![0, 1 / 2] ∈ intrinsicFrontier ℝ
      (localHull (⊤ : SimpleGraph (Fin 4)).toDigraph impossibilityInitState i) := by
  rw [← (isClosed_localHull (⊤ : SimpleGraph (Fin 4)).toDigraph
    impossibilityInitState i).sdiff_intrinsicInterior]
  exact ⟨vec2_mem_localHull i le_rfl zero_le_one (by norm_num) (by norm_num),
    impossibilityTerminal_notMem_intrinsicInterior i⟩

/-- At step `j = 0`, steering any agent `i : Fin 4` of `impossibilityInitState` to the boundary
point `(0, 1 / 2)` in one step is feasible for the local multi-step OCP. -/
theorem impossibilityStep0_isOCPFeasible (i : Fin 4) :
    IsOCPFeasible (fun x u : EuclideanSpace ℝ (Fin 2) ↦ x + u) univ impossibilityInputSet
      impossibilityAlpha 1 (impossibilityInitState i)
      (localBarycenter (⊤ : SimpleGraph (Fin 4)).toDigraph impossibilityInitState i)
      (localHull (⊤ : SimpleGraph (Fin 4)).toDigraph impossibilityInitState i)
      (fun _ ↦ WithLp.toLp 2 ![0, 1 / 2] - impossibilityInitState i) := by
  have hroll : agentRollout (fun x u : EuclideanSpace ℝ (Fin 2) ↦ x + u)
      (impossibilityInitState i)
      (extendControl (fun _ : Fin 1 ↦ WithLp.toLp 2 ![0, 1 / 2] - impossibilityInitState i)) 1 =
      WithLp.toLp 2 ![0, 1 / 2] := by simp [extendControl_of_lt]
  have hU : WithLp.toLp 2 ![0, 1 / 2] - impossibilityInitState i ∈ impossibilityInputSet := by
    intro a
    fin_cases i <;> fin_cases a <;> simp [impossibilityInitState] <;> norm_num
  have hC : WithLp.toLp 2 ![0, 1 / 2] ∈
      localHull (⊤ : SimpleGraph (Fin 4)).toDigraph impossibilityInitState i :=
    vec2_mem_localHull i le_rfl zero_le_one (by norm_num) (by norm_num)
  have hdist_target : ‖(WithLp.toLp 2 ![0, 1 / 2] : EuclideanSpace ℝ (Fin 2)) -
      WithLp.toLp 2 ![1 / 2, 1 / 2]‖ = 1 / 2 := by
    change ‖vec2 0 (1 / 2) - vec2 (1 / 2) (1 / 2)‖ = 1 / 2
    rw [vec2_sub, norm_vec2,
      show (0 - 1 / 2 : ℝ) ^ 2 + (1 / 2 - 1 / 2) ^ 2 = (1 / 2) ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
  have hdist_init : ‖impossibilityInitState i - WithLp.toLp 2 ![1 / 2, 1 / 2]‖ =
      Real.sqrt (1 / 2) := by
    fin_cases i <;>
      (change ‖vec2 _ _ - vec2 (1 / 2) (1 / 2)‖ = Real.sqrt (1 / 2);
       rw [vec2_sub, norm_vec2]; congr 1; norm_num)
  refine ⟨fun _ ↦ ⟨trivial, hU⟩, ⟨trivial, by rw [hroll]; exact hC⟩, ?_⟩
  rw [hroll, localBarycenter_impossibilityInitState, hdist_target, hdist_init,
    impossibilityAlpha_def]
  have hsq : Real.sqrt (1 / 2 : ℝ) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg (1 / 2 : ℝ)]

/-- Impossibility of concluding relative-interior strictness from the local multi-step OCP and
joint connectivity alone: there exist a 4-agent network in `ℝ²`, a jointly connected graph
sequence with window `B = 1`, $\mathcal{K}$-bounded single-integrator dynamics with box input
constraints `[-1, 1]²`, a class $\mathcal{K}_\infty$ strict contraction `α < id`, and a globally
OCP-feasible distributed multi-step MPC trajectory `(z, u)` such that at `j = 0`, agent `0` has a
nontrivial local neighbor hull `C₀(0)` yet its implemented terminal state `z 1 0` lies on
`intrinsicFrontier ℝ (C₀(0))` and outside `intrinsicInterior ℝ (C₀(0))`. -/
theorem impossibility_ri_strictness_from_ocp :
    ∃ (G : ℕ → _root_.Digraph (Fin 4))
      (g : Fin 4 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2))
      (X U : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)))
      (α : Fin 4 → ℝ → ℝ)
      (z : ℕ → AgentState 4 2)
      (u : ℕ → Fin 4 → Fin 1 → EuclideanSpace ℝ (Fin 2)),
      Digraph.HasJointSpanningTree G 1 ∧
      (∀ i, IsKBounded (g i) (X i) (U i)) ∧
      (∀ i, ODE.IsClassKInf (α i) ∧ ∀ r > 0, α i r < r) ∧
      IsDMPCFeasibleTrajectory G g X U α 1 z u ∧
      (localHull (G 0) (z 0) 0).Nontrivial ∧
      z 1 0 ∈ intrinsicFrontier ℝ (localHull (G 0) (z 0) 0) ∧
      z 1 0 ∉ intrinsicInterior ℝ (localHull (G 0) (z 0) 0) ∧
      ¬ (∀ v : Fin 1 → EuclideanSpace ℝ (Fin 2),
          IsOCPFeasible (g 0) (X 0) (U 0) (α 0) 1 (z 0 0)
            (localBarycenter (G 0) (z 0) 0) (localHull (G 0) (z 0) 0) v →
          agentRollout (g 0) (z 0 0) (extendControl v) 1 ∈
            intrinsicInterior ℝ (localHull (G 0) (z 0) 0)) := by
  classical
  let G : ℕ → _root_.Digraph (Fin 4) := fun _ ↦ (⊤ : SimpleGraph (Fin 4)).toDigraph
  let g : Fin 4 → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
      EuclideanSpace ℝ (Fin 2) := fun _ x v ↦ x + v
  let X : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ univ
  let U : Fin 4 → Set (EuclideanSpace ℝ (Fin 2)) := fun _ ↦ impossibilityInputSet
  let α : Fin 4 → ℝ → ℝ := fun _ ↦ impossibilityAlpha
  let ξ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1 / 2]
  let z : ℕ → AgentState 4 2 := fun j ↦
    match j with | 0 => impossibilityInitState | _ + 1 => constAgentState ξ
  let u : ℕ → Fin 4 → Fin 1 → EuclideanSpace ℝ (Fin 2) :=
    fun j i _ ↦ match j with | 0 => ξ - impossibilityInitState i | _ + 1 => 0
  have htraj : IsDMPCFeasibleTrajectory G g X U α 1 z u := fun j i ↦ by
    cases j with
    | zero => exact ⟨impossibilityStep0_isOCPFeasible i, by simp [z, g, u, extendControl_of_lt]⟩
    | succ j' =>
      have hbary : localBarycenter (⊤ : SimpleGraph (Fin 4)).toDigraph
          (constAgentState (ℓ := 4) ξ) i = ξ := by
        rw [localBarycenter_def, closedInNeighbors_top_toDigraph_four, Finset.card_univ,
          Fintype.card_fin]
        simp only [constAgentState_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; norm_num
      refine ⟨⟨fun _ ↦ ⟨trivial, fun a ↦ by simp [u]⟩, ⟨trivial, ?_⟩, ?_⟩,
        by simp [z, g, u, extendControl_of_lt]⟩
      · simpa [z, g, u, extendControl_of_lt] using self_mem_localHull (G (j' + 1)) (z (j' + 1)) i
      · simp [z, g, u, G, α, extendControl_of_lt, hbary, impossibilityAlpha_def]
  have hnt : (localHull (G 0) (z 0) 0).Nontrivial :=
    ⟨vec2 0 0, vec2_mem_localHull 0 le_rfl zero_le_one le_rfl zero_le_one,
      vec2 1 0, vec2_mem_localHull 0 zero_le_one le_rfl le_rfl zero_le_one,
      fun h ↦ by
        have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
        norm_num [vec2] at h0⟩
  refine ⟨G, g, X, U, α, z, u, Digraph.hasJointSpanningTree_top_toDigraph (by decide),
    fun _ ↦ isKBounded_add_linear univ impossibilityInputSet,
    fun _ ↦ isClassKInf_impossibilityAlpha, htraj, hnt,
    impossibilityTerminal_mem_intrinsicFrontier 0,
    impossibilityTerminal_notMem_intrinsicInterior 0, fun hall ↦ ?_⟩
  have hmem := hall (u 0 0) (htraj 0 0).1
  rw [← (htraj 0 0).2] at hmem
  exact impossibilityTerminal_notMem_intrinsicInterior 0 hmem

end Dynamics

end Papers.arxiv_2602_14714
