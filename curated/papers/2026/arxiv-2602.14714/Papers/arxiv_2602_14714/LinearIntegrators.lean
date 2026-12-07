module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Navid Noroozi, "Distributed Multi-Step Model Predictive Control for Consensus",
arXiv:2602.14714 (v1), https://arxiv.org/abs/2602.14714. Original paper copyright (c) 2026 Navid
Noroozi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import Papers.arxiv_2602_14714.Lexicographic
public import Papers.arxiv_2602_14714.LtiReachability

/-!
# Explicit LTI, Single-Integrator, and Double-Integrator Consensus Corollaries

This module formalizes Section 8 of *Distributed Multi-Step Model
Predictive Control for Consensus* (Navid Noroozi, `arXiv:2602.14714`):

1. **General discrete-time LTI agents (Corollary 1, and Remark 7)**: equivalence between
`agentRollout` for linear dynamics
   $x(t + 1) = A x(t) + B u(t)$ and `Matrix.controlTrajectory`, explicit controllability and
   slack state-constraint conditions `(L1)`–`(L3)` implying OCP feasibility and relative-interior
   existence (`SatisfiesRIExistence`), the unconstrained-state specialization
   (`X_i = \mathbb{R}^d`), and asymptotic consensus under lexicographic selection.
2. **Single-integrator dynamics (Corollary 2)**:
   closed-form constant-input steering over horizon
   $M \ge \max\{1, \lceil V(z(0)) / u_{\min} \rceil\}$,
   inductive multi-step OCP feasibility across all outer steps $j \ge 0$, automatic RI existence
   via `localBarycenter_mem_intrinsicInterior_localHull`, and asymptotic consensus under
   lexicographic selection.
3. **Double-integrator dynamics (Corollary 3)**:
   closed-form three-phase rest-to-rest maneuver (velocity reset over $M_1$ steps, symmetric
   accelerate/decelerate translation over $2 M_2$ steps, and zero-input coasting over the remaining
   steps) for horizon $M \ge \max\{2, \lceil 2 v_{\max} / u_{\min} \rceil +
   2 \lceil \sqrt{V_r(0) / u_{\min}} \rceil\}$,
   single-step and multi-step position-OCP feasibility and automatic RI existence, concrete
   2-agent counterexamples showing both the Phase-1 velocity-reset drift failure of the uncorrected
   horizon ($v_{\max} = 1$) and step-1 infeasibility from velocity growth when $v_{\max} = 0$ and
   terminal velocity is unconstrained, and asymptotic position consensus under lexicographic
   selection.

## Main declarations

- **General LTI systems (`namespace Dynamics`)**: `ltiDynamics`,
  `agentRollout_ltiDynamics_eq_controlTrajectory`, `SatisfiesLTISteeringSlack`,
  `lti_isOCPFeasible_of_slack`, `lti_satisfiesRIExistence_feasible_of_slack`,
  `lti_satisfiesLTISteeringSlack_of_univ`, `lti_achievesAsymptoticConsensus_uniform`,
  `lti_achievesAsymptoticConsensus_continuous`.
- **Single-integrators (`namespace Dynamics`)**: `singleIntegratorDynamics`,
  `singleIntegratorHorizon`, `singleIntegratorSteering`, `singleIntegratorSteering_rollout_M`,
  `singleIntegrator_isOCPFeasible_step`, `singleIntegrator_satisfiesRIExistence_feasible`,
  `singleIntegrator_trajectory_feasible_and_ri`,
  `singleIntegrator_achievesAsymptoticConsensus_uniform`,
  `singleIntegrator_achievesAsymptoticConsensus_continuous`.
- **Double-integrators (`namespace Dynamics`)**: `DoubleIntegratorState`, `doubleIntegratorPos`,
  `doubleIntegratorVel`, `doubleIntegratorDynamics`, `doubleIntegratorRollout`,
  `doubleIntegratorRollout_add`, `doubleIntegratorRollout_congr`,
  `IsDoubleIntegratorPositionOCPFeasible`, `doubleIntegratorFeasibleTerminalSet`,
  `doubleIntegratorHorizon`, `doubleIntegratorRestHorizon`, `doubleIntegratorRestHorizon_zero`,
  `doubleIntegratorRestToRest`, `doubleIntegrator_isPositionOCPFeasible_step`,
  `doubleIntegrator_restToRest_step_endpoint`,
  `doubleIntegrator_satisfiesRIExistence_feasible`,
  `doubleIntegrator_trajectory_feasible_and_ri`,
  `exists_counterexample_doubleIntegrator_uncorrectedHorizon`,
  `exists_counterexample_doubleIntegrator_velocityGrowth`,
  `doubleIntegrator_achievesAsymptoticConsensus_uniform`,
  `doubleIntegrator_achievesAsymptoticConsensus_continuous`.

## Source correspondence

- Section 8 (`\label{eq:lti_agents}`, Corollary `\label{cor:lti_feas_ri}`, Remark
  `\label{rem:lti_interpretation}`): `Dynamics.ltiDynamics`,
  `Dynamics.agentRollout_ltiDynamics_eq_controlTrajectory`, `Dynamics.SatisfiesLTISteeringSlack`,
  `Dynamics.lti_isOCPFeasible_of_slack`, `Dynamics.lti_satisfiesRIExistence_feasible_of_slack`,
  `Dynamics.lti_satisfiesLTISteeringSlack_of_univ`,
  `Dynamics.lti_achievesAsymptoticConsensus_uniform`,
  `Dynamics.lti_achievesAsymptoticConsensus_continuous`.
- Section 8.1 (`\label{eq:si}`,
  Corollary `\label{cor:single_integrator_explicit}`): `Dynamics.singleIntegratorDynamics`,
  `Dynamics.singleIntegratorHorizon`, `Dynamics.singleIntegrator_isOCPFeasible_step`,
  `Dynamics.singleIntegrator_satisfiesRIExistence_feasible`,
  `Dynamics.singleIntegrator_trajectory_feasible_and_ri`,
  `Dynamics.singleIntegrator_achievesAsymptoticConsensus_uniform`,
  `Dynamics.singleIntegrator_achievesAsymptoticConsensus_continuous`.
- Section 8.1 (`\label{eq:di}`,
  Corollary `\label{cor:double_integrator_explicit}`): `Dynamics.DoubleIntegratorState`,
  `Dynamics.doubleIntegratorDynamics`, `Dynamics.doubleIntegratorHorizon`,
  `Dynamics.doubleIntegratorRestHorizon`, `Dynamics.doubleIntegrator_isPositionOCPFeasible_step`,
  `Dynamics.doubleIntegrator_satisfiesRIExistence_feasible`,
  `Dynamics.doubleIntegrator_trajectory_feasible_and_ri`,
  `Dynamics.exists_counterexample_doubleIntegrator_uncorrectedHorizon`,
  `Dynamics.exists_counterexample_doubleIntegrator_velocityGrowth`,
  `Dynamics.doubleIntegrator_achievesAsymptoticConsensus_uniform`,
  `Dynamics.doubleIntegrator_achievesAsymptoticConsensus_continuous`.

## Formalization notes

1. **Horizon lower bound when $V(z(0)) = 0$ in Corollary 2**: When
   $V(z(0)) = 0$, $\lceil V(z(0)) / u_{\min} \rceil = 0$, whereas the multi-step OCP horizon $M$ is
   a positive natural number ($M \ge 1$ so $u_i(0{:}M-1)$ is nonempty and `singleIntegratorSteering`
   divides by $M$). Defining `singleIntegratorHorizon` with
   $\max\{1, \lceil V(z(0)) / u_{\min} \rceil\}$ covers both $V(z(0)) > 0$ and $V(z(0)) = 0$.
2. **Phase-1 velocity-reset drift and outer-step velocity bound in Corollary 3**: During the
$M_1$-step velocity
   reset from $(r_i(jM), v_i(jM))$ to $(r_i(jM + M_1), 0)$, the position drifts by
   $\frac{M_1 + 1}{2} v_i(jM)$, so $\|\Delta r\| = \|\bar r_i(j) - r_i(jM + M_1)\|$ can reach
   $V_r(0) + \frac{M_1 + 1}{2} v_{\max}$ rather than $V_r(0)$ (`asymptotic_consensus.tex`, lines
   1220–1224). For $\ell = 2$ agents in $\mathbb{R}^1$ with $r_1(0) = r_2(0) = 0$, $v_1(0) = 1$,
   $v_2(0) = 0$, and $u_{\min} = 1$, `\label{eq:M_DI}` yields $M = 2$, which is infeasible at
   step $j = 0$ because $r_1(2) = 2 + u_1(0) \ge 1 > 0$
   (`exists_counterexample_doubleIntegrator_uncorrectedHorizon`). Replacing $V_r(0)$ by
   $V_r(0) + \frac{M_1 + 1}{2} v_{\max}$ in $M_2$ (`doubleIntegratorRestHorizon`) restores exact
   admissibility and reduces to `\label{eq:M_DI}` when $v_{\max} = 0$. In addition, because OCP
   `\label{eq:OCP}` constrains only terminal position and not terminal velocity, even when
   $v_{\max} = 0$ and $M = 2$ (matching `doubleIntegratorRestHorizon r₀ 0 1`), feasible step-0
   controls for $\ell = 2$ agents in $\mathbb{R}^1$ starting at rest with $r_0(0) = 0$,
   $r_1(0) = e$ can drive both agents to $e/2$ while leaving $\|v_0(2)\| = 3/2 > 0$, rendering the
   step-1 position OCP infeasible (`exists_counterexample_doubleIntegrator_velocityGrowth`).
   Consequently, the proof's outer-step velocity bound $\|v_i(jM)\| \le v_{\max}$ requires assuming
   uniform outer-step velocity boundedness for $j \ge 1$ (automatically satisfied by the
   rest-to-rest trajectory, which sets $v_i((j+1)M) = 0$). Lines 1181 and 1185 of
   `asymptotic_consensus.tex` also contain minor index typos writing $r_i(jM)$ for the predicted
   terminal position $r_i(M)$.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2602_14714

namespace Dynamics

/-! ## 1. General Discrete-Time Linear Time-Invariant (LTI) Agents -/

section LTIAgents

variable {d m : ℕ}

/-- Discrete-time LTI transition map `x ↦ A x + B u` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def ltiDynamics (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin d) :=
  Matrix.toEuclideanLin A x + Matrix.toEuclideanLin B u
theorem ltiDynamics_def (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin m)) :
    ltiDynamics A B x u = Matrix.toEuclideanLin A x + Matrix.toEuclideanLin B u := rfl

/-- Rolling out `ltiDynamics A B` from `x₀` under `u` agrees at every step `k` with
`Matrix.controlTrajectory A B x₀.ofLp (fun t ↦ (u t).ofLp) k`. -/
theorem agentRollout_ltiDynamics_eq_controlTrajectory
    (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin d)) (u : ℕ → EuclideanSpace ℝ (Fin m)) (k : ℕ) :
    agentRollout (ltiDynamics A B) x₀ u k =
      WithLp.toLp 2 (_root_.Matrix.controlTrajectory A B x₀.ofLp (fun t ↦ (u t).ofLp) k) := by
  induction k with
  | zero =>
    ext r
    rfl
  | succ k ih =>
    rw [agentRollout_succ, ih]
    ext r
    rfl

/-- Condition `(L2)` of Corollary 1: every target point `ξ` in the intersection of the
`ρ`-ball around `zbar` and the local hull `C` can be reached in `M` steps from `z_init` by an
admissible control sequence `u : Fin M → ℝᵐ` whose trajectory stays inside `X`. -/
def SatisfiesLTISteeringSlack (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (X : Set (EuclideanSpace ℝ (Fin d))) (U : Set (EuclideanSpace ℝ (Fin m)))
    (M : ℕ) (z_init zbar : EuclideanSpace ℝ (Fin d))
    (C : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ) : Prop :=
  ∀ ξ ∈ Metric.closedBall zbar ρ ∩ C,
    ∃ u : Fin M → EuclideanSpace ℝ (Fin m),
      (∀ k : Fin M, agentRollout (ltiDynamics A B) z_init (extendControl u) k.val ∈ X ∧ u k ∈ U) ∧
      agentRollout (ltiDynamics A B) z_init (extendControl u) M ∈ X ∧
      agentRollout (ltiDynamics A B) z_init (extendControl u) M = ξ
theorem satisfiesLTISteeringSlack_def (A : Matrix (Fin d) (Fin d) ℝ)
    (B : Matrix (Fin d) (Fin m) ℝ) (X : Set (EuclideanSpace ℝ (Fin d)))
    (U : Set (EuclideanSpace ℝ (Fin m))) (M : ℕ) (z_init zbar : EuclideanSpace ℝ (Fin d))
    (C : Set (EuclideanSpace ℝ (Fin d))) (ρ : ℝ) :
    SatisfiesLTISteeringSlack A B X U M z_init zbar C ρ =
      (∀ ξ ∈ Metric.closedBall zbar ρ ∩ C,
        ∃ u : Fin M → EuclideanSpace ℝ (Fin m),
          (∀ k : Fin M,
            agentRollout (ltiDynamics A B) z_init (extendControl u) k.val ∈ X ∧ u k ∈ U) ∧
          agentRollout (ltiDynamics A B) z_init (extendControl u) M ∈ X ∧
          agentRollout (ltiDynamics A B) z_init (extendControl u) M = ξ) := rfl

/-- Corollary 1(a): under `(L1)` (full row rank of the `M`-step controllability matrix and
`closedBall 0 r_u ⊆ U` with `0 < r_u`) and `(L2)` (`SatisfiesLTISteeringSlack` with radius
`ρ = minSingularValue (controllabilityBlockMatrix A B M) * r_u`), the local barycenter is
reachable as a feasible terminal state, so the local LTI OCP is feasible whenever
`0 ≤ α ‖z_init - zbar‖`. -/
theorem lti_isOCPFeasible_of_slack {ℓ : ℕ} (G : _root_.Digraph (Fin ℓ)) (z : AgentState ℓ d)
    (i : Fin ℓ)
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {U : Set (EuclideanSpace ℝ (Fin m))}
    {α : ℝ → ℝ} {M : ℕ} (hd : 0 < d)
    (hrank : (Matrix.controllabilityBlockMatrix A B M).rank = d)
    {r_u : ℝ} (hr_u : 0 < r_u)
    (hsl : SatisfiesLTISteeringSlack A B X U M (z i) (localBarycenter G z i) (localHull G z i)
      (Matrix.minSingularValue (Matrix.controllabilityBlockMatrix A B M) * r_u))
    (hα : 0 ≤ α ‖z i - localBarycenter G z i‖) :
    (∃ u : Fin M → EuclideanSpace ℝ (Fin m),
      IsOCPFeasible (ltiDynamics A B) X U α M (z i) (localBarycenter G z i)
        (localHull G z i) u) ∧
    localBarycenter G z i ∈
      feasibleTerminalSet (ltiDynamics A B) X U α M (z i) (localBarycenter G z i)
        (localHull G z i) := by
  have hρ_pos : 0 < Matrix.minSingularValue (Matrix.controllabilityBlockMatrix A B M) * r_u :=
    mul_pos (Matrix.minSingularValue_pos_of_rank_eq hd hrank) hr_u
  have hmem : localBarycenter G z i ∈
      Metric.closedBall (localBarycenter G z i)
        (Matrix.minSingularValue (Matrix.controllabilityBlockMatrix A B M) * r_u) ∩
      localHull G z i :=
    ⟨Metric.mem_closedBall_self hρ_pos.le, localBarycenter_mem_localHull G z i⟩
  obtain ⟨u, hXU, hXM, heq⟩ := hsl (localBarycenter G z i) hmem
  have hfeas : IsOCPFeasible (ltiDynamics A B) X U α M (z i) (localBarycenter G z i)
      (localHull G z i) u := by
    refine ⟨hXU, ⟨hXM, ?_⟩, ?_⟩
    · rw [heq]; exact localBarycenter_mem_localHull G z i
    · rw [heq, sub_self, norm_zero]; exact hα
  exact ⟨⟨u, hfeas⟩, ⟨u, hfeas, heq⟩⟩

/-- Corollary 1(b): under the same LTI controllability and slack-steering hypotheses `(L1)`–`(L2)`,
the feasible terminal set intersects `intrinsicInterior ℝ (localHull G z i)` whenever the local
hull is nontrivial (`SatisfiesRIExistence`). -/
theorem lti_satisfiesRIExistence_feasible_of_slack {ℓ : ℕ} (G : _root_.Digraph (Fin ℓ))
    (z : AgentState ℓ d) (i : Fin ℓ)
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    {X : Set (EuclideanSpace ℝ (Fin d))} {U : Set (EuclideanSpace ℝ (Fin m))}
    {α : ℝ → ℝ} {M : ℕ} (hd : 0 < d)
    (hrank : (Matrix.controllabilityBlockMatrix A B M).rank = d)
    {r_u : ℝ} (hr_u : 0 < r_u)
    (hsl : SatisfiesLTISteeringSlack A B X U M (z i) (localBarycenter G z i) (localHull G z i)
      (Matrix.minSingularValue (Matrix.controllabilityBlockMatrix A B M) * r_u))
    (hα : 0 ≤ α ‖z i - localBarycenter G z i‖) :
    SatisfiesRIExistence (localHull G z i)
      (feasibleTerminalSet (ltiDynamics A B) X U α M (z i) (localBarycenter G z i)
        (localHull G z i)) := by
  intro _
  obtain ⟨_, hmem⟩ := lti_isOCPFeasible_of_slack G z i hd hrank hr_u hsl hα
  exact ⟨localBarycenter G z i, hmem, localBarycenter_mem_intrinsicInterior_localHull G z i⟩

/-- Remark 7: in the unconstrained-state regime `X = Set.univ`,
if `controllabilityBlockMatrix A B M` has full row rank `d > 0`, `closedBall 0 r_u ⊆ U` (`r_u > 0`),
and `Metric.closedBall zbar ρ ∩ C ⊆ Metric.closedBall (toEuclideanLin (A ^ M) z_init) ρ` (for
instance when `zbar` is well inside the open-loop reachability ball around `A^M z_init`), then
`SatisfiesLTISteeringSlack` holds automatically by Lemma 4 (`closedBall_subset_ltiReachableSet`). -/
theorem lti_satisfiesLTISteeringSlack_of_univ
    {A : Matrix (Fin d) (Fin d) ℝ} {B : Matrix (Fin d) (Fin m) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin m))} {M : ℕ} (hd : 0 < d)
    (hrank : (Matrix.controllabilityBlockMatrix A B M).rank = d)
    {r_u : ℝ} (hr_u : 0 < r_u)
    (hU : Metric.closedBall (0 : EuclideanSpace ℝ (Fin m)) r_u ⊆ U)
    {z_init zbar : EuclideanSpace ℝ (Fin d)} {C : Set (EuclideanSpace ℝ (Fin d))}
    (hsub : Metric.closedBall zbar
        (Matrix.minSingularValue (Matrix.controllabilityBlockMatrix A B M) * r_u) ∩ C ⊆
      Metric.closedBall (Matrix.toEuclideanLin (A ^ M) z_init)
        (Matrix.minSingularValue (Matrix.controllabilityBlockMatrix A B M) * r_u)) :
    SatisfiesLTISteeringSlack A B Set.univ U M z_init zbar C
      (Matrix.minSingularValue (Matrix.controllabilityBlockMatrix A B M) * r_u) := by
  intro ξ hξ
  obtain ⟨_, hball⟩ := Matrix.closedBall_subset_ltiReachableSet hd hrank hr_u hU z_init
  obtain ⟨u, huU, htraj⟩ :=
    (Matrix.mem_ltiReachableSet_iff A B U M z_init ξ).1 (hball (hsub hξ))
  refine ⟨fun k : Fin M ↦ u k.val, fun k ↦ ⟨trivial, huU k.val k.isLt⟩, trivial, ?_⟩
  rw [agentRollout_ltiDynamics_eq_controlTrajectory]
  have hcongr : _root_.Matrix.controlTrajectory A B z_init.ofLp
      (fun t ↦ (extendControl (fun k : Fin M ↦ u k.val) t).ofLp) M =
      _root_.Matrix.controlTrajectory A B z_init.ofLp (fun t ↦ (u t).ofLp) M := by
    refine _root_.Matrix.controlTrajectory_congr (fun t ht ↦ ?_)
    simp [extendControl_of_lt _ ht]
  rw [hcongr]
  exact htraj

/-- Corollary 1(c) (uniform-weight regime): for jointly spanning-tree connected LTI agents
implementing lexicographic selection from primary-optimal terminal sets satisfying
`SatisfiesRIExistence` with uniform positive convex-combination weights `μ > 0`, the closed-loop
trajectory satisfies Moreau strict convexity and achieves asymptotic consensus. -/
theorem lti_achievesAsymptoticConsensus_uniform {ℓ B_conn : ℕ} (hℓ : 0 < ℓ)
    {G : ℕ → _root_.Digraph (Fin ℓ)} (hG : Digraph.HasJointSpanningTree G B_conn)
    {A : Fin ℓ → Matrix (Fin d) (Fin d) ℝ} {B : Fin ℓ → Matrix (Fin d) (Fin m) ℝ}
    {X : Fin ℓ → Set (EuclideanSpace ℝ (Fin d))} {U : Fin ℓ → Set (EuclideanSpace ℝ (Fin m))}
    {Q : Fin ℓ → Matrix (Fin d) (Fin d) ℝ} {R : Fin ℓ → Matrix (Fin m) (Fin m) ℝ}
    {α : Fin ℓ → ℝ → ℝ} {M : ℕ} {z : ℕ → AgentState ℓ d}
    {u_prev : ℕ → Fin ℓ → EuclideanSpace ℝ (Fin m)}
    (hri : ∀ j i, SatisfiesRIExistence (localHull (G j) (z j) i)
      (primaryOptimalTerminalSet (ltiDynamics (A i) (B i)) (X i) (U i) (Q i) (R i) (α i) M
        (z j i) (localBarycenter (G j) (z j) i) (u_prev j i) (localHull (G j) (z j) i)))
    (hsel : ∀ j i, IsLexicographicSelection (localHull (G j) (z j) i)
      (primaryOptimalTerminalSet (ltiDynamics (A i) (B i)) (X i) (U i) (Q i) (R i) (α i) M
        (z j i) (localBarycenter (G j) (z j) i) (u_prev j i) (localHull (G j) (z j) i))
      (z (j + 1) i))
    {μ : ℝ} (hμ : 0 < μ)
    (hw : ∀ j i,
      let _ := Classical.decRel (G j).Adj
      ∃ w : Fin ℓ → ℝ, (∀ k ∈ (G j).closedInNeighbors i, μ ≤ w k) ∧
        (∑ k ∈ (G j).closedInNeighbors i, w k = 1) ∧
        z (j + 1) i = ∑ k ∈ (G j).closedInNeighbors i, w k • z j k) :
    SatisfiesMoreauStrictConvexity G z ∧ AchievesAsymptoticConsensus z :=
  have hM := satisfiesMoreauStrictConvexity_of_lexicographicPrimaryOptimal hri hsel
  ⟨hM, achievesAsymptoticConsensus_of_uniformMoreauStrictConvexity hℓ hG ⟨hμ, hM.1, hw⟩⟩

/-- Corollary 1(c) (continuous selection regime): for jointly spanning-tree connected LTI agents
driven by a continuous graph-dependent lexicographic selection map `Φ`, the closed-loop
trajectory satisfies Moreau strict convexity and achieves asymptotic consensus. -/
theorem lti_achievesAsymptoticConsensus_continuous {ℓ B_conn : ℕ} (hℓ : 0 < ℓ)
    {G : ℕ → _root_.Digraph (Fin ℓ)} (hG : Digraph.HasJointSpanningTree G B_conn)
    {S : _root_.Digraph (Fin ℓ) → AgentState ℓ d → Fin ℓ → Set (EuclideanSpace ℝ (Fin d))}
    {Φ : _root_.Digraph (Fin ℓ) → AgentState ℓ d → AgentState ℓ d}
    (hcont : ∀ H, Continuous (Φ H))
    (hsub : ∀ H x i, S H x i ⊆ localHull H x i)
    (hri : ∀ H x i, SatisfiesRIExistence (localHull H x i) (S H x i))
    (hsel : ∀ H x i, IsLexicographicSelection (localHull H x i) (S H x i) (Φ H x i))
    {z : ℕ → AgentState ℓ d} (hz : ∀ j, z (j + 1) = Φ (G j) (z j)) :
    SatisfiesMoreauStrictConvexity G z ∧ AchievesAsymptoticConsensus z :=
  achievesAsymptoticConsensus_of_lexicographicDMPC_continuous hℓ hG hcont hsub hri hsel hz

end LTIAgents

/-! ## 2. Explicit Horizon and Automatic RI Existence for Single-Integrators -/

section SingleIntegrator

variable {ℓ d : ℕ}

/-- Discrete-time single-integrator transition map `x ↦ x + u` on `EuclideanSpace ℝ (Fin d)`. -/
def singleIntegratorDynamics (x u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x + u
theorem singleIntegratorDynamics_def (x u : EuclideanSpace ℝ (Fin d)) :
    singleIntegratorDynamics x u = x + u := rfl

/-- Explicit horizon lower bound $\max\{1, \lceil V(z_0) / u_{\min} \rceil\}$ for single-integrator
multi-step MPC. -/
noncomputable def singleIntegratorHorizon (z₀ : AgentState ℓ d) (u_min : ℝ) : ℕ :=
  max 1 ⌈disagreementDiam z₀ / u_min⌉₊
theorem singleIntegratorHorizon_def (z₀ : AgentState ℓ d) (u_min : ℝ) :
    singleIntegratorHorizon z₀ u_min = max 1 ⌈disagreementDiam z₀ / u_min⌉₊ := rfl

/-- The distance from agent `i`'s state `z i` to its local barycenter `localBarycenter G z i` is
bounded above by the global disagreement diameter `disagreementDiam z`. -/
theorem norm_localBarycenter_sub_self_le_disagreementDiam (G : _root_.Digraph (Fin ℓ))
    (z : AgentState ℓ d) (i : Fin ℓ) :
    ‖localBarycenter G z i - z i‖ ≤ disagreementDiam z := by
  have h1 : localBarycenter G z i ∈ globalHull z :=
    localHull_subset_globalHull G z i (localBarycenter_mem_localHull G z i)
  have h2 : z i ∈ globalHull z :=
    localHull_subset_globalHull G z i (self_mem_localHull G z i)
  simpa only [dist_eq_norm, disagreementDiam_def] using
    Metric.dist_le_diam_of_mem (isCompact_globalHull z).isBounded h1 h2

/-- Constant `M`-step input `(zbar - z_init) / M` steering a single-integrator from `z_init` to
`zbar`. -/
noncomputable def singleIntegratorSteering (M : ℕ)
    (z_init zbar : EuclideanSpace ℝ (Fin d)) : Fin M → EuclideanSpace ℝ (Fin d) :=
  fun _ ↦ ((M : ℝ)⁻¹) • (zbar - z_init)
theorem singleIntegratorSteering_def (M : ℕ)
    (z_init zbar : EuclideanSpace ℝ (Fin d)) :
    singleIntegratorSteering M z_init zbar = fun _ ↦ ((M : ℝ)⁻¹) • (zbar - z_init) := rfl

/-- Rolling out `singleIntegratorDynamics` from `z_init` under the constant `M`-step steering
input `singleIntegratorSteering M z_init zbar` (`0 < M`) reaches `zbar` at step `M`. -/
theorem singleIntegratorSteering_rollout_M {M : ℕ} (hM : 0 < M)
    (z_init zbar : EuclideanSpace ℝ (Fin d)) :
    agentRollout singleIntegratorDynamics z_init
      (extendControl (singleIntegratorSteering M z_init zbar)) M = zbar := by
  have hcongr :
      agentRollout singleIntegratorDynamics z_init
        (extendControl (singleIntegratorSteering M z_init zbar)) M =
      agentRollout singleIntegratorDynamics z_init
        (fun _ ↦ ((M : ℝ)⁻¹) • (zbar - z_init)) M := by
    refine agentRollout_congr singleIntegratorDynamics z_init fun k hk ↦ ?_
    simp [singleIntegratorSteering, extendControl_of_lt _ hk]
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM.ne'
  rw [hcongr]
  change agentRollout (fun x u ↦ x + u) z_init (fun _ ↦ ((M : ℝ)⁻¹) • (zbar - z_init)) M = zbar
  rw [agentRollout_add_const, smul_smul, mul_inv_cancel₀ hM_ne, one_smul, add_sub_cancel]

/-- Corollary 2(a)–(b) (single-step): if `0 < u_min ≤ u_max`, `M ≥ max 1 ⌈V(z₀) / u_min⌉₊`, and
`disagreementDiam z ≤ disagreementDiam z₀`, then the constant steering input to `localBarycenter`
is OCP-feasible and places `localBarycenter` in `feasibleTerminalSet ∩ intrinsicInterior ℝ C_i`,
so `SatisfiesRIExistence` holds automatically. -/
theorem singleIntegrator_isOCPFeasible_step (G : _root_.Digraph (Fin ℓ)) (z₀ z : AgentState ℓ d)
    (i : Fin ℓ) {u_min u_max : ℝ} (hu_min : 0 < u_min) (hu_le : u_min ≤ u_max)
    {M : ℕ} (hM : singleIntegratorHorizon z₀ u_min ≤ M)
    (hdiam : disagreementDiam z ≤ disagreementDiam z₀)
    {α : ℝ → ℝ} (hα : 0 ≤ α ‖z i - localBarycenter G z i‖) :
    IsOCPFeasible singleIntegratorDynamics Set.univ
      {u : EuclideanSpace ℝ (Fin d) | ‖u‖ ≤ u_max} α M (z i)
      (localBarycenter G z i) (localHull G z i)
      (singleIntegratorSteering M (z i) (localBarycenter G z i)) ∧
    localBarycenter G z i ∈
      feasibleTerminalSet singleIntegratorDynamics Set.univ
        {u : EuclideanSpace ℝ (Fin d) | ‖u‖ ≤ u_max} α M (z i)
        (localBarycenter G z i) (localHull G z i) := by
  have hM_pos : 0 < M := Nat.lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 _).trans hM)
  have hM_real_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
  have hceil : ⌈disagreementDiam z₀ / u_min⌉₊ ≤ M := (le_max_right 1 _).trans hM
  have hdiv_le : disagreementDiam z₀ / u_min ≤ M := Nat.ceil_le.mp hceil
  have hV_le : disagreementDiam z₀ ≤ (M : ℝ) * u_min := (div_le_iff₀ hu_min).mp hdiv_le
  have hnorm_u : ∀ k : Fin M,
      ‖singleIntegratorSteering M (z i) (localBarycenter G z i) k‖ ≤ u_max := by
    intro _
    simp only [singleIntegratorSteering, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr hM_real_pos.le)]
    rw [inv_mul_le_iff₀ hM_real_pos]
    calc ‖localBarycenter G z i - z i‖
        ≤ disagreementDiam z := norm_localBarycenter_sub_self_le_disagreementDiam G z i
      _ ≤ disagreementDiam z₀ := hdiam
      _ ≤ (M : ℝ) * u_min := hV_le
      _ ≤ (M : ℝ) * u_max := mul_le_mul_of_nonneg_left hu_le hM_real_pos.le
  have hterm : agentRollout singleIntegratorDynamics (z i)
      (extendControl (singleIntegratorSteering M (z i) (localBarycenter G z i))) M =
      localBarycenter G z i :=
    singleIntegratorSteering_rollout_M hM_pos (z i) (localBarycenter G z i)
  have hfeas : IsOCPFeasible singleIntegratorDynamics Set.univ
      {u : EuclideanSpace ℝ (Fin d) | ‖u‖ ≤ u_max} α M (z i)
      (localBarycenter G z i) (localHull G z i)
      (singleIntegratorSteering M (z i) (localBarycenter G z i)) := by
    refine ⟨fun k ↦ ⟨trivial, hnorm_u k⟩, ⟨trivial, ?_⟩, ?_⟩
    · rw [hterm]; exact localBarycenter_mem_localHull G z i
    · rw [hterm, sub_self, norm_zero]; exact hα
  exact ⟨hfeas, ⟨_, hfeas, hterm⟩⟩

/-- Corollary 2(b): automatic RI existence on the feasible terminal set for single-integrators
whenever `M ≥ max 1 ⌈V(z₀) / u_min⌉₊` and `disagreementDiam z ≤ disagreementDiam z₀`. -/
theorem singleIntegrator_satisfiesRIExistence_feasible (G : _root_.Digraph (Fin ℓ))
    (z₀ z : AgentState ℓ d) (i : Fin ℓ) {u_min u_max : ℝ} (hu_min : 0 < u_min)
    (hu_le : u_min ≤ u_max) {M : ℕ} (hM : singleIntegratorHorizon z₀ u_min ≤ M)
    (hdiam : disagreementDiam z ≤ disagreementDiam z₀)
    {α : ℝ → ℝ} (hα : 0 ≤ α ‖z i - localBarycenter G z i‖) :
    SatisfiesRIExistence (localHull G z i)
      (feasibleTerminalSet singleIntegratorDynamics Set.univ
        {u : EuclideanSpace ℝ (Fin d) | ‖u‖ ≤ u_max} α M (z i)
        (localBarycenter G z i) (localHull G z i)) := by
  intro _
  obtain ⟨_, hmem⟩ := singleIntegrator_isOCPFeasible_step G z₀ z i hu_min hu_le hM hdiam hα
  exact ⟨localBarycenter G z i, hmem, localBarycenter_mem_intrinsicInterior_localHull G z i⟩

/-- Corollary 2(a)–(b) (inductive over all outer steps `j ≥ 0`): along any feasible
single-integrator DMPC trajectory `z` with `M ≥ singleIntegratorHorizon (z 0) u_min`,
`disagreementDiam (z j)` is nonincreasing (`V(z(j)) ≤ V(z(0))`), so both OCP feasibility and
`SatisfiesRIExistence` on the feasible terminal set hold for every agent `i` and every outer time
`j ≥ 0`. -/
theorem singleIntegrator_trajectory_feasible_and_ri {G : ℕ → _root_.Digraph (Fin ℓ)}
    {u_max : Fin ℓ → ℝ} {α : Fin ℓ → ℝ → ℝ} {M : ℕ} {z : ℕ → AgentState ℓ d}
    {u : ℕ → Fin ℓ → Fin M → EuclideanSpace ℝ (Fin d)}
    (htraj : IsDMPCFeasibleTrajectory G (fun _ ↦ singleIntegratorDynamics) (fun _ ↦ Set.univ)
      (fun i ↦ {v : EuclideanSpace ℝ (Fin d) | ‖v‖ ≤ u_max i}) α M z u)
    {u_min : ℝ} (hu_min : 0 < u_min) (hu_le : ∀ i, u_min ≤ u_max i)
    (hM : singleIntegratorHorizon (z 0) u_min ≤ M)
    (hα : ∀ j i, 0 ≤ α i ‖z j i - localBarycenter (G j) (z j) i‖) (j : ℕ) (i : Fin ℓ) :
    (∃ v : Fin M → EuclideanSpace ℝ (Fin d),
      IsOCPFeasible singleIntegratorDynamics Set.univ
        {w : EuclideanSpace ℝ (Fin d) | ‖w‖ ≤ u_max i} (α i) M (z j i)
        (localBarycenter (G j) (z j) i) (localHull (G j) (z j) i) v) ∧
    SatisfiesRIExistence (localHull (G j) (z j) i)
      (feasibleTerminalSet singleIntegratorDynamics Set.univ
        {w : EuclideanSpace ℝ (Fin d) | ‖w‖ ≤ u_max i} (α i) M (z j i)
        (localBarycenter (G j) (z j) i) (localHull (G j) (z j) i)) := by
  have hdiam : disagreementDiam (z j) ≤ disagreementDiam (z 0) :=
    disagreementDiam_antitone_of_isDMPCFeasibleTrajectory htraj (Nat.zero_le j)
  obtain ⟨hfeas, _⟩ :=
    singleIntegrator_isOCPFeasible_step (G j) (z 0) (z j) i hu_min (hu_le i) hM hdiam (hα j i)
  exact ⟨⟨_, hfeas⟩,
    singleIntegrator_satisfiesRIExistence_feasible (G j) (z 0) (z j) i hu_min (hu_le i) hM
      hdiam (hα j i)⟩

/-- Corollary 2(c) (uniform-weight regime): for single-integrator agents under joint
spanning-tree connectivity and lexicographic selection with uniform positive convex-combination
weights, the closed-loop trajectory satisfies Moreau strict convexity and achieves asymptotic
consensus. -/
theorem singleIntegrator_achievesAsymptoticConsensus_uniform {B_conn : ℕ} (hℓ : 0 < ℓ)
    {G : ℕ → _root_.Digraph (Fin ℓ)} (hG : Digraph.HasJointSpanningTree G B_conn)
    {z : ℕ → AgentState ℓ d} {S : ℕ → Fin ℓ → Set (EuclideanSpace ℝ (Fin d))}
    (hlex : IsLexicographicDMPCTrajectory G z S)
    (hri : ∀ j i, SatisfiesRIExistence (localHull (G j) (z j) i) (S j i))
    {μ : ℝ} (hμ : 0 < μ)
    (hw : ∀ j i,
      let _ := Classical.decRel (G j).Adj
      ∃ w : Fin ℓ → ℝ, (∀ k ∈ (G j).closedInNeighbors i, μ ≤ w k) ∧
        (∑ k ∈ (G j).closedInNeighbors i, w k = 1) ∧
        z (j + 1) i = ∑ k ∈ (G j).closedInNeighbors i, w k • z j k) :
    SatisfiesMoreauStrictConvexity G z ∧ AchievesAsymptoticConsensus z :=
  achievesAsymptoticConsensus_of_lexicographicDMPC_uniform hℓ hG hlex hri hμ hw

/-- Corollary 2(c) (continuous selection regime): for single-integrator agents under joint
spanning-tree connectivity and a continuous graph-dependent lexicographic selection law `Φ`, the
closed-loop trajectory satisfies Moreau strict convexity and achieves asymptotic consensus. -/
theorem singleIntegrator_achievesAsymptoticConsensus_continuous {B_conn : ℕ} (hℓ : 0 < ℓ)
    {G : ℕ → _root_.Digraph (Fin ℓ)} (hG : Digraph.HasJointSpanningTree G B_conn)
    {S : _root_.Digraph (Fin ℓ) → AgentState ℓ d → Fin ℓ → Set (EuclideanSpace ℝ (Fin d))}
    {Φ : _root_.Digraph (Fin ℓ) → AgentState ℓ d → AgentState ℓ d}
    (hcont : ∀ H, Continuous (Φ H))
    (hsub : ∀ H x i, S H x i ⊆ localHull H x i)
    (hri : ∀ H x i, SatisfiesRIExistence (localHull H x i) (S H x i))
    (hsel : ∀ H x i, IsLexicographicSelection (localHull H x i) (S H x i) (Φ H x i))
    {z : ℕ → AgentState ℓ d} (hz : ∀ j, z (j + 1) = Φ (G j) (z j)) :
    SatisfiesMoreauStrictConvexity G z ∧ AchievesAsymptoticConsensus z :=
  achievesAsymptoticConsensus_of_lexicographicDMPC_continuous hℓ hG hcont hsub hri hsel hz

end SingleIntegrator

/-! ## 3. Explicit Horizon and Automatic RI Existence for Double-Integrators -/

section DoubleIntegrator

variable {ℓ d : ℕ}

/-- Lifted position-velocity state space `ℝ^d × ℝ^d` for a discrete-time double-integrator agent. -/
abbrev DoubleIntegratorState (d : ℕ) :=
  EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)

/-- Position projection `r` of a double-integrator state `(r, v)`. -/
def doubleIntegratorPos (x : DoubleIntegratorState d) : EuclideanSpace ℝ (Fin d) := x.1
theorem doubleIntegratorPos_def (x : DoubleIntegratorState d) :
    doubleIntegratorPos x = x.1 := rfl
@[simp] theorem doubleIntegratorPos_mk (r v : EuclideanSpace ℝ (Fin d)) :
    doubleIntegratorPos (r, v) = r := rfl

/-- Velocity projection `v` of a double-integrator state `(r, v)`. -/
def doubleIntegratorVel (x : DoubleIntegratorState d) : EuclideanSpace ℝ (Fin d) := x.2
theorem doubleIntegratorVel_def (x : DoubleIntegratorState d) :
    doubleIntegratorVel x = x.2 := rfl
@[simp] theorem doubleIntegratorVel_mk (r v : EuclideanSpace ℝ (Fin d)) :
    doubleIntegratorVel (r, v) = v := rfl

/-- Discrete-time double-integrator dynamics `(r, v) ↦ (r + v, v + u)`. -/
def doubleIntegratorDynamics (x : DoubleIntegratorState d)
    (u : EuclideanSpace ℝ (Fin d)) : DoubleIntegratorState d :=
  (x.1 + x.2, x.2 + u)
theorem doubleIntegratorDynamics_def (x : DoubleIntegratorState d)
    (u : EuclideanSpace ℝ (Fin d)) :
    doubleIntegratorDynamics x u = (x.1 + x.2, x.2 + u) := rfl

/-- Rollout of `doubleIntegratorDynamics` from `(r₀, v₀)` under input sequence `u`. -/
def doubleIntegratorRollout (r₀ v₀ : EuclideanSpace ℝ (Fin d))
    (u : ℕ → EuclideanSpace ℝ (Fin d)) : ℕ → DoubleIntegratorState d
  | 0 => (r₀, v₀)
  | k + 1 => doubleIntegratorDynamics (doubleIntegratorRollout r₀ v₀ u k) (u k)
@[simp] theorem doubleIntegratorRollout_zero (r₀ v₀ : EuclideanSpace ℝ (Fin d))
    (u : ℕ → EuclideanSpace ℝ (Fin d)) :
    doubleIntegratorRollout r₀ v₀ u 0 = (r₀, v₀) := rfl
@[simp] theorem doubleIntegratorRollout_succ (r₀ v₀ : EuclideanSpace ℝ (Fin d))
    (u : ℕ → EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    doubleIntegratorRollout r₀ v₀ u (k + 1) =
      doubleIntegratorDynamics (doubleIntegratorRollout r₀ v₀ u k) (u k) := rfl
theorem doubleIntegratorRollout_def (r₀ v₀ : EuclideanSpace ℝ (Fin d))
    (u : ℕ → EuclideanSpace ℝ (Fin d)) :
    doubleIntegratorRollout r₀ v₀ u =
      Nat.rec (r₀, v₀) (fun k x ↦ doubleIntegratorDynamics x (u k)) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih => rw [doubleIntegratorRollout_succ, ih]

/-- Additivity of `doubleIntegratorRollout` across concatenated time intervals `k + m`. -/
theorem doubleIntegratorRollout_add (r₀ v₀ : EuclideanSpace ℝ (Fin d))
    (u : ℕ → EuclideanSpace ℝ (Fin d)) (k m : ℕ) :
    doubleIntegratorRollout r₀ v₀ u (k + m) =
      doubleIntegratorRollout
        (doubleIntegratorRollout r₀ v₀ u k).1
        (doubleIntegratorRollout r₀ v₀ u k).2
        (fun t ↦ u (k + t)) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [← Nat.add_assoc, doubleIntegratorRollout_succ, doubleIntegratorRollout_succ, ih]

/-- Congruence of `doubleIntegratorRollout` when two input sequences agree on `t < M`. -/
theorem doubleIntegratorRollout_congr (r₀ v₀ : EuclideanSpace ℝ (Fin d))
    {u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin d)} (M : ℕ)
    (h : ∀ t < M, u₁ t = u₂ t) :
    doubleIntegratorRollout r₀ v₀ u₁ M = doubleIntegratorRollout r₀ v₀ u₂ M := by
  induction M with
  | zero => rfl
  | succ M ih =>
    rw [doubleIntegratorRollout_succ, doubleIntegratorRollout_succ,
      ih (fun t ht ↦ h t (Nat.lt_succ_of_lt ht)), h M (Nat.lt_succ_self M)]

/-- Closed-form velocity and position under constant acceleration `c` for `k` steps. -/
private theorem doubleIntegratorRollout_const (r₀ v₀ c : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
    doubleIntegratorRollout r₀ v₀ (fun _ ↦ c) k =
      (r₀ + (k : ℝ) • v₀ + (((k * (k - 1)) / 2 : ℕ) : ℝ) • c, v₀ + (k : ℝ) • c) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [doubleIntegratorRollout_succ, ih, doubleIntegratorDynamics_def]
    ext1
    · dsimp only
      have htri : (k + 1) * (k + 1 - 1) / 2 = k * (k - 1) / 2 + k := by
        cases k with
        | zero => simp
        | succ k' =>
          have hlin : (k' + 1 + 1) * (k' + 1 + 1 - 1) =
              (k' + 1) * (k' + 1 - 1) + (k' + 1) * 2 := by
            simp only [Nat.add_sub_cancel]
            ring
          rw [hlin, Nat.add_mul_div_right _ _ (by decide : 0 < 2)]
      rw [htri]
      push_cast
      module
    · dsimp only
      push_cast
      module

/-- Position-OCP feasibility predicate for a double-integrator agent: inputs stay in `{u | ‖u‖ ≤
u_max}`, terminal
position lies in `C`, and terminal position satisfies `‖r(M) - rbar‖ ≤ α ‖r_init - rbar‖`. -/
def IsDoubleIntegratorPositionOCPFeasible (u_max : ℝ) (α : ℝ → ℝ) (M : ℕ)
    (r_init v_init rbar : EuclideanSpace ℝ (Fin d))
    (C : Set (EuclideanSpace ℝ (Fin d))) (u : Fin M → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ k : Fin M, ‖u k‖ ≤ u_max) ∧
    (doubleIntegratorRollout r_init v_init (extendControl u) M).1 ∈ C ∧
    ‖(doubleIntegratorRollout r_init v_init (extendControl u) M).1 - rbar‖ ≤ α ‖r_init - rbar‖
theorem isDoubleIntegratorPositionOCPFeasible_def (u_max : ℝ) (α : ℝ → ℝ) (M : ℕ)
    (r_init v_init rbar : EuclideanSpace ℝ (Fin d))
    (C : Set (EuclideanSpace ℝ (Fin d))) (u : Fin M → EuclideanSpace ℝ (Fin d)) :
    IsDoubleIntegratorPositionOCPFeasible u_max α M r_init v_init rbar C u =
      ((∀ k : Fin M, ‖u k‖ ≤ u_max) ∧
        (doubleIntegratorRollout r_init v_init (extendControl u) M).1 ∈ C ∧
        ‖(doubleIntegratorRollout r_init v_init (extendControl u) M).1 - rbar‖ ≤
          α ‖r_init - rbar‖) := rfl
@[simp] theorem isDoubleIntegratorPositionOCPFeasible_iff (u_max : ℝ) (α : ℝ → ℝ) (M : ℕ)
    (r_init v_init rbar : EuclideanSpace ℝ (Fin d))
    (C : Set (EuclideanSpace ℝ (Fin d))) (u : Fin M → EuclideanSpace ℝ (Fin d)) :
    IsDoubleIntegratorPositionOCPFeasible u_max α M r_init v_init rbar C u ↔
      (∀ k : Fin M, ‖u k‖ ≤ u_max) ∧
        (doubleIntegratorRollout r_init v_init (extendControl u) M).1 ∈ C ∧
        ‖(doubleIntegratorRollout r_init v_init (extendControl u) M).1 - rbar‖ ≤
          α ‖r_init - rbar‖ := Iff.rfl

/-- The feasible terminal position set induced by the double-integrator position OCP. -/
def doubleIntegratorFeasibleTerminalSet (u_max : ℝ) (α : ℝ → ℝ) (M : ℕ)
    (r_init v_init rbar : EuclideanSpace ℝ (Fin d))
    (C : Set (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  {ξ | ∃ u : Fin M → EuclideanSpace ℝ (Fin d),
    IsDoubleIntegratorPositionOCPFeasible u_max α M r_init v_init rbar C u ∧
    (doubleIntegratorRollout r_init v_init (extendControl u) M).1 = ξ}
theorem doubleIntegratorFeasibleTerminalSet_def (u_max : ℝ) (α : ℝ → ℝ) (M : ℕ)
    (r_init v_init rbar : EuclideanSpace ℝ (Fin d))
    (C : Set (EuclideanSpace ℝ (Fin d))) :
    doubleIntegratorFeasibleTerminalSet u_max α M r_init v_init rbar C =
      {ξ | ∃ u : Fin M → EuclideanSpace ℝ (Fin d),
        IsDoubleIntegratorPositionOCPFeasible u_max α M r_init v_init rbar C u ∧
        (doubleIntegratorRollout r_init v_init (extendControl u) M).1 = ξ} := rfl
@[simp] theorem mem_doubleIntegratorFeasibleTerminalSet_iff (u_max : ℝ) (α : ℝ → ℝ) (M : ℕ)
    (r_init v_init rbar : EuclideanSpace ℝ (Fin d))
    (C : Set (EuclideanSpace ℝ (Fin d))) (ξ : EuclideanSpace ℝ (Fin d)) :
    ξ ∈ doubleIntegratorFeasibleTerminalSet u_max α M r_init v_init rbar C ↔
      ∃ u : Fin M → EuclideanSpace ℝ (Fin d),
        IsDoubleIntegratorPositionOCPFeasible u_max α M r_init v_init rbar C u ∧
        (doubleIntegratorRollout r_init v_init (extendControl u) M).1 = ξ := Iff.rfl

/-- Uncorrected horizon lower bound
$\max\{2, \lceil 2 v_{\max} / u_{\min} \rceil + 2 \lceil \sqrt{V_r(0) / u_{\min}} \rceil\}$
written in `\label{eq:M_DI}` (valid when $v_{\max} = 0$, but omitting the Phase-1 velocity-reset
drift when $v_{\max} > 0$). -/
noncomputable def doubleIntegratorHorizon (r₀ : AgentState ℓ d) (v_max u_min : ℝ) : ℕ :=
  max 2 (⌈2 * v_max / u_min⌉₊ + 2 * ⌈Real.sqrt (disagreementDiam r₀ / u_min)⌉₊)
theorem doubleIntegratorHorizon_def (r₀ : AgentState ℓ d) (v_max u_min : ℝ) :
    doubleIntegratorHorizon r₀ v_max u_min =
      max 2 (⌈2 * v_max / u_min⌉₊ + 2 * ⌈Real.sqrt (disagreementDiam r₀ / u_min)⌉₊) := rfl

/-- Repaired horizon lower bound for double-integrator multi-step MPC accounting for the Phase-1
velocity-reset drift $\frac{M_1 + 1}{2} v_{\max}$ in $M_2$; reduces to `doubleIntegratorHorizon`
when $v_{\max} = 0$. -/
noncomputable def doubleIntegratorRestHorizon (r₀ : AgentState ℓ d) (v_max u_min : ℝ) : ℕ :=
  let M₁ := ⌈2 * v_max / u_min⌉₊
  let M₂ := ⌈Real.sqrt ((disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max) / u_min)⌉₊
  max 2 (M₁ + 2 * M₂)
theorem doubleIntegratorRestHorizon_def (r₀ : AgentState ℓ d) (v_max u_min : ℝ) :
    doubleIntegratorRestHorizon r₀ v_max u_min =
      let M₁ := ⌈2 * v_max / u_min⌉₊
      let M₂ := ⌈Real.sqrt ((disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max) / u_min)⌉₊
      max 2 (M₁ + 2 * M₂) := rfl

/-- When $v_{\max} = 0$, `doubleIntegratorRestHorizon` agrees with `doubleIntegratorHorizon`. -/
theorem doubleIntegratorRestHorizon_zero (r₀ : AgentState ℓ d) (u_min : ℝ) :
    doubleIntegratorRestHorizon r₀ 0 u_min = doubleIntegratorHorizon r₀ 0 u_min := by
  simp [doubleIntegratorRestHorizon, doubleIntegratorHorizon]

/-- Three-phase rest-to-rest steering sequence for a double-integrator:
Phase 1 (`0 ≤ k < M₁`) resets initial velocity `v_init` to `0` using `-v_init / M₁`;
Phase 2 (`M₁ ≤ k < M₁ + 2 M₂`) performs a symmetric accelerate/decelerate translation by
`Δr = rbar - r(M₁)` using `±Δr / M₂²`;
Phase 3 (`M₁ + 2 M₂ ≤ k < M`) coasts with zero acceleration. -/
noncomputable def doubleIntegratorRestToRest (M₁ M₂ M : ℕ)
    (r_init v_init rbar : EuclideanSpace ℝ (Fin d)) : Fin M → EuclideanSpace ℝ (Fin d) :=
  fun k ↦
    let r₁ := (doubleIntegratorRollout r_init v_init
      (fun _ ↦ if M₁ = 0 then 0 else -(((M₁ : ℝ)⁻¹) • v_init)) M₁).1
    let Δr := rbar - r₁
    if k.val < M₁ then
      if M₁ = 0 then 0 else -(((M₁ : ℝ)⁻¹) • v_init)
    else if k.val < M₁ + M₂ then
      if M₂ = 0 then 0 else (((M₂ : ℝ) ^ 2)⁻¹) • Δr
    else if k.val < M₁ + 2 * M₂ then
      if M₂ = 0 then 0 else -((((M₂ : ℝ) ^ 2)⁻¹) • Δr)
    else 0
theorem doubleIntegratorRestToRest_def (M₁ M₂ M : ℕ)
    (r_init v_init rbar : EuclideanSpace ℝ (Fin d)) :
    doubleIntegratorRestToRest M₁ M₂ M r_init v_init rbar =
      fun k ↦
        let r₁ := (doubleIntegratorRollout r_init v_init
          (fun _ ↦ if M₁ = 0 then 0 else -(((M₁ : ℝ)⁻¹) • v_init)) M₁).1
        let Δr := rbar - r₁
        if k.val < M₁ then
          if M₁ = 0 then 0 else -(((M₁ : ℝ)⁻¹) • v_init)
        else if k.val < M₁ + M₂ then
          if M₂ = 0 then 0 else (((M₂ : ℝ) ^ 2)⁻¹) • Δr
        else if k.val < M₁ + 2 * M₂ then
          if M₂ = 0 then 0 else -((((M₂ : ℝ) ^ 2)⁻¹) • Δr)
        else 0 := rfl

private theorem doubleIntegratorRestToRest_endpoint {M₁ M₂ M : ℕ} (hM : M₁ + 2 * M₂ ≤ M)
    (r_init v_init rbar : EuclideanSpace ℝ (Fin d))
    (hv_zero : M₁ = 0 → v_init = 0)
    (hΔ_zero : M₂ = 0 →
      rbar = (doubleIntegratorRollout r_init v_init
        (fun _ ↦ if M₁ = 0 then 0 else -(((M₁ : ℝ)⁻¹) • v_init)) M₁).1) :
    doubleIntegratorRollout r_init v_init
      (extendControl (doubleIntegratorRestToRest M₁ M₂ M r_init v_init rbar)) M =
      (rbar, 0) := by
  let a₁ : EuclideanSpace ℝ (Fin d) := if M₁ = 0 then 0 else -(((M₁ : ℝ)⁻¹) • v_init)
  let r₁ := (doubleIntegratorRollout r_init v_init (fun _ ↦ a₁) M₁).1
  let Δr := rbar - r₁
  let a₂ : EuclideanSpace ℝ (Fin d) := if M₂ = 0 then 0 else (((M₂ : ℝ) ^ 2)⁻¹) • Δr
  let uExt := extendControl (doubleIntegratorRestToRest M₁ M₂ M r_init v_init rbar)
  have hr₁_eq : r₁ = (doubleIntegratorRollout r_init v_init
      (fun _ ↦ if M₁ = 0 then 0 else -(((M₁ : ℝ)⁻¹) • v_init)) M₁).1 := rfl
  have h1 : doubleIntegratorRollout r_init v_init uExt M₁ = (r₁, 0) := by
    have hc : doubleIntegratorRollout r_init v_init uExt M₁ =
        doubleIntegratorRollout r_init v_init (fun _ ↦ a₁) M₁ := by
      refine doubleIntegratorRollout_congr r_init v_init M₁ fun t ht ↦ ?_
      have htM : t < M := lt_of_lt_of_le ht (le_trans (Nat.le_add_right M₁ _) hM)
      dsimp only [uExt]
      rw [extendControl_of_lt _ htM]
      dsimp only [doubleIntegratorRestToRest]
      simp only [ht, ↓reduceIte]
      rfl
    rw [hc]
    ext1
    · rfl
    · rw [doubleIntegratorRollout_const]
      dsimp only [a₁]
      split_ifs with hM₁
      · simp [hv_zero hM₁]
      · have hne : (M₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM₁
        rw [smul_neg, smul_smul, mul_inv_cancel₀ hne, one_smul, add_neg_cancel]
  have h2 : doubleIntegratorRollout r_init v_init uExt (M₁ + M₂) =
      (r₁ + (((M₂ * (M₂ - 1)) / 2 : ℕ) : ℝ) • a₂, (M₂ : ℝ) • a₂) := by
    rw [doubleIntegratorRollout_add, h1]
    have hc : doubleIntegratorRollout r₁ 0 (fun t ↦ uExt (M₁ + t)) M₂ =
        doubleIntegratorRollout r₁ 0 (fun _ ↦ a₂) M₂ := by
      refine doubleIntegratorRollout_congr r₁ 0 M₂ fun t ht ↦ ?_
      have htM : M₁ + t < M := by omega
      have h1' : ¬ (M₁ + t < M₁) := by omega
      have h2' : M₁ + t < M₁ + M₂ := by omega
      dsimp only [uExt]
      rw [extendControl_of_lt _ htM]
      dsimp only [doubleIntegratorRestToRest]
      simp only [h1', h2', ↓reduceIte]
      rfl
    rw [hc, doubleIntegratorRollout_const]
    simp
  have h3 : doubleIntegratorRollout r_init v_init uExt (M₁ + 2 * M₂) = (rbar, 0) := by
    have hsplit : M₁ + 2 * M₂ = (M₁ + M₂) + M₂ := by omega
    rw [hsplit, doubleIntegratorRollout_add, h2]
    have hc : doubleIntegratorRollout
        (r₁ + (((M₂ * (M₂ - 1)) / 2 : ℕ) : ℝ) • a₂) ((M₂ : ℝ) • a₂)
        (fun t ↦ uExt ((M₁ + M₂) + t)) M₂ =
        doubleIntegratorRollout
          (r₁ + (((M₂ * (M₂ - 1)) / 2 : ℕ) : ℝ) • a₂) ((M₂ : ℝ) • a₂)
          (fun _ ↦ -a₂) M₂ := by
      refine doubleIntegratorRollout_congr _ _ M₂ fun t ht ↦ ?_
      have htM : M₁ + M₂ + t < M := by omega
      have h1' : ¬ (M₁ + M₂ + t < M₁) := by omega
      have h2' : ¬ (M₁ + M₂ + t < M₁ + M₂) := by omega
      have h3' : M₁ + M₂ + t < M₁ + 2 * M₂ := by omega
      dsimp only [uExt]
      rw [extendControl_of_lt _ htM]
      dsimp only [doubleIntegratorRestToRest]
      simp only [h1', h2', h3', ↓reduceIte]
      dsimp only [a₂]
      change (if M₂ = 0 then (0 : EuclideanSpace ℝ (Fin d))
        else -((((M₂ : ℝ) ^ 2)⁻¹) • (rbar - r₁))) =
        -(if M₂ = 0 then (0 : EuclideanSpace ℝ (Fin d))
          else (((M₂ : ℝ) ^ 2)⁻¹) • Δr)
      split_ifs <;> simp [Δr]
    rw [hc, doubleIntegratorRollout_const]
    ext1
    · dsimp only [a₂, Δr]
      split_ifs with hM₂
      · simp only [smul_zero, add_zero, neg_zero]
        exact (hr₁_eq.trans (hΔ_zero hM₂).symm)
      · have hne : (M₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hM₂
        calc r₁ + (((M₂ * (M₂ - 1)) / 2 : ℕ) : ℝ) • (((M₂ : ℝ) ^ 2)⁻¹ • (rbar - r₁)) +
              (M₂ : ℝ) • ((M₂ : ℝ) • (((M₂ : ℝ) ^ 2)⁻¹ • (rbar - r₁))) +
              (((M₂ * (M₂ - 1)) / 2 : ℕ) : ℝ) • -(((M₂ : ℝ) ^ 2)⁻¹ • (rbar - r₁))
            = r₁ + ((M₂ : ℝ) * (M₂ : ℝ) * (((M₂ : ℝ) ^ 2)⁻¹)) • (rbar - r₁) := by module
          _ = r₁ + (1 : ℝ) • (rbar - r₁) := by
              congr 2
              field_simp [hne]
          _ = rbar := by module
    · dsimp only
      rw [smul_neg, add_neg_cancel]
  obtain ⟨k_rem, rfl⟩ := Nat.exists_eq_add_of_le hM
  rw [doubleIntegratorRollout_add, h3]
  have hc : doubleIntegratorRollout rbar 0 (fun t ↦ uExt (M₁ + 2 * M₂ + t)) k_rem =
      doubleIntegratorRollout rbar 0 (fun _ ↦ 0) k_rem := by
    refine doubleIntegratorRollout_congr rbar 0 k_rem fun t ht ↦ ?_
    have htM : M₁ + 2 * M₂ + t < M₁ + 2 * M₂ + k_rem := by omega
    have h1' : ¬ (M₁ + 2 * M₂ + t < M₁) := by omega
    have h2' : ¬ (M₁ + 2 * M₂ + t < M₁ + M₂) := by omega
    have h3' : ¬ (M₁ + 2 * M₂ + t < M₁ + 2 * M₂) := by omega
    dsimp only [uExt]
    rw [extendControl_of_lt _ htM]
    dsimp only [doubleIntegratorRestToRest]
    simp only [h1', h2', h3', ↓reduceIte]
  rw [hc, doubleIntegratorRollout_const]
  simp

private theorem doubleIntegrator_phase1_drift_le {M₁ : ℕ}
    (r_init v_init : EuclideanSpace ℝ (Fin d)) {v_max : ℝ}
    (hv_nonneg : 0 ≤ v_max) (hv_bound : ‖v_init‖ ≤ v_max) :
    let a₁ : EuclideanSpace ℝ (Fin d) := if M₁ = 0 then 0 else -(((M₁ : ℝ)⁻¹) • v_init)
    ‖(doubleIntegratorRollout r_init v_init (fun _ ↦ a₁) M₁).1 - r_init‖ ≤
      (((M₁ : ℝ) + 1) / 2) * v_max := by
  intro a₁
  rw [doubleIntegratorRollout_const]
  dsimp only [a₁]
  split_ifs with hM₁
  · subst hM₁; simp [hv_nonneg]
  · have hM₁_ge1 : (1 : ℕ) ≤ M₁ := Nat.one_le_iff_ne_zero.mpr hM₁
    have hM₁_pos : (0 : ℝ) < M₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM₁)
    have htri_nat : 2 * (M₁ * (M₁ - 1) / 2) = M₁ * (M₁ - 1) :=
      Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self M₁)
    have htri_real : ((M₁ * (M₁ - 1) / 2 : ℕ) : ℝ) = (M₁ : ℝ) * ((M₁ : ℝ) - 1) / 2 := by
      have hcast : (2 : ℝ) * ((M₁ * (M₁ - 1) / 2 : ℕ) : ℝ) = (M₁ : ℝ) * ((M₁ : ℝ) - 1) := by
        exact_mod_cast htri_nat
      linarith
    have hvec : r_init + (M₁ : ℝ) • v_init +
        (((M₁ * (M₁ - 1) / 2 : ℕ) : ℝ) • -(((M₁ : ℝ)⁻¹) • v_init)) - r_init =
        (((M₁ : ℝ) + 1) / 2) • v_init := by
      rw [htri_real, smul_neg, smul_smul, add_assoc, add_sub_cancel_left, ← sub_eq_add_neg,
        ← sub_smul]
      congr 1
      field_simp [hM₁_pos.ne']
      ring
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left hv_bound (by linarith)

/-- Corollary 3(a)–(b) (single-step, repaired horizon): if `0 < u_min ≤ u_max`,
`M ≥ doubleIntegratorRestHorizon r₀ v_max u_min`, `disagreementDiam r ≤ disagreementDiam r₀`, and
`‖v i‖ ≤ v_max` (`0 ≤ v_max`), then the three-phase rest-to-rest steering sequence to
`localBarycenter G r i` is position-OCP feasible and places `localBarycenter G r i` in
`doubleIntegratorFeasibleTerminalSet ∩ intrinsicInterior ℝ C_i`. -/
theorem doubleIntegrator_isPositionOCPFeasible_step (G : _root_.Digraph (Fin ℓ))
    (r₀ r v : AgentState ℓ d) (i : Fin ℓ) {v_max u_min u_max : ℝ}
    (hv_nonneg : 0 ≤ v_max) (hv_bound : ‖v i‖ ≤ v_max)
    (hu_min : 0 < u_min) (hu_le : u_min ≤ u_max)
    {M : ℕ} (hM : doubleIntegratorRestHorizon r₀ v_max u_min ≤ M)
    (hdiam : disagreementDiam r ≤ disagreementDiam r₀)
    {α : ℝ → ℝ} (hα : 0 ≤ α ‖r i - localBarycenter G r i‖) :
    let M₁ := ⌈2 * v_max / u_min⌉₊
    let M₂ := ⌈Real.sqrt ((disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max) / u_min)⌉₊
    IsDoubleIntegratorPositionOCPFeasible u_max α M (r i) (v i)
      (localBarycenter G r i) (localHull G r i)
      (doubleIntegratorRestToRest M₁ M₂ M (r i) (v i) (localBarycenter G r i)) ∧
    localBarycenter G r i ∈
      doubleIntegratorFeasibleTerminalSet u_max α M (r i) (v i)
        (localBarycenter G r i) (localHull G r i) := by
  intro M₁ M₂
  have hM_sum : M₁ + 2 * M₂ ≤ M := (le_max_right 2 _).trans hM
  let a₁ : EuclideanSpace ℝ (Fin d) := if M₁ = 0 then 0 else -(((M₁ : ℝ)⁻¹) • v i)
  let r₁ := (doubleIntegratorRollout (r i) (v i) (fun _ ↦ a₁) M₁).1
  let Δr := localBarycenter G r i - r₁
  have ha₁_bound : ‖a₁‖ ≤ u_max := by
    dsimp only [a₁]
    split_ifs with hM₁
    · rw [norm_zero]; exact le_trans hu_min.le hu_le
    · have hM₁_pos : (0 : ℝ) < M₁ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM₁)
      have hv_div : 2 * v_max / u_min ≤ M₁ := Nat.ceil_le.mp le_rfl
      have hv_mul : 2 * v_max ≤ (M₁ : ℝ) * u_min := (div_le_iff₀ hu_min).mp hv_div
      simp only [norm_neg, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr hM₁_pos.le)]
      rw [inv_mul_le_iff₀ hM₁_pos]
      calc ‖v i‖ ≤ v_max := hv_bound
        _ ≤ 2 * v_max := by linarith
        _ ≤ (M₁ : ℝ) * u_min := hv_mul
        _ ≤ (M₁ : ℝ) * u_max := mul_le_mul_of_nonneg_left hu_le hM₁_pos.le
  have hΔr_norm : ‖Δr‖ ≤ disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max := by
    have hsplit : Δr = (localBarycenter G r i - r i) - (r₁ - r i) := by
      dsimp only [Δr]; abel
    rw [hsplit]
    calc ‖(localBarycenter G r i - r i) - (r₁ - r i)‖
        ≤ ‖localBarycenter G r i - r i‖ + ‖r₁ - r i‖ := norm_sub_le _ _
      _ ≤ disagreementDiam r + (((M₁ : ℝ) + 1) / 2) * v_max :=
          add_le_add (norm_localBarycenter_sub_self_le_disagreementDiam G r i)
            (doubleIntegrator_phase1_drift_le (r i) (v i) hv_nonneg hv_bound)
      _ ≤ disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max :=
          add_le_add hdiam le_rfl
  have ha₂_bound :
      ‖if M₂ = 0 then (0 : EuclideanSpace ℝ (Fin d)) else (((M₂ : ℝ) ^ 2)⁻¹) • Δr‖ ≤ u_max := by
    split_ifs with hM₂
    · rw [norm_zero]; exact le_trans hu_min.le hu_le
    · have hM₂_pos : (0 : ℝ) < M₂ := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hM₂)
      have hsq_pos : (0 : ℝ) < (M₂ : ℝ) ^ 2 := sq_pos_of_pos hM₂_pos
      have hnum_nonneg :
          0 ≤ (disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max) / u_min :=
        div_nonneg (add_nonneg (disagreementDiam_nonneg r₀) (by positivity)) hu_min.le
      have hceil : Real.sqrt ((disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max) / u_min) ≤ M₂ :=
        Nat.ceil_le.mp le_rfl
      have hsq_le :
          (disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max) / u_min ≤ (M₂ : ℝ) ^ 2 := by
        calc (disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max) / u_min
            = (Real.sqrt ((disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max) / u_min)) ^ 2 :=
              (Real.sq_sqrt hnum_nonneg).symm
          _ ≤ (M₂ : ℝ) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hceil 2
      have hmul : disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max ≤ (M₂ : ℝ) ^ 2 * u_min :=
        (div_le_iff₀ hu_min).mp hsq_le
      simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hsq_pos.le)]
      rw [inv_mul_le_iff₀ hsq_pos]
      calc ‖Δr‖ ≤ disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max := hΔr_norm
        _ ≤ (M₂ : ℝ) ^ 2 * u_min := hmul
        _ ≤ (M₂ : ℝ) ^ 2 * u_max := mul_le_mul_of_nonneg_left hu_le hsq_pos.le
  have hu_bound : ∀ k : Fin M,
      ‖doubleIntegratorRestToRest M₁ M₂ M (r i) (v i) (localBarycenter G r i) k‖ ≤ u_max := by
    intro k
    dsimp only [doubleIntegratorRestToRest]
    by_cases h1 : k.val < M₁
    · simp only [h1, ↓reduceIte]; exact ha₁_bound
    · by_cases h2 : k.val < M₁ + M₂
      · simp only [h1, h2, ↓reduceIte]; exact ha₂_bound
      · by_cases h3 : k.val < M₁ + 2 * M₂
        · simp only [h1, h2, h3, ↓reduceIte]
          by_cases hM₂ : M₂ = 0
          · simp only [hM₂, ↓reduceIte, norm_zero]; exact le_trans hu_min.le hu_le
          · simp only [hM₂, ↓reduceIte, norm_neg]
            simpa [hM₂] using ha₂_bound
        · simp only [h1, h2, h3, ↓reduceIte, norm_zero]; exact le_trans hu_min.le hu_le
  have hv_zero : M₁ = 0 → v i = 0 := by
    intro hM₁
    have hle0 : 2 * v_max / u_min ≤ 0 := by
      have hceil : 2 * v_max / u_min ≤ (M₁ : ℝ) := Nat.ceil_le.mp le_rfl
      simpa [hM₁] using hceil
    have hv0 : v_max ≤ 0 := by
      have : 2 * v_max ≤ 0 * u_min := (div_le_iff₀ hu_min).mp hle0
      linarith
    exact norm_le_zero_iff.mp (hv_bound.trans hv0)
  have hΔ_zero : M₂ = 0 → localBarycenter G r i = r₁ := by
    intro hM₂
    have hnum_nonneg :
        0 ≤ (disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max) / u_min :=
      div_nonneg (add_nonneg (disagreementDiam_nonneg r₀) (by positivity)) hu_min.le
    have hle0 :
        Real.sqrt ((disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max) / u_min) ≤ 0 := by
      have hceil :
          Real.sqrt ((disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max) / u_min) ≤ (M₂ : ℝ) :=
        Nat.ceil_le.mp le_rfl
      simpa [hM₂] using hceil
    have hdiv0 : (disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max) / u_min ≤ 0 := by
      calc (disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max) / u_min
          = (Real.sqrt ((disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max) / u_min)) ^ 2 :=
            (Real.sq_sqrt hnum_nonneg).symm
        _ ≤ 0 ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle0 2
        _ = 0 := by norm_num
    have hsum0 : disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max ≤ 0 := by
      have : disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max ≤ 0 * u_min :=
        (div_le_iff₀ hu_min).mp hdiv0
      linarith
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (hΔr_norm.trans hsum0))
  have hend : (doubleIntegratorRollout (r i) (v i)
      (extendControl (doubleIntegratorRestToRest M₁ M₂ M (r i) (v i) (localBarycenter G r i)))
      M).1 = localBarycenter G r i :=
    congrArg Prod.fst
      (doubleIntegratorRestToRest_endpoint hM_sum (r i) (v i) (localBarycenter G r i)
        hv_zero hΔ_zero)
  have hfeas : IsDoubleIntegratorPositionOCPFeasible u_max α M (r i) (v i)
      (localBarycenter G r i) (localHull G r i)
      (doubleIntegratorRestToRest M₁ M₂ M (r i) (v i) (localBarycenter G r i)) := by
    refine ⟨hu_bound, ?_, ?_⟩
    · rw [hend]; exact localBarycenter_mem_localHull G r i
    · rw [hend, sub_self, norm_zero]; exact hα
  exact ⟨hfeas, ⟨_, hfeas, hend⟩⟩

/-- Corollary 3(a) rest-to-rest endpoint: under the same hypotheses as
`doubleIntegrator_isPositionOCPFeasible_step`, the three-phase rest-to-rest steering sequence
is position-OCP feasible and terminates at `(localBarycenter G r i, 0)` (zero terminal velocity). -/
theorem doubleIntegrator_restToRest_step_endpoint (G : _root_.Digraph (Fin ℓ))
    (r₀ r v : AgentState ℓ d) (i : Fin ℓ) {v_max u_min u_max : ℝ}
    (hv_nonneg : 0 ≤ v_max) (hv_bound : ‖v i‖ ≤ v_max)
    (hu_min : 0 < u_min) (hu_le : u_min ≤ u_max)
    {M : ℕ} (hM : doubleIntegratorRestHorizon r₀ v_max u_min ≤ M)
    (hdiam : disagreementDiam r ≤ disagreementDiam r₀)
    {α : ℝ → ℝ} (hα : 0 ≤ α ‖r i - localBarycenter G r i‖) :
    let M₁ := ⌈2 * v_max / u_min⌉₊
    let M₂ := ⌈Real.sqrt ((disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max) / u_min)⌉₊
    IsDoubleIntegratorPositionOCPFeasible u_max α M (r i) (v i)
      (localBarycenter G r i) (localHull G r i)
      (doubleIntegratorRestToRest M₁ M₂ M (r i) (v i) (localBarycenter G r i)) ∧
    doubleIntegratorRollout (r i) (v i)
      (extendControl (doubleIntegratorRestToRest M₁ M₂ M (r i) (v i) (localBarycenter G r i)))
      M = (localBarycenter G r i, 0) := by
  intro M₁ M₂
  refine ⟨(doubleIntegrator_isPositionOCPFeasible_step G r₀ r v i hv_nonneg hv_bound hu_min hu_le
    hM hdiam hα).1, ?_⟩
  have hM_sum : M₁ + 2 * M₂ ≤ M := (le_max_right 2 _).trans hM
  have hv_zero : M₁ = 0 → v i = 0 := by
    intro hM₁
    have hle0 : 2 * v_max / u_min ≤ 0 := by
      have hceil : 2 * v_max / u_min ≤ (M₁ : ℝ) := Nat.ceil_le.mp le_rfl
      simpa [hM₁] using hceil
    have hv0 : v_max ≤ 0 := by
      have : 2 * v_max ≤ 0 * u_min := (div_le_iff₀ hu_min).mp hle0
      linarith
    exact norm_le_zero_iff.mp (hv_bound.trans hv0)
  have hΔ_zero : M₂ = 0 →
      localBarycenter G r i = (doubleIntegratorRollout (r i) (v i)
        (fun _ ↦ if M₁ = 0 then 0 else -(((M₁ : ℝ)⁻¹) • v i)) M₁).1 := by
    intro hM₂
    have hle0 :
        Real.sqrt ((disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max) / u_min) ≤ 0 := by
      have hceil :
          Real.sqrt ((disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max) / u_min) ≤ (M₂ : ℝ) :=
        Nat.ceil_le.mp le_rfl
      simpa [hM₂] using hceil
    have hnum_nonneg :
        0 ≤ (disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max) / u_min :=
      div_nonneg (add_nonneg (disagreementDiam_nonneg r₀) (by positivity)) hu_min.le
    have hdiv0 : (disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max) / u_min ≤ 0 := by
      calc (disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max) / u_min
          = (Real.sqrt ((disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max) / u_min)) ^ 2 :=
            (Real.sq_sqrt hnum_nonneg).symm
        _ ≤ 0 ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hle0 2
        _ = 0 := by norm_num
    have hsum0 : disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max ≤ 0 := by
      have : disagreementDiam r₀ + (((M₁ : ℝ) + 1) / 2) * v_max ≤ 0 * u_min :=
        (div_le_iff₀ hu_min).mp hdiv0
      linarith
    have hnonneg₁ : 0 ≤ disagreementDiam r₀ := disagreementDiam_nonneg r₀
    have hnonneg₂ : 0 ≤ (((M₁ : ℝ) + 1) / 2) * v_max := by positivity
    have hr₁_eq : (doubleIntegratorRollout (r i) (v i)
        (fun _ ↦ if M₁ = 0 then 0 else -(((M₁ : ℝ)⁻¹) • v i)) M₁).1 = r i :=
      sub_eq_zero.mp (norm_le_zero_iff.mp
        ((doubleIntegrator_phase1_drift_le (r i) (v i) hv_nonneg hv_bound).trans (by linarith)))
    have hbar_eq : localBarycenter G r i = r i :=
      sub_eq_zero.mp (norm_le_zero_iff.mp
        ((norm_localBarycenter_sub_self_le_disagreementDiam G r i).trans
          (hdiam.trans (by linarith))))
    exact hbar_eq.trans hr₁_eq.symm
  exact doubleIntegratorRestToRest_endpoint hM_sum (r i) (v i) (localBarycenter G r i)
    hv_zero hΔ_zero

/-- Corollary 3(b): automatic RI existence on `doubleIntegratorFeasibleTerminalSet` whenever
`M ≥ doubleIntegratorRestHorizon r₀ v_max u_min`, `disagreementDiam r ≤ disagreementDiam r₀`,
and `‖v i‖ ≤ v_max`. -/
theorem doubleIntegrator_satisfiesRIExistence_feasible (G : _root_.Digraph (Fin ℓ))
    (r₀ r v : AgentState ℓ d) (i : Fin ℓ) {v_max u_min u_max : ℝ}
    (hv_nonneg : 0 ≤ v_max) (hv_bound : ‖v i‖ ≤ v_max)
    (hu_min : 0 < u_min) (hu_le : u_min ≤ u_max)
    {M : ℕ} (hM : doubleIntegratorRestHorizon r₀ v_max u_min ≤ M)
    (hdiam : disagreementDiam r ≤ disagreementDiam r₀)
    {α : ℝ → ℝ} (hα : 0 ≤ α ‖r i - localBarycenter G r i‖) :
    SatisfiesRIExistence (localHull G r i)
      (doubleIntegratorFeasibleTerminalSet u_max α M (r i) (v i)
        (localBarycenter G r i) (localHull G r i)) := by
  intro _
  obtain ⟨_, hmem⟩ :=
    doubleIntegrator_isPositionOCPFeasible_step G r₀ r v i hv_nonneg hv_bound hu_min hu_le hM
      hdiam hα
  exact ⟨localBarycenter G r i, hmem, localBarycenter_mem_intrinsicInterior_localHull G r i⟩

/-- Corollary 3(a)–(b) (inductive over all outer steps `j ≥ 0`): along any outer double-integrator
trajectory `(r, v)` whose position updates satisfy the terminal hull and contraction constraints
and whose outer-step velocities remain bounded by `v_max`, `disagreementDiam (r j)` is
nonincreasing (`V_r(j) ≤ V_r(0)`), so position-OCP feasibility and `SatisfiesRIExistence` hold at
every `(j, i)`. -/
theorem doubleIntegrator_trajectory_feasible_and_ri {G : ℕ → _root_.Digraph (Fin ℓ)}
    {u_max : Fin ℓ → ℝ} {α : Fin ℓ → ℝ → ℝ} {M : ℕ} {r v : ℕ → AgentState ℓ d}
    {u : ℕ → Fin ℓ → Fin M → EuclideanSpace ℝ (Fin d)}
    (htraj : ∀ j i,
      IsDoubleIntegratorPositionOCPFeasible (u_max i) (α i) M (r j i) (v j i)
        (localBarycenter (G j) (r j) i) (localHull (G j) (r j) i) (u j i) ∧
      (r (j + 1) i, v (j + 1) i) =
        doubleIntegratorRollout (r j i) (v j i) (extendControl (u j i)) M)
    {v_max u_min : ℝ} (hv_nonneg : 0 ≤ v_max) (hv_bound : ∀ j i, ‖v j i‖ ≤ v_max)
    (hu_min : 0 < u_min) (hu_le : ∀ i, u_min ≤ u_max i)
    (hM : doubleIntegratorRestHorizon (r 0) v_max u_min ≤ M)
    (hα : ∀ j i, 0 ≤ α i ‖r j i - localBarycenter (G j) (r j) i‖) (j : ℕ) (i : Fin ℓ) :
    (∃ w : Fin M → EuclideanSpace ℝ (Fin d),
      IsDoubleIntegratorPositionOCPFeasible (u_max i) (α i) M (r j i) (v j i)
        (localBarycenter (G j) (r j) i) (localHull (G j) (r j) i) w) ∧
    SatisfiesRIExistence (localHull (G j) (r j) i)
      (doubleIntegratorFeasibleTerminalSet (u_max i) (α i) M (r j i) (v j i)
        (localBarycenter (G j) (r j) i) (localHull (G j) (r j) i)) := by
  have hantitone : Antitone (fun k ↦ disagreementDiam (r k)) := by
    refine antitone_nat_of_succ_le fun k ↦
      disagreementDiam_le_of_forall_mem_localHull (G k) fun a ↦ ?_
    obtain ⟨hfeas, hnext⟩ := htraj k a
    have hr_eq : r (k + 1) a =
        (doubleIntegratorRollout (r k a) (v k a) (extendControl (u k a)) M).1 :=
      congrArg Prod.fst hnext
    rw [hr_eq]
    exact hfeas.2.1
  have hdiam : disagreementDiam (r j) ≤ disagreementDiam (r 0) := hantitone (Nat.zero_le j)
  obtain ⟨hfeas, _⟩ :=
    doubleIntegrator_isPositionOCPFeasible_step (G j) (r 0) (r j) (v j) i hv_nonneg
      (hv_bound j i) hu_min (hu_le i) hM hdiam (hα j i)
  exact ⟨⟨_, hfeas⟩,
    doubleIntegrator_satisfiesRIExistence_feasible (G j) (r 0) (r j) (v j) i hv_nonneg
      (hv_bound j i) hu_min (hu_le i) hM hdiam (hα j i)⟩

/-- Counterexample showing why `doubleIntegratorHorizon` requires the Phase-1
velocity-reset drift term in `M₂` when `v_max > 0`: for `ℓ = 2` agents in `ℝ¹` starting at
`r₁(0) = r₂(0) = 0`, `v₁(0) = 1`, `v₂(0) = 0` with `u_min = 1`, `doubleIntegratorHorizon` yields
`M = 2`, yet `r₁(2) = 2 + u₁(0) ≥ 1 > 0`, so no input sequence with `‖u₁(k)‖ ≤ 1` satisfies
`r₁(2) ∈ localHull = {0}`. -/
theorem exists_counterexample_doubleIntegrator_uncorrectedHorizon :
    ∃ (r₀ v₀ : AgentState 2 1) (G : _root_.Digraph (Fin 2)),
      disagreementDiam r₀ = 0 ∧
      ‖v₀ 0‖ = 1 ∧ ‖v₀ 1‖ = 0 ∧
      doubleIntegratorHorizon r₀ 1 1 = 2 ∧
      ∀ (α : ℝ → ℝ) (u : Fin 2 → EuclideanSpace ℝ (Fin 1)),
        ¬ IsDoubleIntegratorPositionOCPFeasible 1 α 2 (r₀ 0) (v₀ 0)
          (localBarycenter G r₀ 0) (localHull G r₀ 0) u := by
  let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have he_norm : ‖e‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e]
  let r₀ : AgentState 2 1 := constAgentState 0
  let v₀ : AgentState 2 1 := WithLp.toLp 2 ![e, 0]
  let G : _root_.Digraph (Fin 2) := (⊤ : SimpleGraph (Fin 2)).toDigraph
  refine ⟨r₀, v₀, G, ?_, ?_, ?_, ?_, ?_⟩
  · exact (disagreementDiam_eq_zero_iff r₀).2 (constAgentState_mem_consensusSet 0)
  · simpa [v₀] using he_norm
  · simp [v₀]
  · simp [doubleIntegratorHorizon,
      (disagreementDiam_eq_zero_iff r₀).2 (constAgentState_mem_consensusSet 0)]
  · intro α u hfeas
    have hhull : localHull G r₀ 0 = {0} :=
      localHull_eq_singleton_of_forall_eq G r₀ 0 fun _ _ ↦ rfl
    have hr2_mem := hfeas.2.1
    rw [hhull, mem_singleton_iff] at hr2_mem
    have hr2_eq :
        (doubleIntegratorRollout (r₀ 0) (v₀ 0) (extendControl u) 2).1 =
          (2 : ℝ) • e + u 0 := by
      simp [doubleIntegratorRollout, doubleIntegratorDynamics, extendControl_of_lt, r₀, v₀]
      module
    have hnorm_ge : (1 : ℝ) ≤ ‖(2 : ℝ) • e + u 0‖ := by
      have htri := norm_add_le ((2 : ℝ) • e + u 0) (-u 0)
      have h2e : ‖(2 : ℝ) • e‖ = 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), he_norm]
        norm_num
      have hu0 : ‖-u 0‖ ≤ 1 := by rw [norm_neg]; exact hfeas.1 0
      have hsum : (2 : ℝ) • e + u 0 + -u 0 = (2 : ℝ) • e := by abel
      rw [hsum, h2e] at htri
      linarith
    rw [hr2_eq] at hr2_mem
    rw [hr2_mem, norm_zero] at hnorm_ge
    linarith

/-- Counterexample showing why outer-step velocity boundedness cannot be omitted when the
position OCP constrains only terminal position and not terminal velocity: even for `ℓ = 2`
agents in `ℝ¹` starting at rest (`v_max = 0`) with `r₀ = ![0, e]`, `u_min = u_max = 1`, and
`M = doubleIntegratorRestHorizon r₀ 0 1 = 2`, feasible step-0 controls drive both agents to
`e / 2` while leaving `‖v₁ 0‖ = 3 / 2 > 0`, making the step-1 position OCP infeasible for
agent `0`. -/
theorem exists_counterexample_doubleIntegrator_velocityGrowth :
    ∃ (r₀ v₀ r₁ v₁ : AgentState 2 1) (G : _root_.Digraph (Fin 2)) (α : ℝ → ℝ)
      (u₀ : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 1)),
      ODE.IsClassKInf α ∧ (∀ r > 0, α r < r) ∧
      Digraph.HasJointSpanningTree (fun _ ↦ G) 1 ∧
      (∀ i, v₀ i = 0) ∧
      doubleIntegratorRestHorizon r₀ 0 1 = 2 ∧
      (∀ i,
        IsDoubleIntegratorPositionOCPFeasible 1 α 2 (r₀ i) (v₀ i)
          (localBarycenter G r₀ i) (localHull G r₀ i) (u₀ i) ∧
        (r₁ i, v₁ i) =
          doubleIntegratorRollout (r₀ i) (v₀ i) (extendControl (u₀ i)) 2) ∧
      0 < ‖v₁ 0‖ ∧
      ∀ u : Fin 2 → EuclideanSpace ℝ (Fin 1),
        ¬ IsDoubleIntegratorPositionOCPFeasible 1 α 2 (r₁ 0) (v₁ 0)
          (localBarycenter G r₁ 0) (localHull G r₁ 0) u := by
  let e : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  have he_norm : ‖e‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp [e]
  let G : _root_.Digraph (Fin 2) := (⊤ : SimpleGraph (Fin 2)).toDigraph
  let _ := Classical.decRel G.Adj
  let r₀ : AgentState 2 1 := WithLp.toLp 2 ![0, e]
  let v₀ : AgentState 2 1 := constAgentState 0
  let r₁ : AgentState 2 1 := constAgentState ((2 : ℝ)⁻¹ • e)
  let v₁ : AgentState 2 1 := WithLp.toLp 2 ![(3 / 2 : ℝ) • e, -((2 : ℝ)⁻¹ • e)]
  let α : ℝ → ℝ := fun r ↦ (9 / 10 : ℝ) * r
  let u₀ : Fin 2 → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
    ![![(2 : ℝ)⁻¹ • e, e], ![-((2 : ℝ)⁻¹ • e), 0]]
  have hclosed (i : Fin 2) : G.closedInNeighbors i = Finset.univ := by
    ext k
    simp only [_root_.Digraph.mem_closedInNeighbors_iff, G, SimpleGraph.toDigraph_adj,
      SimpleGraph.top_adj, Finset.mem_univ, iff_true]
    exact eq_or_ne k i
  have hbary (i : Fin 2) : localBarycenter G r₀ i = (2 : ℝ)⁻¹ • e := by
    rw [localBarycenter_def, hclosed i]
    simp [Fin.sum_univ_two, r₀]
  have hdiam : disagreementDiam r₀ = 1 := by
    rw [disagreementDiam_eq_sup (by decide : 0 < 2)]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun p _ ↦ Finset.sup'_le _ _ fun q _ ↦ ?_
      fin_cases p <;> fin_cases q <;> simp [r₀, he_norm]
    · have hle : ‖r₀ 1 - r₀ 0‖ ≤
          Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
            (fun p ↦ Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
              (fun q ↦ ‖r₀ p - r₀ q‖)) :=
        (Finset.le_sup' (fun q ↦ ‖r₀ 1 - r₀ q‖) (Finset.mem_univ (0 : Fin 2))).trans
          (Finset.le_sup'
            (fun p ↦ Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩
              (fun q ↦ ‖r₀ p - r₀ q‖))
            (Finset.mem_univ (1 : Fin 2)))
      have h10 : ‖r₀ 1 - r₀ 0‖ = 1 := by
        simp [r₀, he_norm]
      linarith
  have hroll (i : Fin 2) :
      (r₁ i, v₁ i) = doubleIntegratorRollout (r₀ i) (v₀ i) (extendControl (u₀ i)) 2 := by
    fin_cases i <;>
      ext1 <;>
        simp [doubleIntegratorRollout, doubleIntegratorDynamics, extendControl_of_lt,
          r₀, v₀, r₁, v₁, u₀] <;>
        module
  refine ⟨r₀, v₀, r₁, v₁, G, α, u₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ODE.isClassKInf_mul_left (by norm_num : (0 : ℝ) < 9 / 10)
  · intro r hr
    dsimp only [α]
    linarith
  · exact Digraph.hasJointSpanningTree_top_toDigraph (by decide)
  · intro i
    rfl
  · simp [doubleIntegratorRestHorizon, hdiam]
  · intro i
    refine ⟨⟨?_, ?_, ?_⟩, hroll i⟩
    · intro k
      fin_cases i <;> fin_cases k <;> simp [u₀, norm_smul, he_norm] <;> norm_num
    · have hpos : (doubleIntegratorRollout (r₀ i) (v₀ i) (extendControl (u₀ i)) 2).1 =
          localBarycenter G r₀ i := by
        rw [← (congrArg Prod.fst (hroll i)), hbary i]
        rfl
      rw [hpos]
      exact localBarycenter_mem_localHull G r₀ i
    · have hpos : (doubleIntegratorRollout (r₀ i) (v₀ i) (extendControl (u₀ i)) 2).1 =
          localBarycenter G r₀ i := by
        rw [← (congrArg Prod.fst (hroll i)), hbary i]
        rfl
      rw [hpos, sub_self, norm_zero]
      dsimp only [α]
      positivity
  · have hv₁0 : ‖v₁ 0‖ = 3 / 2 := by
      simp only [v₁, Matrix.cons_val_zero, norm_smul, Real.norm_eq_abs, he_norm]
      norm_num
    linarith
  · intro u hfeas
    have hhull : localHull G r₁ 0 = {(2 : ℝ)⁻¹ • e} :=
      localHull_eq_singleton_of_forall_eq G r₁ 0 fun _ _ ↦ rfl
    have hr2_mem := hfeas.2.1
    rw [hhull, mem_singleton_iff] at hr2_mem
    have hr2_eq :
        (doubleIntegratorRollout (r₁ 0) (v₁ 0) (extendControl u) 2).1 =
          (7 / 2 : ℝ) • e + u 0 := by
      simp [doubleIntegratorRollout, doubleIntegratorDynamics, extendControl_of_lt, r₁, v₁]
      module
    have h3e_add : (3 : ℝ) • e + u 0 = 0 := by
      have hsub : (7 / 2 : ℝ) • e + u 0 - (2 : ℝ)⁻¹ • e = 0 := by
        rw [← hr2_eq, hr2_mem, sub_self]
      calc (3 : ℝ) • e + u 0 = (7 / 2 : ℝ) • e + u 0 - (2 : ℝ)⁻¹ • e := by module
        _ = 0 := hsub
    have hnorm_ge : (2 : ℝ) ≤ ‖(3 : ℝ) • e + u 0‖ := by
      have htri := norm_add_le ((3 : ℝ) • e + u 0) (-u 0)
      have h3e : ‖(3 : ℝ) • e‖ = 3 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), he_norm]
        norm_num
      have hu0 : ‖-u 0‖ ≤ 1 := by rw [norm_neg]; exact hfeas.1 0
      have hsum : (3 : ℝ) • e + u 0 + -u 0 = (3 : ℝ) • e := by abel
      rw [hsum, h3e] at htri
      linarith
    rw [h3e_add, norm_zero] at hnorm_ge
    linarith

/-- Corollary 3(c) (uniform-weight regime): for double-integrator agents whose position sequence
`r` follows a lexicographic DMPC trajectory with candidate sets `S j i ⊆ localHull (G j) (r j) i`
satisfying `SatisfiesRIExistence` and uniform positive convex-combination weights `μ > 0`, the
position trajectory satisfies Moreau strict convexity and achieves asymptotic consensus. -/
theorem doubleIntegrator_achievesAsymptoticConsensus_uniform {B_conn : ℕ} (hℓ : 0 < ℓ)
    {G : ℕ → _root_.Digraph (Fin ℓ)} (hG : Digraph.HasJointSpanningTree G B_conn)
    {r : ℕ → AgentState ℓ d} {S : ℕ → Fin ℓ → Set (EuclideanSpace ℝ (Fin d))}
    (hlex : IsLexicographicDMPCTrajectory G r S)
    (hri : ∀ j i, SatisfiesRIExistence (localHull (G j) (r j) i) (S j i))
    {μ : ℝ} (hμ : 0 < μ)
    (hw : ∀ j i,
      let _ := Classical.decRel (G j).Adj
      ∃ w : Fin ℓ → ℝ, (∀ k ∈ (G j).closedInNeighbors i, μ ≤ w k) ∧
        (∑ k ∈ (G j).closedInNeighbors i, w k = 1) ∧
        r (j + 1) i = ∑ k ∈ (G j).closedInNeighbors i, w k • r j k) :
    SatisfiesMoreauStrictConvexity G r ∧ AchievesAsymptoticConsensus r :=
  achievesAsymptoticConsensus_of_lexicographicDMPC_uniform hℓ hG hlex hri hμ hw

/-- Corollary 3(c) (continuous selection regime): for double-integrator agents whose position
updates follow a continuous graph-dependent lexicographic selection law `Φ` over a jointly
spanning-tree connected digraph sequence, the position trajectory satisfies Moreau strict convexity
and achieves asymptotic consensus. -/
theorem doubleIntegrator_achievesAsymptoticConsensus_continuous {B_conn : ℕ} (hℓ : 0 < ℓ)
    {G : ℕ → _root_.Digraph (Fin ℓ)} (hG : Digraph.HasJointSpanningTree G B_conn)
    {S : _root_.Digraph (Fin ℓ) → AgentState ℓ d → Fin ℓ → Set (EuclideanSpace ℝ (Fin d))}
    {Φ : _root_.Digraph (Fin ℓ) → AgentState ℓ d → AgentState ℓ d}
    (hcont : ∀ H, Continuous (Φ H))
    (hsub : ∀ H x i, S H x i ⊆ localHull H x i)
    (hri : ∀ H x i, SatisfiesRIExistence (localHull H x i) (S H x i))
    (hsel : ∀ H x i, IsLexicographicSelection (localHull H x i) (S H x i) (Φ H x i))
    {r : ℕ → AgentState ℓ d} (hr : ∀ j, r (j + 1) = Φ (G j) (r j)) :
    SatisfiesMoreauStrictConvexity G r ∧ AchievesAsymptoticConsensus r :=
  achievesAsymptoticConsensus_of_lexicographicDMPC_continuous hℓ hG hcont hsub hri hsel hr

end DoubleIntegrator

end Dynamics

end Papers.arxiv_2602_14714
