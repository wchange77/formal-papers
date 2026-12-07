# Hierarchical Event-Triggered Systems: Safe Learning of Quasi-Optimal Deadline Policies

Lean 4 formalization of:

- **Title**: *Hierarchical Event-Triggered Systems: Safe Learning of Quasi-Optimal Deadline Policies*
- **Authors**: Pio Ong, Manuel Mazo Jr., and Aaron D. Ames
- **arXiv Version**: `arXiv:2409.09812v1`

## Formalization Notes

The notes below record minor statement and display-equation discrepancies identified during the
Lean 4 formalization of `arXiv:2409.09812v1` (*Hierarchical Event-Triggered Systems: Safe Learning
of Quasi-Optimal Deadline Policies*, Pio Ong, Manuel Mazo Jr., and Aaron D. Ames), together with
their formal counterexamples and amended statements in `namespace Papers.arxiv_2409_09812`.

### 1. Proposition 2 (`main.tex:302-311`): Elapsed-Time vs. State-Only Equivalent Triggering Condition $\Xi'$

- **Source location**: `main.tex`, lines 302–311
  (Proposition 2 and proof, `arXiv:2409.09812v1`).
- **Source text**: Proposition 2 states that for the dynamic-deadline scheme (8) using a triggering
  condition $\Xi$ and any deadline policy $\mathcal{D}: \mathcal{X} \to [\delta_{\min},
  \delta_{\max}]$ with $\delta_{\min} > 0$, *"there exists an equivalent ETC scheme in the form of
  (4) using a $\Xi'$ such that $\Xi$ dominates $\Xi'$. As a consequence, the trigger scheme enforces
  $\Xi(x(t), x(t_i)) < 0$ at all time."* The proof on line 309 defines
  $\Xi'(\cdot) = \min\{\tau_\Xi(x(t_i)), \mathcal{D}(x(t_i))\}$.
- **Observation**: The expression $\min\{\tau_\Xi(x(t_i)), \mathcal{D}(x(t_i))\}$ is the scalar
  inter-event duration $t_{i+1} - t_i > 0$, rather than a function $\Xi'(x(t), x(t_i))$ whose zero
  crossing $\{t \ge t_i \mid \Xi'(x(t), x(t_i)) \ge 0\}$ occurs at $t = t_i +
  \min\{\tau_\Xi(x(t_i)), \mathcal{D}(x(t_i))\}$. If $\Xi': \mathcal{X} \times \mathcal{X} \to
  \mathbb{R}$ is restricted to depend only on the unaugmented state pair $(x(t), x(t_i))$ (without
  elapsed time $t - t_i$), then at any stationary flow point $x_0$ ($\phi(\tau, x_0) = x_0$ for all
  $\tau \ge 0$) where $\Xi(x_0, x_0) < 0$ and $0 < \mathcal{D}(x_0) < \delta_{\max}$, the value
  $\Xi'(x(t), x(t_i)) = \Xi'(x_0, x_0)$ is constant in $t$. Consequently, scheme (4) triggers
  either immediately at $t_i$ (if $\Xi'(x_0, x_0) \ge 0$, giving inter-event time $0$) or at the
  heartbeat $t_i + \delta_{\max}$ (if $\Xi'(x_0, x_0) < 0$, giving inter-event time
  $\delta_{\max}$), and cannot yield the deadline inter-event time $\mathcal{D}(x_0) \in
  (0, \delta_{\max})$.
- **Formal counterexample and amended theorems** (`Papers/arxiv_2409_09812/EventTriggered.lean`):
  - Counterexample for state-only $\Xi'$ at a stationary point:
    `Papers.arxiv_2409_09812.no_stateOnly_equiv_trigger_at_equilibrium`.
  - Unconditional proof of the safety, inter-event time identity
    $t_{i+1} = t_i + \min\{\tau_\Xi(x(t_i)), \mathcal{D}(x(t_i))\}$, positive MIET
    $\min\{\tau^*_\Xi, \delta_{\min}\} > 0$, and control-objective satisfaction conclusions of
    Proposition 2:
    `Papers.arxiv_2409_09812.deadlineEventTime_succ_eq_min`,
    `Papers.arxiv_2409_09812.trigger_with_deadlines_miet_pos`, and
    `Papers.arxiv_2409_09812.trigger_with_deadlines_enforces_objectives`.
  - Equivalence with scheme (4) via the dominated triggering condition
    $\Xi'(x, \bar{x}) = \max(\Xi(x, \bar{x}), T(x, \bar{x}) - \mathcal{D}(\bar{x}))$ whenever the
    state trajectory carries an elapsed-time functional $T(\phi(\tau, \bar{x}), \bar{x}) = \tau$
    (as noted in `main.tex:229`):
    `Papers.arxiv_2409_09812.trigger_with_deadlines_equiv_dominated`.

### 2. Section IV.C (`main.tex:349, 351, 356`): Bellman Summation Index over State Space $\mathcal{S}$ vs. Action Space $\mathcal{A}$

- **Source location**: `main.tex`, lines 349, 351, and 356 (Section IV.C, `arXiv:2409.09812v1`).
- **Source text**: In the discretized MDP formulation with finite state space $\mathcal{S}$ and
  finite action space $\mathcal{A}$ (`main.tex:343-345`), the Bellman equations for
  $V^{\tilde{\mathcal{D}}}(\mathbf{x})$, $V^*(\mathbf{x})$, and $Q^*(\mathbf{x}, \delta)$ write
  the expected continuation term as
  $\sum_{\mathbf{x}' \in \mathcal{A}} P_{\mathbf{x}\mathbf{x}'}(\tilde{\mathcal{D}}(\mathbf{x})) V^{\tilde{\mathcal{D}}}(\mathbf{x}')$
  (`main.tex:349`) and
  $\sum_{\mathbf{x}' \in \mathcal{A}} P_{\mathbf{x}\mathbf{x}'}(\delta) V^*(\mathbf{x}')$
  (`main.tex:351, 356`).
- **Observation**: Here $\mathbf{x}' \in \mathcal{S}$ denotes the discretized next state,
  $P_{\mathbf{x}\mathbf{x}'}(\delta)$ is the transition probability from $\mathbf{x} \in \mathcal{S}$
  to $\mathbf{x}' \in \mathcal{S}$ under action $\delta \in \mathcal{A}$, and the value functions
  $V^{\tilde{\mathcal{D}}}, V^* : \mathcal{S} \to \mathbb{R}$ are indexed over states. Accordingly,
  the summation index is the state space $\mathcal{S}$ ($\sum_{\mathbf{x}' \in \mathcal{S}}$)
  rather than the action space $\mathcal{A}$.
- **Formalized Bellman operators and optimality theorem**
  (`Papers/arxiv_2409_09812/DeadlineOptimization.lean`):
  - Discretized Bellman policy evaluation, action-value, and optimality operators summing over
    next states `x' : S`:
    `Papers.arxiv_2409_09812.bellmanPolicyEval`,
    `Papers.arxiv_2409_09812.bellmanOptimalQ`, and
    `Papers.arxiv_2409_09812.bellmanOptimalV`.
  - Bellman optimality consistency for greedy deadline policies:
    `Papers.arxiv_2409_09812.greedy_policy_bellman_optimal`.

### 3. Section IV.C, Algorithm 1 (`main.tex:383`): Counterfactual Next State $x(t_i + \delta')$ vs. $x(t_i + \delta)$

- **Source location**: `main.tex`, line 383 (Algorithm 1, line 3, `arXiv:2409.09812v1`; cf. prose
  at `main.tex:374`).
- **Source text**: Inside the first loop (`for` $\delta' \in \mathcal{A}$ and
  $\delta' \le t_{i+1} - t_i$), line 3 of Algorithm 1 sets
  $V \gets \max_{a \in \mathcal{A}} Q(x(t_i + \delta), a)$ using the executed deadline $\delta$
  rather than the loop's counterfactual deadline $\delta'$.
- **Observation**: As stated in the motivating paragraph immediately preceding Algorithm 1
  (`main.tex:374`, *"states $\mathbf{x}^{\delta'}_{i+1} = \mathbf{x}(t_i + \delta')$ for actions
  $\delta' < \delta$"*), a counterfactual deadline $\delta' \le t_{i+1} - t_i =
  \min\{\tau_\Xi(x(t_i)), \delta\}$ triggers at time $t_i + \delta'$ and leads to state
  $x(t_i + \delta')$, whereas $x(t_i + \delta)$ is not even reached within $[t_i, t_{i+1}]$ when
  $t_{i+1} - t_i < \delta$. Evaluating $V$ at $x(t_i + \delta')$ ensures each counterfactual
  update in the first loop pairs reward $R = \delta'$ with its exact counterfactual next state
  $x(t_i + \delta')$.
- **Formalized update and exactness theorems**
  (`Papers/arxiv_2409_09812/DeadlineOptimization.lean`):
  - Multi-action Q-learning update evaluating `x_traj (t_i + actVal a')` for counterfactual
    deadlines `actVal a' ≤ t_next - t_i`:
    `Papers.arxiv_2409_09812.algUpdateQ`.
  - Exactness of the counterfactual reward $r(x_i, \delta')$ and next-state evaluation across
    both loops, and agreement with standard Q-learning at the executed action:
    `Papers.arxiv_2409_09812.algUpdateQ_counterfactual_reward_exact` and
    `Papers.arxiv_2409_09812.algUpdateQ_eq_singleUpdate_at_taken`.

### 4. Section V.B (`main.tex:428, 432, 446`): Coefficient in the Orbital Barrier Lie Derivative $\mathcal{L}_f h(\vec{r}, \vec{v})$

- **Source location**: `main.tex`, lines 419, 428, 432,
  and 446 (Section V.B, `arXiv:2409.09812v1`).
- **Source text**: For the radial barrier function $h(r) = (0.4 R)^2 - (r - 2 R)^2$ (`main.tex:419`),
  the display equation on line 428 labels the first term as
  $$\underbrace{-2(r - 0.4 R)(\vec{r}\cdot\vec{v})/r}_{= \mathcal{L}_f h(\vec{r}, \vec{v})},$$
  and line 446 states that the target radius $r_{\mathrm{tgt}}$ and true anomaly $\nu$ are chosen
  with a bias based on $S = \frac{r - 2 R}{0.4 R}$ *"so that the jump will result in a positive
  $\mathcal{L}_f h(\vec{r}, \vec{v})$."*
- **Observation**: Differentiating $h(r) = (0.4 R)^2 - (r - 2 R)^2$ with respect to $r = \|\vec{r}\|$
  along $\dot{\vec{r}} = \vec{v}$ yields
  $$\mathcal{L}_f h(\vec{r}, \vec{v}) = \frac{dh}{dr}\, \dot{r} = -2(r - 2 R)\frac{\vec{r}\cdot\vec{v}}{r},$$
  with center offset $2 R$ rather than $0.4 R$. In the inner half of the safe orbital shell
  $1.6 R < r < 2 R$ ($-1 < S < 0$), the perifocal impulse policy (`main.tex:437-455`) sets
  $\nu = -(\pi / 2) S \in (0, \pi / 2)$ with $\sin \nu > 0$ so that $\vec{r}\cdot\vec{v}^+ =
  r \sqrt{\mu / p}\, e \sin \nu > 0$ (moving outward toward the nominal radius $2 R$). Consequently,
  the true Lie derivative $\mathcal{L}_f h(\vec{r}, \vec{v}^+) = -2(r - 2 R)(\vec{r}\cdot\vec{v}^+)/r$
  is strictly positive across the entire non-centered safe shell $r \in (1.6 R, 2 R) \cup
  (2 R, 2.4 R)$, whereas the printed expression $-2(r - 0.4 R)(\vec{r}\cdot\vec{v}^+)/r$ is
  strictly negative for every $r \in (1.6 R, 2 R)$ because $r > 1.6 R > 0.4 R$.
- **Formal counterexample and amended theorems** (`Papers/arxiv_2409_09812/SatelliteOrbit.lean`):
  - Exact Fréchet/Lie derivative calculation on $\mathbb{R}^3 \times \mathbb{R}^3$:
    `Papers.arxiv_2409_09812.hasFDerivAt_orbitBarrier_lieDerivative`.
  - Strict positivity of the true post-jump Lie derivative across $(1.6 R, 2 R) \cup (2 R, 2.4 R)$:
    `Papers.arxiv_2409_09812.postJump_orbitBarrierTrueLieDeriv_pos`.
  - Strict negativity of the printed expression $-2(r - 0.4 R)(\vec{r}\cdot\vec{v}^+)/r$ on the
    inner safe shell $1.6 R < r < 2 R$:
    `Papers.arxiv_2409_09812.postJump_orbitBarrierPaperLieExpr_neg_inner`.

### 5. Section V.B (`main.tex:449-450`): Conic Eccentricity Quotient vs. Printed Product and Domain of $0 < e$

- **Source location**: `main.tex`, lines 449–450 (Section V.B, `arXiv:2409.09812v1`).
- **Source text**: From the target radius $r_{\mathrm{tgt}} = 2R - (0.2R)S = 3R - 0.5r$ and true
  anomaly $\nu$, line 449 writes
  $$e = (r - r_{\mathrm{tgt}})(\mathrm{sgn}(S) r_{\mathrm{tgt}} - r\cos\nu),$$
  and line 450 defines the semi-latus rectum $p = r_{\mathrm{tgt}}(1 + \mathrm{sgn}(S) e)$.
- **Observation**: In the polar conic-section relation $r(1 + e\cos\nu) = p$ with
  $p = r_{\mathrm{tgt}}(1 + \mathrm{sgn}(S)e)$, eliminating $p$ gives
  $r - r_{\mathrm{tgt}} = e(\mathrm{sgn}(S) r_{\mathrm{tgt}} - r\cos\nu)$, so solving for the
  dimensionless eccentricity yields the quotient
  $$e = \frac{r - r_{\mathrm{tgt}}}{\mathrm{sgn}(S) r_{\mathrm{tgt}} - r\cos\nu}$$
  (`targetEccentricityConic`) rather than the printed product (`targetEccentricityPaper`, which
  carries units of squared length). Moreover, while $0 < e$ holds on the inner safe shell
  $(1.6 R, 2 R)$ and on the inner half of the outer shell $(2 R, 2.2 R]$ (where
  $\nu = -\pi + \pi S \in (-\pi, -\pi/2]$ gives $\cos\nu \le 0$), on $(2.2 R, 2.4 R)$ we have
  $\cos\nu > 0$, and as $r \to 2.4 R^-$ ($S \to 1^-$) the factor
  $\mathrm{sgn}(S) r_{\mathrm{tgt}} - r\cos\nu = r_{\mathrm{tgt}} - r\cos\nu$ approaches
  $1.8 R - 2.4 R = -0.6 R < 0$ (for example, at $r = 2.35 R$, $r_{\mathrm{tgt}} = 1.825 R$ whereas
  $r\cos(-\pi/8) > 2.35(\sqrt{3}/2)R > 2.03 R$). Consequently, $0 < e$ holds on $(1.6 R, 2.2 R]$
  (away from $2 R$) and fails near $2.4 R$ for both the conic quotient and the printed product.
  Accordingly, `Papers.arxiv_2409_09812.postJump_orbitBarrierTrueLieDeriv_pos` takes `0 < e` and
  `0 < p` directly as explicit hypotheses rather than substituting `targetEccentricityConic` and
  `targetSemiLatusRectum`.
- **Formalized definitions and theorems** (`Papers/arxiv_2409_09812/SatelliteOrbit.lean`):
  - Printed product, conic quotient, semi-latus rectum, and exact polar conic equation
    $r(1 + e\cos\nu) = p$:
    `Papers.arxiv_2409_09812.targetEccentricityPaper`,
    `Papers.arxiv_2409_09812.targetEccentricityConic`,
    `Papers.arxiv_2409_09812.targetSemiLatusRectum`, and
    `Papers.arxiv_2409_09812.conic_polar_equation`.
  - Strict positivity $0 < e$ on $(1.6 R, 2 R)$ and $(2 R, 2.2 R]$:
    `Papers.arxiv_2409_09812.targetEccentricity_pos_inner` and
    `Papers.arxiv_2409_09812.targetEccentricity_pos_outer_half`.
  - Post-jump Lie derivative positivity under explicit `0 < e` and `0 < p` hypotheses:
    `Papers.arxiv_2409_09812.postJump_orbitBarrierTrueLieDeriv_pos`.

## Source & Attribution

- **Title**: *Hierarchical Event-Triggered Systems: Safe Learning of Quasi-Optimal Deadline Policies*
- **Author(s)**: Pio Ong, Manuel Mazo, Aaron D. Ames
- **Copyright**: Copyright © 2024 Pio Ong, Manuel Mazo, Aaron D. Ames (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.09812 (`arXiv:2409.09812v1`); arXiv eess.SY (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, assumptions, propositions, problem formulations, remarks, algorithms,
and orbital control proofs from Sections II, III, IV, and V.A–V.C of `arXiv:2409.09812v1` are
formalized inside `namespace Papers.arxiv_2409_09812` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`). Section V.D reports empirical simulation statistics (Monte Carlo
averages over 100 random trajectories and plots across 180 Q-learning generations), while the
analytical orbital dynamics, control barrier function, Lie derivative, triggering condition, and
perifocal impulse control law of Section V.A–V.B are formalized and proved in full.

## Section-to-Module Mapping

| Paper Section (`arXiv:2409.09812v1`) | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section II: Event-triggered Control Preliminaries (Eqs. 1–2, Footnote 1) | `Papers/arxiv_2409_09812/EventTriggered.lean` | `lieDerivative`, `sampleAndHoldFlow`, `sampleAndHoldDeltaU`, `sampleAndHoldJump`, `sampleAndHoldLieDeriv`, `lyapunovTriggerSet`, `lyapunovNextEventTime`, `lyapunovNextEventTime_neg_before` |
| Section III: Problem Description (Eqs. 3–5, Definition 1, Assumptions 1–2) | `Papers/arxiv_2409_09812/EventTriggered.lean` | `impulsiveFlowRHS`, `closedLoopJump`, `sampleAndHold_as_impulsive_flow`, `sampleAndHold_as_impulsive_jump`, `interEventTime`, `nextEventTime`, `nominalEventSeq`, `IsObjectiveBasedTrigger`, `minInterEventTime` |
| Section III: Long-Term Inter-Event Metrics (Eqs. 6–7, Problem 1) | `Papers/arxiv_2409_09812/DeadlineOptimization.lean` | `partialAIET`, `averageInterEventTime`, `averageInterEventTime_bounds`, `partialDIET`, `discountedInterEventTime`, `discountedInterEventTime_eq_tsum`, `discountedInterEventTime_bounds` |
| Section IV.A: Safety Layer — Satisfying Control Objectives (Definition 2, Eq. 8, Propositions 1–2) | `Papers/arxiv_2409_09812/EventTriggered.lean` | `DominatesTrigger`, `interEventTimeWithDeadline`, `nextEventTimeWithDeadline`, `deadlineEventSeq`, `equivalent_deadline_policy`, `interEventTimeWithDeadline_eq_min_interEventTime`, `trigger_with_deadlines_miet_pos`, `trigger_with_deadlines_enforces_objectives`, `trigger_with_deadlines_equiv_dominated` |
| Section IV.B: Optimization Layer — Improving DIET (Remark 1, Eqs. 9–10, Problem 2) | `Papers/arxiv_2409_09812/DeadlineOptimization.lean` | `deadlineReward`, `abstractedStep`, `abstractedTrajectory`, `abstractedTrajectory_eq_deadlineEventState`, `deadlineEventTime_eq_sum_deadlineReward`, `policyDIET`, `IsOptimalDeadlinePolicy`, `greedy_trigger_improves_diet` |
| Section IV.C: Reinforcement Learning for Deadline Optimization (Eqs. 11–12, Remark 2, Algorithm 1) | `Papers/arxiv_2409_09812/DeadlineOptimization.lean` | `bellmanPolicyEval`, `valueFromQ`, `bellmanOptimalQ`, `bellmanOptimalV`, `IsGreedyDeadlinePolicy`, `exists_isGreedyDeadlinePolicy`, `greedy_policy_bellman_optimal`, `online_learning_episode_safe`, `qLearningSingleUpdate`, `algUpdateQ`, `algUpdateQ_counterfactual_reward_exact`, `algUpdateQ_eq_singleUpdate_at_taken` |
| Section V: Application to Satellite Orbiting Control (Sections V.A–V.B) | `Papers/arxiv_2409_09812/SatelliteOrbit.lean` | `Vec3`, `orbitalRadius`, `newtonGravityAccel`, `satelliteFlowField`, `satelliteDisturbedFlow`, `satelliteJump`, `orbitBarrierRadius`, `orbitBarrier`, `orbitSafeSet`, `orbitBarrierRadius_pos_iff`, `orbitBarrierTrueLieDeriv`, `hasFDerivAt_orbitBarrier_lieDerivative`, `orbitNominalTriggerTrue`, `safetyFactor`, `targetRadius`, `targetTrueAnomaly`, `targetEccentricityConic`, `targetSemiLatusRectum`, `desiredPostJumpVelocity`, `orbitalImpulsePolicy`, `postJump_orbitBarrierTrueLieDeriv_pos` |
