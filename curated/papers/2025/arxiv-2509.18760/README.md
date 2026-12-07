# Guaranteed Robust Nonlinear MPC via Disturbance Feedback

Lean 4 formalization of the mathematical definitions, propositions, theorems, and proofs of
*Guaranteed Robust Nonlinear MPC via Disturbance Feedback* (`arXiv:2509.18760v1`).

## Formalization Notes

The notes below record four statement and proof discrepancies encountered while formalizing the
compiled LaTeX source (`arXiv:2509.18760v1`, submitted 2025-09-23) of:

- **Antoine P. Leeman, Johannes Köhler, and Melanie N. Zeilinger**, *Guaranteed Robust Nonlinear
  MPC via Disturbance Feedback*, `arXiv:2509.18760v1` (https://arxiv.org/abs/2509.18760, 2025).

Each item below cites the exact compiled location in `arXiv:2509.18760v1`, describes the
mathematical discrepancy under the paper's standing assumptions, points to a compiling Lean 4
counterexample on concrete $C^2$ systems satisfying those standing assumptions, and summarizes the
amended definitions and theorems proved in `Papers.arxiv_2509_18760`.

---

### 1. Additive Disturbance Term Omitted in Assumption 1 (Eq. (9))

- **Compiled source location (`arXiv:2509.18760v1`)**: Section III-A, Assumption 1 (Eq. (9)).
- **Note**: Assumption 1 quantifies over all $(x, u), (z, v) \in \mathcal{C}$ and
  all disturbances $w \in \mathcal{B}^{n_{\mathrm{x}}}$, stating that the error between the
  uncertain nonlinear dynamics $x(t+1) = f(x(t), u(t)) + E(x(t), u(t))\,w(t)$
  (Eq. (1)) and its LTV approximation
  $\widehat{\Delta x}^+ = A(z, v)\Delta x + B(z, v)\Delta u$ (Eq. (8)) is
  bounded by $\sigma(z, v, \tau)$ via the displayed componentwise inequality
  $$\bigl| f(z, v) + \widehat{\Delta x}^+ - f(x, u) \bigr| \le \sigma(z, v, \tau).$$
  The disturbance term $E(x, u)\,w$ is absent from the displayed left-hand side even though $w$ is
  quantified in the sentence immediately following Eq. (9), and Remark 1 (Eq. (13)),
  Proposition 1 (Eq. (19)), and Appendix A (Eq. (32)) all rely on
  $\sigma(z, v, \tau)$ bounding the full uncertain transition mismatch
  $\bigl| f(z, v) + \widehat{\Delta x}^+ - \bigl(f(x, u) + E(x, u)\,w\bigr) \bigr|$. Under the
  literal disturbance-free inequality alone, $\sigma \equiv 0$ is admissible for any linear nominal
  model $f$, causing the reachable tubes $\mathcal{R}_{\mathrm{x}}$ in Proposition 1 to collapse to
  singletons that fail to contain disturbed states when $E(x, u)\,w \ne 0$.
- **Lean counterexample**:
  `Papers.arxiv_2509_18760.erratum_eq_LTV_uncertain_literal_insufficient` in
  `Papers/arxiv_2509_18760/Reachability.lean` constructs the scalar system $f(x, u) = 0$,
  $E(x, u) = I_1$, $\sigma \equiv 0$, $\mathcal{C} = [-1, 1]^2$, satisfying `IsWellPosedSystem`,
  `IsAdmissibleConstraintSet`, and `IsLiteralLinearizationBound`, for which
  `IsUncertainLinearizationBound` fails and the closed-loop state at $k = 1$ under $w_0 = 1 \in
  \mathcal{B}^1$ escapes the Proposition 1 tube ($x_1 = 1 \notin \{0\} = \mathcal{R}_{\mathrm{x}}$).
- **Formalized statement**: `Papers/arxiv_2509_18760/Linearization.lean` defines both the literal
  predicate `IsLiteralLinearizationBound` and the disturbance-inclusive predicate
  `IsUncertainLinearizationBound`:
  $$\bigl| f(z, v) + \widehat{\Delta x}^+ - \bigl(f(x, u) + E(x, u)\,w\bigr) \bigr| \le
    \sigma(z, v, \tau),$$
  under which Proposition 1 (`slp_tube_representation`, `slp_reachable_sets_of_affineErrorFeedback`,
  `forall_slp_reachable_sets_of_affineErrorFeedback`) and Theorem 1 (`recursive_feasibility`) hold
  unconditionally.

---

### 2. State-Input Variation of $E(x, u)$ in Remark 1 (Eqs. (11)–(13))

- **Compiled source location (`arXiv:2509.18760v1`)**: Section III-A, Remark 1 (Eqs. (11)–(13)).
- **Note**: Remark 1 defines the componentwise Hessian
  $H_i(\xi, \tilde{w}) = \frac{\partial^2 (f(x, u) + E(x, u)\,w)_i}{\partial y^2}\big|_{y=\xi,\,
  w=\tilde{w}}$ with $y = (x, u)$, curvature constant
  $$\mu_i = \frac{1}{2} \max_{\substack{\xi \in \mathcal{C},\, \tilde{w} \in
  \mathcal{B}^{n_{\mathrm{x}}} \\ \|h\|_\infty \le 1}} \bigl| h^\top H_i(\xi, \tilde{w})\,h \bigr|,$$
  and overbound $\sigma_i(z, v, \tau) = \tau^2 \mu_i + \|e_i^\top E(z, v)\|_1$, stating that this
  $\sigma$ satisfies Assumption 1. Because the LTV model $\widehat{\Delta x}^+ = A(z, v)\Delta x +
  B(z, v)\Delta u$ linearizes only $f$ and omits the first-order derivative of $(x, u) \mapsto
  E(x, u)\,w$ at $(z, v)$, Taylor's formula around $(z, v)$ leaves an uncompensated first-order
  term $\bigl((E(x, u) - E(z, v))\,w\bigr)_i$ whenever $E$ depends non-constantly on $(x, u)$.
- **Lean counterexample**:
  `Papers.arxiv_2509_18760.erratum_rem_def_stateDependent_E_counterexample` in
  `Papers/arxiv_2509_18760/Reachability.lean` exhibits $f(x, u) = 0$ and
  $E(x, u) = \begin{bmatrix} 1 + (x_0 + 1)^2 \end{bmatrix}$ on $\mathcal{C} = [-1/2, 1/2]^2$,
  satisfying `IsWellPosedSystem` ($f, E \in C^2$, $f(0, 0) = 0$, $\det E(x, u) \ge 1$) and
  `IsAdmissibleConstraintSet`. At $(z, v) = (0, 0)$, $(x, u) = (1/2, 0) \in \mathcal{C}$,
  $w = 1 \in \mathcal{B}^1$, and $\tau = 1/2$, Remark 1's formula (`lagrangeOverbound`) satisfies
  $\mu_0 \le 1$ and $\sigma_0(0, 0, 1/2) \le (1/2)^2 \cdot 1 + 2 = 9/4$, whereas the actual
  uncertain mismatch is $|E(1/2, 0)\,w| = 13/4 > 9/4$.
- **Formalized statement**: `Papers/arxiv_2509_18760/Linearization.lean` proves that
  `lagrangeOverbound` satisfies `IsLiteralLinearizationBound` for arbitrary $C^2$ dynamics and
  arbitrary $E$ (`isLiteralLinearizationBound_lagrangeOverbound`), and satisfies the full
  uncertain bound `IsUncertainLinearizationBound` whenever $E(x, u) \equiv E_0$ is constant on
  $\mathcal{C}$ (`isUncertainLinearizationBound_lagrangeOverbound_of_const`).

---

### 3. Nominal Trajectory Anchoring $(z_k, v_k) \in \mathcal{C}$ in Problem (22) and Theorem 1

- **Compiled source location (`arXiv:2509.18760v1`)**: Section III-B, Problem (22) (Eq. (22h))
  and Section IV-A / Appendix A, Theorem 1.
- **Note**: In Problem (22), the tightened polytopic constraints Eq. (22h)
  require the reachable tubes centered at
  $(z_k + \psi_k^{\mathrm{x}}, v_k + \psi_k^{\mathrm{u}})$ to lie inside $\mathcal{C}$, without
  explicitly requiring the nominal linearization point $(z_k, v_k)$ itself to lie in $\mathcal{C}$.
  In Step 2 of Appendix A, however, constructing the equivalent normalized
  disturbance $\bar{w} \in \mathcal{B}^{n_{\mathrm{x}}}$ via
  $\Phi_{1,0}^{\mathrm{x}\star}\bar{w} = x(t+1) - z_1^\star - \psi_1^{\mathrm{x}\star}$ applies
  Assumption 1 around $(z_0^\star, v_0^\star)$, which requires $(z_0^\star, v_0^\star) \in
  \mathcal{C}$. Without $(z_k, v_k) \in \mathcal{C}$, an off-polytope nominal point $(z_0, v_0)
  \notin \mathcal{C}$ paired with a canceling offset $\psi_0$ can artificially inflate the local
  Jacobian $A(z_0, v_0)$ so Problem (22) is feasible at $t = 0$ at a state from which Problem (22)
  becomes strictly infeasible at $t = 1$.
- **Lean counterexample**:
  `Papers.arxiv_2509_18760.erratum_literal_rmpc_not_recursively_feasible` in
  `Papers/arxiv_2509_18760/RecursiveFeasibility.lean` constructs the cubic polynomial system
  $f(x, u) = \frac{1}{262144} x_0^3 + \frac{9}{4} x_0 + u_0$, $E \equiv \frac{1}{16} I_1$,
  $\mathcal{C} = [-1, 1]^2$, $\mathcal{X}_{\mathrm{f}} = [-3/8, 3/8]$, $K_{\mathrm{f}} = -\frac{9}{4}$,
  horizon $T = 1$, and Remark 1's Lagrange Hessian overbound $\sigma = \text{lagrangeOverbound}$,
  satisfying `IsWellPosedSystem`, `IsAdmissibleConstraintSet`, `IsOriginInteriorTerminalSet`,
  `IsUncertainLinearizationBound`, and `IsTerminalRPISet`. Because `lagrangeOverbound` maximizes
  the Hessian curvature only over $\mathcal{C} = [-1, 1]^2$ ($\mu_0 \le 3/262144$), at $x_0 = 1$
  the unanchored candidate with $z_0 = 64 \notin [-1, 1]$, $v_0 = -145$, $\psi_0^{\mathrm{x}} =
  -63$, and $\psi_0^{\mathrm{u}} = 9261/64$ satisfies all literal constraints
  (`IsLiteralRMPCFeasible`), whereas for every literally feasible candidate at $x_0 = 1$,
  disturbance $w_0 = 1 \in \mathcal{B}^1$ drives the next state to
  $x_1 = \frac{606209}{262144} + u_0 \ge \frac{344065}{262144} > 1$, where no literally feasible
  candidate exists.
- **Formalized statement**: `Papers/arxiv_2509_18760/Defs.lean` defines both `IsLiteralRMPCFeasible`
  and `IsAnchoredNominalRMPCFeasible` (adding $\forall k < T,\; (z_k, v_k) \in \mathcal{C}$, which
  is preserved under the Appendix A nominal shift since $(0, 0) \in \mathcal{C}$). Under
  `IsAnchoredNominalRMPCFeasible`, `Papers/arxiv_2509_18760/RecursiveFeasibility.lean` proves
  Appendix A's shifted-candidate feasibility (`IsAnchoredNominalRMPCFeasible.shiftedCandidate_feasible`),
  robust positive invariance of `feasibleRegion` (`isRobustPositiveInvariantSet_feasibleRegion`),
  and multi-step recursive feasibility and closed-loop constraint satisfaction
  (`recursive_feasibility_of_selector`, `recursive_feasibility`).

---

### 4. Unpenalized Step-Zero Linearization Mismatch in Theorem 2

- **Compiled source location (`arXiv:2509.18760v1`)**: Section IV-B, Theorem 2 and its proof.
- **Note**: Theorem 2 states that under the hypotheses of Theorem 1 and
  Assumption 3, the optimal cost $V_t$ is an ISS-Lyapunov
  function and the closed-loop system is input-to-state stable, asserting in the proof
  that the shifted candidate from Appendix A satisfies
  $$V_{t+1} - V_t \le -x(t)^\top Q x(t) + c_\ell\,\|w(t)\|.$$
  Because $z_0^\star$ in Problem (22) is a free decision variable with
  $\psi_0^{\mathrm{x}\star} = x(t) - z_0^\star$ and the cost $J_T$ (Eq. (21))
  penalizes only the sums $z_k + \psi_k^{\mathrm{x}}$ and $v_k + \psi_k^{\mathrm{u}}$ (which equal
  $x(t)$ and $u(t)$ at $k = 0$ regardless of $z_0^\star$), the equivalent normalized disturbance
  $\bar{w}$ in Eq. (32) satisfies
  $$\Phi_{1,0}^{\mathrm{x}\star}\bar{w} =
    \underbrace{f(x(t), u(t)) - \bigl(f(z_0^\star, v_0^\star) +
      A(z_0^\star, v_0^\star)\psi_0^{\mathrm{x}\star} +
      B(z_0^\star, v_0^\star)\psi_0^{\mathrm{u}\star}\bigr)}_{r_0(x(t), \mathrm{cand}^\star)} +
    E(x(t), u(t))\,w(t).$$
  For nonlinear $f$ with unanchored $z_0^\star \ne x(t)$, the step-zero Taylor remainder
  $r_0(x(t), \mathrm{cand}^\star)$ need not vanish when $w(t) = 0$. In particular, at a nonzero
  unforced equilibrium $f(x_{\mathrm{eq}}, 0) = x_{\mathrm{eq}} \ne 0$, the optimizer can select
  $(z_0^\star, v_0^\star) \ne (x_{\mathrm{eq}}, 0)$ so that the LTV auxiliary step predicts
  $z_1^\star = \psi_1^{\mathrm{x}\star} = 0$ while applying $u(t) = v_0^\star + \psi_0^{\mathrm{u}\star}
  = 0$, yielding the constant nonzero closed-loop trajectory $x(t) \equiv x_{\mathrm{eq}}$ for
  $w \equiv 0$ and violating both the ISS-Lyapunov dissipation inequality and regional ISS.
- **Lean counterexamples**:
  - `Papers.arxiv_2509_18760.erratum_thm_iss_unanchored_fixed_point` in
    `Papers/arxiv_2509_18760/Benchmark.lean` refutes the conclusion of Theorem 2 directly on the
    scalar system $f(x, u) = \frac{3}{4} x_0 + x_0^2 + u_0$, $E \equiv \frac{1}{16} I_1$,
    $\mathcal{C} = [-1, 1]^2$, $\mathcal{X}_{\mathrm{f}} = [-1/2, 1/2]$, $Q = 1$, $R = 1$,
    $P = 2$, $K_{\mathrm{f}} = -\frac{3}{4}$, $T = 1$, and Remark 1's overbound
    $\sigma = \text{lagrangeOverbound}$, satisfying `IsWellPosedSystem`,
    `IsAdmissibleConstraintSet`, `IsOriginInteriorTerminalSet`, $Q, R, P \succ 0$,
    `IsUncertainLinearizationBound`, `IsTerminalRPISet`, `IsTerminalLyapunovDecrease`, and global
    minimizer existence on `feasibleRegion`. At $x_{\mathrm{eq}} = \frac{1}{4} \ne 0$, every
    optimal RMPC candidate applies $u = 0$ (attaining optimal cost $1/16$ via $z_0^\star = -1/4$,
    $v_0^\star = 1/8$, $\psi_0^{\mathrm{x}\star} = 1/2$, $\psi_0^{\mathrm{u}\star} = -1/8$,
    $\psi_1^{\mathrm{x}\star} = 0$), so for every optimal selector `sel`, the closed-loop system
    admits no discrete-time ISS-Lyapunov function (`∀ V, ¬ Dynamics.IsDiscreteISSLyapunovOn ... V`)
    and is not regionally ISS (`¬ Dynamics.IsDiscreteISSOn ...`).
  - `Papers.arxiv_2509_18760.erratum_stepZeroRemainder_nonzero_at_optimal_candidate` in
    `Papers/arxiv_2509_18760/ClosedLoopISS.lean` separately witnesses `stepZeroRemainder ≠ 0` and
    $\bar{w} \ne 0$ at $w_t = 0$ for an optimal RMPC candidate.
- **Amended statements**: `Papers/arxiv_2509_18760/ClosedLoopISS.lean` defines
  `stepZeroRemainder` and `rmpcPerturbationGain`, proves the exact one-step dissipation inequality
  retaining `‖stepZeroRemainder‖` (`optimalValue_step_dissipation_le_rmpcPerturbationGain`,
  `optimalValue_step_dissipation_explicit`, `exists_optimalValue_step_dissipation`), and proves
  regional ISS-Lyapunov and discrete-time ISS (`Dynamics.IsDiscreteISSLyapunovOn` and
  `Dynamics.IsDiscreteISSOn`) in three regimes:
  1. Unconditional regional ISS for linear nominal dynamics $f(x, u) = A x + B u$
     (`iss_of_linear_dynamics`, `exists_optimal_selector_iss_of_linear_dynamics`);
  2. Anchored step-zero or vanishing-remainder selectors (`iss_of_anchored_stepZero`,
     `iss_of_zero_stepZeroRemainder`);
  3. Nonlinear selectors whose step-zero remainder is dominated by the stage state cost via
     `rmpcPerturbationGain * ‖stepZeroRemainder f x (sel x)‖ ≤ θ * (x^\top Q x)` with $\theta < 1$
     (`iss_of_stepZeroRemainder_bound`), jointly instantiated with Theorem 1 on a concrete 2-state,
     1-input, horizon $T = 2$ cubic nonlinear system in `exists_planar_horizon2_nonlinear_rmpc_iss`
     (`Papers/arxiv_2509_18760/Benchmark.lean`).

## Source & Attribution

- **Title**: *Guaranteed Robust Nonlinear MPC via Disturbance Feedback*
- **Author(s)**: Antoine P. Leeman, Johannes Köhler, Melanie N. Zeilinger
- **Copyright**: Copyright © 2025 Antoine P. Leeman, Johannes Köhler, Melanie N. Zeilinger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2509.18760 (`arXiv:2509.18760v1`, submitted 2025-09-23); arXiv math.OC (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

All formalized declarations live in `namespace Papers.arxiv_2509_18760` (together with reusable
discrete-time input-to-state stability infrastructure in
`PaperLib.Dynamics.DiscreteStability.InputStateStability` and
`PaperLib.Optimization.Control.InputStability`) and are proved in Lean with standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or `megatheorem`
imports.

- **Formalized mathematical content (§I–§IV and Appendix A)**:
  - **§I–§II Problem setup** (`Setup.lean`): stacked state-input vectors, componentwise absolute
    values, $\ell_\infty$ balls, $\ell_1$ and matrix-$\infty$ dual norms, uncertain $C^2$
    discrete-time nonlinear dynamics $x(t+1) = f(x(t), u(t)) + E(x(t), u(t))\,w(t)$, compact
    polytopic state-input constraints $\mathcal{C}$, and quadratic stage/terminal costs with
    coercivity and Lipschitz bounds.
  - **§III-A Robust reachable sets & Proposition 1** (`Linearization.lean`, `Reachability.lean`):
    nominal nonlinear trajectories, partial Fréchet Jacobians $A(z, v)$ and $B(z, v)$, LTV error
    approximations, Lagrange Hessian curvature overbounds (Remark 1), causal equivalence between
    affine error feedback and disturbance-feedback impulse responses, and finite-horizon robust
    reachable-tube inclusions (Proposition 1).
  - **§III-B Finite-horizon RMPC optimization** (`Defs.lean`): Minkowski state, input, and joint
    tubes, exact variational characterization of $\|[\Phi_{(k)}, \psi_k]\|_\infty \le \tau_k$,
    exact $\ell_1$ support-function polytopic tightening equivalences for $\mathcal{C}$ and
    $\mathcal{X}_{\mathrm{f}}$, RMPC feasibility predicates, and terminal RPI and Lyapunov
    decrease conditions (Assumptions 2–3).
  - **§IV-A & Appendix A Recursive feasibility & Theorem 1** (`RecursiveFeasibility.lean`):
    shifted candidate trajectory and block-shifted tube matrices, existence of the equivalent
    normalized disturbance $\bar{w} \in \mathcal{B}^{n_{\mathrm{x}}}$, shifted reachable-tube
    inclusions, robust positive/control invariance of the RMPC feasible region, and all-time
    closed-loop recursive feasibility and constraint satisfaction (Theorem 1).
  - **§IV-B Stability, minimizer existence & Theorem 2** (`Stability.lean`, `ClosedLoopISS.lean`,
    `Benchmark.lean`): global RMPC minimizer attainment via right-diagonal tube contraction and
    compactness, quadratic lower and global upper value-function bounds on the feasible region
    (formalizing the local-to-global boundedness step via
    `Dynamics.pow_upper_bound_of_local_and_bddAbove`), explicit one-step value-function dissipation
    retaining the step-zero linearization remainder, regional ISS-Lyapunov and discrete-time ISS
    guarantees (`Dynamics.IsDiscreteISSLyapunovOn` and `Dynamics.IsDiscreteISSOn`) for linear
    nominal dynamics unconditionally and for anchored or stage-cost-dominated nonlinear regimes,
    and a concrete 2-state, 1-input, horizon $T = 2$ cubic nonlinear benchmark instantiating all
    assumptions and both main theorems simultaneously.
- **Empirical and algorithmic sections outside the mathematical scope (§V–§VI)**:
  - Section V (*Implementation via SCP*, Algorithm 1, Remarks 2–3) describes an iterative
    sequential convex programming (SCP) / real-time iteration (RTI) solver heuristic and informal
    per-iteration big-$\mathcal{O}$ floating-point operation counts without formal convergence
    theorems.
  - Section VI (*Numerical Examples*: cart-pole, 17-state rocket landing with heuristic $\mu = 0$
    and omitted terminal constraints, soft-constrained MPC plots, and Apple M1 / LEON4 runtime
    tables) consists of numerical simulation benchmarks and hardware timing measurements.
- **Statement discrepancies & amended hypotheses**: Four discrepancies in `arXiv:2509.18760v1`
  (Assumption 1 disturbance omission in Eq. (9), Remark 1 Eqs. (11)–(13) with state-dependent
  $E(x, u)$, nominal anchoring $(z_k, v_k) \in \mathcal{C}$ in Problem (22) / Theorem 1, and
  unanchored step-zero remainder in Theorem 2) are documented with compiling counterexamples and
  amended theorems in `## Formalization Notes`.

## Section-to-Module Map

| Paper section (`arXiv:2509.18760v1`) | Module | Key Lean declarations |
|:--- |:--- |:--- |
| Reusable discrete-time ISS & ISS-Lyapunov extensions | `PaperLib/Optimization/Control/InputStability.lean` | `Dynamics.pow_upper_bound_of_local_and_bddAbove`, `Dynamics.exists_pow_upper_bound_of_local_and_bddAbove`, `Dynamics.IsDiscreteISSOn.tendsto_zero_of_zero_disturbance`, `Dynamics.isDiscreteISSLyapunovOn_of_pow_bounds`, `Dynamics.isDiscreteISSOn_of_pow_bounds` |
| §I Notation & §II Problem Setup (Eqs. 1–5) | `Papers/arxiv_2509_18760/Setup.lean` | `stackXU`, `vecAbs`, `unitInfBall`, `vecL1Norm`, `matInfNorm`, `nonlinearStep`, `nonlinearRollout`, `closedLoopRollout`, `IsWellPosedSystem`, `constraintPolytope`, `IsAdmissibleConstraintSet`, `stageCost`, `terminalCost` |
| §III-A Linearization, Assumption 1 & Remark 1 (Eqs. 6–15) | `Papers/arxiv_2509_18760/Linearization.lean` | `IsNominalTrajectory`, `stateJacobian`, `inputJacobian`, `ltvStep`, `IsLiteralLinearizationBound`, `IsUncertainLinearizationBound`, `stepHessianForm`, `curvatureBound`, `lagrangeOverbound`, `isUncertainLinearizationBound_lagrangeOverbound_of_const`, `IsLTVAuxTrajectory`, `affineErrorFeedback` |
| §III-B Finite-Horizon RMPC (Problem 22, Eqs. 20–22) & §IV Terminal Conditions (Eqs. 24–25) | `Papers/arxiv_2509_18760/Defs.lean` | `stateTube`, `inputTube`, `jointTube`, `concatTubeInfNorm`, `forall_mem_constraintPolytope_iff_tightened`, `terminalPolytope`, `IsOriginInteriorTerminalSet`, `forall_mem_terminalPolytope_iff_tightened`, `rmpcCost`, `RMPCCandidate`, `IsLiteralRMPCFeasible`, `IsAnchoredNominalRMPCFeasible`, `IsTerminalRPISet`, `IsTerminalLyapunovDecrease` |
| §III-A Proposition 1 & Linearization Counterexamples (Eqs. 16–19) | `Papers/arxiv_2509_18760/Reachability.lean` | `IsDisturbanceFeedbackLoop`, `slp_tube_representation`, `affineErrorFeedback_eq_disturbanceFeedback`, `exists_affineErrorFeedback_gains_of_isUnit`, `slp_reachable_sets_of_affineErrorFeedback`, `forall_slp_reachable_sets_of_affineErrorFeedback`, `IsAnchoredNominalRMPCFeasible.closedLoop_constraints_and_terminal`, `erratum_eq_LTV_uncertain_literal_insufficient`, `erratum_rem_def_stateDependent_E_counterexample` |
| §IV-A Theorem 1, Appendix A & Unanchored Counterexample (Eqs. 23, 27–43) | `Papers/arxiv_2509_18760/RecursiveFeasibility.lean` | `rmpcFeedbackInput`, `feasibleRegion`, `shiftedCandidate`, `exists_equiv_disturbance`, `IsAnchoredNominalRMPCFeasible.shiftedCandidate_feasible`, `isRobustPositiveInvariantSet_feasibleRegion`, `recursive_feasibility_of_selector`, `recursive_feasibility`, `erratum_literal_rmpc_not_recursively_feasible` |
| §IV-B Optimal Value (Eq. 26), Minimizer Existence & Value Bounds | `Papers/arxiv_2509_18760/Stability.lean` | `optimalValue`, `IsOptimalRMPCCandidate`, `exists_isOptimalRMPCCandidate`, `exists_isOptimalRMPCCandidate_lagrangeOverbound_const`, `optimalValue_ge_stateQuadForm`, `terminalPolytope_subset_feasibleRegion`, `optimalValue_le_terminalCost_on_terminalPolytope`, `exists_global_quad_upper_bound_optimalValue`, `closedLoopRollout_const_eq_discreteDisturbanceTraj` |
| §IV-B One-Step Dissipation & Theorem 2 Regional ISS | `Papers/arxiv_2509_18760/ClosedLoopISS.lean` | `stepZeroRemainder`, `rmpcPerturbationGain`, `optimalValue_step_dissipation_le_rmpcPerturbationGain`, `optimalValue_step_dissipation_explicit`, `iss_of_stepZeroRemainder_bound`, `iss_of_zero_stepZeroRemainder`, `iss_of_anchored_stepZero`, `iss_of_linear_dynamics`, `exists_optimal_selector_iss_of_linear_dynamics` |
| §IV-B Unanchored ISS Counterexample & Planar $T = 2$ Benchmark | `Papers/arxiv_2509_18760/Benchmark.lean` | `erratum_thm_iss_unanchored_fixed_point`, `exists_planar_horizon2_nonlinear_rmpc_iss` |
| Paper umbrella | `Papers/arxiv_2509_18760.lean` | Re-exports all modules of `Papers.arxiv_2509_18760` |
