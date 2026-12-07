# Agent-Supervisor Coordination for Decentralized Event-Triggered Optimization (`arXiv:2109.05356v1`)

Lean 4 formalization of Priyank Srivastava, Guido Cavraro, and Jorge Cortés, *Agent-Supervisor Coordination for Decentralized Event-Triggered Optimization* (`arXiv:2109.05356v1`, IEEE Control Systems Letters, vol. 6, pp. 1970–1975, 2021).

## Formalization Notes

The notes below record all statement discrepancies and boundary formalization notes identified while formalizing Priyank Srivastava, Guido Cavraro, and Jorge Cortés, *Agent-Supervisor Coordination for Decentralized Event-Triggered Optimization* (`arXiv:2109.05356v1`, compiled source `main.tex`). Every discrepancy is backed by compiling Lean 4 counterexamples on genuine Euclidean carriers satisfying all explicit source hypotheses of `arXiv:2109.05356v1`.

---

### 1. Missing Convexity, Closedness, and Minimizer Hypotheses in `` (Section II)

- **Source statement (`main.tex`, `arXiv:2109.05356v1`, Section II, lines 202–209, ``)**:
  Assuming only that $\Omega \subseteq \mathbb{R}^n$ is convex and $\nabla h$ is locally Lipschitz continuous on an open set containing $\Omega$, part (ii) asserts that for all $\lambda > 0$, the continuous projected gradient dynamics $\dot{x} = \Pi_\Omega(x - \lambda \nabla h(x)) - x$ (eq (6), ``) is stable and every trajectory starting in $\Omega$ converges to a solution of $\min_{x \in \Omega} h(x)$ (eq (5), ``).
- **Note**:
  Without closedness of $\Omega$ (needed for well-definedness of $\Pi_\Omega$), convexity of $h$ on $\Omega$, and existence of a constrained minimizer of $h$ over $\Omega$, part (ii) does not hold — even when $\Omega$ is closed (or compact) convex and $h \in C^\infty$ with locally Lipschitz gradient everywhere:
  1. Without convexity of $h$, trajectories can converge to a non-optimal stationary point (even a strict local maximum).
  2. Without existence of a constrained minimizer, trajectories can diverge to infinity even for convex linear $h$.
  3. Without convexity and a minimizer together, solutions can blow up in finite time despite $h \in C^\infty$ having locally Lipschitz gradient everywhere on $\mathbb{R}^n$.
  (In the cited literature `\cite{YSX-JW:00,XBG:03}`, pseudoconvexity/convexity and solution-set / compactness / coercivity assumptions are imposed.)
- **Compiling Lean 4 counterexamples (`Papers/arxiv_2109_05356/Preliminaries.lean`)**:
  - `thm_invariant_counterexample_nonconvex`: $\Omega = [-1, 1] \subseteq \mathbb{R}^1$ (compact convex), $h(x) = -\frac{1}{2}\|x\|^2$ ($1$-Lipschitz $\nabla h$), $\lambda = 1$, constant trajectory $x(t) \equiv 0 \in \Omega$ converging to $0$, which is not a minimizer on $\Omega$.
  - `thm_invariant_counterexample_unbounded_linear`: $\Omega = \mathbb{R}^1$ (closed convex), $h(x) = x_0$ (convex with $0$-Lipschitz $\nabla h$), $\lambda = 1$, trajectory $x(t) = -t e_0$ diverging linearly ($\|x(t)\| \to \infty$).
  - `thm_invariant_counterexample_finite_time_blowup`: $\Omega = \mathbb{R}^1$ (closed convex), $h(x) = -\frac{1}{3} x_0^3$ ($C^\infty$ with `LocallyLipschitzOn Set.univ (gradient h)`), $\lambda = 1$, trajectory $x(t) = (1 - t)^{-1} e_0$ blowing up as $t \to 1^-$ and admitting no extension to $[0, \infty)$.
- **Amended formalization (`Papers/arxiv_2109_05356/Preliminaries.lean`)**:
  `thm_invariant_part_i`, `thm_invariant_part_i_global`, `thm_invariant_part_ii`, and `thm_invariant_part_ii_of_isCompact` restore all stated conclusions (forward invariance, global well-posedness, Lyapunov stability of constrained minimizers, and asymptotic convergence) by adding `IsClosed Ω`, `ConvexOn ℝ Ω h`, and existence of a constrained minimizer `∃ xMin ∈ Ω, IsMinOn h Ω xMin` (automatically discharged in `thm_invariant_part_ii_of_isCompact` when `IsCompact Ω`).

---

### 2. Omitted Step-Size Factor $\lambda$ in `` and Eq (13) `` (Section IV)

- **Source statement (`main.tex`, `arXiv:2109.05356v1`, Section IV, lines 328–369, `` & eq (13) ``)**:
  The proposition states that for all $\lambda > 0$, the minimum inter-event time under eq (10) (``) is lower bounded by
  $$\tau_{\mathrm{paper}} = \frac{1}{\lambda H} \log\!\left(\frac{\sigma \lambda H}{L_g} + 1\right) > 0, \qquad H = \max_{i \in [n]} \max_{x \in \mathcal{F}_0} \nabla_{x_i}^2 f_i(x_i).$$
  In eq (13) (``), the time derivative of $|x_i - x_i^k| / |z_i|$ along $\dot{x}_i = -\lambda z_i$ (eq (9)) is written with leading term $1$ instead of $\lambda$, leading to comparison ODE $\dot{y} = 1 + \lambda H y$ instead of $\dot{y} = \lambda + \lambda H y$.
- **Note**:
  Since $\dot{x}_i = -\lambda z_i$, the first term in $\frac{d}{dt} \frac{|x_i - x_i^k|}{|z_i|}$ is $\lambda \frac{(x_i - x_i^k)(-z_i)}{|x_i - x_i^k||z_i|} \le \lambda$, giving $\frac{d}{dt} \frac{|x_i - x_i^k|}{|z_i|} \le \lambda + \lambda H \frac{|x_i - x_i^k|}{|z_i|}$ and comparison solution
  $$y(t) = \frac{1}{H} \left(e^{\lambda H (t - t_k)} - 1\right).$$
  Equating $y(t) = \sigma / L_g$ yields the sharp bound $\tau = \frac{1}{\lambda H} \log\!\left(\frac{\sigma H}{L_g} + 1\right)$ (without $\lambda$ inside the logarithm). Whenever $\lambda > 1$, $\tau_{\mathrm{paper}}$ strictly overestimates the true minimum inter-event time. Moreover, when $H = 0$ (affine local costs) or $L_g = 0$ (affine coupling cost), the algebraic formula divides by zero.
- **Compiling Lean 4 counterexample (`Papers/arxiv_2109_05356/UnconstrainedExistence.lean`)**:
  `prop_zeno_paper_formula_counterexample` constructs the 1-dimensional strongly convex quadratic instance $n = 1$, $f_0(r) = \frac{1}{2} r^2$, $g(x) = \frac{1}{2} x_0^2$, $\lambda = 10$, $\sigma = \frac{1}{2}$, $L_f = 1$, $L_g = 1$, $x(0) = 1$, with an explicit infinite-horizon event-triggered trajectory (`K = none`) whose inter-event times satisfy $t_{k+1} - t_k = \frac{1}{10} \log(3/2) < \frac{1}{10} \log 6 = \tau_{\mathrm{paper}}$ for every $k \in \mathbb{N}$ (while satisfying $t_{k+1} - t_k \ge \frac{1}{10} \log(3/2) = \text{sharpUnconstrainedMIET}$).
- **Amended formalization (`Papers/arxiv_2109_05356/Unconstrained.lean`)**:
  `sharpUnconstrainedMIET` defines $\frac{1}{\lambda L_f} \log(1 + \sigma L_f / L_g)$ when $L_g > 0, L_f > 0$, its $L_f \to 0^+$ limit $\sigma / (\lambda L_g)$ when $L_g > 0, L_f = 0$, and $1$ when $L_g = 0$ (where no trigger can ever fire). `prop_zeno_miet`, `prop_zeno_convergence`, and `prop_zeno` establish this sharp MIET lower bound and global asymptotic convergence.

---

### 3. Degeneracy Guards in `` (Section V) & Notation Note in Figure 1 (Section VI)

- **Source statements (`main.tex`, `arXiv:2109.05356v1`, Section V, lines 456–462 & 487–490, ``; Section VI, line 507, ``)**:
  1. `` states $\lambda < \bar{\lambda} = 1 / \bar{H}$ and $\bar{\tau} = \log(\sigma / (\lambda \bar{L}_g) + 1) > 0$, where $\bar{H} = \max_i \max_{x_i \in \mathcal{X}_i} f_i''(x_i)$.
  2. The caption of Figure 1 (``) writes "The values of $\lambda$ and $\gamma$ are taken as 0.2 and 0.9, respectively".
- **Formalization notes**:
  1. When $\bar{H} = 0$ (affine local costs), $1 / \bar{H}$ is undefined; writing the hypothesis multiplicatively as `lam * constrainedHessBound f X_i < 1` retains every $\lambda > 0$ when $\bar{H} = 0$ (and `constrained_unconditional_miet` / `constrained_unconditional_convergence` in `ConstrainedExistence.lean` establish Zeno-freeness and convergence for all $\lambda > 0$ even when $\lambda \bar{H} \ge 1$). When $\bar{L}_g = 0$ (or $n = 0$), $\sigma / (\lambda \bar{L}_g)$ divides by zero and no trigger can ever fire (`K = some 0`, formalized in `prop_zeno_constraints_miet`).
  2. In the Figure 1 caption, $\gamma = 0.9$ is a notation slip for the triggering parameter $\sigma = 0.9 \in (0, 1)$ used in eq (10) and eq (15) (formalized at $\lambda = 1/5$, $\sigma = 9/10$ in `PowerSystemWitness.lean`).

## Source & Attribution

- **Title**: *Agent-Supervisor Coordination for Decentralized Event-Triggered Optimization*
- **Author(s)**: Priyank Srivastava, Guido Cavraro, Jorge Cortes
- **Copyright**: Copyright © 2021 Priyank Srivastava, Guido Cavraro, Jorge Cortes (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2109.05356 (`arXiv:2109.05356v1`); DOI: https://doi.org/10.1109/LCSYS.2021.3135510; in IEEE Control Systems Letters, vol. 6, pp. 1970-1975 (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

All mathematical definitions, theorems, propositions, assumptions, remarks, and analytical power-distribution models in the compiled source `main.tex` (`arXiv:2109.05356v1`, `v1` matching the latest available arXiv revision) are formalized with zero `sorry`s entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero extra axioms or external conjectures.

Scope and statement repairs:

- **Statement repairs (see `## Formalization Notes`)**: Two statements in `arXiv:2109.05356v1` require amended hypotheses or formulas for validity: (1) `` requires closedness of the constraint set $\Omega$, convexity of $h$ on $\Omega$, and existence of a constrained minimizer in $\Omega$ (`thm_invariant_part_ii`, `thm_invariant_part_ii_of_isCompact`), with three explicit counterexamples proving necessity; (2) `` contains an omitted factor of $\lambda$ in eq (13) (``), repaired by `sharpUnconstrainedMIET` (`prop_zeno_miet`, `prop_zeno`), with an explicit counterexample `prop_zeno_paper_formula_counterexample` at $\lambda = 10$. Boundary cases ($H = 0$, $L_g = 0$, $\bar{H} = 0$, $\bar{L}_g = 0$, $n = 0$) are likewise guarded cleanly.
- **Constructive existence and unconditional constrained convergence**: Beyond the statements explicitly numbered in the paper, the formalization constructs global hybrid event-triggered trajectories for both unconstrained (`exists_unconstrainedEventTriggeredTrajectory`) and constrained (`exists_constrainedEventTriggeredTrajectory`) systems, proves self-triggered implementation equivalence (`remark_self_triggered_equiv`, `remark_constrained_self_triggered_equiv`), and formalizes the Section V conservativeness remark by proving Zeno-freeness and asymptotic convergence for every $\lambda > 0$ (`constrained_unconditional_miet`, `constrained_unconditional_convergence`).
- **Numerical simulations**: The nonlinear exact AC power flow MATPOWER numerical simulations and time-series plots in Figure 1(b)–(c) of Section VI are outside the scope of symbolic theorem proving; the formalization covers the analytical linearized substation power-balance model of eq (16) (``), its gradient chain rule, and a complete 5-generator IEEE 37-bus polynomial witness (`PowerSystemWitness.lean`) jointly inhabiting both the unconstrained and constrained theorems at the paper's Section VI parameters ($\lambda = 0.2$, $\sigma = 0.9$, $c = 2$, $\overline{x} = (0.7, 1, 0.8, 0.5, 0.3)$).

## Module Overview & Source Correspondence

Root umbrella: [`Papers.arxiv_2109_05356`](Papers/arxiv_2109_05356/).

| Module | Source sections / labels | Main declarations |
|:--- |:--- |:--- |
| [`Preliminaries.lean`](Papers/arxiv_2109_05356/Preliminaries.lean) | Sec II (``), eqs (1)–(6), `` | `ODE.IsClassKInf` (imported), `iss_lyapunov_event_triggered_descent`, `iss_lyapunov_strict_descent_at_trigger`, `projGradField`, `thm_invariant_part_i`, `thm_invariant_part_i_global`, `thm_invariant_part_ii`, `thm_invariant_part_ii_of_isCompact`, `thm_invariant_counterexample_{nonconvex,unbounded_linear,finite_time_blowup}` |
| [`Unconstrained.lean`](Papers/arxiv_2109_05356/Unconstrained.lean) | Sec III–IV (``, ``), eqs (7)–(13), Assumption 1, ``, `` | `separableCost`, `separableGrad`, `sublevelSet`, `UnconstrainedAssumptions`, `exists_lipschitz_const_sublevel`, `stageActive`, `ValidTriggerSchedule`, `IsUnconstrainedEventTriggeredTrajectory`, `prop_trigger_stage`, `prop_trigger`, `prop_trigger_lyapunov_stable`, `unconstrainedHessBound`, `sharpUnconstrainedMIET`, `prop_zeno_miet`, `prop_zeno_convergence`, `prop_zeno` |
| [`UnconstrainedExistence.lean`](Papers/arxiv_2109_05356/UnconstrainedExistence.lean) | Sec IV, Remark 3, eq (13) (``) | `agentTriggerPred`, `IsFirstTriggerAfter`, `remark_self_triggered_equiv`, `exists_unconstrainedEventTriggeredTrajectory`, `exists_unconstrainedEventTriggeredTrajectory_of_assumptions`, `paperUnconstrainedMIET`, `prop_zeno_paper_formula_counterexample` |
| [`Constrained.lean`](Papers/arxiv_2109_05356/Constrained.lean) | Sec III & V (``), eqs (14)–(15) (``, ``), ``, `` | `Optimization.productSet` & `Optimization.metricProj` (imported), `ConstrainedAssumptions`, `productSet_isCompact`, `exists_lipschitz_const_productSet`, `constrainedStageField`, `constrainedAgentStep`, `IsConstrainedEventTriggeredTrajectory`, `prop_trigger_constraints_stage`, `prop_trigger_constraints_stable`, `prop_trigger_constraints`, `constrainedHessBound`, `sharpConstrainedMIET`, `prop_zeno_constraints_miet`, `constrained_convergence_of_cover`, `prop_zeno_constraints_convergence`, `prop_zeno_constraints` |
| [`ConstrainedExistence.lean`](Papers/arxiv_2109_05356/ConstrainedExistence.lean) | Sec V, eqs (14)–(15), remark after `` | `constrainedAgentTriggerPred`, `remark_constrained_self_triggered_equiv`, `constrained_unconditional_miet`, `constrained_unconditional_convergence`, `exists_constrainedEventTriggeredTrajectory`, `exists_constrainedEventTriggeredTrajectory_of_assumptions` |
| [`PowerSystemWitness.lean`](Papers/arxiv_2109_05356/PowerSystemWitness.lean) | Sec VI (`eq:p0_appx` eq (16)), Fig. 1 (``) | `substationPowerFlow`, `powerCouplingCost`, `hasGradientAt_powerCouplingCost`, `gradient_powerCouplingCost_apply`, `convexOn_powerCouplingCost`, `locallyLipschitz_gradient_powerCouplingCost`, `ieee37_unconstrainedAssumptions`, `ieee37_constrainedAssumptions`, `ieee37_constrained_nontrivial`, `ieee37_unconstrained_execution_witness`, `ieee37_constrained_execution_witness` |
