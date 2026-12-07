# Certified Approximate Reachability (CARe): Formal Error Bounds on Deep Learning of Reachable Sets (`arXiv:2503.23912v1`)

## Formalization Notes

The notes below record four mathematical discrepancies identified in the compiled LaTeX source of Prashant Solanki, Nikolaus Vertovec, Yannik Schnitzer, Jasper Van Beers, Coen de Visser, and Alessandro Abate, *Certified Approximate Reachability (CARe): Formal Error Bounds on Deep Learning of Reachable Sets* (`arXiv:2503.23912v1`), together with compiling Lean 4 counterexamples on genuine `IsGameDynamics` and `IsTargetCost` systems in [`ErrataCounterexamples.lean`](Papers/arxiv_2503_23912/ErrataCounterexamples.lean) and the sharp amended statements proved in the main formalization.

---

### 1. Theorem 1 (Section 5.2, lines 49–80 of `sec5_e_accurate.tex`): Unconstrained PDE vs. Obstacle Formulation and Lower Value Function Sign

- **Compiled source**: Section 5.2, Theorem 1 (`sec5_e_accurate.tex`, lines 49–80).
- **Note**:
  1. Because the running-cost-perturbed value functions $\overline{V}(t, x) = V(t, x; +\varepsilon_2)$ and $\underline{V}(t, x) = V(t, x; -\varepsilon_2)$ take the infimum over stopping times $\tau \in [t, T]$, they satisfy the obstacle constraint $V \le g$ and solve a variational/obstacle Hamilton–Jacobi equation $\min\{g - w,\, \partial_t w + \min\{c,\, H + c\}\} = 0$ rather than the unconstrained PDE $\partial_t w + \min\{c,\, H + c\} = 0$ on the contact set $\{w = g\}$. Specifically, $\overline{V}$ satisfies the backward viscosity subsolution inequality globally (`upperValueFun_isBackwardHJSubsolutionOn_min`) and the supersolution inequality on the strict sub-obstacle open set $\{\overline{V} < g\}$ (`upperValueFun_isBackwardHJSolutionOn_min_of_lt`), whereas at obstacle contact $\{\overline{V} = g\}$ the supersolution inequality can fail.
  2. For the lower value function $\underline{V}$ with running cost $c = -\varepsilon_2 < 0$, taking the infimum over $\tau \in [t, T]$ gives $\partial_t \underline{V} + \min\{-\varepsilon_2,\, H - \varepsilon_2\} \le 0$ (not $\ge 0$) on $\{\underline{V} < g\}$; accordingly, $\underline{V}$ satisfies the supersolution inequality on $\{\underline{V} < g\}$ (`valueFun_isBackwardHJSupersolutionOn_add_of_lt` with $c = -\varepsilon_2$) rather than the subsolution inequality, and fails the subsolution inequality both inside $\{\underline{V} < g\}$ and at obstacle contact $\{\underline{V} = g\}$.
- **Formal counterexamples** ([`ErrataCounterexamples.lean`](Papers/arxiv_2503_23912/ErrataCounterexamples.lean)):
  - `upperValueFun_not_isBackwardHJSupersolutionOn_min`: with $f \equiv 0$, $g \equiv 0$, $T = 1$, and $\varepsilon_2 = 1$, $\overline{V} \equiv 0$ fails the backward supersolution condition of $\partial_t w + \min\{1, H + 1\} = 0$ at $(1/2, 0)$.
  - `lowerValueFun_not_isBackwardHJSubsolutionOn_min_strict`: with $f \equiv 1$, $g(x) = \mathrm{clamp}_2(x_0 / 2)$, $T = 2$, and $\varepsilon_2 = 1$, on the strict sub-obstacle region $\{1 < t < 2,\, |x_0| < 1\}$ we have $\underline{V}(t, x) = x_0 / 2 - (2 - t) / 2 < g(x)$, and $\underline{V}$ fails the backward subsolution condition of $\partial_t w + \min\{-1, H - 1\} = 0$.
  - `lowerValueFun_not_isBackwardHJSubsolutionOn_min_contact`: with $f \equiv -2$, $g(x) = \mathrm{clamp}_2(-x_0)$, $T = 2$, and $\varepsilon_2 = 1$, at obstacle contact $\underline{V}(3/2, 0) = g(0) = 0$, $\underline{V}$ also fails the backward subsolution condition.
- **Amended statements**:
  - [`ViscositySolution.lean`](Papers/arxiv_2503_23912/ViscositySolution.lean): `upperValueFun_isBackwardHJSubsolutionOn_min`, `upperValueFun_isBackwardHJSolutionOn_min_of_lt`, `valueFun_isBackwardHJSupersolutionOn_add_of_lt`, and `valueFun_isBackwardObstacleHJSolutionOn` (global backward obstacle Hamilton–Jacobi viscosity characterization for every running cost $c \in \mathbb{R}$, with comparison uniqueness `eq_of_isBackwardObstacleHJSolutionOn` in [`ObstacleComparison.lean`](Papers/arxiv_2503_23912/ObstacleComparison.lean)).

---

### 2. Equation (18) (Section 5.2, lines 82–90 of `sec5_e_accurate.tex`): Sign Orientation of the PDE Residual Bound

- **Compiled source**: Section 5.2, Equation (18) (`sec5_e_accurate.tex`, lines 82–90).
- **Note**: Under the convention $\overline{V}(t, x) = V(t, x; +\varepsilon_2)$ (upper envelope, solving $\min\{g - w, \partial_t w + \min\{\varepsilon_2, H + \varepsilon_2\}\} = 0$) and $\underline{V}(t, x) = V(t, x; -\varepsilon_2)$ (lower envelope, solving $\min\{g - w, \partial_t w + \min\{-\varepsilon_2, H - \varepsilon_2\}\} = 0$), a candidate $V_\theta$ with $|\partial_t V_\theta + \min\{0, H\}| \le \varepsilon_2$ satisfies $\partial_t V_\theta + \min\{\varepsilon_2, H + \varepsilon_2\} \ge 0$ (making $V_\theta$ a viscosity supersolution of the $+\varepsilon_2$ obstacle PDE, hence $\overline{V} \le V_\theta$) and $\partial_t V_\theta + \min\{-\varepsilon_2, H - \varepsilon_2\} \le 0$ (making $V_\theta$ a viscosity subsolution of the $-\varepsilon_2$ obstacle PDE, hence $V_\theta \le \underline{V}$). Thus the inequality chain holds in the direction
  $$\underline{V}(t, x) - \varepsilon_1 \le V_\theta(t, x) \le \overline{V}(t, x) + \varepsilon_1$$
  rather than $V_\theta \le \overline{V}$ and $\underline{V} \le V_\theta$. Both directions still imply the main bilateral error bound $|V^*(t, x) - V_\theta(t, x)| \le \varepsilon_1 + \varepsilon_2 (T - t)$.
- **Formal counterexamples** ([`ErrataCounterexamples.lean`](Papers/arxiv_2503_23912/ErrataCounterexamples.lean)):
  - `vtheta_not_le_upperValueFun_global`: with $f \equiv 0$, $g \equiv 0$, $\varepsilon_1 = 1/10$, $\varepsilon_2 = 2$, the $C^\infty$ candidate $V_\theta(t, x) = \frac{3}{2}(1 - t)$ satisfies zero boundary loss and PDE loss $3/2 < 2$ globally on $[0, 1] \times \mathbb{R}$, yet $V_\theta(0, 0) = 3/2 > 0 = \overline{V}(0, 0)$.
  - `lowerValueFun_not_le_vtheta_global`: with $f \equiv 1$, $g(x) = 2\arctan(x_0)$, $\varepsilon_1 = 1/10$, $\varepsilon_2 = 1$, the $C^\infty$ candidate $V_\theta(t, x) = 2\arctan(x_0) - \frac{1}{2}(1 - t)$ satisfies zero boundary loss and PDE loss $1/2 < 1$ globally on $[0, 1] \times \mathbb{R}$, yet $V_\theta(0, 0) = -1/2 < 0 = \underline{V}(0, 0)$.
- **Amended statements**:
  - [`CertifiedReachability.lean`](Papers/arxiv_2503_23912/CertifiedReachability.lean): `valueFunStar_le_nn_add_on_cone`, `nn_sub_le_valueFunStar_on_cone`, `abs_valueFunStar_sub_nn_le_on_cone`, and `abs_valueFunStar_sub_nn_le`.

---

### 3. Lemma 1 (Appendix B, lines 156–215 of `appedix.tex`) and Equation (7) (Section 2, line 39 of `sec2_Problem_Setup.tex`): Time-Autonomy Hypothesis

- **Compiled source**: Appendix B, Lemma 1 (`appedix.tex`, lines 156–215), and Section 2, Equation (7) (`sec2_Problem_Setup.tex`, line 39).
- **Note**: The time-shift proof of Lemma 1 translates trajectories from $[t + \sigma, T]$ back to $[t, T - \sigma]$ while evaluating the dynamics $f$ at shifted times. Without assuming that the vector field $f$ is autonomous (`IsAutonomousGame f`, i.e., $f(t_1, x, u, d) = f(t_2, x, u, d)$), both the backward time-monotonicity inequality $V(t, x) \le V(t + \sigma, x) + \int_t^{t + \sigma} \varepsilon\,ds$ and the standard backward HJB characterization (7) of $V^*$ fail.
- **Formal counterexamples** ([`ErrataCounterexamples.lean`](Papers/arxiv_2503_23912/ErrataCounterexamples.lean)):
  - `valueFun_not_mono_time_nonautonomous`: for the non-autonomous drift $f(t, x, u, d) = 3 - 3t$ on $[0, 2]$ with $U = D = \{0\}$, $g(x) = \mathrm{clamp}_4(x_0)$, and $\varepsilon = 1/4$, we have $V(0, 0) = 0 > -1 \ge V(1, 0) + \int_0^1 \frac{1}{4}\,ds$.
  - `valueFunStar_not_isBackwardHJSolutionOn_nonautonomous`: for the same system, $V^*(t, x) = x_0 - \frac{3}{2}t(2 - t)$ on $[0, 2] \times \{|x_0| \le 1\}$, so $\partial_t V^*(1/2, 0) + \min\{0, H(1/2, 0, \nabla_x V^*(1/2, 0))\} = -3/2 + 0 \ne 0$.
  - `vtheta_zero_residual_not_eq_valueFunStar_nonautonomous`: for the same system on $[0, 2] \times B(0, 4)$, a piecewise-$C^1$ function $V_\theta$ with exact zero terminal loss and exact zero PDE residual still has $V^*(0, 0) = 0 \ne -3/2 = V_\theta(0, 0)$.
- **Amended statements**:
  - [`BellmanOptimality.lean`](Papers/arxiv_2503_23912/BellmanOptimality.lean): `valueFun_mono_time_of_autonomous` (assuming `IsAutonomousGame f`).
  - [`ViscositySolution.lean`](Papers/arxiv_2503_23912/ViscositySolution.lean): `valueFunStar_isBackwardHJSolutionOn` and `valueFunStar_eq_of_isBackwardHJSolutionOn` (assuming `IsAutonomousGame f`).
  - [`CertifiedReachability.lean`](Papers/arxiv_2503_23912/CertifiedReachability.lean): `abs_valueFunStar_sub_nn_le_on_cone` and `abs_valueFunStar_sub_nn_le` (assuming `IsAutonomousGame f`).

---

### 4. Corollary 1 (Appendix B, lines 217–245 of `appedix.tex`): Quantifier Coupling in the Trajectory Obstacle Inequality

- **Compiled source**: Appendix B, Corollary 1 (`appedix.tex`, lines 217–245).
- **Note**: Corollary 1 evaluates $V(\tau, x(\tau))$ outside the $\inf_{\beta} \sup_{u}$ game quantifiers for a trajectory $x(\cdot)$ that is not coupled to the inner $\inf_{\beta} \sup_{u}$ players. When $x(\cdot)$ is generated by an arbitrary admissible strategy $\beta_0$, $V(\tau, x_{u, \beta_0}(\tau)) + \int_t^\tau \varepsilon\,ds$ can exceed $\inf_{\beta} \sup_{u} \bigl(\int_t^\tau \varepsilon\,ds + g(x_{u, \beta}(\tau))\bigr)$. The valid inequality couples the trajectory $x_{u, \beta}(\tau)$ inside the $\inf_{\beta} \sup_{u}$ game value at time $\tau$:
  $$V(t, x) \le \inf_{\beta} \sup_{u} \Bigl(V(\tau, x_{u, \beta}(\tau)) + \int_t^\tau \varepsilon\,ds\Bigr) \le \inf_{\beta} \sup_{u} \Bigl(\int_t^\tau \varepsilon\,ds + g(x_{u, \beta}(\tau))\Bigr).$$
- **Formal counterexample** ([`ErrataCounterexamples.lean`](Papers/arxiv_2503_23912/ErrataCounterexamples.lean)):
  - `coro_value_function_decreasing_false`: with $U = \{0\}$, $D = [-1, 1]$, $f(t, x, u, d) = d$, $T = 2$, $g(y) = \mathrm{clamp}_4(2 y_0)$, $\varepsilon = 1$, $t = 0$, $\tau = 1$, $x = 0$, and constant strategy $\beta_0 \equiv 1$, we have $x_{u, \beta_0}(1) = 1$, giving $V(1, 1) + \int_0^1 1\,ds \ge 2 > -1 \ge \inf_\beta \sup_u \bigl(\int_0^1 1\,ds + g(x_{u, \beta}(1))\bigr)$.
- **Formalized statement**:
  - [`ValueFunction.lean`](Papers/arxiv_2503_23912/ValueFunction.lean): `sInf_sSup_valueFun_add_cost_le` (and its Bellman dynamic programming counterpart `bellmanOptimality` in [`BellmanOptimality.lean`](Papers/arxiv_2503_23912/BellmanOptimality.lean)).

## Source & Attribution

- **Title**: *Certified Approximate Reachability (CARe): Formal Error Bounds on Deep Learning of Reachable Sets*
- **Author(s)**: Prashant Solanki, Nikolaus Vertovec, Yannik Schnitzer, Jasper Van Beers, Coen de Visser, Alessandro Abate
- **Copyright**: Copyright © 2025 Prashant Solanki, Nikolaus Vertovec, Yannik Schnitzer, Jasper Van Beers, Coen de Visser, Alessandro Abate (retained under CC BY 4.0).
- **Source**: <https://arxiv.org/abs/2503.23912> (`arXiv:2503.23912v1`); arXiv `eess.SY` (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (<https://creativecommons.org/licenses/by/4.0/>, legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see <https://creativecommons.org/licenses/by/4.0/legalcode>).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied. See the source archive for staged source and license metadata.

## Scope

All formalized theorems and counterexamples are proved completely without `sorry` and depend exclusively on the **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized scope**: All mathematical definitions, continuous-time differential game dynamics, Carathéodory trajectories, backward reachable tubes, running-cost-perturbed value functions, Bellman dynamic programming, backward Hamilton–Jacobi obstacle viscosity characterizations and comparison uniqueness, certified neural-network error bounds on backward-invariant cones and global domains, certified under- and over-approximations of backward reachable tubes, batch training objective and Algorithm 1 curriculum transitions, the 2D double-integrator reachability instantiation (`t₁ = 31 / 32`), and formal counterexamples documenting four statements in `arXiv:2503.23912v1` that require corrected hypotheses or obstacle formulations (see `## Formalization Notes`).
- **Out of scope**: Empirical neural-network training runs, solver runtimes, and numerical benchmark tables/plots in Section 6 (`sec6_case_study.tex`).

## Module Map

| Module | Paper Sections | Contents |
|:--- |:--- |:--- |
| [`Papers.arxiv_2503_23912.GameDynamics`](Papers/arxiv_2503_23912/GameDynamics.lean) | Section 2, Appendix A | Compact control and disturbance spaces `U, D`, bounded uniformly state-Lipschitz vector fields `IsGameDynamics`, time-independence `IsAutonomousGame`, measurable admissible controls/disturbances (`IsControlOn`, `IsDisturbanceOn`), nonanticipative strategies `IsNonanticipative`, and Carathéodory trajectories `caratheodoryTraj` with uniqueness, semigroup, Grönwall stability, and differentiation along smooth test functions. |
| [`Papers.arxiv_2503_23912.ValueFunction`](Papers/arxiv_2503_23912/ValueFunction.lean) | Sections 2–5, Appendix A | Bounded Lipschitz target cost `IsTargetCost`, target set `targetSet`, open-loop and nonanticipative backward reachable tubes (`openLoopBRT`, `strategyBRT`), differential game Hamiltonian `hamiltonian`, running-cost-perturbed value functions (`valueFun`, `valueFunStar`, `upperValueFun`, `lowerValueFun`), perturbation bounds, terminal values, and trajectory obstacle inequalities (`sInf_sSup_valueFun_add_cost_le`). |
| [`Papers.arxiv_2503_23912.HamiltonianTest`](Papers/arxiv_2503_23912/HamiltonianTest.lean) | Appendix A (Lemma 3) | Directional Hamiltonian viscosity-test differential inequalities along Carathéodory trajectories (`hamiltonianTest_upper_of_le`, `hamiltonianTest_lower_of_ge`). |
| [`Papers.arxiv_2503_23912.BellmanOptimality`](Papers/arxiv_2503_23912/BellmanOptimality.lean) | Appendix A (Lemmas 1–2) | Bellman dynamic programming principle (`bellmanOptimality`, `bellmanOptimality_mul`), autonomous time-monotonicity (`valueFun_mono_time_of_autonomous`), and joint Lipschitz–Hölder continuity (`abs_valueFun_sub_le`, `continuousOn_valueFun`). |
| [`Papers.arxiv_2503_23912.ObstacleComparison`](Papers/arxiv_2503_23912/ObstacleComparison.lean) | Section 5, Appendix A | Backward Hamilton–Jacobi obstacle viscosity subsolutions/supersolutions (`IsBackwardObstacleHJSubsolutionOn`, `IsBackwardObstacleHJSupersolutionOn`, `IsBackwardObstacleHJSolutionOn`) and comparison/uniqueness (`le_of_isBackwardObstacleHJSubsolutionOn`, `eq_of_isBackwardObstacleHJSolutionOn`). |
| [`Papers.arxiv_2503_23912.ViscositySolution`](Papers/arxiv_2503_23912/ViscositySolution.lean) | Section 2, Section 5 (Theorem 1), Appendix A | Viscosity characterizations of `V_c`, `V^*`, and `\overline{V}` (`valueFun_isBackwardHJSubsolutionOn_add`, `valueFun_isBackwardHJSupersolutionOn_add_of_lt`, `valueFunStar_isBackwardHJSolutionOn`, `upperValueFun_isBackwardHJSubsolutionOn_min`, `upperValueFun_isBackwardHJSolutionOn_min_of_lt`, `valueFun_isBackwardObstacleHJSolutionOn`). |
| [`Papers.arxiv_2503_23912.CertifiedReachability`](Papers/arxiv_2503_23912/CertifiedReachability.lean) | Sections 3–6 (Theorem 1, Algorithm 1) | DeepReach terminal and PDE residuals, SMT verification predicates (`IsSmtBoundaryCex`, `IsSmtPdeCex`, `IsSmtCounterexample`), certified value bounds (`valueFunStar_le_nn_add_on_cone`, `nn_sub_le_valueFunStar_on_cone`, `abs_valueFunStar_sub_nn_le_on_cone`, `abs_valueFunStar_sub_nn_le_on_cone_of_unsat`), certified BRT under-/over-approximations (`underApproxBRT_subset_strategyBRT_cone`, `strategyBRT_inter_subset_overApproxBRT_cone`), batch training objectives, Algorithm 1 curriculum transitions, and the 2D double-integrator instantiation. |
| [`Papers.arxiv_2503_23912.ErrataCounterexamples`](Papers/arxiv_2503_23912/ErrataCounterexamples.lean) | Section 2, Section 5, Appendix A | Formal counterexamples on genuine `IsGameDynamics` and `IsTargetCost` systems documenting the four items in `## Formalization Notes`. |
| [`Papers.arxiv_2503_23912`](Papers/arxiv_2503_23912/) | All | Root module exporting all modules above. |
