# Stability Properties of the Adaptive Horizon Multi-Stage MPC (`arXiv:2305.19448v1`)

Lean 4 (`v4.36.0`, `module` system) formalization of Zawadi Mdoe, Dinesh Krishnamoorthy, and Johannes Jäschke, *Stability Properties of the Adaptive Horizon Multi-Stage MPC*, `arXiv:2305.19448v1` (DOI: https://doi.org/10.1016/j.jprocont.2023.103002), based on `manuscript.tex`.

## Formalization Scope

- **Compiled Scope**: All mathematical definitions, assumptions, lemmas, propositions, theorems, and algorithm formulations in Sections 1–5 (`manuscript.tex` lines 290–1024, compiled strictly up to the end of the document excluding commented-out blocks) are formalized inside `namespace Papers.arxiv_2305_19448` on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers, together with concrete `Fin 1` and `Fin 2` non-vacuity and counterexample witnesses.
- **Numbering Note**: `manuscript.tex` uses a single shared counter for theorems and lemmas: Lemma 1 (Section 4.2.1), Lemma 2 (Section 4.2.1), Theorem 3 (Section 4.4), Theorem 4 (Section 5.2), Lemma 5 (Section 5.3), and Theorem 6 (Section 5.3, unlabeled in `manuscript.tex`). All references in this `README.md` follow this compiled single-counter numbering (note that some internal Lean declaration names such as `exists_theorem5_alpha_qpsi_narrow_counterexample` retain historical separate-counter numbering).
- **Boundary Notes**: Section 6 (Case Studies: numerical JuMP/IPOPT benchmarks for a mass-spring-damper, quadruple-tank system, and cooled CSTR) presents empirical solver benchmarks and simulation plots without deductive theorem statements, and is outside the formal proof scope. Mathematical discrepancies and missing hypotheses in literal compiled formulas of `arXiv:2305.19448v1` (Sections 4.1, 4.2.1, 4.2.2, 4.4 Equation (14) and Theorem 3, 4.5 Algorithm 1, 5.1 Assumptions 4.C and 5, 5.2 Theorem 4, and 5.3 Equation (20), Assumption 8, and Theorem 6) are documented with machine-checked counterexamples and amended theorems in `## Formalization Notes`.

## Verification Commands

```bash
lake build \
  PaperLib.Optimization.Control.DiscreteISpS.Comparison \
  PaperLib.Optimization.Control.DiscreteISpS.Lyapunov \
  PaperLib.Optimization.NonlinearProgramming.ParametricKKT.Basic \
  PaperLib.Optimization.NonlinearProgramming.ParametricKKT.ActiveSystem \
  PaperLib.Optimization.NonlinearProgramming.ParametricKKT.Sensitivity

lake exe axioms --module Papers.arxiv_2305_19448
```

## Module Map

### Shared `PaperLib/` Modules
- [`PaperLib/Optimization/Control/DiscreteISpS/Comparison.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Control/DiscreteISpS/Comparison.lean): Subadditive class-$\mathcal{K}$ bounds, discrete class-$\mathcal{KL}$ stability functions, uncertain discrete-time rollouts, and prefix disturbance supremum.
- [`PaperLib/Optimization/Control/DiscreteISpS/Lyapunov.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/Control/DiscreteISpS/Lyapunov.lean): Regional discrete-time ISpS (`Dynamics.IsRegionalISpS`), ISpS Lyapunov functions (`Dynamics.IsISpSLyapunovFun`), trajectory bounds, and indexed-horizon ISpS Lyapunov descent theorem.
- [`PaperLib/Optimization/NonlinearProgramming/ParametricKKT/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/NonlinearProgramming/ParametricKKT/Basic.lean): Parametric nonlinear programs (`Optimization.ParametricNonlinearProgram`), inequality-constraint adapter `ofLeCon`, and parametric KKT/LICQ/SC/SSOSC infrastructure.
- [`PaperLib/Optimization/NonlinearProgramming/ParametricKKT/ActiveSystem.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/NonlinearProgramming/ParametricKKT/ActiveSystem.lean): Active-set KKT map and Jacobian invertibility under LICQ and SSOSC.
- [`PaperLib/Optimization/NonlinearProgramming/ParametricKKT/Sensitivity.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Optimization/NonlinearProgramming/ParametricKKT/Sensitivity.lean): Smoothness and local Lipschitz KKT sensitivity theorem via the Implicit Function Theorem (`exists_kkt_sensitivity_of_licq_ssosc_sc`).

### Paper Modules (`Papers/arxiv_2305_19448`)
- [`Papers/arxiv_2305_19448.lean`](Papers/arxiv_2305_19448/): Root umbrella exporting all sixteen paper modules.
- [`ScenarioTree.lean`](Papers/arxiv_2305_19448/ScenarioTree.lean) (§1–§3): Uncertain discrete-time plant rollout, standard nominal MPC, scenario trees, non-anticipativity constraints, and multi-stage MPC.
- [`VariableTransformation.lean`](Papers/arxiv_2305_19448/VariableTransformation.lean) (§4.1, §4.3): Optimal equilibrium pairs (`HasSteadyStateSolutions`), shifted dynamics/costs/sets, adaptive-horizon problem family (`adaptiveValue`, `adaptiveFeedback`), nominal equivalent (`nominalEquivalent`), `Fin 2` witness, and leaf-varying equilibrium mismatch counterexample.
- [`TerminalRadius.lean`](Papers/arxiv_2305_19448/TerminalRadius.lean) (§4.2.1): Closed-loop linearization split, Assumption 2 (`HasStabilizingLQRTerminalLaw`), Lemma 1 Taylor residual bounds, infinite-horizon LQR/DARE, Assumption 3 (`HasSphericalTerminalRegions`), and Lemma 2 terminal radius (`terminalRadius`).
- [`CommonTerminal.lean`](Papers/arxiv_2305_19448/CommonTerminal.lean) (§4.2.2): Common-gain Stein equations, open-loop Step 2 counterexample, common terminal radius (`commonTerminalRadius`), weighted quadratic terminal cost (`weightedTerminalCost`), robust control invariance, and `Fin 2` witness.
- [`NLPSensitivity.lean`](Papers/arxiv_2305_19448/NLPSensitivity.lean) (§4.4): Euclidean `g ≤ 0` parametric NLP bridge, primal-dual packing, KKT points, multiplier set, strict complementarity, LICQ, and SSOSC.
- [`KKTSensitivity.lean`](Papers/arxiv_2305_19448/KKTSensitivity.lean) (§4.4): First-order predictor (`linearSensitivityApprox`), Theorem 3 KKT sensitivity (`exists_leCon_kkt_sensitivity_of_licq_ssosc_sc`), amended Equation (14) system, `Fin 1` sign counterexample, and compact-domain global Lipschitz upgrades.
- [`HorizonUpdate.lean`](Papers/arxiv_2305_19448/HorizonUpdate.lean) (§4.5): Admissible/feasible horizon sets, Algorithm 1 sensitivity horizon update (`sensitivityHorizonUpdate`, `algorithm1HorizonUpdate`), Definition 6 (`IsAdmissibleHorizonUpdate`, `IsFeasibleHorizonUpdate`), and `Fin 2` witness.
- [`StabilityAssumptions.lean`](Papers/arxiv_2305_19448/StabilityAssumptions.lean) (§5.1): Equation (18) nominal collapse, disturbance diameter (`disturbanceDiameter`), `HorizonNLPBranch` and KKT-branch sensitivity Lipschitz derivation, and Standing Assumptions 4–6 with common-terminal bridges.
- [`RecursiveFeasibility.lean`](Papers/arxiv_2305_19448/RecursiveFeasibility.lean) (§5.0, §5.2): Closed-loop Definitions 7–9 bridges, fully branched scenario trees (`fullyBranchedScenarioTree`), Theorem 4 (`recursiveFeasibility_fullyBranched`, `recursiveFeasibilityAssumption_of_algorithm1_of_pred_le`), and Assumption 7 (`RecursiveFeasibilityAssumption`).
- [`ISpSStability.lean`](Papers/arxiv_2305_19448/ISpSStability.lean) (§5.3): Nominal LQR cost (`nominalLQRCost`), Lemma 5 (effect of linearization on costs), Assumption 8 (`NominalNonlinearEffectsAssumption`), and Theorem 6 ISpS stability (`isps_stability_adaptive_horizon_multistage_mpc`, `isISpSLyapunovFun_and_isRegionalISpS_of_stateHorizonPolicy`).
- [`WitnessKKTBranch.lean`](Papers/arxiv_2305_19448/WitnessKKTBranch.lean): Concrete 2D nonlinear witness plant (`witPlant`, `witProb`), quadratic optimality characterization, and `N = 1` KKT branch (`witHorizonNLPBranch1`).
- [`WitnessKKTBranch2.lean`](Papers/arxiv_2305_19448/WitnessKKTBranch2.lean): Parametric KKT branch `witHorizonNLPBranch2` for horizon `N = 2` on `witProb`.
- [`StabilityWitness.lean`](Papers/arxiv_2305_19448/StabilityWitness.lean): Joint end-to-end 2D nonlinear multi-scenario witness (`exists_joint_adaptive_horizon_isps_witness_fin_two`) satisfying all hypotheses and conclusions of Theorems 4 and 6 simultaneously.
- [`Algorithm1Counterexample.lean`](Papers/arxiv_2305_19448/Algorithm1Counterexample.lean) (§4.5, §5.2): Machine-checked counterexamples to Algorithm 1 Step 1 (`algorithm1_step1_nmin_gt_nr_contradiction`) and literal Theorem 4 Taylor-predictor feasibility (`exists_algorithm1_taylor_infeasible_counterexample`).
- [`AssumptionCounterexamples.lean`](Papers/arxiv_2305_19448/AssumptionCounterexamples.lean) (§5.1): Machine-checked counterexamples to literal Assumption 4.C (`exists_ass4C_discontinuous_value_counterexample`, `exists_smooth_licq_sc_ssosc_feedback_lipschitz_counterexample`) and literal Assumption 5 (`exists_literal_ass5_counterexample`).
- [`StabilityCounterexamples.lean`](Papers/arxiv_2305_19448/StabilityCounterexamples.lean) (§4.2.1, §5.3): Machine-checked counterexamples for `q_r ≤ 1` in Lemma 1–2 (`exists_lemma1_q_le_one_terminalRadius_counterexample`), omitted `z₀ (H + 1) ∈ Xf` in Assumption 8 (`exists_ass8_literal_omission_counterexample`), and narrowing `(α_n, α_v)` to `α_{q,ψ}` (`exists_theorem5_alpha_qpsi_narrow_counterexample`).

## Formalization Notes

**Paper**: Zawadi Mdoe, Dinesh Krishnamoorthy, and Johannes Jäschke, *Stability Properties of the Adaptive Horizon Multi-Stage MPC*, `arXiv:2305.19448v1` (DOI: https://doi.org/10.1016/j.jprocont.2023.103002).

The notes below record mathematical discrepancies and missing hypotheses in compiled formulas and statements of `manuscript.tex` (`arXiv:2305.19448v1`), together with machine-checked counterexamples to the literal statements and the amended theorems proved in `Papers/arxiv_2305_19448/`. (Note: `manuscript.tex` uses a single shared counter for theorems and lemmas, giving Lemma 1, Lemma 2, Theorem 3, Theorem 4, Lemma 5, and Theorem 6; all notes below use this compiled numbering.)

### 1. Equilibrium-Shift Typos and Scenario-Dependent Equilibria in Section 4.1

- **Compiled location**: Section 4.1 (Equations (4)–(7), `manuscript.tex` lines 396–418, `arXiv:2305.19448v1`).
- **Literal statement**: Equation (4) prints $z_i^c = z_i^c - x_f^r$ and $\nu_i^c = \nu_i^c - \nu_f^r$ (for $\overline{z}_i^c$, $\overline{\nu}_i^c$, and $u_f^r$), and Equations (4)–(7) shift each scenario $c$ around its leaf equilibrium $(x_f^{r(c)}, u_f^{r(c)})$.
- **Mathematical issue & counterexample**: Whenever $x_f^{r(c)}$ varies across scenarios $c \in \mathbb{C}$, the shifted initial states $z_0^c - x_f^{r(c)} = x_k - x_f^{r(c)}$ fail to share a common initial condition $\overline{x}_0$, and distinct untransformed states $z_1^c \neq z_1^{c'}$ can collapse to $\overline{z}_1^c = \overline{z}_1^{c'}$ with $\overline{\nu}_1^c \neq \overline{\nu}_1^{c'}$, violating the non-anticipativity constraints. Verified in `Papers.arxiv_2305_19448.exists_distinct_equilibria_transform_mismatch` (`Papers/arxiv_2305_19448/VariableTransformation.lean`).
- **Repair formalized**: Shifting by a single shared equilibrium pair $(x_0^{\mathrm{eq}}, u_0^{\mathrm{eq}})$ preserves initial conditions, non-anticipativity, feasibility, and optimal values (`transformMultiStageProblem_const`, `isMultiStageFeasible_transform_iff`, `multiStageValue_transform_eq` in `VariableTransformation.lean`).

### 2. Parameter Ranges ($q_r > 1$, $\bar{\sigma}_r < 1$, $\epsilon_{LQ} < \underline{\lambda}_{W_r}$) in Lemma 1 and Lemma 2

- **Compiled location**: Section 4.2.1 (Lemma 1, `manuscript.tex` lines 463–465; Lemma 2 and Equation (10), lines 478–485, `arXiv:2305.19448v1`).
- **Literal statement**: Lemma 1 states only $M_r, q_r \in \mathbb{R}_+$, and Lemma 2 defines $c_f^r$ in Equation (10) with exponent $\frac{1}{q_r - 1}$ and $\Lambda_r := \frac{\bar{\lambda}_{W_r}}{(1 - \bar{\sigma}_r)^2}$ without stating $1 < q_r$, $0 < M_r$, $0 \le \bar{\sigma}_r < 1$, or $0 < \epsilon_{LQ} < \underline{\lambda}_{W_r}$.
- **Mathematical issue & counterexample**: On a smooth 1D plant $f(z, u, d) = \frac{1}{2} z + u + 2 z_0^2$ with $K = 0$, $\bar{\sigma} = \frac{1}{2}$, $\underline{\lambda}_W = \bar{\lambda}_W = 1$, $\epsilon_{LQ} = \frac{1}{4}$, and $M = 2$, the bound $|\phi(z, -Kz, 0)| \le M|z|^q$ holds on $\overline{B}(0, 1)$ for both $q = 1$ and $q = \frac{1}{2}$, yet $\overline{B}(0, c_f)$ fails positive invariance in both cases ($q = 1$ divides by $0$ in the exponent and $q = \frac{1}{2}$ gives $c_f > 64 \not\subset \overline{B}(0, 1)$). Verified in `Papers.arxiv_2305_19448.exists_lemma1_q_le_one_terminalRadius_counterexample` (`Papers/arxiv_2305_19448/StabilityCounterexamples.lean`).
- **Repair formalized**: Assuming $1 < q_r$, $0 \le \bar{\sigma}_r < 1$, $0 < \epsilon_{LQ} < \underline{\lambda}_{W_r} \le \bar{\lambda}_{W_r}$, and $0 < M_r$, `terminalRadius` yields a positive-invariant terminal ball satisfying Lyapunov descent (`isPositiveInvariantSet_terminalBall`, `terminalBall_invariance_and_descent_spectral` in `TerminalRadius.lean`).

### 3. Closed-Loop vs. Open-Loop Discrete Lyapunov Equation and Missing Weights in Section 4.2.2

- **Compiled location**: Section 4.2.2 (Terminal ingredients for a fully branched scenario tree, Step 2, `manuscript.tex` line 502; Step 4, line 505, `arXiv:2305.19448v1`).
- **Literal statement**: Step 2 writes $A_r^\top P_r A_r + Q = P_r^\top$ using the open-loop matrix $A_r$ and $Q$, and Step 4 writes $\psi(x) = \sum_r x^{r\top} P_r x^r$ without scenario weights $\omega_r$ or a common shifted state vector $x$.
- **Mathematical issue & counterexample**: Step 1 only guarantees Schur stability of $A_{K_r} = A_r - B_r K$, not of $A_r$. For $A_r = 2 I_2$, $B_r = I_2$, and $K = \frac{3}{2} I_2$, $A_{K_r} = \frac{1}{2} I_2$ is Schur stable, yet for every $Q \succ 0$ no $P_r \succ 0$ satisfies $A_r^\top P_r A_r + Q = P_r$. Verified in `Papers.arxiv_2305_19448.not_exists_posDef_openLoop_stein_two_smul_one` (`Papers/arxiv_2305_19448/CommonTerminal.lean`).
- **Repair formalized**: Closed-loop discrete Stein equation $A_{K_r}^\top P_r A_{K_r} + (Q + K^\top R K) = P_r$ (`existsUnique_commonGain_stein_posDef`) and weighted terminal cost `weightedTerminalCost` (`posDef_sum_smul_steinSeries`, `weightedTerminalCost_scenario_descent` in `CommonTerminal.lean`).

### 4. Signs, Parameter Subscripts, and Regularity in Section 4.4 (Theorem 3 and Equation (14))

- **Compiled location**: Section 4.4 (Theorem 3, lines 591, 597; Equation (14), `manuscript.tex` lines 606–622, `arXiv:2305.19448v1`).
- **Literal statement**: Theorem 3 line 591 prints $F$ for the objective $J$ and allows $k = 0$ ($k + 1 = 1$), while Equation (14) writes the right-hand side as $[\nabla_{wp}^2 \mathcal{L},\; \nabla h^\top,\; \nabla g_{\mathcal{A}}^\top]^\top$, omitting the minus signs on all three blocks and omitting the subscript $p$ on the constraint blocks.
- **Mathematical issue & counterexample**: On $\mathbb{R}^1$ with $J(w, p) = \frac{1}{2}(w_0 - p_0)^2$, $h_0(w, p) = w_0 - p_0$, and no inequality constraints, the unique branch $w^\star(p) = p$, $\lambda^\star(p) = 0$ satisfies SC, LICQ, and SSOSC everywhere, yet at $p_0 = 0$ along $\Delta p = (1)$ the literal unsigned right-hand side gives $1 = -1$ on both the Lagrangian-Hessian block and equality block. Verified in `Papers.arxiv_2305_19448.exists_kktMatrixSens_sign_counterexample_fin_one` (`Papers/arxiv_2305_19448/KKTSensitivity.lean`).
- **Repair formalized**: With $1 \le k$ (at least $C^2$ regularity) and right-hand side $[-\nabla_{wp}^2 \mathcal{L},\ -\nabla_p h^\top,\ -\nabla_p g_{\mathcal{A}}^\top]^\top$, the sensitivity system and Lipschitz/IFT theorem hold under standard Lean axioms (`repaired_kkt_sensitivity_gradient_eq`, `repaired_kkt_sensitivity_active_sum_eq`, `exists_leCon_kkt_sensitivity_of_licq_ssosc_sc` in `KKTSensitivity.lean`).

### 5. Algorithm 1 Step 1 ($N_{\min} > N_R$) and Literal Theorem 4 Sensitivity Predictor

- **Compiled location**: Section 4.5 (Algorithm 1, Step 1, `manuscript.tex` lines 637, 656) and Section 5.2 (Theorem 4, `manuscript.tex` lines 790–798, `arXiv:2305.19448v1`).
- **Literal statements**: Algorithm 1 Step 1 imposes $N_{\min} > N_R$, while Theorem 4 assumes a fully branched tree $N_R = N_k$ (with $N_k \ge N_{\min}$) and claims recursive feasibility for every $N_{k+1}$ returned by Algorithm 1 (which uses the linear Taylor predictor Equation (15)).
- **Mathematical issue & counterexamples**:
  1. $N_{\min} > N_R$ contradicts $N_R = N_k \ge N_{\min}$ (`Papers.arxiv_2305_19448.algorithm1_step1_nmin_gt_nr_contradiction`, `Papers/arxiv_2305_19448/Algorithm1Counterexample.lean`).
  2. On a $C^2$ 1D nonlinear plant satisfying Assumptions 4–6 and $N_R = N_k = 4$, Algorithm 1's first-order KKT sensitivity predictor (`algorithm1HorizonUpdate` wired to the exact derivative `fderiv ℝ wStar`) predicts early entry into $\mathbb{X}_f$ and reduces $N_k = 4 \mapsto N_{k+1} = 2$, yet $2 \notin \mathrm{feasibleHorizons}$ at the true nonlinear successor state (`Papers.arxiv_2305_19448.exists_algorithm1_taylor_infeasible_counterexample`, `Algorithm1Counterexample.lean`).
- **Repair formalized**: Standard shifting feasibility holds under $N_k - 1 \le N_{k+1}$ (`recursiveFeasibility_fullyBranched_of_pred_le` and `recursiveFeasibilityAssumption_of_algorithm1_of_pred_le` in `RecursiveFeasibility.lean`).

### 6. Omitted Strict Complementarity / Branch Regularity in Assumption 4.C and Uniform Lower Bound in Assumption 5

- **Compiled location**: Section 5.1 (Assumption 4.C, `manuscript.tex` line 756; Assumption 5, line 767, `arXiv:2305.19448v1`).
- **Literal statements**: Assumption 4.C states only that the solution satisfies LICQ and SSOSC so Theorem 3 applies; Assumption 5 writes $\alpha_p(|x|) \le \ell(x, \kappa(x), d^r)$ only along a feedback law $\kappa$.
- **Mathematical issue & counterexamples**:
  1. Even on $C^\infty$ problems where every optimal solution satisfies KKT, LICQ, SC, and SSOSC, switching between competing local-minimum branches yields discontinuous optimal values on compact sets (via disconnected compact $\mathbb{U}$, giving a counterexample to global Lipschitz `Lvx`, `exists_ass4C_discontinuous_value_counterexample`) and arbitrarily large feedback ratios $|u^\star(d^c) - u^\star(d^0)| > L_s |\Delta \mathbf{d}|$ for every $L_s > 0$ even when $\mathbb{X}, \mathbb{U}, \mathbb{X}_f$ are convex `closedBall`s (`exists_smooth_licq_sc_ssosc_feedback_lipschitz_counterexample`, `AssumptionCounterexamples.lean`).
  2. Restricting the stage-cost lower bound to $\kappa(x)$ allows another feasible input $u \in \mathbb{U}$ (even with everywhere positive-semidefinite stage cost $\ell(x, u, d) = |u - x|^2 \ge 0$, vanishing at $u = x \neq \kappa_s(x) = 2x$) to yield $V_1^{\mathrm{ahm}}(x) = 0 < \alpha_p(|x|)$, giving a counterexample to Equation (22) and `IsISpSLyapunovFun` (`exists_literal_ass5_counterexample`, `AssumptionCounterexamples.lean`).
- **Repairs formalized**: Compact single-branch $C^2$ KKT interface `HorizonNLPBranch` (`sensitivity_lipschitz_of_basicStabilityAssumptions`) and uniform stage-cost lower bound `∀ u ∈ plant.inputSet, α_p ‖x‖ ≤ ℓ x u (dParam r)` in `StageCostProperty` (`StabilityAssumptions.lean`).

### 7. Equation (20), Assumption 8 ($z^0_{N_{k+1}+1|k} \in \mathbb{X}_f$), and Theorem 6 Hypotheses in Section 5.3

- **Compiled location**: Section 5.3 (Equation (20), `manuscript.tex` line 841; Assumption 8, lines 850–859; Theorem 6, lines 862–865, `arXiv:2305.19448v1`).
- **Literal statements**: Equation (20) prints $z^0_{i+1} = A_0 z^0_i + B_0 \nu^0_i + \psi(z^0_i, d^0)$; Assumption 8 sets $N_{k+1} = H(x_k, N_k, z^0_{k+1|k})$ (nominal one-step state) and in Equation (21b) omits $z^0_{N_{k+1}+1|k} \in \mathbb{X}_f$ when $N_{k+1} < N_k$; Theorem 6 states only Assumptions 5 and 6 in its statement.
- **Mathematical issue & counterexamples**:
  1. Equation (20) conflates the dynamics nonlinear residual with the terminal cost $\psi$; the proof of Lemma 5 requires exact nominal closed-loop rollout `nominalLQRState`.
  2. Assumption 7 (`manuscript.tex` line 829) and the closed-loop proof of Theorem 6 (lines 908, 929, 955) select $N_{k+1} = H(x_k, N_k, x_{k+1})$ at the *uncertain* closed-loop successor $x_{k+1} = f(x_k, \kappa_{N_k}(x_k), d_0^r)$ ($r \in \mathbb{Q}$), whereas printed Assumption 8 (line 858) passes the *nominal* predicted successor $z^0_{k+1|k}$ instead of $x_{k+1}$, leaving Equation (21) uninstantiable at non-nominal disturbance realizations $d_0^r \neq d^0$.
  3. Omitting $z^0_{N_{k+1}+1|k} \in \mathbb{X}_f$ in Equation (21b) prevents applying Lemma 5 to $V_{N_k - N_{k+1} - 1}^{\mathrm{ahm}}(z^0_{N_{k+1}+1|k}, \mathbf{d}^0)$ in Equations (26c)–(26d). On a 1D quadratic-cost problem satisfying Assumptions 5–7, Lemma 5, and literal Assumption 8 without $z^0_{H+1|k} \in \mathbb{X}_f$, shortening $N_k = 3 \mapsto H = 1$ at $x_k = (2)$ increases `adaptiveValue` from $\le \frac{43}{8}$ to $\ge 40$, giving a counterexample to ISpS Lyapunov descent (`exists_ass8_literal_omission_counterexample`, `StabilityCounterexamples.lean`).
  4. Theorem 6's proof requires Assumptions 4, 7, and 8 and a nominal scenario $c_{\mathrm{nom}}$, and relies on the specific $(\alpha_n, \alpha_v)$ from Lemma 5 rather than $\alpha_{q,\psi}$: narrowing $(\alpha_n, \alpha_v)$ to $\alpha_{q,\psi}$ fails Assumption 8 on a linear-quadratic ISpS system where `(1/100) s^2` works (`exists_theorem5_alpha_qpsi_narrow_counterexample`, `StabilityCounterexamples.lean`).
- **Repairs formalized**: `NominalNonlinearEffectsAssumption` (including `z₀ (H + 1) ∈ Xf` under `H < N_k` and uncertain `x_next`), `adaptiveValue_nominal_descent_lt`, `isps_stability_adaptive_horizon_multistage_mpc`, and `isISpSLyapunovFun_and_isRegionalISpS_of_stateHorizonPolicy` (`ISpSStability.lean`).

## Source & Attribution

- **Title**: *Stability Properties of the Adaptive Horizon Multi-Stage MPC*
- **Author(s)**: Zawadi Mdoe, Dinesh Krishnamoorthy, Johannes Jäschke
- **Copyright**: Copyright © 2023 Zawadi Mdoe, Dinesh Krishnamoorthy, Johannes Jäschke (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2305.19448 (`arXiv:2305.19448v1`); DOI: https://doi.org/10.1016/j.jprocont.2023.103002; *Journal of Process Control*
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
