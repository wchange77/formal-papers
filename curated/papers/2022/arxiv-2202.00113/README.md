# Formalization of `arXiv:2202.00113v1`: *Imbedding Deep Neural Networks*

Lean 4 formalization of the continuous-depth Neural ODE invariant imbedding theory, Bolza variational optimality derivation, discrete Euler and integral architectures, numerical input-gradient approximations, constant-parameter augmented adjoint system, and time-series regression formulation from Andrew Corbett and Dmitry Kangin, *Imbedding Deep Neural Networks* (`arXiv:2202.00113v1`).

All formalization declarations reside strictly inside `namespace Papers.arxiv_2202_00113` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

The notes below record mathematical discrepancies and convention clarifications identified while formalizing Andrew Corbett and Dmitry Kangin, *Imbedding Deep Neural Networks* (`arXiv:2202.00113v1`, compiled source `inimnet-camera-ready.tex`). Each substantive discrepancy is accompanied by a compiling Lean 4 counterexample and a repaired formalization inside `namespace Papers.arxiv_2202_00113`.

### Substantive Mathematical Discrepancies

#### 1. Omitted Flow Consistency and Regularity Hypotheses in Theorems 1–2 and Eq. (8)
- **Location**: Section 2.2 (Theorem 1, Eqs. (6) and (8)) and Section 2.3 (Theorem 2, Eq. (10)).
- **Issue**:
  1. *(Flow consistency across subintervals)* When controls depend explicitly on `(t, p, x)`, satisfying the state and adjoint ODEs at each fixed `(p, x)` does not ensure semigroup compatibility across varying `p` (`z(t; r, z(r; p, x)) = z(t; p, x)` and `\theta(t; r, z(r; p, x)) = \theta(t; p, x)`). Without flow consistency, Eqs. (6), (8), and (10) can fail even for smooth `C^\infty` data.
  2. *(Differentiability at control jump points)* Allowing `\theta(t)` to be merely piecewise continuous on `[p, q]` prevents `r \mapsto z(t; r, x)` from being differentiable at jump points of `\theta`.
  3. *(Joint `(p, x)`-differentiability)* Formulations also require joint differentiability of `z`, `\theta`, and `\Lambda` with respect to `(p, x)`.
- **Counterexamples**:
  - `WitnessesAndErrata.lean`: `erratum_1a_non_flow_consistent_counterexample` constructs smooth `f`, `\theta`, `z`, and `\lambda` satisfying both state and adjoint ODEs on `[p, 1]` for all `p \le 1` while failing `IsFlowConsistent` and violating Eqs. (6), (8), and (10) at `(p, t, x) = (0, 1, 0)`.
  - `WitnessesAndErrata.lean`: `erratum_1b_piecewise_control_jump_counterexample` exhibits smooth `f` and a piecewise-continuous `(p, x)`-independent control `\theta` with a jump at `t = 0` for which `z` satisfies the integral state equation and flow consistency everywhere, yet `r \mapsto z(1; r, 0)` is not differentiable at `r = 0`.
- **Repairs**: `ForwardImbedding.lean` (`thm_forward*`, `control_invariant_imbedding*`, `thm_forward_of_control_indep`, `thm_forward_of_unique_optimal`) and `BackwardAdjoint.lean` (`thm_backward*`, `thm_backward_of_unique_optimal`) assume `IsFlowConsistent` (derived constructively for `(p, x)`-independent controls and for unique Bolza minimizers via Bellman's Principle of Optimality) together with explicit continuity/differentiability hypotheses.

#### 2. Unjustified Full-Rank Transpose Inference in Appendix E.5 (Eqs. (53)–(54))
- **Location**: Appendix E.5 (Eqs. (53)–(54)).
- **Issue**: Eq. (53) omits `= 0` on the displayed product `[\nabla_\theta f]^{\mathrm{T}} \cdot (\nabla_p \lambda + \nabla_x \lambda \cdot \Phi)`, and the subsequent step infers Eq. (54) (`\nabla_p \lambda + \nabla_x \lambda \cdot \Phi = 0`) from assuming `[\nabla_\theta f](t, z, \theta) \not\equiv 0`. When `M < N` (or whenever `\mathrm{rank}([\nabla_\theta f]) < N`), the `M \times N` matrix `[\nabla_\theta f]^{\mathrm{T}}` has a nontrivial kernel, so `[\nabla_\theta f]^{\mathrm{T}} \cdot w = 0` does not imply `w = 0`.
- **Counterexample**: `BackwardAdjoint.lean`: `appendix_e5_transpose_kernel_counterexample` exhibits `N = 2, M = 1` with `[\nabla_\theta f] \ne 0` and nonzero `w` satisfying `[\nabla_\theta f]^{\mathrm{T}} w = 0`.
- **Formalization**: `BackwardAdjoint.lean` (`adjoint_invariant_imbedding`, `adjoint_invariant_imbedding_interior`) derives `\nabla_p \lambda + \nabla_x \lambda \cdot \Phi = 0` unconditionally (for all `N, M`) via flow consistency and Grönwall uniqueness of the backward adjoint ODE.

#### 3. Sign Discrepancy in the Auxiliary Variational Equation (Eq. (57), Appendix E.6)
- **Location**: Appendix E.6 (Eq. (57)).
- **Issue**: Differentiating the simplified first variation Eq. (44) (which contains `-\langle \lambda, \dot{\eta} \rangle`) along `\partial_p + \nabla_x(\cdot)\Phi` yields **minus** `\int_p^q \langle \lambda(t; p, x), \nabla_p \dot{\eta} + \nabla_x \dot{\eta} \cdot \Phi \rangle \, dt` for the final integral; Eq. (57) prints `+` instead of `-`. (In Appendix E.7, the linear basis perturbations `\eta_j(t; p, x) = (t - p) e_j` have constant `\dot{\eta}_j = e_j`, so that integral vanishes and the resulting backward adjoint integral equation in Appendix E.7 is unaffected.)
- **Counterexample**: `VariationalOptimality.lean`: `appendix_e6_aux_eq_sign_counterexample` takes `\eta(t; p, x) = (t - p)^2 e_0`, where the printed `+` expression evaluates to `-4 \ne 0` while the repaired `-` expression evaluates to `0`.
- **Formalization**: `VariationalOptimality.lean`: `auxiliary_variational_identity` and `auxiliary_variational_identity_of_imbedding` prove the exact sign-amended identity.

#### 4. Spurious Minus Sign in Newton's Shifted Jacobian Approximation (Eq. (20), Section 3.2)
- **Location**: Section 3.2 (Eq. (20)).
- **Issue**: Prints `\nabla_x z(q; p, x + \Delta_i e_i) \approx -\nabla_x z(q; p, x)` with a minus sign; as `\Delta_i \to 0` for `C^1` flows, `\nabla_x z(q; p, x + \Delta_i e_i) \to +\nabla_x z(q; p, x)`.
- **Counterexample and formalization**: `DiscreteArchitectures.lean`: `section_32_newton_xi_sign_counterexample` (identity flow gives `1` vs `-1` for all `\Delta \ne 0`) and `jacobian_shift_tendsto` (`\nabla_x z_q(x + \delta e_j) \to +\nabla_x z_q(x)`).

#### 5. Omitted Step Size and Chain-Rule Term in the Discrete Euler Jacobian Identity (Section 3.2)
- **Location**: Section 3.2 (unlabeled display on p. 7 preceding Eq. (21)).
- **Issue**: The unlabeled display writes `\nabla_x z(t; p_i, x) = \nabla_x z(t; p_{i+1}, x) - \nabla_x \nabla_x z(t; p_{i+1}, x) \cdot \Phi(p_i, x)` directly from Eq. (14) (`z(t; p_i, x) = z(t; p_{i+1}, x) - (p_i - p_{i+1})\nabla_x z(t; p_{i+1}, x) \cdot \Phi(p_i, x)`), omitting both the step-size factor `(p_i - p_{i+1})` and the first-order chain-rule term `(p_i - p_{i+1})\,\nabla_x z(t; p_{i+1}, x) \cdot \nabla_x \Phi(p_i, x)`.
- **Counterexample and formalization**: `DiscreteArchitectures.lean`: `section_32_line578_counterexample` (`3` vs `0`) and `jacobian_discreteForwardEulerStep_eq`.

#### 6. Double-Counted Drift Term in the Augmented Depth Adjoint PDE (Eq. (34), Appendix D.2)
- **Location**: Appendix D.2 (Eq. (34)).
- **Issue**: Under autonomous `f(z, \theta)` and `\mathcal{R}(z, \theta)`, `\Lambda^{(t)}(p, x) = \langle \Lambda^{(z)}(p, x), \Phi(p, x) \rangle`. Applying the product rule in `x` to `\nabla_x \Lambda^{(t)} \cdot \Phi` already produces `\langle \Lambda^{(z)}, \nabla_x \Phi \cdot \Phi \rangle`, so adding `(\nabla_x \Phi \cdot \Phi)^{\mathrm{T}} \cdot \Lambda^{(z)}` separately in Eq. (34) double-counts that term.
- **Counterexample and formalization**: `WitnessesAndErrata.lean`: `erratum_3_augmented_depth_pde_counterexample`; `AugmentedAndTimeSeries.lean`: `appendix_d2_aug_lam_t_pde_counterexample` (`3 e^2 \ne 2 e^2`) and `aug_lam_t_pde_repaired` / `augDepthSensitivity_eq_neg_deriv_bolzaLoss`.

### Regularity and Convention Clarifications

#### Regularity, Continuity-at-`p`, and Explicit Optimality Hypotheses in Theorem 3 (Eq. (13))
- **Location**: Section 2.4 (Theorem 3, Eq. (13)).
- **Clarification**: Theorem 3's phrasing ("Then the first-order optimality condition for the total loss `\mathcal{J}(\theta; p, x)` to be minimised is given by ...") implicitly conditions on optimality of `\theta` (or Pontryagin stationarity, Eq. (12)) and assumes `C^1` regularity of `f`, `\mathcal{R}`, and `\mathcal{T}` together with continuity of the control `\theta` at `t = p` so that the gradients and pointwise evaluation at `t = p` are well-posed.
- **Formalization**: `EulerLagrangeOptimality.lean` makes these implicit hypotheses explicit: `thm_optimal` and `thm_optimal_matrix` assume Pontryagin stationarity (Eq. (12)) and evaluate it at `t = p`, while `pontryagin_stationarity_along_trajectory` and `thm_optimal_of_bolza_minimizer` derive Eq. (12) and Eq. (13) end-to-end from Bolza local optimality under explicit `C^1` and continuity-at-`p` hypotheses. (For completeness, `WitnessesAndErrata.lean` also includes `erratum_2_nonoptimal_control_counterexample`, verifying that the optimality/stationarity hypothesis is necessary for Eq. (13).)

### Minor Typographical and Notational Notes

- **Figure 2**: Bottom schematic prints `\nabla_p z(q; p, x) = -\nabla_x z(t; p, x) \cdot \Phi(p, x)` (`t` instead of `q`) and displays the two lines of `-\nabla_p \Lambda(p, x)` omitting the `+` sign and the `[\nabla_z \mathcal{R}](p, x, \Psi(p, x))` term from Eq. (10).
- **Section 2.2**: Writes `0 \le \Delta \le p - q` instead of `0 \le \Delta \le q - p`.
- **Section 2.3**: States initial condition `\lambda(q; p, x) = [\nabla_z \mathcal{T}](z(q; p, x))` "at `t = p`" (typo for `t = q`).
- **Algorithm 1**: Inputs line prints `z(q; p_i, x) = x` instead of `z(q; p_n, x) = x` (regularized in `DiscreteArchitectures.lean`).
- **Section 3.1 (Eq. (15)) and Appendix C (Eq. (28))**: Unmatched closing parenthesis `\Phi(p_i, x))`.
- **Appendix B (Eq. (22))**: Prints free symbol `y` in `\nabla_x z(t; p, y)` for `x` (regularized in `ForwardImbedding.lean`).
- **Appendix C (Eq. (26))**: Formulates the endpoint-observation loss as `\mathcal{R}(t, z, \theta) := \sum_i C(z(q; p, z(t; p, x)), y_i)\,\delta_{t, p_i}` using a point-mass Kronecker delta rather than an absolutely continuous integral density; formalized directly via `timeSeriesRunningLoss`, `timeSeriesRunningLossGrad`, and `IsDiscreteTimeSeriesAdjointStep` in `AugmentedAndTimeSeries.lean`.
- **Appendix E.2 and Appendix E.6 (Eq. (57))**: Appendix E.2 writes `t \in [q, p]` for `[p, q]`; Appendix E.6 omits `+` before the first integral `\int_p^q` in Eq. (57) across the line break.
- **Appendix E.7**: Remarks "Theorem 3 follows by specifying (40) at the endpoint `t = q`" (citing Eq. (40), `\delta \mathcal{J} = 0`), whereas Theorem 3 (Eq. (13)) evaluates Eq. (12) / Eq. (43) at `t = p` where `z(p; p, x) = x`, `\theta(p; p, x) = \Psi(p, x)`, and `\lambda(p; p, x) = \Lambda(p, x)`.

## Source & Attribution

- **Title**: *Imbedding Deep Neural Networks*
- **Author(s)**: Andrew Corbett, Dmitry Kangin
- **Copyright**: Copyright © 2022 Andrew Corbett, Dmitry Kangin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.00113 (`arXiv:2202.00113v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Coverage

This formalization covers all mathematical definitions, theorems, derivations, algorithmic/discrete updates, and dynamical-system formulations in `inimnet-camera-ready.tex` (`arXiv:2202.00113v1`), on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Sections 1–2 & Appendix A–B**: Euclidean Jacobian/adjoint/gradient calculus (`jacobian`, `toEuclideanLin_jacobian*`), Bolza loss (`bolzaLoss`, bridged to `PaperLib`'s `Dynamics.bolzaCost`), continuous Neural ODE trajectories (`IsStateTrajectory`), invariant imbedding flow consistency (`IsFlowConsistent`) and Bellman's Principle of Optimality (`bellman_optimality_of_unique_minimizer`), forward state and control invariant imbedding PDEs (`Theorem 1` / Eqs. (1), (6), (8)), backward adjoint ODE and `Theorem 2` (Eq. (10)), and `Theorem 3` (Eq. (13)).
- **Appendix E (Derivations)**: Gateaux first variation and perturbed `ODE.nonautFlow` sensitivity (Appendix E.1), Lagrange-multiplier insertion and control stationarity (Appendix E.2), Euler--Lagrange integration by parts and the Fundamental Lemma of the Calculus of Variations (Appendix E.3), invariant imbedding PDEs for state/control/adjoint (Appendix E.4–E.5), the differentiated simplified first variation (Appendix E.6), and recovery of the backward adjoint integral equation via coordinate basis variations (Appendix E.7).
- **Section 3 & Appendices C, D.2, F.2**: Integral InImNet pass (Algorithm 1), discrete forward and semi-implicit backward Euler steps with local truncation error bounds and linear exact rollouts (`Section 3.1`), symmetric/forward finite-difference gradient approximations with quantitative $O(|\Delta_j|)$ and $O(|\Delta_j|^2)$ error bounds and cropped Jacobian updates (`Section 3.2`), constant-parameter augmented state/adjoint equations and depth-sensitivity PDE (`Appendix D.2`), time-series endpoint-observation loss and discrete adjoint step (`Appendix C`), and the projectile motion regression dynamics (`Appendix F.2`).
- **Joint Witnesses & Formalization Notes**: Non-degenerate `N`-dimensional linear-quadratic Bolza global minimizer witness, projectile motion witness, discrete/augmented benchmark witnesses, and compiling counterexamples + amended theorems for the discrepancies cataloged in `## Formalization Notes`.
- **Axiom profile**: Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`); no external axioms or open conjecture assumptions are used.
- **Empirical experiments and appendices**: Deep learning training experiments, accuracy/runtime tables, qualitative sample figures, and TensorFlow hyperparameter listings (Section 4, Tables 1–5, Figures 3–9, Appendices F.1, F.3–F.5, and G) report empirical experimental measurements rather than mathematical definitions or theorem statements.

Several source claims in `arXiv:2202.00113v1` omit regularity or flow-consistency hypotheses or contain sign/missing-term discrepancies as printed; each is documented with a compiling counterexample or clarification and an amended theorem in `## Formalization Notes`.

## Module Map

- [`Papers/arxiv_2202_00113.lean`](Papers/arxiv_2202_00113/) — root export module re-exporting all formalization submodules.
- [`CalculusAndBolza.lean`](Papers/arxiv_2202_00113/CalculusAndBolza.lean) — Euclidean Jacobian/transpose/gradient bridge, time-space chain rules, `IsStateTrajectory`, `bolzaLoss` (bridged to `Dynamics.bolzaCost`), `inimDrift`, `inimControlInit`, `imbeddedAdjoint`, `IsFlowConsistent`, and Bellman optimality (`Appendix A–B`, `Sections 1–2.3`).
- [`ForwardImbedding.lean`](Papers/arxiv_2202_00113/ForwardImbedding.lean) — `Theorem 1` (`thm_forward*`) and control invariant imbedding (`control_invariant_imbedding*`), constructive `ODE.nonautFlow` existence/regularity, Bellman specialization, and composition/integral imbedding rules (`Sections 1, 2.2`, `Appendices B, E.4`).
- [`BackwardAdjoint.lean`](Papers/arxiv_2202_00113/BackwardAdjoint.lean) — `IsAdjointTrajectory`, backward integral equation, Grönwall uniqueness, constructive `adjointFlow`, flow invariance without rank/control-dimension restrictions, and `Theorem 2` (`thm_backward*`) with linear Neural ODE benchmark (`Section 2.3`, `Appendices E.3, E.5, E.7`).
- [`FirstVariation.lean`](Papers/arxiv_2202_00113/FirstVariation.lean) — Gateaux `firstVariation`, local-minimum stationarity, linearized perturbation ODE `IsVariationalTrajectory`, constructive `variationalFlow`, and Gateaux differentiability of perturbed `ODE.nonautFlow` Bolza losses (`Appendix E.1`).
- [`EulerLagrangeOptimality.lean`](Papers/arxiv_2202_00113/EulerLagrangeOptimality.lean) — Lagrange-multiplier insertion (`Appendix E.2`), Euler--Lagrange integration by parts (`Appendix E.3`), Fundamental Lemma, Pontryagin stationarity along a Bolza minimizer, and `Theorem 3` (`thm_optimal*`, `thm_optimal_of_bolza_minimizer`, `Section 2.4`).
- [`VariationalOptimality.lean`](Papers/arxiv_2202_00113/VariationalOptimality.lean) — `simplifiedFirstVariation`, sign-repaired `auxiliary_variational_identity*` and counterexample (`Appendix E.6`), `basisVariation`, and recovery of the backward adjoint integral equation (`adjoint_init_from_basis_variations*`, `Appendix E.7`).
- [`DiscreteArchitectures.lean`](Papers/arxiv_2202_00113/DiscreteArchitectures.lean) — Integral passes (Algorithm 1), discrete forward/backward Euler rollouts and $o(h)$ local truncation errors (`Section 3.1`), finite-difference Jacobian $O(|\Delta_j|)$ / $O(|\Delta_j|^2)$ bounds, exact discrete Euler Jacobian identity, counterexamples for Eq. (20) and the cropped Jacobian display, and discrete benchmark witness (`Section 3.1–3.2`).
- [`AugmentedAndTimeSeries.lean`](Papers/arxiv_2202_00113/AugmentedAndTimeSeries.lean) — Constant-parameter augmented system (`augDrift`, `IsAugStateTrajectory`, `IsAugAdjointSystem`, `aug_lam_th_eq_param_grad`), depth sensitivity (`augDepthSensitivity`, `aug_lam_t_pde_repaired`, counterexample for Eq. (34), `Appendix D.2`), time-series running loss and discrete adjoint step (`Appendix C`), and augmented benchmark witness.
- [`WitnessesAndErrata.lean`](Papers/arxiv_2202_00113/WitnessesAndErrata.lean) — Joint `N`-dimensional linear-quadratic Bolza global minimizer witness, projectile motion witness (`Appendix F.2`), and compiling counterexamples for Theorems 1–3 and Appendix D.2.

## Verification

Verified on a single frozen commit via:
- `lake build`
- `lake exe runLinter --no-build`
- `lake exe module-system Papers.arxiv_2202_00113`
- `lake exe axioms --module Papers.arxiv_2202_00113`
