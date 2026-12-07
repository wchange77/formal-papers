# Accuracy and Architecture Studies of Residual Neural Networks Solving ODEs (`arXiv:2101.03583`)

## Formalization Notes

The notes below record three mathematical discrepancies in Section 3.1 of the compiled LaTeX source
`Accuracy_and_architecture_studies_of_DNN.tex` (`arXiv:2101.03583v1`,
Changxin Qiu, Aaron Bendickson, Joshua Kalyanapu, and Jue Yan, *Accuracy and Architecture Studies of
Residual Neural Network solving Ordinary Differential Equations*, 2021), together with compiling
counterexamples in `Papers/arxiv_2101_03583/Errata.lean` and sharp amended formulations in
`Papers/arxiv_2101_03583/ErrorEstimates.lean`. All counterexamples satisfy the paper's standing
assumptions ($n \ge 1$, smooth globally Lipschitz autonomous vector fields on $\mathbb{R}^n$, exact
classical solution trajectories, and $\Delta = 0.1$).

### 1. Vector-Valued Weighted Mean-Value Equalities in Case I and Case II (`lines 484–485, 515–516`)

- **Compiled statement** (Section 3.1, Case I `` and Case II
  ``):
  - Line 485 writes for Forward Euler:
    $$\left\|\int_{t_0}^{t_0+\Delta} \bigl(\mathbf{F}(\mathbf{x}_j(t_0), t_0) - \mathbf{F}(\mathbf{x}_j(t), t)\bigr)\,\mathrm{d}t\right\|_2 = \frac{\Delta^2}{2}\left\|\frac{d}{dt}\mathbf{F}(\mathbf{x}_j(\eta), \eta)\right\|_2 \le C \Delta^2.$$
  - Lines 515–516 write for `RK2`:
    $$\left\|\int_{t_0}^{t_0+\Delta} (\mathbf{G}_1(t) - \mathbf{F}(\mathbf{x}_j(t), t))\,\mathrm{d}t\right\|_2 = \frac{1}{2}\left\|\frac{d^2}{dt^2}\mathbf{F}(\mathbf{x}_j(\eta), \eta)\right\|_2 \left|\int_{t_0}^{t_0+\Delta}(t-t_0)(t-(t_0+\Delta))\,\mathrm{d}t\right| = \frac{\Delta^3}{12}\left\|\frac{d^2}{dt^2}\mathbf{F}(\mathbf{x}_j(\eta), \eta)\right\|_2.$$
- **Note**: While the integral weighted mean-value theorem gives such an $\eta \in [t_0, t_0 + \Delta]$
  in scalar dimension $n = 1$ (formalized in `exists_eta_forwardEulerTarget_scalar`), it does not
  hold as an equality with a single evaluation point $\eta$ for vector-valued systems ($n \ge 2$),
  because different components attain their mean values at different intermediate points and can
  partially cancel or miss the strict norm equality.
- **Counterexample (`Papers.arxiv_2101_03583.Errata`)**: On the planar harmonic center system
  $\mathbf{F}(u_1, u_2) = (-u_2, u_1)$ (`harmonicCenterField`) with exact unit-circle trajectory
  $\mathbf{x}(t) = (\cos t, \sin t)$ (`harmonicCenterSol`) at $t_0 = 0$, $\Delta = 1/10$:
  - `norm_deriv_harmonicCenter_slope` and `norm_iteratedDeriv_two_harmonicCenter_slope` prove
    $\|\tfrac{d}{dt}\mathbf{F}(\mathbf{x}(\eta))\|_2 = 1$ and
    $\|\tfrac{d^2}{dt^2}\mathbf{F}(\mathbf{x}(\eta))\|_2 = 1$ for every $\eta \in \mathbb{R}$.
  - `not_exists_eta_forwardEuler_mvt_eq` and `not_exists_eta_rk2_trapezoidal_mvt_eq` prove that the
    corresponding left-hand-side norms are strictly less than $\Delta^2 / 2$ and $\Delta^3 / 12$,
    respectively, so no $\eta \in [0, 1/10]$ realizes either equality.
- **Formalization**: `norm_forwardEulerTarget_sub_exact_le` and
  `norm_rk2_trapezoidal_quadrature_sub_integral_le` replace the single-point vector mean-value
  equalities by the sharp supremum bounds $\tfrac{M_1}{2}\Delta^2$ and $\tfrac{M_2}{12}\Delta^3$.

### 2. Stage-vs-Exact-Slope Difference Conflated with Initial-Value Increment Difference (`lines 542–543`)

- **Compiled statement** (Section 3.1, Case III, `lines 542–543`):
  After splitting the `3/8`-rule `RK4` error at $\mathbf{y}_j^1 = \mathbf{x}_j(t_0)$ into the
  4-point quadrature residual plus
  $$\left\|\frac{\Delta(k_1 + 3k_2 + 3k_3 + k_4)}{8} - \frac{\Delta(k_1 + 3\widetilde{k_2} + 3\widetilde{k_3} + \widetilde{k_4})}{8}\right\|_2,$$
  where $\widetilde{k_m} = \mathbf{F}(\mathbf{x}_j(t_0 + c_m \Delta), t_0 + c_m \Delta)$ are exact
  trajectory slopes, lines 542–543 assert that this norm equals
  $$\Delta\left\|\Phi(t_0, \mathbf{y}_j^1, \mathbf{F}(\mathbf{y}_j^1), \Delta) - \Phi(t_0, \mathbf{x}_j(t_0), \mathbf{F}(\mathbf{x}_j(t_0)), \Delta)\right\|_2 \le C \Delta^5.$$
- **Note**: Because $\mathbf{y}_j^1 = \mathbf{x}_j(t_0)$, the one-step increment difference
  $\Delta\|\Phi(t_0, \mathbf{y}_j^1, \dots) - \Phi(t_0, \mathbf{x}_j(t_0), \dots)\|_2$ is identically
  $0$, whereas $k_2, k_3, k_4$ are evaluated at intermediate Runge–Kutta stage approximations while
  $\widetilde{k_2}, \widetilde{k_3}, \widetilde{k_4}$ are evaluated on the exact trajectory
  $\mathbf{x}_j(t_0 + c_m\Delta)$, so the two quantities are unequal in general.
- **Counterexample (`Papers.arxiv_2101_03583.Errata`)**: On the scalar autonomous ODE $x'(t) = x(t)$
  (`scalarExpField`) with $x(t) = e^t$ (`scalarExpSol`) at $y_1 = x(0)$ and $\Delta = 1/10$:
  - `rk4_increment_self_sub_norm_eq_zero` proves $\Delta\|\Phi(0, y_1, \Delta) - \Phi(0, x(0), \Delta)\|_2 = 0$.
  - `rk4_stage_sub_exact_slopes_norm_pos` proves the stage-vs-exact-slope difference is strictly
    positive, and `rk4_stage_diff_ne_increment_self_diff` proves they are unequal.
- **Formalization**: `ButcherTableau.exists_kuttaThreeEighths_stage_quad_diff_le` (in
  `PaperLib/NumericalAnalysis/TimeIntegration/KuttaThreeEighths.lean`) and
  `exists_rk4_stage_diff_le` directly prove the $O(\Delta^5)$ stage-vs-exact-slope discrepancy bound
  via Taylor expansion and algebraic cancellation of the $O(\Delta^3)$ and $O(\Delta^4)$ terms.

### 3. $\Delta$-Independent $C\Delta^{k+1}$ Bound Under Fixed Round-Off Training Error (`lines 561–568`)

- **Compiled statement** (Section 3.1, Theorem 1 ``, ``, lines 561–568):
  > "Suppose the parameter set $\Theta$ of the ResNet \eqref{Resnet_formula_1} is well trained such
  > that the error between the output $\mathbf{p}_j^{out}$ and its target $\mathbf{y}_j^2$ is on
  > machine round-off error level. Given the target $\mathbf{y}_j^2$ obtained from a $k$-th order
  > one-step method, we have $\|\mathbf{p}_j^{out} - \mathbf{x}_j(t_0+\Delta)\|_2 \le C\Delta^{k+1}$,
  > where constant $C = C(\mathbf{F})$ depends on the regularity of the ODE system."
- **Note**: For any fixed positive training/round-off floor $\varepsilon_{\mathrm{mach}} > 0$
  independent of $\Delta$, the total error $\|\mathbf{p}_j^{out} - \mathbf{x}_j(t_0+\Delta)\|_2$ does
  not satisfy a uniform bound $C \Delta^{k+1}$ as $\Delta \to 0^+$ with a constant $C$ independent
  of $\Delta$ and $\varepsilon_{\mathrm{mach}}$ (for instance, even when the target error vanishes
  identically).
- **Counterexample (`Papers.arxiv_2101_03583.Errata`)**: On the zero ODE $\mathbf{F} \equiv 0$ in
  $\mathbb{R}^2$ (`zeroField2`, exact trajectory `zeroSol2`), the explicit 1-hidden-layer ReLU
  network `constBiasResNet2 ε_mach` has training error $\|\Theta.\mathrm{step}(\mathbf{x}(0)) - \mathbf{y}_j^2\|_2 = \varepsilon_{\mathrm{mach}}$
  and zero Forward Euler local truncation error for all $\Delta > 0$, yet
  `not_exists_const_resnet_error_of_pos_roundoff` (and `not_exists_const_resnet_error_machine_eps` at
  $\varepsilon_{\mathrm{mach}} = 10^{-16}$) proves that no $C \in \mathbb{R}$ satisfies
  $\|\Theta.\mathrm{step}(\mathbf{x}(0)) - \mathbf{x}(\Delta)\|_2 \le C\Delta^2$ for all
  $\Delta \in (0, 1/10]$.
- **Formalization**: `ErrorEstimates.lean` provides three sharp Theorem 1 formulations:
  1. `thm1_resnet_error_additive_le`: explicit training-plus-target decomposition
     $\|\Theta.\mathrm{step}(\mathbf{x}(t_0)) - \mathbf{x}(t_0+\Delta)\| \le \|\Theta.\mathrm{step}(\mathbf{x}(t_0)) - \mathbf{y}_2\| + C \Delta^{k+1}$;
  2. `thm1_resnet_error_le`: uniform $O(\Delta^{k+1})$ bound when the training error is proportional
     to $\Delta^{k+1}$;
  3. `thm1_resnet_error_of_roundoff_le`: $O(\Delta^{k+1})$ bound under fixed round-off floor
     $\varepsilon_{\mathrm{mach}}$ on any step-size interval $\Delta \ge \Delta_0 > 0$ with constant
     $\varepsilon_{\mathrm{mach}} / \Delta_0^{k+1} + C_{\mathrm{target}}$.

## Source & Attribution

- **Title**: *Accuracy and Architecture Studies of Residual Neural Network solving Ordinary Differential Equations*
- **Author(s)**: Changxin Qiu, Aaron Bendickson, Joshua Kalyanapu, Jue Yan
- **Copyright**: Copyright © 2021 Changxin Qiu, Aaron Bendickson, Joshua Kalyanapu, Jue Yan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.03583 (`arXiv:2101.03583v1`); arXiv math.NA (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization translates and verifies the ODE initial value problem setup, residual neural
network (`ResNet`) solver architecture, explicit one-step training target error bounds (Forward
Euler, 2nd-order Runge–Kutta, and Kutta's 4th-order `3/8`-rule Runge–Kutta), `ResNet` solver error
bounds, target-dominance convergence of `Mean(L_2)` error, multi-step rollout stability, and the
analytical properties of the ten ODE and DAE benchmark systems from
`Accuracy_and_architecture_studies_of_DNN.tex` (`arXiv:2101.03583v1`,
submitted 2021-01-10). All declarations in `Papers/arxiv_2101_03583/` and the supporting library
module `PaperLib/NumericalAnalysis/TimeIntegration/KuttaThreeEighths.lean` are proved under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

### Paper Modules (`namespace Papers.arxiv_2101_03583`)

- [`Papers/arxiv_2101_03583.lean`](Papers/arxiv_2101_03583/): Root export module re-exporting all
  paper definitions and theorems.
- [`Papers/arxiv_2101_03583/Defs.lean`](Papers/arxiv_2101_03583/Defs.lean): State-space `L²` and `L^∞` norms on
  `EuclideanSpace ℝ (Fin n)`, autonomous and non-autonomous ODE initial value problem predicates and
  integral formulations (`IsAutonomousIVPSolution`, `IsNonautoIVPSolutionOn`,
  `IsNonautoIVPSolution`, `autonomous_ode_integral_eq`, `nonauto_ode_integral_eq`), global
  existence/uniqueness via `TauCeti.flowOfLipschitz` (`existsUnique_isAutonomousIVPSolution`),
  one-step ReLU `ResNet` structure and rollout (`ResNet`, `ResNet.HasRectArch`, `ResNet.step`,
  `ResNet.trajectory`, `ResNet.pairSqLoss`, `ResNet.meanSqLoss`), explicit one-step training targets
  and local truncation error (`oneStepTarget`, `localTruncationError`, `forwardEulerTarget`,
  `rk2Target`, `rk4Target`), and evaluation metrics (`maxLinfError`, `meanL2Error`,
  `targetMeanL2Error`).
- [`Papers/arxiv_2101_03583/ErrorEstimates.lean`](Papers/arxiv_2101_03583/ErrorEstimates.lean): Bridges to
  `KuttaThreeEighths`, Lemma 1 (`lemma1_oneStep_target_error_le`), `O(Δ²)` Forward Euler error
  (`norm_forwardEulerTarget_sub_exact_le`, `exists_forwardEulerTarget_error_le`) plus 1D weighted
  mean-value identity (`exists_eta_forwardEulerTarget_scalar`), `O(Δ³)` `RK2` error via trapezoidal
  Lagrange interpolation (`norm_rk2_trapezoidal_quadrature_sub_integral_le`,
  `norm_rk2Target_sub_exact_le`, `exists_rk2Target_error_le`), `O(Δ⁵)` `3/8`-rule `RK4` error via
  Simpson `3/8` quadrature and fifth-order stage discrepancy (`exists_rk4_stage_diff_le`,
  `exists_localTruncationError_rk4_le`, `exists_rk4Target_error_le`), Theorem 1 `ResNet` error
  bounds (`thm1_resnet_error_additive_le`, `thm1_resnet_error_le`,
  `thm1_resnet_error_of_roundoff_le`), target-dominance convergence
  (`tendsto_meanL2Error_targetMeanL2Error_of_tendsto_meanSqLoss`), and multi-step rollout stability
  (`norm_resnet_trajectory_sub_exact_le`, `norm_resnet_trajectory_sub_flow_le`).
- [`Papers/arxiv_2101_03583/Errata.lean`](Papers/arxiv_2101_03583/Errata.lean): Smooth, globally Lipschitz autonomous ODE
  counterexamples verifying the three Section 3.1 statement discrepancies documented in
  `## Formalization Notes`.
- [`Papers/arxiv_2101_03583/LinearAndOscillatorExamples.lean`](Papers/arxiv_2101_03583/LinearAndOscillatorExamples.lean):
  Examples 4.1–4.4 — exact 1-hidden-layer width-`2n` ReLU `ResNet` realizability for linear ODE
  targets and flows (`ResNet.ofAffineResidual`, `exists_rectArch_one_exact_forwardEuler_linearODE`,
  `exists_rectArch_one_exact_rk2_linearODE`, `exists_rectArch_one_exact_rk4_linearODE`,
  `exists_rectArch_one_exact_flow_linearODE`) and equilibria/spectral invariants for all six planar
  linear systems, damped pendulum Lyapunov energy dissipation (`antitone_pendulumEnergy_along`),
  four-critical-point Jacobian classifications (`fourCritField_eq_zero_iff`,
  `fourCritJacobian_classifications`), and cubic unit-circle barrier invariance and asymptotic
  attraction (`mem_unitCircleBarrier_iff_along`, `norm_le_one_iff_along`, `unitDiskForwardOrbit`,
  `strictAntiOn_and_tendsto_norm_of_one_lt_norm`).
- [`Papers/arxiv_2101_03583/NonlinearAndDAEExamples.lean`](Papers/arxiv_2101_03583/NonlinearAndDAEExamples.lean):
  Examples 4.5–4.10 — modified Lotka–Volterra smoothness and three equilibria
  (`modifiedLotkaVolterraField_eq_zero_iff`), non-autonomous state augmentation
  (`augmentAutonomous`, `isAutonomousIVPSolution_augmentAutonomous_iff`) and 4D system
  (`ex6AutoField`), Van der Pol first-/second-order equivalence and unstable spiral origin
  (`vanDerPol_secondOrder_iff`, `vanDerPol_origin_unstable_spiral`), FitzHugh–Nagumo unique
  equilibrium enclosure and spiral instability (`existsUnique_fitzhughNagumo_equilibrium`,
  `fitzhughNagumo_equilibrium_unstable_spiral`), genetic toggle switch DAE reduction and
  `[0, 20]^2 ↔ [0, 1]^2` rescaling (`geneticToggle_dae_to_ode_iff`,
  `bijOn_scaleBy20_geneticToggleDomain`, `isAutonomousIVPSolution_scaleBy20_iff`), and nonlinear
  electric network index-1 DAE existence and uniqueness (`isElectricNetworkDAESolution_iff`,
  `existsUnique_electricNetwork_dae`, `existsUnique_pulchElectricNetwork_ivp`).
- `## Formalization Notes`: Notes and compiling counterexamples for three
  statement discrepancies in Section 3.1 of `Accuracy_and_architecture_studies_of_DNN.tex`.

### Supporting `PaperLib` Module

- [`PaperLib/NumericalAnalysis/TimeIntegration/KuttaThreeEighths.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/TimeIntegration/KuttaThreeEighths.lean):
  Closed 4-point Newton–Cotes (`Simpson 3/8`) quadrature remainder (`M₄ / 12 * h ^ 5`), Kutta's
  (1901) `3/8`-rule 4-stage explicit Butcher tableau (`ButcherTableau.kuttaThreeEighths`),
  rooted-tree order-4 verification (`kuttaThreeEighths_isOrderFour`), one-step Lipschitz stability
  (`norm_kuttaThreeEighthsStep_sub_le`), fifth-order Banach-space local truncation error
  (`exists_kuttaThreeEighths_stage_quad_diff_le`, `exists_kuttaThreeEighthsStep_local_error_le`),
  and non-exactness witness on `y' = y` (`kuttaThreeEighthsStep_exp_error_ne_zero`).

## Scope

- All mathematical definitions, lemmas, theorems, and ODE/DAE system analyses are proved under
  standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Theorem 1 (`thm1_resnet_error_additive_le`, `thm1_resnet_error_le`,
  `thm1_resnet_error_of_roundoff_le`) and the Section 3.2 `Mean(L_2)` convergence theorem
  (`tendsto_meanL2Error_targetMeanL2Error_of_tendsto_meanSqLoss`) are proved conditionally on small
  or vanishing training error, matching the paper's analytical assumptions; empirical stochastic
  gradient descent optimization runs, hyperparameter architecture sweeps, and figure plots from
  Sections 3.2 and 4 are outside the formal scope.
