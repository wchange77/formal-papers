# Recursive Flow Matching (`arXiv:2605.26535v1`)

* **Authors**: Jiahe Huang, Sihan Xu, Sharvaree Vadgama, Rose Yu
* **Title**: *Recursive Flow Matching*
* **Source**: [`arXiv:2605.26535v1`](https://arxiv.org/abs/2605.26535)

## Formalization Notes

The notes below record mathematical clarifications identified while formalizing *Recursive Flow Matching* (`arXiv:2605.26535v1`) by Jiahe Huang, Sihan Xu, Sharvaree Vadgama, and Rose Yu.

---

### 1. Corollary B.3 (`cor:few_step`, `appendix/02Additional_Proof.tex:82-98` in `arXiv:2605.26535v1`): Unqualified One-Step Euler Distributional Equality vs. Zero Trajectory Acceleration

#### Source Location and Verbatim Statement

In Appendix B (`appendix/02Additional_Proof.tex`, lines 82–98 of `arXiv:2605.26535v1`), Corollary B.3 (*Consistent Few-Step Sampling*, `cor:few_step`) is stated (without a separate `\begin{proof}` environment) as:

> Let $v_{\theta^*}$ be as in Proposition B.1 (`prop:convergence`).
>
> **(i)** For any $\alpha \in (0, 1]$, a single Euler step of size $\alpha$ along the *primary* trajectory at $t = 0$ yields a sample whose distribution matches the endpoint of the secondary trajectory:
> $$x_0 + \alpha\, v_{\theta^*}(x_0, 0, 1) \;\stackrel{d}{=}\; x_0 + \int_0^1 v_{\theta^*}\!\bigl(x(\tau), \tau, \alpha\bigr)\, d\tau \;\sim\; p_\alpha.$$
> Consequently, the family of secondary trajectories indexed by $\alpha$ provides a continuum of self-consistent few-step samplers, each producing a valid interpolant marginal $p_\alpha$ regardless of the discretization granularity.
>
> **(ii)** By Theorem 3.1 (`thm:truncation`), one-step generation is exact if and only if the trajectory acceleration $\mathbf{a} \equiv 0$. Since $\mathcal{L}_{\mathrm{cons}}$ directly penalizes $\|\partial_t v_\theta\|$, a component of $\|\mathbf{a}\|$, RecFM actively drives the trajectory toward the zero-curvature regime where few-step Euler integration is accurate. Vanilla FM imposes no such constraint, leaving trajectory curvature uncontrolled.

#### Note

1. **Part (i) holds unconditionally for the initial velocity step $x_0 + \alpha v_{\theta^*}(x_0, 0, 1) = x_0 + v_{\theta^*}(x_0, 0, \alpha)$ and for the exact secondary ODE endpoint $x_0 + \int_0^1 v_{\theta^*}(x(\tau), \tau, \alpha) \, d\tau \sim p_\alpha$, but the distributional equality $x_0 + \alpha v_{\theta^*}(x_0, 0, 1) \stackrel{d}{=} p_\alpha$ fails whenever trajectories have non-zero acceleration**:
   Cross-scale consistency $v_{\theta^*}(x, t / \alpha, \alpha) = \alpha v_{\theta^*}(x, t, 1)$ gives the initial-step identity
   $$x_0 + \alpha v_{\theta^*}(x_0, 0, 1) = x_0 + v_{\theta^*}(x_0, 0, \alpha),$$
   and Theorem B.2 (`thm:marginal`) establishes that the exact secondary ODE endpoint $X_1^{(\alpha)} = X_0 + \int_0^1 v_{\theta^*}(X_\tau^{(\alpha)}, \tau, \alpha) \, d\tau$ has marginal distribution $p_\alpha = \mathrm{Law}((1 - \alpha) X_0 + \alpha X_1)$. However, the single Euler step $X_0 + \alpha v_{\theta^*}(X_0, 0, 1)$ does not in general share the marginal distribution $p_\alpha$ when the optimal probability flow has non-zero curvature $\mathbf{a} \not\equiv 0$ — even for smooth, globally $1$-Lipschitz optimal velocity fields on independent standard Gaussian marginals $X_0, X_1 \sim \mathcal{N}(0, 1)$.

2. **Part (ii) at a single fixed horizon ($\Delta t = 1$) vs. across all step horizons $\alpha \in [0, 1]$**:
   For a single fixed horizon $\Delta t = 1$, vanishing trajectory acceleration $\mathbf{a}(\psi(t), t) \equiv 0$ on $[0, 1]$ is sufficient for one-step Euler exactness $\psi(1) = \psi(0) + v(\psi(0), 0, 1)$ (by Theorem 3.1), but it is not necessary at $t = 1$ alone because the integral remainder $\psi(1) - \psi(0) - v(\psi(0), 0, 1) = \int_0^1 (1 - t) \mathbf{a}(\psi(t), t) \, dt$ can vanish by sign cancellation without $\mathbf{a}(\psi(t), t)$ vanishing identically. Vanishing acceleration $\mathbf{a}(\psi(t), t) = 0$ for all $t \in [0, 1]$ is necessary and sufficient for one-step Euler generation from $t = 0$ to be exact across **all** step horizons $\alpha \in [0, 1]$ ($\psi(\alpha) = \psi(0) + \alpha v(\psi(0), 0, 1)$ for all $\alpha \in [0, 1]$).

#### Machine-Checked Counterexamples and Sharp Amended Statements

In `Papers/arxiv_2605_26535/FewStepSampling.lean` (all proved under standard Lean axioms):

* **Counterexample to unqualified Part (i)** (`Papers.arxiv_2605_26535.cor_few_step_part1_counterexample`):
  On $\Omega = \mathbb{R} \times \mathbb{R}$ with independent standard Gaussian product law $\mu = \mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1)$, $X_0(\omega) = \omega_1$, $X_1(\omega) = \omega_2$, the smooth, globally $1$-Lipschitz optimal velocity field
  $$v_{\theta^*}(x, \tau, \alpha) = \alpha \frac{2(\alpha \tau) - 1}{2(\alpha \tau)^2 - 2(\alpha \tau) + 1} x$$
  satisfies every hypothesis of Proposition B.1 and Theorem B.2: `IsCrossScaleConsistent`, joint continuity and uniform $1$-Lipschitz continuity in $x$ across all $\alpha \in (0, 1]$ and $\tau \in \mathbb{R}$, exact conditional expectation $v_{\theta^*}(X_t, t, 1) =^{\mathrm{a.e.}} \mathbb{E}[X_1 - X_0 \mid X_t]$ for all $t \in \mathbb{R}$, and exact secondary ODE endpoint law $p_\alpha = \mathcal{N}(0, (1 - \alpha)^2 + \alpha^2)$ via $\Phi_{\mathrm{sec}}^{(\alpha)}(0, \tau, x) = \sqrt{2(\alpha \tau)^2 - 2(\alpha \tau) + 1} \cdot x$. Yet at $t = 0$, $v_{\theta^*}(x, 0, 1) = -x$, so for **every** $\alpha \in (0, 1]$ the single Euler step $X_0 + \alpha v_{\theta^*}(X_0, 0, 1) = (1 - \alpha) X_0$ has distribution $\mathcal{N}(0, (1 - \alpha)^2) \neq \mathcal{N}(0, (1 - \alpha)^2 + \alpha^2) = p_\alpha$.
* **Counterexample to single-horizon necessity in Part (ii)** (`Papers.arxiv_2605_26535.cor_few_step_part2_single_horizon_counterexample`):
  The velocity field $v(x, \tau, \alpha) = \alpha (3 (\alpha \tau)^2 - 2 (\alpha \tau))$ on $\mathbb{R}$ satisfies `IsCrossScaleConsistent`, and $\psi(t) = t^3 - t^2$ solves $\dot{\psi}(t) = v(\psi(t), t, 1)$ with $\psi(1) = 0 = \psi(0) + 1 \cdot v(\psi(0), 0, 1)$, while its trajectory acceleration at $t = 1$ is $\mathbf{a}(\psi(1), 1) = 4 \neq 0$.
* **Sharp Amended Statements**:
  * `Papers.arxiv_2605_26535.cor_few_step_euler_step_eq_secondary_step` proves the unconditional scale-step identity $x_0 + \alpha v_{\theta^*}(x_0, 0, 1) = x_0 + v_{\theta^*}(x_0, 0, \alpha)$ for $\alpha \in (0, 1]$.
  * `Papers.arxiv_2605_26535.cor_few_step_secondary_ode_endpoint` proves the unconditional secondary ODE integral endpoint identity $x_0 + \int_0^1 v_{\theta^*}(x(\tau), \tau, \alpha) \, d\tau = x(1)$.
  * `Papers.arxiv_2605_26535.cor_few_step_repaired_of_zero_acceleration` proves that under zero trajectory acceleration $\mathbf{a}(\psi(t), t) = 0$ on $[0, 1]$, the single Euler step coincides pointwise with the secondary ODE integral endpoint $x_0 + \alpha v_{\theta^*}(x_0, 0, 1) = x_0 + \int_0^1 v_{\theta^*}(x(\tau), \tau, \alpha) \, d\tau = x(1) = \psi(\alpha)$.
  * `Papers.arxiv_2605_26535.cor_few_step_repaired_law_of_zero_acceleration` proves that under Proposition B.1's hypotheses and zero trajectory acceleration along every primary trajectory, the single Euler step $X_0 + \alpha v_{\theta^*}(X_0, 0, 1)$ has exact marginal distribution $p_\alpha$ for every $\alpha \in (0, 1]$.
  * `Papers.arxiv_2605_26535.cor_few_step_exact_all_horizons_iff_zero_acceleration` proves the sharp equivalence: one-step Euler generation from $t = 0$ is exact across all horizons $\alpha \in [0, 1]$ ($\forall \alpha \in [0, 1], \psi(\alpha) = \psi(0) + \alpha v(\psi(0), 0, 1)$) if and only if $\forall t \in [0, 1], \mathbf{a}(\psi(t), t) = 0$.

## Source & Attribution

* **Title**: *Recursive Flow Matching*
* **Authors**: Jiahe Huang, Sihan Xu, Sharvaree Vadgama, Rose Yu
* **Source**: [`https://arxiv.org/abs/2605.26535`](https://arxiv.org/abs/2605.26535) (`arXiv:2605.26535v1`)
* **Copyright**: Copyright © 2026 Jiahe Huang, Sihan Xu, Sharvaree Vadgama, Rose Yu (retained under CC BY 4.0)
* **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Disclaimer of Warranties**: The source work and this adaptation are provided "AS IS", without warranty of any kind, express or implied, as detailed in Section 5 of the [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode).
* **Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2605_26535.lean` and `Papers/arxiv_2605_26535/*.lean`) and companion documentation (`README.md`) are an AI-generated mathematical formalization adapted from the source preprint `arXiv:2605.26535v1`, translating its definitions, propositions, theorems, corollaries, and proofs into machine-checked Lean 4 code.
* **Non-Endorsement Notice**: Neither the original authors nor any licensor endorses this adaptation or any use made of it.

## Scope and Overview

This directory contains a Lean 4 formalization of the mathematical theory of *Recursive Flow Matching* (`arXiv:2605.26535v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2605_26535`.

* **Mathematical Theory Covered**:
  * **Section 2 (`sec/02background.tex`)**: Flow matching conditional target velocity $v^* = x_1 - x_0$, linear interpolant $x_t = (1 - t) x_0 + t x_1$, self-consistent flow map semigroup condition (proved for canonical `TauCeti.timeDependentFlow`), and one-step consistency condition.
  * **Section 3.1 (`subsection:wall_bouncing`, `sec/03method.tex:4-33`)**: Piecewise-affine constant-speed wall-bouncing pendulum trajectories on $[0, 1]$, recursive velocity damping $v^{(i+1)} = \alpha v^{(i)}$, closed-form geometric decay $v^{(i)} = \alpha^{(i)} v^*$ with $\alpha^{(i)} = \alpha^{i-1}$, and step kinetic energy loss $\Delta E = \frac{1}{2} m (1 - \alpha^2) v^2$.
  * **Section 3.2 (`sec/03method.tex:44-98`, `alg:train`, `eq:training_objective`)**: Rescaled time $\tau^{(i)} = t / \alpha^{(i)}$ and partial target $x_{\alpha^{(i)}} = (1 - \alpha^{(i)}) x_0 + \alpha^{(i)} x_1$, proof that every scale $i$ recovers the exact spatial state $(1 - \tau^{(i)}) x_0 + \tau^{(i)} x_{\alpha^{(i)}} = x_t$ (`linearInterpolant_partialTarget_rescaledTime`, `appendix/08shortcut.tex:23`), secondary ODE chain-rule derivative $\frac{d\tilde{x}_\tau}{d\tau} = \alpha (x_1 - x_0)$, physical-domain cross-scale consistency `IsCrossScaleConsistent`, trajectory/consistency/total losses $\mathcal{L}_{\mathrm{traj}}, \mathcal{L}_{\mathrm{cons}}, \mathcal{L}_{\mathrm{total}}$ (`eq:training_objective`), and single-step/multi-step Euler sampling.
  * **Section 3.3 (Theoretical Analysis — Theorem 3.1, `thm:truncation`, `sec/03method.tex:105-116`)**: Trajectory acceleration $\mathbf{a}(x, t) = \partial_t v_\theta(x, t, 1) + (\nabla_x v_\theta(x, t, 1)) v_\theta(x, t, 1)$, single-step local truncation error bound $\frac{1}{2} h^2 A$, $K$-step Euler global truncation error bound (`eq:euler`), including both $L > 0$ and the $L = 0$ limit:
    $$\|\psi(1) - \hat{x}_K\| \le \frac{h}{2} \frac{e^L - 1}{L} \sup_{t \in [0, 1]} \|\mathbf{a}(\psi(t), t)\|,$$
    first-order right-derivative Taylor expansion of the cross-scale consistency residual (`appendix/02Additional_Proof.tex:70-76`), and the cross-scale coherence PDE (`eq:pde`) on $[0, 1)$ (plus $t = 1$ by left continuity):
    $$t \, \partial_t v_\theta(x, t, 1) + v_\theta(x, t, 1) = \partial_\alpha v_\theta(x, t, \alpha)\big|_{\alpha = 1}.$$
  * **Appendix B (`appendix:proof`, `appendix/02Additional_Proof.tex`)**:
    * **Proposition B.1 (`prop:convergence`)**: $L^2$ conditional-expectation Pythagorean identity and global optimality/uniqueness of $v_{\theta^*}(x, t, 1) = \mathbb{E}[X_1 - X_0 \mid X_t = x]$ (`eq:vfm`), secondary scaling $v_{\theta^*}(x, t/\alpha^{i-1}, \alpha^{i-1}) = \alpha^{i-1} v_{\theta^*}(x, t, 1)$ (`eq:vsec_opt`), automatic vanishing of $\mathcal{L}_{\mathrm{cons}}$, joint global optimality/uniqueness for $\mathcal{L}_{\mathrm{total}}$, and continuity-equation proof that the optimal primary ODE flow generates the exact interpolant marginal path $p_t$ for all $t \in [0, 1]$.
    * **Theorem B.2 (`thm:marginal`)**: Time-rescaled primary trajectory solution to the secondary ODE (`eq:secondary_ode`), uniqueness via Grönwall's inequality on $[0, 1]$, continuity equation `TauCeti.IsContinuityEquation` for the secondary marginal path, uniqueness via `MeasureTheory.eq_map_flow_of_isContinuityEquation`, and marginal preservation $q_\tau^{(\alpha)} = \mathrm{Law}((1 - \alpha \tau) X_0 + \alpha \tau X_1)$ with endpoint marginals $q_0^{(\alpha)} = p_0$ and $q_1^{(\alpha)} = p_\alpha$ (`eq:marginal_form`), including a canonical `TauCeti.timeDependentFlow` specialization.
    * **Corollary B.3 (`cor:few_step`)**: Scale-step identity at $t = 0$, secondary ODE integral endpoint, sharp pointwise and distributional zero-acceleration repairs, and machine-checked counterexamples to the unqualified literal statements (including a smooth, uniformly $1$-Lipschitz independent standard Gaussian counterexample to Part (i); documented in `## Formalization Notes`).
  * **Appendix H (`app:shortcut-recfm`, `appendix/08shortcut.tex`)**: Physical-domain discrete dyadic Shortcut consistency (`eq:shortcut-consistency`), continuous RecFM cross-scale consistency (`eq:recfm-consistency`), infinitesimal Taylor expansions for both Shortcut and RecFM (`eq:recfm-infinitesimal`), and an explicit velocity field $v(x, \tau, \alpha) = \alpha x$ with non-zero spatial Jacobian satisfying RecFM cross-scale consistency everywhere while violating dyadic Shortcut consistency at $(t, d) = (0, 1/4)$ under raw, unscaled, and scale-normalized conventions.
  * **Section 5 & Appendices A, F (`sec:exp`, `appendix:dataset`, `appendix:pbfm`)**: Continuous Ranked Probability Score (`crps`), Mean Squared Error (`mse`), Spread-Skill Ratio (`spreadSkillRatio`), and exact 1D wave PDE residual zero for the Helmholtz Staircase evolution (`helmholtzWaveEvolution_wave_pde_residual`).
* **Empirical Sections Not Applicable to Formal Theorem Proving**:
  * Neural network hyperparameter tables, empirical benchmark evaluations (Sea Surface Temperatures, Navier-Stokes Flow, Helmholtz Staircase, and ImageNet-1k), and trajectory plots in Section 5 (`sec:exp`) and Appendices C–G, I (`appendix:additional_ablation`, `appendix:architecture`, `appendix:vis`, `appendix:pbfm`, `appendix:stdev`, `appendix:img`) are experimental benchmarks rather than formal mathematical theorems.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Primary Declarations |
|:--- |:--- |:--- |
| Section 2 (`sec/02background.tex`) | `Papers/arxiv_2605_26535/Defs.lean` | `IsSelfConsistentFlowMap`, `isSelfConsistentFlowMap_timeDependentFlow`, `targetVelocity`, `linearInterpolant`, `IsOneStepConsistent`, `hasDerivAt_linearInterpolant` |
| Section 3.1 (`subsection:wall_bouncing`, `sec/03method.tex:4-33`) | `Papers/arxiv_2605_26535/Defs.lean` | `IsConstantVelocityPendulumOn`, `pendulumVelocityStep`, `pendulumKineticEnergy_loss_eq`, `recursiveScale`, `pendulumVelocity`, `pendulumVelocityIter_eq_pendulumVelocity` |
| Section 3.2 (`sec/03method.tex:44-98`, `alg:train`, `eq:training_objective`) | `Papers/arxiv_2605_26535/Defs.lean` | `rescaledTime`, `partialTarget`, `linearInterpolant_partialTarget_rescaledTime`, `hasDerivAt_secondaryInterpolant`, `VelocityField`, `predictedVelocity`, `IsCrossScaleConsistent`, `trajLoss`, `consLoss`, `totalLoss`, `singleStepBackwardEuler`, `multiStepBackwardEuler`, `forwardEulerStep`, `forwardEulerTrajectory` |
| Section 5 & Appendices A, F (`appendix:dataset`, `appendix:pbfm`) | `Papers/arxiv_2605_26535/Defs.lean` | `crps`, `crps_nonneg`, `crps_step`, `mse`, `spreadSkillRatio`, `helmholtzWaveEvolution`, `helmholtzWaveEvolution_wave_pde_residual` |
| Section 3.3 Theorem 3.1 (`thm:truncation`, `eq:euler`, `eq:pde`) | `Papers/arxiv_2605_26535/TruncationError.lean` | `temporalVelocityDeriv`, `spatialVelocityJacobian`, `scaleVelocityDeriv`, `advectiveAcceleration`, `trajectoryAcceleration`, `hasDerivAt_velocity_along_trajectory`, `norm_euler_local_truncation_le`, `euler_truncation_error_bound`, `euler_truncation_error_bound_sSup`, `euler_truncation_error_bound_zero_lip`, `euler_truncation_error_bound_sSup_lip`, `consistencyResidualEps`, `hasDerivAt_consistencyResidualEps_zero`, `crossScale_coherence_pde`, `crossScale_coherence_pde_at_one`, `norm_trajectoryAcceleration_le_of_crossScale_coherence_pde` |
| Appendix H (`app:shortcut-recfm`, `eq:shortcut-consistency`, `eq:recfm-consistency`, `eq:recfm-infinitesimal`) | `Papers/arxiv_2605_26535/TruncationError.lean` | `shortcutDoubleStep`, `shortcutTwoSingleSteps`, `IsShortcutConsistent`, `shortcutResidual`, `hasDerivAt_shortcutResidual_zero`, `shortcut_infinitesimal_pde`, `exists_crossScaleConsistent_not_shortcutConsistent`, `constVelocity_satisfies_recfm_and_shortcut` |
| Appendix B Proposition B.1 (`prop:convergence`, `eq:vfm`, `eq:vsec_opt`) | `Papers/arxiv_2605_26535/Convergence.lean` | `condExp_l2_pythagorean`, `condExp_l2_minimal`, `condExp_l2_eq_min_iff_ae_eq`, `trajectory_convergence_primary`, `trajectory_convergence_secondary`, `trajectory_convergence_consistency_zero`, `trajectory_convergence_totalLoss`, `primary_isContinuityEquation`, `primary_marginal_generation`, `primary_marginal_generation_timeDependentFlow` |
| Appendix B Theorem B.2 (`thm:marginal`, `eq:secondary_ode`, `eq:marginal_form`) | `Papers/arxiv_2605_26535/Convergence.lean` | `secondaryInterpolantRV`, `interpolantMarginal`, `secondary_ode_rescaled_solution`, `secondary_ode_unique_eq_rescaled_primary`, `secondary_isContinuityEquation`, `secondary_marginal_preservation`, `secondary_marginal_endpoints`, `secondary_marginal_preservation_timeDependentFlow`, `secondary_marginal_velocity_eq`, `secondary_marginal_weak_continuity_equation` |
| Appendix B Corollary B.3 (`cor:few_step`) & Curved Non-Vacuity | `Papers/arxiv_2605_26535/FewStepSampling.lean` | `cor_few_step_euler_step_eq_secondary_step`, `cor_few_step_secondary_ode_endpoint`, `cor_few_step_repaired_of_zero_acceleration`, `cor_few_step_repaired_law_of_zero_acceleration`, `cor_few_step_part1_counterexample`, `cor_few_step_exact_all_horizons_iff_zero_acceleration`, `cor_few_step_part2_single_horizon_counterexample`, `recfm_intended_domain_nonvacuity` |
