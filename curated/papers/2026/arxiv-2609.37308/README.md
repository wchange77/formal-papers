# Hybrid Joint-Selective Optimization: Reduced-Space Levenberg-Marquardt Refinement of Low-Dimensional Parameters of Interest (`arXiv:2609.37308`)

Lean 4 formalization of the mathematical framework, conditional descent analysis, and benchmark problem formulations in `arXiv:2609.37308`.

## Formalization Notes

- **Authors**: Muhammad Luthfi Shahab, Gabriella Alfa Indahsari, Imam Mukhlash, Hadi Susanto
- **Title**: *Hybrid Joint-Selective Optimization: Reduced-Space Levenberg-Marquardt Refinement of Low-Dimensional Parameters of Interest*
- **Source**: `arXiv:2609.37308` (`https://arxiv.org/abs/2609.37308`)

None.

## Source & Attribution

- **Title**: *Hybrid Joint-Selective Optimization: Reduced-Space Levenberg-Marquardt Refinement of Low-Dimensional Parameters of Interest*
- **Author(s)**: Muhammad Luthfi Shahab, Gabriella Alfa Indahsari, Imam Mukhlash, Hadi Susanto
- **Copyright**: Copyright © 2026 Muhammad Luthfi Shahab, Gabriella Alfa Indahsari, Imam Mukhlash, Hadi Susanto (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.37308 (`arXiv:2609.37308`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All formalized definitions and theorems live inside `namespace Papers.arxiv_2609_37308` and are verified under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, megatheorems, or conditional conjecture hypotheses.

- **Formalized mathematical content**:
  1. **Section 2 — HJSO Framework and Conditional Cycle-Wise Descent** (`Defs.lean`, `Descent.lean`): Partitioned parameter space `ℝ^p × ℝ^q` (`ParamVec p q`) and its continuous linear equivalence with `ℝ^{p + q}`; reduced nonlinear least-squares objective `Φ(r) = (1 / 2) ‖r‖₂²` and its Fréchet derivative; Levenberg-Marquardt normal matrix `Jᵀ J + μ I_q`, its symmetry, strict positive definiteness for `μ > 0`, and Gauss-Newton limit as `μ → 0`; early-stopping joint first-order (`foPhase`) and selective LM (`lmPhase`) recursions; selective objective compatibility `L(θ̄_r, θ_poi) = c Φ(r(θ̄_r, θ_poi)) + C` (`c > 0`); and the conditional cycle-wise descent theorem (Theorem 2.1) together with its `T`-cycle induction (`Algorithm 1`).
  2. **Section 3.1 — Matrix Eigenvalue Problem and Lehmer Matrix** (`EigenvalueProblem.lean`): Definition of the `n × n` Lehmer matrix `A_{ij} = min(i, j) / max(i, j)`, its symmetry, exact weighted upper-tail sum-of-squares quadratic form, and strict positive definiteness for all `n`; normalized all-ones initialization and renormalization; vanishing-loss eigenpair characterization; selective compatibility (`c = 1`, `C = 0`); residual Jacobian `-v̄` and reduced derivative `λ ‖v̄‖₂² - v̄ᵀ A v̄`; global optimality of the Rayleigh quotient `v̄ᵀ A v̄` when `‖v̄‖₂ = 1`; closed-form damped LM step `(μ λ + v̄ᵀ A v̄) / (1 + μ)`, monotone reduced-objective decrease for `μ > 0`, convergence to the Rayleigh quotient as `μ → 0`, and concrete HJSO cycle descent.
  3. **Section 3.2 — Inverse Bratu Problem in a PINN Framework** (`BratuInverse.lean`): Hard homogeneous Dirichlet trial ansatz `x(1 - x) ũ(x)`; analytical reference profile `u*(x) = 2 log(cosh ϑ / cosh(ϑ(1 - 2x)))`, existence of `ϑ ∈ (0, 1)` solving `cosh ϑ = 2 ϑ`, and exact verification of `u*''(x) + 2 exp(u*(x)) = 0` with `u*(0) = u*(1) = 0`; 99-point collocation physics residual, vanishing residual at `(λ₁*, λ₂*) = (2, 1)`, joint PINN loss `MSE_f + α² MSE_u`, and selective compatibility (`c = 2 / N_f > 0`, `C = α² MSE_u`); analytical `N_f × 2` Jacobian derivatives `[exp(λ₂ u(x_i)), λ₁ u(x_i) exp(λ₂ u(x_i))]`; nonsingular `2 × 2` LM step solvability for `μ > 0`; and HJSO cycle descent.
  4. **Section 3.3 — High-Dimensional Nonlinear Black-Scholes Equation via DeepBSDE** (`BlackScholesDeepBSDE.lean`): Piecewise-linear default intensity `Q(u)` (boundary values, continuity for `v^h < v^l`, antitonicity for `γ^l ≤ γ^h`, `[γ^l, γ^h]` range, and `[0.02, 0.2]` specialization to the benchmark parameters); geometric Brownian motion drift/volatility, default-risk BSDE generator, and minimum-asset European payoff; discrete Euler-Maruyama forward/backward DeepBSDE propagation and continuity in the scalar initial-value POI `u₀`; sample-trajectory joint and reduced objectives, selective compatibility (`c = 2 / M > 0`, `C = 0`), and HJSO cycle descent.
- **Empirical boundaries**: Numerical solver execution logs, MATLAB/SciPy/TensorFlow wall-clock timing comparisons, and empirical convergence plots/tables (`Tables 1–5`, `Figures 1–3`) are experimental benchmarks rather than mathematical theorems and are outside the formalization scope.

## Module Structure

| Module | Lines | Description |
|:--- |:---: |:--- |
| `Papers/arxiv_2609_37308.lean` | ~65 | Root umbrella re-exporting all modules for `arXiv:2609.37308` |
| `Papers/arxiv_2609_37308/Defs.lean` | ~350 | Parameter partition, reduced least squares, LM system, compatibility, and HJSO outer cycle |
| `Papers/arxiv_2609_37308/Descent.lean` | ~230 | Least-squares calculus, LM positive definiteness, Gauss-Newton limit, and Theorem 2.1 |
| `Papers/arxiv_2609_37308/EigenvalueProblem.lean` | ~595 | Lehmer matrix positive definiteness, Rayleigh quotient optimality, and closed-form LM update |
| `Papers/arxiv_2609_37308/BratuInverse.lean` | ~475 | Exact Bratu ODE solution, PINN selective compatibility, `N_f × 2` Jacobian, and LM solvability |
| `Papers/arxiv_2609_37308/BlackScholesDeepBSDE.lean` | ~595 | Piecewise-linear default intensity, Euler-Maruyama DeepBSDE rollout, and selective compatibility |
