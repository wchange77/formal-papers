# Constrained Convex Quaternion Optimization (`arXiv:2102.02763v1`)

Lean 4 formalization of Julien Flamant, Sebastian Miron, and David Brie, *"A general framework for constrained convex quaternion optimization"* (`arXiv:2102.02763v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A general framework for constrained convex quaternion optimization*
- **Author(s)**: Julien Flamant, Sebastian Miron, David Brie
- **Copyright**: Copyright © 2021 Julien Flamant, Sebastian Miron, David Brie (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2102.02763 (`arXiv:2102.02763v1`); DOI: https://doi.org/10.1109/TSP.2021.3137746; arXiv math.OC (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and the [Formalization Notes](#formalization-notes) below are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, equivalences, propositions, optimality conditions, ADMM convergence results, and application derivations in Sections II–VI and Appendix A of `arXiv:2102.02763v1` are formalized under standard Lean axioms:

- Three mathematical and typographical discrepancies in `arXiv:2102.02763v1` (Appendix A repeated `A₂ᴴ` factor, Section VI-B eqs. (113)–(114) omitted penalty parameter `ρ`, and Section V-D line 1221 dual non-uniqueness, plus the Section V-E sign convention note) are documented with compiling counterexamples and repaired statements in [Formalization Notes](#formalization-notes).
- The empirical Monte Carlo convergence plots in Section VI-B (Figure 1, numerical curves for a random Gaussian dictionary) are experimental simulations rather than mathematical claims and are out of scope.

## Module Map

- [`Papers/arxiv-2102.02763.lean`](Papers/arxiv_2102_02763/) — Entrypoint exporting all formalization modules.
- [`Papers/arxiv-2102.02763/QuaternionAugmentation.lean`](Papers/arxiv_2102_02763/QuaternionAugmentation.lean) — Section II-A and Section II-B: quaternion algebra, rotations, canonical involutions (`qi`, `qj`, `qk`), augmented real and quaternion representations (`augRealEquiv`, `augQuat`), transformation matrix `augJ`, and conservation of real inner products and 2-norms (`Proposition 1`).
- [`Papers/arxiv-2102.02763/WidelyAffineGHR.lean`](Papers/arxiv_2102_02763/WidelyAffineGHR.lean) — Section II-C and Section III: widely affine constraints `(A)`, `(A_H)`, `(A_R)`, strictly affine specialization, generalized `ℍℝ` (GHR) derivatives (`Definition 1`), conjugate and canonical rotation rules, quaternion and augmented gradients, and stationary-point equivalence (`Proposition 2`).
- [`Papers/arxiv-2102.02763/QuaternionConvexOptim.lean`](Papers/arxiv_2102_02763/QuaternionConvexOptim.lean) — Section IV: quaternion convex sets, cones, and convex cones (`Remark 1`), convex and strictly convex functions, first-order characterization (`Proposition 3`), widely affine squared-norm convexity example, constrained programs `(P)`, `(P_H)`, `(P_R)`, Lagrangians and weak duality, first-order feasible optimality, KKT sufficiency and Slater KKT necessity (`Proposition 4`), and explicit Lagrangian stationarity (`Proposition 5`).
- [`Papers/arxiv-2102.02763/QuaternionADMM.lean`](Papers/arxiv_2102_02763/QuaternionADMM.lean) — Section V-A–E: general two-block quaternion ADMM (Q-ADMM) for extended-real objectives, residual and augmented Lagrangian equivalences, unscaled and scaled Q-ADMM updates, and the proximal/indicator-projection specialization (`q - p = 0`) for the `p`-subproblem.
- [`Papers/arxiv-2102.02763/QuaternionADMMConvergence.lean`](Papers/arxiv_2102_02763/QuaternionADMMConvergence.lean) — Section V-D–E: quantitative `O(1/N)` ergodic convergence rates, monotone Lyapunov energy decay, summability of residuals and `B`-steps, asymptotic residual, objective, and dual convergence to a saddle multiplier for extended-real objectives (with unique-multiplier convergence and non-uniqueness counterexample), and indicator-projection `q`-subproblem characterization (`IsQuatAdmmXMin` / `IsScaledQuatAdmmXMin`).
- [`Papers/arxiv-2102.02763/ConstrainedWLLS.lean`](Papers/arxiv_2102_02763/ConstrainedWLLS.lean) — Section VI-A and Appendix A: constrained widely linear least squares via Q-ADMM, real- and quaternion-augmented normal equations, strictly linear specialization, explicit quaternion gradient descent updates, repaired Appendix A gradient, and a non-vacuous domain witness.
- [`Papers/arxiv-2102.02763/BasisPursuitDenoising.lean`](Papers/arxiv_2102_02763/BasisPursuitDenoising.lean) — Section VI-B: 3D basis pursuit denoising, quaternion `ℓ₁`-norm convexity, pure-quaternion output constraint `Re(D q) = 0`, quaternion soft-thresholding proximal optimality, repaired KKT conditions and closed-form `q`-update, and compiling counterexamples for source discrepancies.
- [`Papers/arxiv-2102.02763/BasisPursuitADMM.lean`](Papers/arxiv_2102_02763/BasisPursuitADMM.lean) — Section VI-B: extended-real block formulation (`bpdnQuatBlockObj`), Q-ADMM `q`-subproblem and trajectory bridges, closed-form trajectory existence, Section V-D Q-ADMM convergence instantiation (`bpdn_qadmm_convergence`), and a nonzero saddle-point witness (`bpdn_nonzero_saddlePoint_witness`).

## Formalization Notes

This document records three mathematical and typographical discrepancies (together with one notational convention note) identified in `quaternionConvexOptimization.tex` (`arXiv:2102.02763v1`), together with their repaired formulations and compiling counterexamples in [`BasisPursuitDenoising.lean`](Papers/arxiv_2102_02763/BasisPursuitDenoising.lean), [`ConstrainedWLLS.lean`](Papers/arxiv_2102_02763/ConstrainedWLLS.lean), and [`QuaternionADMMConvergence.lean`](Papers/arxiv_2102_02763/QuaternionADMMConvergence.lean).

### 1. Repeated `A₂ᴴ` Factor in Appendix A Gradient (Appendix A, line 1490)

- **Source statement**: For `f(q) = (1 / 2) ‖A₁ q + A₂ q^i + A₃ q^j + A₄ q^k - b‖₂²` and residual `r = A₁ q + A₂ q^i + A₃ q^j + A₄ q^k - b`, the final display of Appendix A (`quaternionConvexOptimization.tex`, line 1490) writes:
  $$\nabla_{\mathbf{q}^*} f(\mathbf{q}) = \frac{1}{4}\left(\mathbf{A}_1^{\mathsf{H}} \mathbf{r} + (\mathbf{A}_2^{\mathsf{H}} \mathbf{r})^{\mathbf{i}} + (\mathbf{A}_2^{\mathsf{H}} \mathbf{r})^{\mathbf{j}} + (\mathbf{A}_2^{\mathsf{H}} \mathbf{r})^{\mathbf{k}}\right),$$
  repeating `A₂ᴴ` in the `j`- and `k`-involution terms instead of `A₃ᴴ` and `A₄ᴴ`.
- **Repaired statement**: Expanding the first block row of `(1 / 4) A_Hᴴ r_H` from eq. (26) (cf. Proposition 5, eq. (57), line 1052) gives
  $$\nabla_{\mathbf{q}^*} f(\mathbf{q}) = \frac{1}{4}\left(\mathbf{A}_1^{\mathsf{H}} \mathbf{r} + (\mathbf{A}_2^{\mathsf{H}} \mathbf{r})^{\mathbf{i}} + (\mathbf{A}_3^{\mathsf{H}} \mathbf{r})^{\mathbf{j}} + (\mathbf{A}_4^{\mathsf{H}} \mathbf{r})^{\mathbf{k}}\right),$$
  proved in `quatConjGrad_half_norm_sq_widelyAffine` ([`ConstrainedWLLS.lean`](Papers/arxiv_2102_02763/ConstrainedWLLS.lean)).
- **Counterexample**: `erratum_appendixA_counterexample` ([`BasisPursuitDenoising.lean`](Papers/arxiv_2102_02763/BasisPursuitDenoising.lean)) exhibits `p = n = 1`, `A₁ = A₂ = A₄ = 0`, `A₃ = 1`, `q = 1`, `b = 0`, where the true gradient equals `1 / 4 ≠ 0` while the repeated-`A₂ᴴ` expression evaluates to `0`.

### 2. Omitted Penalty Weight `ρ` in Section VI-B Closed-Form `q`-Update (eqs. (113)–(114), lines 1419, 1421, 1424)

- **Source statement**: In the stationarity equation (eq. (112), lines 1412–1413) for the 3D BPDN `q`-subproblem `(1 / 2) ‖y - D q‖₂² + (ρ / 2) ‖q - v‖₂²`, the gradient term is `(1 / 4) Dᴴ (D q̃ - y) + (ρ / 4)(q̃ - v)`. Solving for `q̃` in eqs. (113)–(114) (lines 1419, 1421, 1424) omits the factor `ρ` on the identity matrix, writing `(Dᴴ D + Iₙ)⁻¹` in place of `(Dᴴ D + ρ Iₙ)⁻¹`.
- **Repaired statement**: Retaining `ρ` yields `(Dᴴ D + ρ Iₙ) q̃ = ρ v + Dᴴ y - 4 Dᴴ Re(λ̃)` (`bpdnSubproblemKKT`, `bpdnSubproblem_closedForm_kkt`, and `bpdnSubproblem_unconstrained_feasible_kkt` in [`BasisPursuitDenoising.lean`](Papers/arxiv_2102_02763/BasisPursuitDenoising.lean)).
- **Counterexample**: `erratum_sectionVIB_rho_counterexample` ([`BasisPursuitDenoising.lean`](Papers/arxiv_2102_02763/BasisPursuitDenoising.lean)) exhibits `m = n = 1`, `ρ = 2`, `D = 1`, `y = 0`, `v = i`, `λ̃ = 0`, where the true KKT minimizer is `q* = (2 / 3) i`, whereas `(Dᴴ D + I₁)⁻¹ (2 v) = i` violates stationarity.

### 3. Dual Multiplier Non-Uniqueness in Section V-D (lines 1215–1221)

- **Source statement**: In Section V-D (`quaternionConvexOptimization.tex`, lines 1215–1221), assuming that `f` and `g` are closed, proper, and convex and that there exists "at least one" saddle point $(\tilde{\mathbf{q}}, \tilde{\mathbf{p}}, \tilde{\boldsymbol{\lambda}})$ of $L_0$, the third bullet asserts dual convergence $\boldsymbol{\lambda}^{(k)} \to \tilde{\boldsymbol{\lambda}}$ as $k \to \infty$ to that chosen saddle multiplier $\tilde{\boldsymbol{\lambda}}$.
- **Repaired statement**: Without an additional uniqueness hypothesis on the dual saddle multiplier, the iterates $\boldsymbol{\lambda}^{(k)}$ converge to *some* saddle multiplier $\boldsymbol{\lambda}_{\lim}$ pairing with $(\tilde{\mathbf{q}}, \tilde{\mathbf{p}})$ (`qadmm_dual_convergence` in [`QuaternionADMMConvergence.lean`](Papers/arxiv_2102_02763/QuaternionADMMConvergence.lean)), and converge specifically to $\tilde{\boldsymbol{\lambda}}$ whenever the dual saddle multiplier for $(\tilde{\mathbf{q}}, \tilde{\mathbf{p}})$ is unique (`qadmm_dual_convergence_unique`).
- **Counterexample**: `erratum_sectionVD_dual_nonuniqueness_counterexample` ([`QuaternionADMMConvergence.lean`](Papers/arxiv_2102_02763/QuaternionADMMConvergence.lean)) exhibits $p = 2$, $n = m = 1$, $\rho = 1$, $f(q) = \Vert q \Vert_2^2$, $g(p) = \Vert p \Vert_2^2$ (verified closed, proper, and convex), $\mathbf{A}_1 = [1, 0]^\top$, $\mathbf{B}_1 = [-1, 0]^\top$, $\mathbf{c} = \mathbf{0}$, for which $(0, 0, \mathbf{0})$ is a saddle point, yet the exact Q-ADMM trajectory initialized at $p^{(0)} = 0$, $\boldsymbol{\lambda}^{(0)} = [0, 1]^\top$ remains constant and converges to the distinct saddle multiplier $[0, 1]^\top \neq \mathbf{0}$.

### 4. Sign Convention Note in Section V-E (line 1228)

- In Section V-E (`quaternionConvexOptimization.tex`, line 1228), the splitting constraint `q - p = 0` in the two-block constraint `A₁ q + B₁ p = c` (eq. (61)) is summarized in prose as `A₁ = B₁ = Iₙ`; as shown by the subproblem objectives in eq. (83) (lines 1231–1233), the constraint is `q - p = 0`, corresponding to `A₁ = Iₙ`, `B₁ = -Iₙ`, and `c = 0` (`qadmmResidual_eq_sub` in [`QuaternionADMM.lean`](Papers/arxiv_2102_02763/QuaternionADMM.lean)).
