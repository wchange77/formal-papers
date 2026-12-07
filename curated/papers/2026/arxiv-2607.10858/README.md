# Structure-Preserving Neural ODEs via Nonstandard Finite Difference Discretization

Lean 4 formalization of Achraf Zinihi, Matthias Ehrhardt, and Moulay Rchid Sidi Ammi, *Structure-Preserving Neural ODEs via Nonstandard Finite Difference Discretization* (`arXiv:2607.10858v1`, July 12, 2026).

## Formalization Notes

The following notes record minor statement discrepancies identified while formalizing Achraf Zinihi, Matthias Ehrhardt, and Moulay Rchid Sidi Ammi, *Structure-Preserving Neural ODEs via Nonstandard Finite Difference Discretization* (`arXiv:2607.10858v1`, July 12, 2026; `paper.tex`, lines 1–535).

### 1. State-Space Regularity Hypothesis in Multi-Step Differentiability (Proposition 3, `paper.tex` lines 297–305)

- **Compiled source statement**: Proposition 3 states: *"If $g_{\theta, i}, \ell_{\theta, i}$ are differentiable with respect to $\theta$ for every $x, t$, then $x_i^{n+1}$ is also differentiable with respect to $\theta$ for every $n$."*
- **Formalization note**: For $n = 0$ (a single update from a fixed initial state $x^0$), differentiability of $\theta \mapsto g_{\theta, i}(x^0, t_0)$ and $\theta \mapsto \ell_{\theta, i}(x^0, t_0)$ suffices (`proposition2_differentiability_oneStep`). For $n \ge 1$, however, $x^{n+1}(\theta)$ depends on $\theta$ both directly and through the intermediate iterate $x^n(\theta)$, so applying the chain rule recursively requires joint differentiability of $(\theta, x) \mapsto g_{\theta, i}(x, t_n)$ and $(\theta, x) \mapsto \ell_{\theta, i}(x, t_n)$ (`proposition2_differentiability_iter`). While neural networks with smooth activations (Section 2, lines 193–198) satisfy this joint regularity automatically, pointwise differentiability in $\theta$ alone does not suffice when $g_{\theta, i}$ or $\ell_{\theta, i}$ is discontinuous in $x$.
- **Compiling witness**: `Papers.arxiv_2607_10858.errata_prop2_pointwise_only_counterexample` in [`FluxAndSir.lean`](Papers/arxiv_2607_10858/FluxAndSir.lean) constructs step functions $g_\theta(x, t)$ and $\ell_\theta(x, t)$ on $\mathbb{R} \times \mathbb{R} \times \mathbb{R}$ that are linear (hence everywhere differentiable) in $\theta$ for every fixed $(x, t)$, yet produce a discontinuous second iterate $\theta \mapsto x_0^2(\theta)$ that is not differentiable at $\theta = 0$.

## Source & Attribution

- **Title**: *Structure-Preserving Neural ODEs via Nonstandard Finite Difference Discretization*
- **Author(s)**: Achraf Zinihi, Matthias Ehrhardt, Moulay Rchid Sidi Ammi
- **Copyright**: Copyright © 2026 Achraf Zinihi, Matthias Ehrhardt, Moulay Rchid Sidi Ammi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.10858 (`arXiv:2607.10858v1`); arXiv math.NA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

All theoretical definitions, propositions, theorems, and remarks of `arXiv:2607.10858` (`paper.tex`, lines 1–535) are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s, isolated inside `namespace Papers.arxiv_2607_10858` (building on the general NSFD denominator and gain-loss discretization framework in `PaperLib.NumericalAnalysis.TimeIntegration.NonstandardFiniteDifference` and `Real.softplus` in `PaperLib.Analysis.Matrix.DissipativeExponential`). Empirical training runs and floating-point tables in Section 5 (Tables 1–2, Figure 1) are outside the formal deductive scope.

Specifically, the formalization establishes:
1. **Gain-Loss Neural ODE Parameterization (Section 2)**: componentwise nonnegativity on $\mathbb{R}_+^\iota$ (`IsNonnegState`), the continuous-time gain-loss ODE system (`IsGainLossSolution`), canonical decomposition of subtangential vector fields on $\mathbb{R}_+^\iota$ (`subtangentialGain_sub_subtangentialLossRate_mul`), and unconditional strict positivity and smoothness of softplus-activated gain and loss networks (`softplusGain_pos`, `softplusLoss_pos`, `differentiable_softplusGain_param`, `differentiable_softplusLoss_param`, `differentiable_softplusGain_prod`, `differentiable_softplusLoss_prod`).
2. **Closed-Form NSFD Discretization & Qualitative Guarantees (Section 3)**:
   - Equivalence of the explicit rational update `softplusNsfdStep` with the semi-implicit difference equation (`softplusNsfdStep_eq_iff`);
   - **Proposition 1 (`proposition1_consistency`, `proposition1_consistency_of_c1_rhs`, `proposition1_residual_isBigO`)**: first-order temporal consistency ($O(\Delta t^2)$ one-step local truncation error and $O(\Delta t)$ semi-implicit residual as $\Delta t \to 0^+$) for smooth trajectories solving the gain-loss system;
   - **Theorem 2 (`theorem1_unconditional_positivity`, `theorem1_softplus_unconditional_positivity`, `theorem1_invariant_boundedness`)**: unconditional preservation of componentwise nonnegativity $x^n \in \mathbb{R}_+^\iota$ for all $n \ge 0$ and arbitrary step sizes $\Delta t > 0$, together with trajectory boundedness on positively invariant bounded sets $\Omega \subseteq \mathbb{R}_+^\iota$;
   - **Proposition 3 (`proposition2_differentiability_oneStep`, `proposition2_differentiability_iter`, `proposition2_differentiability_iter_component`)**: differentiability with respect to network parameters $\theta$ for one step under pointwise parameter differentiability and across arbitrary unrolled horizons $n \ge 0$ under joint $(\theta, x)$-differentiability.
3. **Conservative Pairwise Flux Systems & Classical SIR Model (Sections 4–5)**:
   - Exact telescoping conservation $\frac{d}{dt}\sum_i x_i(t) = 0$ and $\sum_i x_i(t) = \sum_i x_i(0)$ for pairwise nonnegative flux systems (`section4_flux_total_deriv_eq_zero`, `section4_flux_total_mass_conserved`);
   - Classical three-compartment SIR epidemic ODEs in gain-loss form, continuous total-population conservation, full 3D NSFD-NODE positivity and susceptible monotonicity (`sirGain_sub_sirLoss_mul_eq_sirRhs`, `sir_continuous_conservation`, `sirNsfdIter_nonneg`, `sirNsfdIter_susceptible_antitone`);
   - **Remark 2 (`remark1_reduced_sir_nonneg`, `remark1_reduced_sir_conservation`, `remark1_recovered_R_can_be_negative`)**: exact total-population conservation $S^n + I^n + R^n = N_0$ and nonnegativity of $(S^n, I^n)$ for the reduced $(S, I)$ NSFD-NODE with algebraic recovery $R^n = N_0 - S^n - I^n$, along with an explicit witness confirming the paper's caveat that $R^n < 0$ can occur when $S^n + I^n > N_0$.

## Module Map

| Source section (`paper.tex`) | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Section 2 (Equation (1)) | [`GainLossNode.lean`](Papers/arxiv_2607_10858/GainLossNode.lean) | `IsNonnegState`, `IsGainLossSolution`, `subtangentialGain`, `subtangentialLossRate`, `subtangentialGain_sub_subtangentialLossRate_mul`, `softplusGain`, `softplusLoss`, `softplusGain_pos`, `softplusLoss_pos` |
| Section 3 (Equations (2)–(3), Proposition 1, Theorem 2, Proposition 3) | [`NsfdScheme.lean`](Papers/arxiv_2607_10858/NsfdScheme.lean) | `softplusNsfdStep`, `softplusNsfdIter`, `proposition1_consistency`, `proposition1_consistency_of_c1_rhs`, `proposition1_residual_isBigO`, `theorem1_unconditional_positivity`, `theorem1_softplus_unconditional_positivity`, `theorem1_invariant_boundedness`, `proposition2_differentiability_oneStep`, `proposition2_differentiability_iter` |
| Section 4 & Section 5 (Remark 2) | [`FluxAndSir.lean`](Papers/arxiv_2607_10858/FluxAndSir.lean) | `softplusFlux`, `section4_flux_total_mass_conserved`, `sirGain`, `sirLoss`, `sir_continuous_conservation`, `sirNsfdIter_nonneg`, `sirNsfdIter_susceptible_antitone`, `reducedSirIter`, `recoveredR`, `remark1_reduced_sir_conservation`, `remark1_recovered_R_can_be_negative`, `errata_prop2_pointwise_only_counterexample` |
| Umbrella export | [`Papers/arxiv-2607.10858.lean`](Papers/arxiv_2607_10858/) | Publicly re-exports all modules of the formalization |
