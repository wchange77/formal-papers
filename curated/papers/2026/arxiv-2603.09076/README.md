# On the Solvability of Parameter Estimation-Based Observers for Nonlinear Systems

Lean 4 formalization of Bowen Yi, Leyan Fang, and Romeo Ortega, *On the Solvability of Parameter Estimation-Based Observers for Nonlinear Systems* (`arXiv:2603.09076v2`), carried out in `namespace Papers.arxiv_2603_09076`.

## Source & Attribution

- **Title**: *On the solvability of parameter estimation-based observers for nonlinear systems*
- **Author(s)**: Bowen Yi, Leyan Fang, Romeo Ortega
- **Copyright**: Copyright © 2026 Bowen Yi, Leyan Fang, Romeo Ortega (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.09076 (`arXiv:2603.09076v2`); arXiv math.OC (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper studies theoretical solvability of Parameter Estimation-Based Observers (PEBO) for general nonautonomous nonlinear systems $\dot{x} = f(x, t)$, $y = h(x)$, establishing:

1. **PEBO PDE solvability and dynamic-extension boundedness** (Proposition 1): explicit KKL–exponential solution $\varphi(x, t)$ to the PEBO PDE and uniform boundedness of $\zeta(t)$ for $t \ge t_0$ when $H(y, t) = e^{-\rho t} y$ and $-(A + \rho I)$ is Hurwitz.
2. **Generic left invertibility** (Proposition 2): self-contained proof of generic injectivity of complex and real block-diagonal KKL/PEBO mappings outside a Lebesgue-null exceptional set $\mathcal{E} \subset \mathbb{C}_{<0}^{n+1}$ under Condition 1 and backward distinguishability.
3. **Global identifiability under differential observability** (Proposition 3, Remark R5, Appendix A): generic left invertibility for $t > t_c > \max\{t_0, t_\star\}$, global identifiability of the PEBO regressor on the feasible parameter intersection $\Theta(t)$, unique global minimality of the least-squares cost functional $J(\hat{\theta})$ using $\zeta(t)$, and finite-sample unconstrained identifiability (Remark R5).
4. **Local identifiability via the PEBO Gramian** (Proposition 4): generic variational immersion under Assumption 4 ($\mathcal{E}_u = \mathcal{E}_v \cup \mathcal{E}$), local identifiability over $[t_1, T]$ and $[t_0, T]$ from nonsingularity of $W_\Phi[t_1, T]$ for any $C^1$-extended left inverse $\phi^{\mathtt{L}}$ (and constructive least-squares variant with Jacobian $\psi^\dagger$), plus a joint nonlinear intended-domain non-vacuity witness.
5. **Worked nonlinear benchmark** (Section 6): complete verification of the 2D planar system $\dot{x} = (-x_1, -x_2 + x_1^2)$, $y = x_2 + x_1^3$, including $\mathcal{O}_1$ singular set $\Omega_l$, $\mathcal{O}_2$ global injectivity, explicit flow, time-varying matrix $P(t)$, global signed-cube-root left inverse $\phi^{\mathtt{L}}$, linear regressor, and single-instant non-identifiability even with $\theta_3 = \theta_{\star, 3}$ fixed.

## Formalization Notes

- **Case-1 $C^2$ regularity repair on $H$ for variational immersion (`main.tex:513-514, 705-709, 1194-1215, 1897-1944`, `arXiv:2603.09076v2`)**: Proposition 1 (`main.tex:513-514`) and Condition 1 (`main.tex:705-709`) state only $C^1$ joint regularity for the auxiliary output map $H : \mathbb{R}^p \times \mathbb{R}_{\ge 0} \to \mathbb{R}^p$, and Propositions 3 and 4 (`prop:global_id`, `main.tex:893-902`; `prop:id`, `main.tex:1150-1153`) invoke Propositions 1–2 under Condition 1. However, Appendix A (`main.tex:1897-1944`) and Section 4.3 (`main.tex:1194-1215`) apply `[BERAND, Thm 3]` to the variational system with output map $\frac{\partial H}{\partial y}(h(X), s)\frac{\partial h}{\partial x}(X)\,\delta X$, which requires $\partial H/\partial y$ to be $C^1$ (i.e., $H \in C^2$). Literally under `ContDiff ℝ 1` on $H$, both variational immersion steps are false: [`ImmersionCounterexample.lean`](Papers/arxiv_2603_09076/ImmersionCounterexample.lean) constructs an explicit 1D $C^1$-diffeomorphic Peano-curve output map $H$ (`f = 0`, `h = id`, $\mathcal{X} = B_2(0)$, `t_c = 1`) proving `Papers.arxiv_2603_09076.prop3_peboTransform_injectiveImmersion_local_C1_counterexample`, `Papers.arxiv_2603_09076.prop4_step1_variational_immersion_C1_counterexample`, and `Papers.arxiv_2603_09076.c1_diffeo_immersion_counterexample_witness` under standard Lean axioms only. Accordingly, the formalization proves `prop1_*`, `prop2_*`, `peboTransform_injective_of_set`, and `prop4_local_identifiability` under `ContDiff ℝ 1` on $H$ (and $f, h$), while `variational_*_immersion_of_set`, `prop3_*`, `prop4_step1_*`, and `prop4_local_identifiability_leastSquares` carry the sharp Case-1 hypothesis `ContDiff ℝ 2` on $H$.
- **Domain-localized ODE flows (`main.tex:314-336`, `assm:1`, `assm:back`)**: All main propositions and Appendix Lemma 3 use the domain-localized predicate `IsFlowOn f X U J` (with `IsCompleteFlow` retained as the `(Set.univ, Set.univ)` specialization), and `prop1_bounded_zeta*` requires only forward trajectory continuity `ContinuousOn (fun t ↦ X x₀ 0 t) (Set.Ici 0)`. In Proposition 3, where `IsCompactInjectiveImmersion` is differentiated on `closure 𝒳`, `prop3_global_identifiability` and `prop3_local_horizon_without_assumption2` pair `IsFlowOn f X 𝒳 J` on $[0, \infty)$ with a local flow `IsFlowOn f X U J_loc` on an open neighborhood $U \supseteq \operatorname{cl}(\mathcal{X})$ and open convex $J_{\mathrm{loc}} \supseteq [0, t_c]$, admitting systems whose flows blow up backward outside $\operatorname{cl}(\mathcal{X})$ (such as $\dot{x} = x - x^3$ on $\mathcal{X} = (-1, 1)$).

## Scope

- **Completeness**: 100% of compiled mathematical definitions, assumptions, lemmas (Appendix Lemmas 1–3), propositions (Propositions 1–4, with the Case-1 `ContDiff ℝ 2` repair on `H` and companion `ContDiff ℝ 1` counterexamples documented above), Remark R5, and the Section 6 analytical example of `arXiv:2603.09076v2` are formalized faithfully and verified sorry-free under standard Lean axioms.
- **Diagrams & empirical plots**: Signal-flow/geometric diagrams (`fig:pebo_diagram`, `fig:invariant`, `fig:twofigs1`) and the single-time cost landscape (`fig:J`, `figs/J_t2.pdf`, matching `ex_single_instant_nonidentifiable_fixed_third`) are faithfully reflected in the formalization; empirical MATLAB numerical simulation trajectories (`fig:pebo_batch`, `fig:pebo_2`, `fig:pebo_fctls`) are empirical illustrations rather than mathematical claims.

## Module Map

- [`Papers/arxiv-2603.09076.lean`](Papers/arxiv_2603_09076/): root module re-exporting all submodules.
- [`Defs.lean`](Papers/arxiv_2603_09076/Defs.lean): Section 2 PEBO definitions (`outputEvolution`, `IsBackwardDistinguishable`, `IsLeftInverseOn`, `peboRegressor`, `IsGloballyIdentifiableAt`, `IsGloballyIdentifiableOnAt`, `IsForwardBoundedIn`, `IsLocallyIdentifiableAt`, `IsLocallyIdentifiableOnAt`, `IsFlowOn`, `IsCompleteFlow`, `IsDynamicExtension`, `IsDynamicExtensionFrom`, `SolvesPeboPDE`, `invariant_foliation`, `invariant_foliation_from`) and $C^{k+1}$ flow regularity/variational equations.
- [`Appendix.lean`](Papers/arxiv_2603_09076/Appendix.lean): Appendix definitions and auxiliary lemmas (`IsHomotopyStable`, `IsSmoothHomotopyStable`, `IsCompactInjectiveImmersion`, `isCompactInjectiveImmersion_homotopy_stable`, `embedding_homotopy_stable`, `IsLocallyIdentifiableAt.mono_interval`, `IsLocallyIdentifiableOnAt.mono_interval`, `IsVariationalSolutionOn`, `variational_solutionOn_eqOn_fderiv_flow`, `fderiv_flow_isVariationalSolutionOn`).
- [`PDESolvability.lean`](Papers/arxiv_2603_09076/PDESolvability.lean): Section 3.1 Proposition 1 (`kklTransform`, `psiTransform`, `peboTransform`, `peboBeta`, `expDecayOutput`, `prop1_pde_solvability`, `prop1_pde_solvability_integral`, `isHurwitz_neg_add_smul_one`, `prop1_bounded_zeta_from`, `prop1_bounded_zeta`).
- [`LeftInvertibility.lean`](Papers/arxiv_2603_09076/LeftInvertibility.lean): Section 3.2 Condition 1 and Proposition 2 (`IsDiffeoOutput`, `openLeftHalfPlane`, `complexKKLTransform`, `complexPeboTransform`, `realPeboTransform`, `eq_zero_of_forall_integral_exp_mul_eq_zero`, `volume_bad_param_set_eq_zero_on`, `prop2_peboTransform_injective`, `prop2_kklTransform_injective`, `prop2_realPeboTransform_injective`).
- [`VariationalImmersion.lean`](Papers/arxiv_2603_09076/VariationalImmersion.lean): Spatial Jacobian formulas (`fderiv_complexPeboTransform_apply`, `fderiv_complexKKLTransform_eq_variational`, `fderiv_realPeboTransform_eq`) and Bernard–Andrieu variational generic immersion (`variational_realPeboTransform_immersion_of_set`, `realPeboTransform_injective_of_set`).
- [`ObservabilityMap.lean`](Papers/arxiv_2603_09076/ObservabilityMap.lean): Section 4.1 observability map (`diffOp`, `iterDiffOp`, `observabilityMap`), feasible parameter sets (`feasibleParamSet`, `feasibleParamInter`, `peboCost`), lift regularity (`continuousOn_leftInv_curve_of_injOn`, `contDiffAt_leftInv_curve_of_injectiveImmersion`), and abstract global identifiability/cost-minimizer engines (`global_identifiable_of_peboPDE_and_obs_from`, `intervalIntegrable_peboCost_of_open_injOn`, `peboCost_unique_minimizer_of_open_from`).
- [`ImmersionCounterexample.lean`](Papers/arxiv_2603_09076/ImmersionCounterexample.lean): Case-1 Peano-curve `C¹`-`H` counterexamples (`c1_diffeo_immersion_counterexample_witness`, `prop3_peboTransform_injectiveImmersion_local_C1_counterexample`, `prop4_step1_variational_immersion_C1_counterexample`, `prop3_peboTransform_injectiveImmersion_local_complete_C1_counterexample`, `prop4_step1_variational_immersion_complete_C1_counterexample`).
- [`GlobalIdentifiability.lean`](Papers/arxiv_2603_09076/GlobalIdentifiability.lean): Section 4.1–4.2 Proposition 3 and Remark R5 (`prop3_peboTransform_injectiveImmersion_local`, `exists_leftInverseOn_of_injOn`, `prop3_global_identifiability`, `prop3_global_identifiability_closure`, `prop3_local_horizon_without_assumption2`, `remark_omega_unconstrained_identifiability`, `remark_omega_unconstrained_cost_minimizer`).
- [`GramianIdentifiability.lean`](Papers/arxiv_2603_09076/GramianIdentifiability.lean): Section 4.3 Assumption 4 (`IsInfinitesimallyDistinguishable`, `isInfinitesimallyDistinguishable_iff_variationalOn`), least-squares left inverse (`IsLeastSquaresLeftInverse`, `leastSquaresLeftInverse_local_contDiff_and_fderiv`), and Gramian identifiability engines (`gramianOp`, `peboExtGramian`, `peboExtGramian_injective_iff_posDef`, `locallyIdentifiable_of_contDiffOn_leftInverse`, `peboGramian`, `locallyIdentifiable_of_peboGramian_injective`).
- [`LocalIdentifiability.lean`](Papers/arxiv_2603_09076/LocalIdentifiability.lean): Section 4.3 Proposition 4 (`prop4_step1_variational_immersion`, `prop4_step1_injectiveImmersion`, `exists_leastSquaresLeftInverse`, `prop4_local_identifiability`, `prop4_local_identifiability_leastSquares`) and intended-domain non-vacuity (`pebo_joint_nonvacuity_nonlinear`).
- [`Example.lean`](Papers/arxiv_2603_09076/Example.lean): Section 6 nonlinear planar example (`exF`, `exH`, `exLieDerivH`, `exObsJac`, `exSingularSet`, `exLieDeriv2H`, `exObsMap2`, `exObsMap2_injective`, `exObsMap2_fderiv_injective_iff`, `exFlow`, `exFlow_isCompleteFlow`, `ex_isBackwardDistinguishable`, `exMatrixP`, `exPhi`, `exBeta`, `exPhi_solvesPeboPDE`, `exPhi_injective`, `exLeftInverse`, `exLeftInverse_isLeftInverseOn`, `exRegressor_linear`, `exRegressor_eq`, `ex_single_instant_nonidentifiable_fixed_third`, `ex_single_instant_nonidentifiable`).

## Statement-by-Statement Correspondence

| Paper label (`main.tex`, v2) | Lean declaration (`Papers.arxiv_2603_09076`) | Module |
|---|---|---|
| Assumptions 1–3 (`assm:1`, `assm:2`, `assm:back`) | `IsForwardBoundedIn`, `IsBackwardDistinguishable`, `IsFlowOn` | `Defs.lean` |
| PEBO PDE, left inverse, extension, foliation | `SolvesPeboPDE`, `IsLeftInverseOn`, `IsDynamicExtensionFrom`, `invariant_foliation_from` | `Defs.lean` |
| Definition 1 (local/global identifiability on $\Theta$) | `IsGloballyIdentifiableAt`, `IsGloballyIdentifiableOnAt`, `IsLocallyIdentifiableAt`, `IsLocallyIdentifiableOnAt` | `Defs.lean` |
| Proposition 1 (`prop:1`, Eqs. (10)–(11)) | `prop1_pde_solvability`, `prop1_pde_solvability_integral`, `prop1_bounded_zeta_from` | `PDESolvability.lean` |
| Condition 1 (`cond:1`) | `IsDiffeoOutput`, `isDiffeoOutput_expDecayOutput` | `LeftInvertibility.lean` |
| Proposition 2 (`prop:2`, Eq. (12)) | `prop2_peboTransform_injective`, `prop2_realPeboTransform_injective` | `LeftInvertibility.lean` |
| Case-1 $C^1$-$H$ variational counterexamples | `prop3_peboTransform_injectiveImmersion_local_C1_counterexample`, `prop4_step1_variational_immersion_C1_counterexample` | `ImmersionCounterexample.lean` |
| Proposition 3 (`prop:global_id`, Eqs. (16)–(17), App. A) | `prop3_global_identifiability`, `peboCost_unique_minimizer_of_open_from` | `GlobalIdentifiability.lean`, `ObservabilityMap.lean` |
| Remark R5 (`subsec42`, Section 4.2) | `remark_omega_unconstrained_identifiability`, `remark_omega_unconstrained_cost_minimizer` | `GlobalIdentifiability.lean` |
| Assumption 4 (`assm:4`, Eq. (19)) | `IsInfinitesimallyDistinguishable`, `isInfinitesimallyDistinguishable_iff_variationalOn` | `GramianIdentifiability.lean` |
| Proposition 4 (`prop:id`, Eq. (20)) | `prop4_local_identifiability`, `prop4_local_identifiability_leastSquares`, `pebo_joint_nonvacuity_nonlinear` | `LocalIdentifiability.lean` |
| Section 6 worked example (`sec:6`, Fig. `fig:J`) | `exObsJac_det_eq_zero_iff`, `exObsMap2_injective`, `exPhi_solvesPeboPDE`, `exLeftInverse_isLeftInverseOn`, `ex_single_instant_nonidentifiable_fixed_third` | `Example.lean` |
| Appendix Lemma 1 (`lem:embedding`) | `isCompactInjectiveImmersion_homotopy_stable`, `embedding_homotopy_stable` | `Appendix.lean` |
| Appendix Lemma 2 (`lem:id_interval`) | `IsLocallyIdentifiableAt.mono_interval`, `IsLocallyIdentifiableOnAt.mono_interval`, `IsGloballyIdentifiableAt.mono_interval`, `IsGloballyIdentifiableOnAt.mono_interval` | `Appendix.lean` |
| Appendix Lemma 3 (`lem:3`, Eq. `eq:delta_X`) | `fderiv_flow_isVariationalSolutionOn`, `variational_solutionOn_eqOn_fderiv_flow` | `Appendix.lean` |

## Build & Verification

```bash
lake build
lake exe runLinter --no-build
```
