# Formalization of *Optimal Depth of Neural Networks* (`arXiv:2506.16862v1`)

## Formalization Notes

None.

All compiled mathematical definitions, propositions, theorems, remarks, and proofs in Qian Qi, *"Optimal Depth of Neural Networks"* (`arXiv:2506.16862v1`, `neurips_2025.tex`) were formalized faithfully without formalization notes.

## Source & Attribution

- **Title**: *Optimal Depth of Neural Networks*
- **Author(s)**: Qian Qi
- **Copyright**: Copyright © 2025 Qian Qi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.16862 (`arXiv:2506.16862v1`); arXiv cs.LG (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical definitions, propositions, theorems, remarks, and proofs of Qian Qi, *"Optimal Depth of Neural Networks"* (`arXiv:2506.16862v1`, compiled from `neurips_2025.tex`) in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All theoretical sections of the paper are covered:

- **ResNet optimal stopping formulation (Sections 2–3, Appendix A.1)**: Layer-by-layer hidden-state dynamics $\mathbf{h}_{l+1} = \mathbf{h}_l + f_l(\mathbf{h}_l)$, natural filtration $\mathcal{F}_l = \sigma(\mathbf{h}_0, \dots, \mathbf{h}_l)$, finite-horizon stopping times, net reward $Y_l = g(\mathbf{h}_l) - c \cdot l$, Snell envelope backward induction, optimality of $\tau^* = \min \{l \le L \mid U_l = Y_l\}$, and the Markov property $P(\mathbf{h}_{l+1} \in A \mid \mathcal{F}_l) = P(\mathbf{h}_{l+1} \in A \mid \sigma(\mathbf{h}_l))$.
- **Finite-horizon policy structure & negative expected utility drift (Section 4.1, Appendix A.2)**: Technical regularity assumptions A1 (bounded utility) and A2 (compact state trajectories with Lipschitz utility), deterministic backward dynamic programming value function $v_l(\mathbf{h}_l)$, state-dependent optimal stopping rule characterization, and negative expected utility drift $\mathbb{E}[g(\mathbf{h}_{l+1}) - g(\mathbf{h}_l)] < c$ when $\mathbb{E}[\|f_l(\mathbf{h}_l)\|] \le \delta$ and $c > K_g \delta$.
- **Infinite-horizon finiteness of expected optimal depth (Section 4.2, Appendix A.3)**: Infinite-horizon stopping times, Bochner and Lebesgue expected value decompositions $V = \mathbb{E}[g(\mathbf{h}_{\tau^*})] - c\,\mathbb{E}[\tau^*]$, constructive infinite-horizon optimal stopping time, and finiteness $\mathbb{E}[\tau^*] \le (g_{\max} - \mathbb{E}[g(\mathbf{h}_{L_0})]) / c + L_0 < \infty$.
- **Depth regularization objective & utility instantiations (Sections 5, 6, 9.2.1)**: Depth regularizer $\mathcal{L}_{\mathrm{depth}} = \sum_{l=0}^{L-1} w_l \mathbb{E}[\|f_l(\mathbf{h}_l)\|^2]$, Jensen bound $(\mathbb{E}[\|f_l(\mathbf{h}_l)\|])^2 \le \mathbb{E}[\|f_l(\mathbf{h}_l)\|^2]$, polynomial and quadratic weight schedules, softmax prediction-confidence utility, negative cross-entropy classification utility, mutual-information utility $I(\mathbf{h}_l; Y)$, and the ASTI training objective.
- **Continuous-depth limit & Hamilton–Jacobi–Bellman variational inequality (Section 7)**: ODE flow limit $d\mathbf{h}(t)/dt = f(\mathbf{h}(t), t)$, continuation region $\mathcal{C}$, stopping region $\mathcal{S}$, free boundary $\partial\mathcal{C}$, dynamic programming principle, and both classical and Crandall–Lions viscosity formulations of $\max(\partial_t V + \nabla_{\mathbf{h}} V \cdot f - c,\, g(\mathbf{h}) - V(\mathbf{h}, t)) = 0$.
- **Transformer generalization & Adaptive Stopping-Time Inference (Sections 8–9)**: Extension to matrix token states $\mathbf{h}_l \in \mathbb{R}^{N \times d}$ with Frobenius-norm regularizer $\mathcal{L}_{\mathrm{depth}}^{\mathrm{Trans}}$, one-step lookahead rule $g(\mathbf{h}_{l+1}) - g(\mathbf{h}_l) \le c$, and look-then-leap ASTI stopping time $\tau_{\mathrm{ASTI}}$ with filtration admissibility and cost monotonicity.

Section 10 reports empirical ImageNet / ResNet-50 simulation curves and benchmark measurements, which are experimental evaluations rather than mathematical theorems and are not formalized.

## Module Map

All declarations live inside `namespace Papers.arxiv_2506_16862` and are re-exported by [`Papers/arxiv_2506_16862.lean`](Papers/arxiv_2506_16862/):

- [`Papers/arxiv_2506_16862/ResNetProcess.lean`](Papers/arxiv_2506_16862/ResNetProcess.lean): ResNet trajectories (`resnetState`), natural filtration (`resnetFiltration`), stopping times (`IsFiniteStoppingTime`), reward process (`rewardProcess`), Assumptions A1–A2 (`IsBoundedUtility`, `HasCompactLipschitzTrajectory`), Snell envelope (`resnetSnellEnvelope`, `resnetOptimalStoppingTime`), and Markov property (`markov_property_resnet`).
- [`Papers/arxiv_2506_16862/FiniteHorizonPolicy.lean`](Papers/arxiv_2506_16862/FiniteHorizonPolicy.lean): Deterministic backward DP value function (`deterministicValueFn`), optimal policy structure (`optimal_stopping_rule_structure`), and negative expected utility drift (`expected_utility_drift_le_mul_residual_norm`, `negative_expected_utility_drift`).
- [`Papers/arxiv_2506_16862/InfiniteHorizon.lean`](Papers/arxiv_2506_16862/InfiniteHorizon.lean): Infinite-horizon stopping times (`IsInfiniteStoppingTime`), value decomposition (`expectedReward_eq_expectedUtility_sub_cost_mul_expectedDepth`), constructive infinite-horizon optimal stopping time (`infiniteResnetOptimalStoppingTime`), and expected depth finiteness (`finiteness_of_expected_optimal_depth`).
- [`Papers/arxiv_2506_16862/TrainingAndUtility.lean`](Papers/arxiv_2506_16862/TrainingAndUtility.lean): Depth regularizer (`depthRegularizationLoss`, `totalTrainingObjective`), Jensen inequality (`sq_expected_norm_residual_le_expected_sq`), weight schedules (`polyDepthWeight`, `quadDepthWeight`), concrete utilities (`confidenceUtility`, `clfUtility`, `infoUtility`), and ASTI training loss (`expectedAstiLoss`).
- [`Papers/arxiv_2506_16862/ContinuousDepthHJB.lean`](Papers/arxiv_2506_16862/ContinuousDepthHJB.lean): Continuous-depth ODE flow (`IsODEFlowOn`), value function (`contValueFn`), region partition (`continuationRegion`, `stoppingRegion`, `freeBoundary`), dynamic programming (`contValueFn_dpp`), classical HJB variational inequality (`hjb_variational_inequality_classical`), and viscosity HJB solutions (`hjb_viscosity_subsolution`, `hjb_viscosity_supersolution`).
- [`Papers/arxiv_2506_16862/TransformerAndASTI.lean`](Papers/arxiv_2506_16862/TransformerAndASTI.lean): Transformer token dynamics (`transformerState`), Frobenius depth regularizer (`transformerDepthRegularizationLoss`), one-step lookahead rule (`oneStepLookahead_stop_iff`), and ASTI look-then-leap inference (`astiStoppingTime`, `isFiniteStoppingTime_astiStoppingTime`, `astiPredict`).

## Source Correspondence

| Source Reference (`neurips_2025.tex`) | Lean Declaration(s) |
|:--- |:--- |
| Section 2.1, Eq. (1) | `resnetState`, `measurable_resnetState` |
| Section 2.2, Definition 2.1 | `IsFiniteStoppingTime`, `isFiniteStoppingTime_iff_isAdmissibleStoppingTime` |
| Section 2.2, Definition 2.2 (Eqs. (3)–(4)) & Proposition 2.3 (Eq. (5)) | `resnetSnellEnvelope`, `resnetOptimalStoppingTime`, `isGreatest_expectedReward_isFiniteStoppingTime` |
| Section 3.2 & Appendix A.1, Proposition 3.1 & Proposition A.1 | `resnetFiltration`, `markov_property_resnet`, `markov_property_resnet_eq_indicator` |
| Section 3.3, Eq. (6) | `rewardProcess`, `stronglyAdapted_rewardProcess` |
| Section 4.1, Assumptions A1–A2 | `IsBoundedUtility`, `HasCompactLipschitzTrajectory` |
| Section 4.1, Proposition 4.2 (Eqs. (7)–(8)) | `deterministicValueFn`, `resnetSnellEnvelope_ae_eq_deterministicValueFn`, `optimal_stopping_rule_structure` |
| Section 4.1 & Appendix A.2, Proposition 4.3 (Eq. (9)) & Proposition A.2 | `expected_utility_drift_le_mul_residual_norm`, `negative_expected_utility_drift` |
| Section 4.2 & Appendix A.3, Theorem 4.4 (Eq. (10)) & Theorem A.3 | `IsInfiniteStoppingTime`, `expectedReward_eq_expectedUtility_sub_cost_mul_expectedDepth`, `infiniteResnetOptimalStoppingTime`, `finiteness_of_expected_optimal_depth` |
| Section 5, Eqs. (11)–(12) | `depthRegularizationLoss`, `totalTrainingObjective`, `sq_expected_norm_residual_le_expected_sq`, `polyDepthWeight`, `quadDepthWeight` |
| Section 6 | `clfUtility`, `infoUtility`, `confidenceUtility`, `expected_utility_drift_le_of_depthRegularizationLoss` |
| Section 7, Eq. (13); Remark 7.1, Eqs. (14)–(15) | `IsODEFlowOn`, `contValueFn`, `continuationRegion`, `stoppingRegion`, `freeBoundary`, `hjb_variational_inequality_classical`, `hjb_viscosity_subsolution`, `hjb_viscosity_supersolution` |
| Section 8, Eq. (16) | `transformerState`, `markov_property_transformer`, `transformerDepthRegularizationLoss`, `finiteness_of_expected_optimal_depth_transformer` |
| Section 9, Eq. (17), Remark 9.1 & Eq. (18) | `oneStepLookahead_stop_iff`, `expectedAstiLoss`, `astiStoppingTime`, `isFiniteStoppingTime_astiStoppingTime`, `astiStoppingTime_anti_cost`, `astiPredict` |
