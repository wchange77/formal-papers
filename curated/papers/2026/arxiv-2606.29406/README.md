# Adaptive AI Delegation under Uncertainty: A Bayesian Governance Policy for Sequential Decision Authority (`arXiv:2606.29406v1`)

## Source & Attribution

- **Title**: *Adaptive AI Delegation under Uncertainty: A Bayesian Governance Policy for Sequential Decision Authority*
- **Author(s)**: Matthew Francis Dixon
- **Copyright**: Copyright © 2026 Matthew Francis Dixon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.29406 (`arXiv:2606.29406v1`); arXiv q-fin.RM (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This directory formalizes the mathematical model, diagnostics, dynamic-programming fixed-point theory, Bayesian filtering sufficiency, monotone comparative statics, appetite parameterization, supplementary proof details, and decision-epoch algorithm of `arXiv:2606.29406v1` (Sections 3–9, Appendix A.1–A.5, and Appendix C Algorithm 1), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Namespace**: Every declaration in `Papers/arxiv_2606_29406/` is placed inside `namespace Papers.arxiv_2606_29406` and re-exported through `Papers/arxiv_2606_29406.lean`.
- **Empirical Sections Outside Theorem Scope**: Sections 10–13 and Appendix B report synthetic governance laboratory simulations, Monte Carlo convergence plots, and historical market-replay benchmark tables validating the theoretical properties empirically rather than stating additional mathematical theorems.

## Module Overview & Source Correspondence

| Module | Paper Sections & References | Principal Declarations (`Papers.arxiv_2606_29406.*`) |
| :--- | :--- | :--- |
| `Papers/arxiv_2606_29406/Defs.lean` | Sections 3, 5, 6, 9 — Eqs. (1)–(4), (8)–(9), (12) | `AIOutput`, `aiInfer`, `GovernanceState`, `predictiveBelief`, `isProbDist_predictiveBelief`, `bayesUpdate`, `bayesFilterStep`, `isProbDist_bayesFilterStep`, `bayesUpdate_eq_pmf_cond`, `GovernanceAppetite`, `governanceUtility`, `governanceUtility_maximizes_constrained_return`, `discountedGovernanceObjective` |
| `Papers/arxiv_2606_29406/Defs.lean` | Section 8 — Proposition 1; Appendix A.4 | `executedRecommendation`, `executedRecommendation_eq_shrinkage`, `executedRecommendation_of_alpha_eq_zero`, `executedRecommendation_of_alpha_eq_one`, `executedRecommendation_mem_of_convex`, `reference_consistency_and_admissibility` |
| `Papers/arxiv_2606_29406/BeliefAtRisk.lean` | Section 7 — Eqs. (14)–(15) | `normalizedEntropy`, `normalizedEntropy_mem_Icc`, `normalizedEntropy_eq_zero_iff`, `normalizedEntropy_eq_one_iff`, `beliefInstability`, `ofReal_beliefInstability_eq_klDiv`, `beliefInstability_eq_zero_iff`, `expectedConsequence`, `beliefAtRisk`, `beliefAtRisk_nonneg`, `beliefAtRisk_single`, `barFormula_mono`, `measurable_beliefAtRisk`, `exists_fin_two_strict_beliefAtRisk_perturbation` |
| `Papers/arxiv_2606_29406/BellmanExistence.lean` | Section 6.4 — Eq. (13); Section 8 — Assumption 1; Appendix C Algorithm 1 | `GovernancePrimitives`, `optimalActionFinset`, `optimalWeightFinset`, `governanceActionVal`, `governanceBellmanOp`, `governanceOptimalActions`, `governanceOptimalWeights`, `AlgorithmStepRecord`, `governanceDecisionEpoch`, `governanceDecisionEpoch_invariants` |
| `Papers/arxiv_2606_29406/BellmanExistence.lean` | Section 8 — Theorem 1; Appendix A.2 | `norm_governanceBellmanOp_sub_le`, `contractingWith_governanceBellmanOp`, `governanceValueStar`, `governanceValueStar_unique`, `governanceValueStar_unique_bounded_measurable`, `optimalGovernancePolicy`, `existence_and_uniqueness_of_governance_value`, `existence_of_optimal_measurable_governance_policy` |
| `Papers/arxiv_2606_29406/BayesianSufficiency.lean` | Section 8 — Theorem 2; Appendix A.1 | `bayesian_sufficiency_latent_finite`, `bayesian_sufficiency_latent_kernel`, `predictiveLatentKernel`, `isMarkovKernel_predictiveLatentKernel`, `inducedGovernanceKernel`, `isMarkovKernel_inducedGovernanceKernel`, `integral_inducedGovernanceKernel`, `recursiveGovernanceUpdate`, `measurable_uncurry_recursiveGovernanceUpdate`, `bayesian_sufficiency_for_governance`, `bayesian_sufficiency_for_recursiveGovernanceUpdate`, `exists_nondegenerate_bayesian_sufficiency_model` |
| `Papers/arxiv_2606_29406/ComparativeStatics.lean` | Section 8 — Theorems 3–5; Section 9; Appendix A.3 & A.5 | `barPenaltyDiff_eq`, `hasDecreasingDifferencesOn_barPenalty`, `bar_monotonicity`, `bar_monotonicity_optimalGovernancePolicy`, `bar_monotonicity_of_direct_penalty`, `governanceUtility_withConfidence_eq`, `reported_confidence_robustness`, `reported_confidence_robustness_star`, `GovernanceState.withEvidence`, `governanceUtility_crossDiff_indep_of_intCost`, `adaptive_delegation_bellman`, `adaptive_delegation_of_hasIncreasingDifferencesOn`, `adaptive_delegation_under_improving_evidence`, `appetite_calibration_lambdaBaR_monotonicity`, `appetite_calibration_lambdaBaR_optimalGovernancePolicy`, `exists_nondegenerate_adaptive_governance_pomdp` |

## Shared Upstream Foundations Added in `PaperLib`

Two reusable, paper-independent library modules support this formalization under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `PaperLib.Optimization.ComparativeStatics.StrongSetOrder`: Veinott's strong set order (`Optimization.StrongSetLE`), finite/set maximizer and minimizer correspondences (`Optimization.argmaxSet`, `Optimization.argmaxFinset`), and Topkis's correspondence monotonicity theorems under weak and strict increasing/decreasing differences.
- `PaperLib.Probability.Decision.MarkovDecisionProcess.MeasurableBellman`: discounted optimal and policy-evaluation Bellman operators on general measurable state spaces (`MeasureTheory.BoundedBorelMap S ℝ`) with finite action sets, supremum-norm contraction, unique fixed points, and measurable conservative greedy policy selection (`ProbabilityTheory.kernelGreedyPolicy`).

## Formalization Notes

Paper: Matthew Francis Dixon, *"Adaptive AI Delegation under Uncertainty: A Bayesian Governance Policy for Sequential Decision Authority"*, `arXiv:2606.29406v1` (2026).

- All formal statements (Theorems 1–5 and Proposition 1), supporting primitives (Assumption 1, Belief-at-Risk diagnostics, appetite calibration, and Appendix C Algorithm 1), and non-degenerate finite-state witnesses are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Standard mathematical regularity side-conditions left implicit in the prose are stated explicitly in the Lean signatures: `2 ≤ Fintype.card X` for the `\log K` denominator in normalized entropy (Eq. (14)), support domination (`bPrev i = 0 → b i = 0`) for finite discrete Kullback–Leibler divergence in `beliefInstability`, and positive marginal likelihood (`0 < bayesNorm`) for the Bayes update (Eq. (9)), with a measurable predictive-belief fallback in `recursiveGovernanceUpdate`.
