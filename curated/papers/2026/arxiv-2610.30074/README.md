# Parallel AI Agent Collaboration as Graph-Structured Distributed Block Optimization

Formalization in Lean 4 of the mathematical definitions, assumptions, theorems, proposition, corollary, algorithm, proofs, and analytical examples from `arXiv:2610.30074v1`, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `Mathlib` and `PaperLib.Combinatorics.FractionalColoring.{Basic,Duality}`.

## Source & Attribution

- **Title**: *Parallel AI Agent Collaboration as Graph-Structured Distributed Block Optimization*
- **Author(s)**: Hanmin Li, Yury Demidovich, Peter Richtárik
- **Copyright**: Copyright © 2026 Hanmin Li, Yury Demidovich, Peter Richtárik
- **Source**: https://arxiv.org/abs/2610.30074 (`arXiv:2610.30074v1`); arXiv cs.MA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

Every mathematical definition, assumption, theorem, corollary, proposition, algorithm, and analytical example in Sections 2–5 and Appendices F–G of `arXiv:2610.30074v1` is formalized and proved without `sorry` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). Section 6 and Appendices A–E contain empirical LLM code-repair benchmarks, road-network/timetabling/CVRP computational studies, and simulation tables rather than mathematical theorems. No source discrepancies were found (`## Formalization Notes`).

## Module Map

| Module | Contents |
|:--- |:--- |
| [`Papers/arxiv-2610.30074.lean`](Papers/arxiv_2610_30074/) | Root export module importing all submodules |
| [`Defs.lean`](Papers/arxiv_2610_30074/Defs.lean) | Global gap, block improvement, `FactorDecomposition`, dependency graph, matchings, `singletonGain`, `applyProposals`, `indepSetScore`, `interactionSurplus` |
| [`Integration.lean`](Papers/arxiv_2610_30074/Integration.lean) | Singleton filtering, exact additivity on independent sets, Theorem 1 (`fractionalMerge_bound`), Corollary 3 (`ordinaryColor_bound`), separable case, Proposition 4 (`optimistic_gain_bound`), Algorithm 1 (`optimisticRound`) |
| [`Tightness.lean`](Papers/arxiv_2610_30074/Tightness.lean) | Worst-case quadratic objective, LP-duality tightness with nonnegative and strictly positive gains (Theorem 2), complete-graph interference family |
| [`Convergence.lean`](Papers/arxiv_2610_30074/Convergence.lean) | Assignment coverage, contraction factor, Assumptions 2–3 (`CondLocalImprove`, `BlockErrorBound`), conditional-expectation proof and Theorem 5 (`geometricConvergence_*`) |
| [`Allocation.lean`](Papers/arxiv_2610_30074/Allocation.lean) | Assignment optimization LP (`IsAssignmentLPFeasible`, `exists_assignmentLP_maximizer`), optimistic cost/duration, round horizon `roundHorizon`, time/token resource bounds |
| [`Examples.lean`](Papers/arxiv_2610_30074/Examples.lean) | Running example (`runningObj`), trap example (`trapObj`), complete-graph optimistic fallback, $C_5$ optimal retention (`2/5`), synthetic six-block survival formulas |
| [`JointWitness.lean`](Papers/arxiv_2610_30074/JointWitness.lean) | Joint non-vacuity witnesses (`geometricConvergence_safe_jointWitness`, `geometricConvergence_optimistic_jointWitness`) on an infinite i.i.d. Bernoulli(1/2) product space |

## Statement Mapping

| Paper Reference | Formalized Declarations |
|:--- |:--- |
| Section 2, eq. (1) | `optVal`, `objGap`, `blockMin`, `blockImprove` |
| Assumption 1 (`ass:structure`), eq. (2) | `FactorDecomposition`, `FactorDecomposition.inducedGraph`, `FactorDecomposition.IsDependencyCertificate` |
| Section 2, eq. (3), `fig:collaboration`, `fig:teaser` | `runningObj`, `runningDecomp`, `runningDecomp_inducedGraph_eq`, `runningColoring`, `runningObj_safeCandidate_eq`, `runningObj_interactionSurplus` |
| Section 2, eq. (4) | `IsMatching`, `Matching`, `filterProposal`, `filterProposals`, `singletonGain`, `singletonGain_filterProposal_nonneg` |
| Section 3, eqs. (5)–(7), (12) | `SimpleGraph.IsFractionalColoring`, `SimpleGraph.fractionalChromaticNumber`, `indepSetScore`, `safeIndepSet`, `safeCandidate`, `interactionSurplus` |
| Theorem 1 (`thm:fractional-merge`), eqs. (8)–(9) | `sub_applyProposals_eq_totalSingletonGain_of_indep`, `fractionalMerge_bound`, `exists_optimal_fractionalMerge_bound` |
| Theorem 2 (`thm:tight`), eq. (10) | `tightObj`, `tightFactorDecomp`, `tightness_instance`, `tightness_no_better_fraction`, `tightness_positive_instance`, `tightness_strictly_positive_gains` |
| Corollary 3 (`cor:kappa`), eq. (11) | `integralColoring_merge_bound`, `ordinaryColor_bound`, `separable_merge_eq` |
| Proposition 4 (`prop:optimistic`), eqs. (13)–(14) | `fullUnionCandidate`, `optimisticCandidate`, `optimisticUnionGain`, `optimistic_gain_eq_max`, `optimistic_gain_eq_max_withBot`, `optimistic_gain_bound` |
| Algorithm 1 (`alg:round`) | `optimisticRound`, `optimisticRound_bound`, `optimisticRound_le_base` |
| Assumption 2 (`ass:oracle`), eq. (15) | `CondLocalImprove` |
| Assumption 3 (`ass:error`), eqs. (16)–(17) | `BlockErrorBound`, `trapObj`, `trapObj_no_blockErrorBound` |
| Section 4, eqs. (18)–(20) | `CondAssignDist`, `marginalAssignProb`, `blockCoverage`, `minCoverage`, `contractionFactor`, `contractionFactor_eq_div_fractionalChromaticNumber` |
| Theorem 5 (`thm:rate`), eq. (21) & Appendix G (`app:proofs`, eqs. (31)–(34)) | `expected_local_progress`, `condExp_objGap_succ_le`, `integral_objGap_succ_le`, `integral_objGap_le_pow`, `geometricConvergence_safe`, `geometricConvergence_optimistic`, `geometricConvergence_optimisticRound`, `geometricConvergence_safe_of_optimal`, `geometricConvergence_optimistic_of_optimal`, `geometricConvergence_coloring` |
| Section 5, eqs. (22)–(26) | `IsAssignmentLPFeasible`, `assignmentSimplex`, `isCompact_assignmentSimplex`, `exists_assignmentLP_maximizer`, `optimisticDuration`, `optimisticCost`, `expectedRoundCost`, `roundHorizon`, `roundHorizon_exp_le`, `expected_objGap_le_eps_at_roundHorizon_safe`, `expected_objGap_le_eps_at_roundHorizon_optimistic`, `expected_objGap_le_eps_at_roundHorizon_optimisticRound`, `totalTime_le_mul_roundHorizon`, `totalExpectedCost_le_mul_roundHorizon` |
| Appendix F (`app:synthetic`), eqs. (27)–(30) | `syntheticRateMatrix`, `syntheticEta`, `syntheticDurationCol`, `syntheticObj`, `block_survival_pow_eq`, `synthetic_mean_loss_eq`, `max_one_sub_blockCoverage_pow_eq`, `worst_block_round_horizon_le`, `cliqueObj`, `cliqueObj_subset_gain`, `cliqueObj_subset_gain_le_one`, `cliqueObj_full_union_gain`, `cliqueObj_safeCandidate_gain`, `cliqueObj_optimisticCandidate_eq_safeCandidate`, `cycleFive_optimal_fractionalMerge_bound` |
