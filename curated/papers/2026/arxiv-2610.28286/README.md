# Local Work, Global Progress: A Convergence Theory of AI Agent Collaboration (`arXiv:2610.28286v1`)

Lean 4 (`v4.36.0`) formalization of the optimization theory, convergence analysis, correction learning, calibration certificates, worked examples, multi-robot grid routing model/audits, and synthetic `6 × 8` path benchmark of:

> Ivan Ilin and Peter Richtárik, *"Local Work, Global Progress: A Convergence Theory of AI Agent Collaboration"*, `arXiv:2610.28286v1` (2026).

## Source & Attribution

- **Title**: *Local Work, Global Progress: A Convergence Theory of AI Agent Collaboration*
- **Author(s)**: Ivan Ilin, Peter Richtárik
- **Copyright**: Copyright © 2026 Ivan Ilin, Peter Richtárik (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.28286 (`arXiv:2610.28286v1`); arXiv cs.MA (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Empirical Evaluations

- **Formalized in Lean 4**: Every theorem in `Papers.arxiv_2610_28286` and its supporting library prerequisite [`PaperLib.Combinatorics.SimpleGraph.GreedyWeightedIndep`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/GreedyWeightedIndep.lean) is proved strictly under standard Lean axioms with zero `sorry`s. This covers all mathematical models, assumptions, lemmas, propositions, theorems, corollaries, algebraic/geometric examples (`eq:obstacle`, `eq:worked-task`, `fig:protocol`, `sec:obstacle`), the `16 × 16` grid multi-robot routing loss/audit identities (`eq:routing-objective`, `eq:routing-audit-error`, `86400` uniform bound), exact Map 1 (`F* = 144`, `init = 1476`), Map 2 (`F* = 147`, `init = 1479`), and two-floor (`F* = 291`, `init = 2955`) lower bounds and optimal witnesses, the `F* + 100` safety certificate, the CBS/DP block relaxation certificates, the active-color (`min {κ, |I^k|}`), effective-color (`κ_k`), and realized-color (`κ^*_k`) recorded-run envelopes (`dev:prop:recorded`), the SQLite separable surrogate structure (`κ = 1`, `μ = 1`, zero correction) and dataset arithmetic (`4.927M` edges, mean fan-out `401`), and the full `6 × 8` binary path synthetic benchmark (`F* = 17/5`, `Δ₀ = ∑ a_{bj}`, `κ = 2`, diagonal-dominance `muDom`, feature separability, bias invariance, stopping certificate, and expected-gap/horizon bounds).
- **Empirical & experimental studies (outside formal deduction)**: Experimental evaluations with `GPT-OSS-120B` LLM teams (`sec:main-routing`, `appendices/routing-development.tex`, `appendices/routing-results.tex`), empirical SQLite query execution timings (`sec:main-sqlite`, `appendices/sqlite-feedback.tex`), 2,000-trial Monte Carlo synthetic trajectories (`sec:main-synthetic`, `appendices/synthetic-correction.tex`), permutation tests, and prompt-design ablations report measured LLM/hardware data rather than mathematical theorems. As noted in `sec:conclusions` of the paper, `CondLocalContraction` is measured empirically on visited LLM histories rather than certified uniformly for `GPT-OSS-120B`, and six final recorded states near the optimum in the routing campaign are single-block traps.

## Module Architecture

| Module | Contents | Source Sections |
| :--- | :--- | :--- |
| [`PaperLib/Combinatorics/SimpleGraph/GreedyWeightedIndep.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/Combinatorics/SimpleGraph/GreedyWeightedIndep.lean) | Sakai–Togasaki–Yamazaki GWMIN greedy weighted independent set theorem on finite simple graphs | `app:routing-merge-theory` |
| [`Papers/arxiv_2610_28286.lean`](Papers/arxiv_2610_28286/) | Top-level umbrella re-exporting all paper modules | All |
| [`Model.lean`](Papers/arxiv_2610_28286/Model.lean) | Product block updates, `globalMin`, `gap`, `condChange`, `exactCorrection`, `surrogateChange`, `bestBlockDecrease`, `verifiedGain`, `IsAnchored`, `IsFactorDecomp`, `depGraph`, `bestColorMerge`, `bestCombinationMerge`, `greedyCombinationMerge` | `sec:main-setup` |
| [`Convergence.lean`](Papers/arxiv_2610_28286/Convergence.lean) | `TwoPointAccuracy`, `CondLocalContraction`, `BlockErrorBound`, Lemma 1 (`lem:local`), Theorem 2 (`thm:rate`), Corollary 3 (`cor:realized-rate`), Proposition 5 (`prop:geometry`), Proposition 6 (`dev:prop:recorded`), relative-error geometric decay | `sec:main-convergence`, `sec:main-combination`, `app:development` |
| [`PairwiseConflicts.lean`](Papers/arxiv_2610_28286/PairwiseConflicts.lean) | `realizedColors` (`κ^*_k`), `pairwiseInteraction` (`ξ_{bb'}`), `eq:pairwise-expansion`, `conflictGraph`, `effectiveColors` (`κ_k`), Proposition 4 (`prop:realized-conflicts`), `greedyConflictMerge`, `bestOfGreedyAndColorMerge`, trap invariance | `sec:main-combination`, `app:routing-merge-theory` |
| [`HorizonCost.lean`](Papers/arxiv_2610_28286/HorizonCost.lean) | Sufficient epoch count `suffEpochs` (`dev:eq:time`), completion-cost bound, Proposition 7 (`prop:horizon`) on existence/uniqueness/unimodality of `H_*` and `H_* < √(2C/(cλ))` | `sec:main-cost`, `sec:horizon` |
| [`CorrectionLearning.lean`](Papers/arxiv_2610_28286/CorrectionLearning.lean) | `StaticResidual`, Kaczmarz calibration updates (`dev:eq:project`), Pythagorean projection identity, `learnedCorrection`, `ExcitingCalibration`, Lemma 8 (`lem:learning`), Theorem 9 (`dev:thm:joint`), Proposition 10 (`prop:reuse`), unstructured-objective lower bound | `sec:main-learning`, `sec:learn`, `dev:sec:structure` |
| [`BinaryCertificate.lean`](Papers/arxiv_2610_28286/BinaryCertificate.lean) | `BinaryCoordModel`, 1-bit probes (`bitProbe_exact`), single-unknown reuse, `blockRadius` / `totalRadius`, Proposition 11 (`prop:radius`), Corollary 12 (`cor:observable`), acquisition-cost bound (`dev:eq:learncost`) | `sec:certificate` |
| [`WorkedExamplesAndSQLite.lean`](Papers/arxiv_2610_28286/WorkedExamplesAndSQLite.lean) | Worked examples (`mismatchObj`, `workedTaskF`, `protocolObj`, `clashObj`, `trapObj`), joint non-vacuity witnesses for `thm:rate`, `dev:thm:joint`, and `cor:observable`, and `sqliteSurrogate` | `sec:obstacle`, `sec:main-coloring`, `fig:protocol`, `app:development`, `sec:main-sqlite`, `appendices/sqlite-feedback.tex` |
| [`RoutingModel.lean`](Papers/arxiv_2610_28286/RoutingModel.lean) | `16 × 16` grid kinematics, BFS shortest distance, `deliveryCost`, `pairConflicts` (`≤ 48`), inline 2-robot collision example (`104` vs. `5`), `routingLoss`, `routingLocal`, `routingImplCorrection`, `routing_audit_error_eq`, `86400` uniform bound, `3`-color pairwise factor structure | `sec:main-routing`, `appendices/routing-task.tex`, `appendices/routing-results.tex` |
| [`RoutingInstancesAndAudit.lean`](Papers/arxiv_2610_28286/RoutingInstancesAndAudit.lean) | Map 1 (`F* = 144`, `1476`), Map 2 (`F* = 147`, `1479`), two-floor (`F* = 291`, `2955`) bounds and optimal routes, `F* + 100` safety threshold, CBS/DP block audit sandwich, `activeColorDivisor` (`min {κ, |I^k|}`), singleton `realizedColors` identity, recorded trajectory envelopes, parallel vs. sequential timing | `sec:main-routing`, `appendices/routing-references.tex`, `appendices/routing-results.tex` |
| [`SyntheticTask.lean`](Papers/arxiv_2610_28286/SyntheticTask.lean) | `6 × 8` path binary problem (`F* = 17/5`, `Δ₀ = ∑ a_{bj}`, `κ = 2`), coordinate solver (`ρ_b = π_b / 8`), diagonal dominance (`muDom`), `8 × 2⁶` feature separability, bias invariance, stopping certificate (`eq:synthetic-stop`), and instantiations `synth_exact_rate`, `synth_observable_joint_rate`, `synth_expected_learn_cost_le`, `synth_suffEpochs_bound` | `sec:main-synthetic`, `tab:synthetic-task`, `app:synthetic-correction` |

## Key Formalized Results

| Source Label | Primary Lean Declaration(s) (`Papers.arxiv_2610_28286.*`) |
| :--- | :--- |
| `eq:additive` (Independent-subset additivity) | `sum_condChange_subset_of_indep` |
| `alg:protocol`, `eq:merge` (Best-color merge) | `bestColorMerge_gain_eq`, `bestColorMerge_gain_ge_avg`, `bestColorMerge_loss_le` |
| `lem:local` (Correction error & local gain) | `condExp_verifiedGain_ge`, `condExp_gap_step_le_of_merge_bound` |
| `thm:rate` (Expected-gap convergence) | `expected_gap_rate`, `expected_gap_rate_exact`, `expected_gap_rate_relative` |
| `alg:best-combination`, `cor:realized-rate` | `bestCombinationMerge_gain_ge_avg`, `greedyCombinationMerge_gain_ge_avg`, `expected_gap_rate_realizedColors` |
| `eq:pairwise-expansion` (Pairwise expansion) | `sum_condChange_add_pairwiseInteraction`, `sum_condChange_add_half_sum_pairwiseInteraction` |
| `prop:realized-conflicts` (Effective colors `κ_k`) | `merge_gain_ge_of_conflictFree`, `bestCombinationMerge_gain_ge_effective`, `realizedColors_bestCombinationMerge_le_effectiveColors` |
| `app:routing-merge-theory` (Greedy conflict merge & traps) | `greedyConflictMerge_gain_ge`, `greedyConflictMerge_gain_ge_of_maxDegree_le`, `expected_gap_rate_greedyConflict`, `trap_invariance_under_merge` |
| `prop:geometry` (Block error bound & stopping) | `blockErrorBound_exists_iff`, `gap_le_stop_exact`, `gap_le_stop_inexact`, `gap_le_stop_inexact_of_minimizer` |
| `dev:prop:recorded` (Recorded-trajectory envelope) | `recorded_step_bound`, `recorded_step_bound_bestColorMerge`, `recorded_envelope_le`, `recorded_max_block_rate` |
| `prop:horizon` (Optimal synchronization horizon) | `existsUnique_stationary_horizon`, `relaxedCost_min_at_stationary`, `integer_horizon_minimizer_of_pos`, `stationary_horizon_lt_sqrt`, `suffEpochs_cost_bound` |
| `lem:learning`, `dev:thm:joint`, `prop:reuse` (Kaczmarz learning) | `kaczmarzUpdate_norm_sq_eq`, `condExp_paramError_sq_le`, `joint_potential_rate`, `reuse_norm_le`, `joint_potential_rate_reuse` |
| `dev:sec:structure` (Unstructured lower bound) | `unstructured_indistinguishable_error` |
| `prop:radius`, `cor:observable` (Binary coordinate certificates) | `bitProbe_exact`, `condExp_totalRadius_le`, `observable_joint_rate`, `expected_learn_cost_le` |
| `sec:main-routing`, `app:routing-task`, `appendices/routing-results.tex` | `inline_collision_example`, `routing_audit_error_eq`, `routing_uniform_error_bound_86400`, `isFactorDecomp_routingLoss`, `map1_opt_attained`, `map2_opt_attained`, `safe_of_loss_lt_opt_add_100`, `routing_soft_opt_cert`, `routing_dp_sandwich`, `twoFloor_bounds_and_optimum`, `activeColorDivisor`, `merge_gain_ge_div_activeColorDivisor`, `recorded_step_bound_activeColorDivisor`, `twoFloor_perFloor_divisor_step_bound`, `meanEnvelope_le`, `parallel_time_le_sequential` |
| `sec:main-sqlite`, `sec:main-synthetic` | `sqliteSurrogate`, `blockErrorBound_sqliteSurrogate_one`, `sqlite_dataset_constants`, `globalMin_synthGlobalLoss_eq`, `coordFlipStep_bias_invariant`, `synth_exact_rate`, `synth_observable_joint_rate`, `synth_suffEpochs_bound` |

## Formalization Notes

None.
