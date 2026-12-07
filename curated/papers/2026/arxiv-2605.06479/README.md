# Risk-Controlled Post-Processing of Decision Policies (`arXiv:2605.06479v1`)

Lean 4 formalization of the mathematical theory in Sunay Joshi, Tao Wang, Hamed Hassani, and Edgar
Dobriban, *"Risk-Controlled Post-Processing of Decision Policies"* (`arXiv:2605.06479v1`).

## Source & Attribution

- **Title**: *Risk-Controlled Post-Processing of Decision Policies*
- **Author(s)**: Sunay Joshi, Tao Wang, Hamed Hassani, Edgar Dobriban
- **Copyright**: Copyright © 2026 Sunay Joshi, Tao Wang, Hamed Hassani, Edgar Dobriban (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.06479 (`arXiv:2605.06479v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

None.

## Scope & Formalized Results

Empirical experiments, training curves, and benchmark plots (`sec:experiments`, `app:synthetic_exp`,
`app:additional-covid-results`, `app:additional-llm-routing-results`) are empirical evaluations
outside the mathematical theorem inventory, while the prediction-set formulation and COVID-19
radiograph diagnosis loss matrix (`covidLossMatrix`) are formalized in `Examples.lean`.

- **Population Oracle** (`sec:population-oracle`, `app:tau-pop`): `oracleThreshold_spec`
  (`lem:tau-pop`) and `populationOracle_solution` (`thm:zero-one-pop`) establishing the
  four-regime solution under atomlessness of $P_X$.
- **Exact-Safe Conformal Risk Control** (`subsubsec:safe-policy`, `alg:crc-nonmono-conservative`):
  `safe_policy_crc` (`thm:safe-policy-crc`) controlling expected test violation risk at level
  $\varepsilon$ under exchangeability.
- **Non-Monotone Rank Stability & Risk Control** (`subsubsec:crc-nonmono-stability`,
  `app:formal-rank-stability`, `app:low-sum-blocks`, `subsubsec:interior-crossing`,
  `app:concomitants`):
  - `prop_stab_K`, `prop_stab_K_ae_of_iIndepFun` (`prop:stab-K`)
  - `lem_T_perturb` (`lem:T-perturb`)
  - `lem_endpoint_crossing` (`lem:endpoint-crossing`)
  - `lem_block_3` (`lem:block-3`)
  - `cor_low_sum_b` (`cor:low-sum-b`)
  - `lem_Eint_all_high_prob` (`lem:Eint-all-high-prob`)
  - `map_orderStat_concomitants_eq_compProd`, `condDistrib_concomitants_ae`,
    `condDistrib_concomitant_coord_ae` (`lem:concomitants`)
  - `expected_rankInstability_le` (`thm:EK-log`)
  - `expected_violationLoss_le` (`cor:beta-logn-over-n`)
  - `trueSwitchBenefit`, `condExp_driftVar_ae_eq_trueSwitchBenefit`,
    `condExp_driftVar_ae_eq_condExp_trueSwitchBenefit`, `oracle_drift_cond` (Section 4.1 remark)
- **Adaptive Concentration & Near-Optimality** (`subsubsec:conc`, `app:constants`,
  `app:near-optimality-full`):
  - `constC4`, `constC5`, `constC6`, `nearOptEpsN`, `nearOptNuN`, `nearOptEtaN`,
    `nearOptEtaN_le_const` (`app:constants`)
  - `thresholdDisagreement_le_modulus`, `thresholdDisagreement_le_thresholdApproxError`,
    `thresholdApproxError_le_of_bddDensity` (Appendix C.3 threshold-disagreement remark)
  - `populationOptimalValue_eq_of_exactSafe_crossing`
  - `empBaseRate`, `abs_measureReal_Iio_sub_le_kolmogorovSmirnovDist`,
    `measureReal_forall_empIio_sub_le`, `adaptive_concentration_exactSafe`,
    `adaptive_concentration_exactSafe_nat` (`cor:step1-eps1`)
  - `near_optimality_exactSafe`, `near_optimality_exactSafe_asymptotic` (`thm:near-opt`)
  - `near_optimality_exactSafe_short_explicit`, `near_optimality_exactSafe_short`
    (`thm:near-opt-short`)
- **Examples & Intended-Domain Non-Vacuity Witnesses**:
  - `predictionSetLoss`, `predictionSetFallback`, `isExactSafe_predictionSetFallback`,
    `predictionSet_safe_policy_crc` (Section 4.2 remark)
  - `covidLossMatrix`, `isExactSafe_covidTesting_iff`, `not_exists_isExactSafe_covid_of_le_six`,
    `covid_safe_policy_crc` (Section 5.1)
  - `nonvacuity_populationOracle`, `nonvacuity_nonmonotoneRisk`, and `bernoulliProjKernel` /
    `nonvacuity_nearOptimality`

## Module Map

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2605_06479/Defs.lean) | Conditional risk, tie-broken fallback, oracle score, extended threshold $\overline{\mathcal{T}}$, calibration algorithm |
| [RankDefs.lean](Papers/arxiv_2605_06479/RankDefs.lean) | Order-statistic ranks, augmented and leave-one-out partial sums, drift increments, suffix block lengths, disagreement modulus |
| [SafePolicyCRC.lean](Papers/arxiv_2605_06479/SafePolicyCRC.lean) | Unbumped-grid comparison, exchangeability argument, and `safe_policy_crc` |
| [PopulationOracle.lean](Papers/arxiv_2605_06479/PopulationOracle.lean) | Threshold regularity, two-action Lagrangian reduction, and `populationOracle_solution` |
| [RankStability.lean](Papers/arxiv_2605_06479/RankStability.lean) | Rank bridges, `prop_stab_K`, `lem_T_perturb`, `lem_endpoint_crossing`, and `lem_block_3` |
| [LowSumBlocks.lean](Papers/arxiv_2605_06479/LowSumBlocks.lean) | Hoeffding-MGF block tail bound (`cor_low_sum_b`) and interior crossing (`lem_Eint_all_high_prob`) |
| [Concomitants.lean](Papers/arxiv_2605_06479/Concomitants.lean) | Conditional independence and disintegration of concomitants (`lem:concomitants`) |
| [NonmonotoneRisk.lean](Papers/arxiv_2605_06479/NonmonotoneRisk.lean) | Constants, event concentration, `expected_rankInstability_le`, and `expected_violationLoss_le` |
| [Examples.lean](Papers/arxiv_2605_06479/Examples.lean) | Prediction-set and COVID-19 diagnosis examples plus population and rank-stability non-vacuity witnesses |
| [NearOptPopulation.lean](Papers/arxiv_2605_06479/NearOptPopulation.lean) | Constants $C_4, C_5, C_6$, schedules, threshold-disagreement modulus, drift remark, exact-safe value $J^*$ |
| [AdaptiveConcentration.lean](Papers/arxiv_2605_06479/AdaptiveConcentration.lean) | Strict left half-line DKW bound and adaptive concentration (`cor:step1-eps1`) |
| [NearOptimality.lean](Papers/arxiv_2605_06479/NearOptimality.lean) | Finite-sample and asymptotic near-optimality guarantees (`thm:near-opt`, `thm:near-opt-short`) |
| [NearOptWitness.lean](Papers/arxiv_2605_06479/NearOptWitness.lean) | Bernoulli projection kernel and joint non-vacuity witness `nonvacuity_nearOptimality` |
