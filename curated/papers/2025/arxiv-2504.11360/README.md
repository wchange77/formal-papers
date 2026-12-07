# Posterior Consistency in Parametric Models via a Tighter Notion of Identifiability

Lean 4 formalization of **Nicola Bariletto, Bernardo Flores, and Stephen G. Walker**, *"Posterior Consistency in Parametric Models via a Tighter Notion of Identifiability"* (`arXiv:2504.11360`, 2025), inside `namespace Papers.arxiv_2504_11360`.

## Scope and Foundations

Every compiled mathematical definition, lemma, proposition, theorem, corollary, remark, and parametric family in `arxiv.tex` (Sections 1–6 and the Supplementary Material) is formalized and proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero external `megatheorem` axioms and zero open-conjecture hypotheses.

Canonical shared carriers used throughout:
- Divergences: `InformationTheory.hellingerDist`, `InformationTheory.hellingerSq`, and `InformationTheory.klDiv` on `MeasureTheory.Measure ℝ`.
- Weak convergence & CDFs: `MeasureTheory.levyProkhorovDist`, `MeasureTheory.ProbabilityMeasure`, and `ProbabilityTheory.cdf`.
- Special functions, distributions & standard simplex: `Real.sinc`, `ProbabilityTheory.exponentialPDFReal`, `ProbabilityTheory.gaussianPDFReal 0 1`, and `Convexity.StdSimplex ℝ (Fin K)`.
- Diophantine approximation: `TauCeti.kronecker_approximation_nat` and `TauCeti.infinite_simultaneousApproximationDenominators_inv_card`.

## Module Map

| Module | Paper Coverage | Main Declarations |
|---|---|---|
| `Papers.arxiv_2504_11360.Defs` | Sections 2–4.1 (`def:KL_support`, `def:identifiability`, `def:sequential_identifiability`, `ass:walker_ass1`–`3`) | `IsLebesgueDensity`, `densityHellingerDist`, `densityKL`, `weakDist`, `IsDensityModel`, `IsMetricHellingerEquiv`, `IsInKLS`, `IsIdentifiable`, `IsSeqIdentifiableAt`, `IsSeqIdentifiable`, `posteriorMeasure`, `posteriorPredictiveDensity`, `IsWeaklyConsistentAt`, `IsPosteriorConsistentAt`, `IsHellingerConsistentAt`, `IsWalkerW1`, `IsWalkerW2`, `IsWalkerW3` |
| `Papers.arxiv_2504_11360.SequentialConsistency` | Sections 3.1, 3.3, 4.1 (`thm:schwartz`, `eq:walker_hjort_MLE_condition`, `thm:general_parametric_consistency`) | `ae_eventually_posteriorMarginalENNReal_gt_exp_neg`, `schwartz_weak_consistency`, `general_parametric_consistency`, `tendsto_posteriorPredictiveDensity_of_isHellingerConsistentAt`, `walker_hjort_condition_iff`, `isHellingerConsistentAt_of_walkerHjort_log` |
| `Papers.arxiv_2504_11360.Oscillations` | Section 4.1 (`thm:oscillations`) | `IsOpenInterval`, `oscillationCount`, `sInf_openInterval_decomp_eq_oscillationCount`, `tendsto_oscillationCount_atTop` |
| `Papers.arxiv_2504_11360.ParametricExamples` | Sections 4.2–4.4 (Examples 1–3) | `expFamilyDensity`, `expRateDensity`, `isSeqIdentifiable_expRateDensity`, `isPosteriorConsistentAt_expRateDensity_expPosPrior`, `uniformScaleDensity`, `isSeqIdentifiable_uniformScaleDensity`, `isPosteriorConsistentAt_uniformScaleDensity_expPosPrior`, `normalMixtureDensity`, `NormalMixtureSpace`, `normalMixtureModel`, `isSeqIdentifiable_normalMixtureModel`, `isPosteriorConsistentAt_normalMixtureModel` |
| `Papers.arxiv_2504_11360.CosineModel` | Section 5.1 (`eq:sin_density`, `pro:properties_counterexample`, `lem:hellinger<euclidean`) | `CosineParam`, `cosineDensity`, `densityHellingerDist_cosineDensity_le`, `isIdentifiable_cosineDensity`, `isMetricHellingerEquiv_cosineDensity`, `isSeqIdentifiableAt_cosineDensity_of_pos`, `tendsto_weakDist_cosineDensity_atTop`, `not_isSeqIdentifiableAt_cosineDensity_zero`, `not_exists_tendsto_densityHellingerDist_cosineDensity_atTop`, `not_exists_tendsto_cosineDensity_two_pi_mul_of_irrational`, `adversarialUniformDensity` |
| `Papers.arxiv_2504_11360.CosineInconsistency` | Section 5.2 (Corollary 1, Remark 1, `pro:failure_walker`, `lem:upperbound_prod_likelihood`, `thm:MLE_inconsistency`) | `isPosteriorConsistentAt_cosineDensity_of_pos`, `isPosteriorConsistentAt_cosineDensity_expCosinePrior`, `infinite_gt_pow_sampleLikelihood_cosineDensity`, `two_pow_le_sSup_sampleLikelihood_cosineDensity`, `proposition_failure_walker`, `exists_const_lt_two_integral_prod_cosineDensity_add_le`, `ae_eventually_max_sampleLikelihood_lt_sSup_cosineDensity`, `ae_tendsto_atTop_of_isMaxOn_sampleLikelihood_cosineDensity` |
| `Papers.arxiv_2504_11360.SieveConsistency` | Section 5.3 (`pro:G-VdV_consistency`, `pro:consistency_walker2004`) | `cosinePriorWithDensity`, `integral_sqrt_setIntegral_likelihoodRatio_le`, `isHellingerConsistentAt_of_sqrt_prior_summable`, `isHellingerConsistentAt_of_hellinger_sieve`, `isPosteriorConsistentAt_cosineDensity_zero_of_superlinear_log_tail`, `summable_one_div_mul_log_rpow`, `isPosteriorConsistentAt_cosineDensity_zero_of_walker2004` |
| `Papers.arxiv_2504_11360.UniformConsistency` | Sections 5.3 & 6 (`eq:sieve_MLE_consistent`, `thm:our_consistency`, Pareto tail separation) | `ae_eventually_sSup_prod_sqrt_cosineDensity_lt`, `tendsto_sieve_hellingerCompl_cosineDensity_zero`, `tendsto_posteriorMeasure_polynomial_tail_cosineDensity_zero`, `isPosteriorConsistentAt_cosineDensity_zero_of_polynomial_tail`, `expPriorDensity`, `paretoPriorDensity`, `isPosteriorConsistentAt_cosineDensity_zero_paretoPrior`, `not_walker2004_tail_paretoPrior_of_lt_one`, `not_superlinear_log_tail_paretoPrior` |

## Formalization Notes

None; see `## Formalization Notes`.

## Source & Attribution

- **Title**: *Posterior Consistency in Parametric Models via a Tighter Notion of Identifiability*
- **Author(s)**: Nicola Bariletto, Bernardo Flores, Stephen G. Walker
- **Copyright**: Copyright © 2025 Nicola Bariletto, Bernardo Flores, Stephen G. Walker (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.11360 (`arXiv:2504.11360`); arXiv math.ST (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
