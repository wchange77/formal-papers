# Confidence on the Focal: Conformal Prediction with Selection-Conditional Coverage

Lean 4 formalization of Ying Jin and Zhimei Ren, *Confidence on the Focal: Conformal Prediction
with Selection-Conditional Coverage* (`arXiv:2403.03868v3`).

## Source & Attribution

- **Title**: *Confidence on the Focal: Conformal Prediction with Selection-Conditional Coverage*
- **Author(s)**: Ying Jin, Zhimei Ren
- **Copyright**: Copyright © 2025 Ying Jin, Zhimei Ren (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.03868 (`arXiv:2403.03868v3`); arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

Sections 2–4 (Propositions 1–5, Theorem 1, Algorithms 1–3), Appendix A.2, Appendix B
(Propositions 6–7), Appendices D.1–D.8, and Appendices E.1–E.5 (Lemmas 1–4, Propositions 8–9) of
`arXiv:2403.03868v3` are formalized and proved in Lean 4 under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero additional axioms:

1. **Selection-conditional coverage and FCR relations (Section 2, Appendices D.1–D.3, E.1)**:
   - Strong and weak selection-conditional coverage (`HasStrongSelectionCoverage`,
     `HasWeakSelectionCoverage`) and false coverage proportion/rate (`fcp`, `fcr`).
   - Proposition 1 (`strong_implies_weak_selection_coverage`): strong coverage across a disjoint
     taxonomy partition implies weak coverage.
   - Proposition 2 (`fcr_le_mul_prob_nonempty_of_strong_coverage`, `fcr_le_of_strong_coverage`):
     strong coverage across fixed-cardinality taxonomy partitions implies `FCR ≤ α · ℙ(Ŝ ≠ ∅) ≤ α`.
   - Proposition 3 (`exists_weak_selection_coverage_not_fcr_le`): explicit construction for every
     `α ∈ (0, 1)` showing weak selection-conditional coverage does not imply `FCR ≤ α`.
   - Appendix E.1, Lemma 1 (`tendsto_fcr_and_condMiscoverage_eq_triangular`,
     `tendsto_fcr_and_condMiscoverage_eq`, `tendsto_fcr_and_condMiscoverage_eq_of_continuous`):
     asymptotic equivalence of `FCR` and selection-conditional miscoverage under test-permutation
     equivariance and convergence to a threshold selection rule.
2. **JOMI framework and conditional validity (Section 3, Appendix A.2, Appendix D.4)**:
   - Extended-real empirical quantiles `empiricalQuantileEReal` (bridged to `Fintype.orderStatistic`)
     and `+\infty`-augmented quantiles `augmentedQuantile`.
   - Swapped calibration/test datasets (`swapCalib`, `swapTest`, `swapSelection`), reference sets
     `refSet`, deterministic and randomized JOMI prediction sets (`jomiPredictionSet`,
     `jomiRandPredictionSet`), and Appendix A.2 reduction to Mondrian Conformal Prediction
     (`refSet_eq_mcpRefSet`, `jomiPredictionSet_eq_mcpPredictionSet`).
   - Theorem 1(a) (`jomi_hasStrongSelectionCoverage`, `jomi_cond_coverage_ge`,
     `jomi_cond_coverage_le`): finite-sample selection-conditional lower bound `1 - α`, tie-free
     conditional upper bound `1 - α + 𝔼[1 / (1 + |R̂|) | j ∈ Ŝ, Ŝ ∈ 𝔖]`, split conformal
     corollaries, and a continuous counterexample to the printed unconditioned upper bound.
   - Theorem 1(b) (`jomiRand_cond_coverage_eq`): exact randomized validity `1 - α` via
     `TauCeti.Probability.uniformMeasure 0 1`.
3. **Computationally tractable JOMI instances and extensions (Section 4, Appendices B, D.5–D.8,
   E.2–E.5)**:
   - **Section 4.1 & Appendix B (Covariate-dependent selection)**: Algorithm 1 (`covRefSet`,
     `covJomiPredictionSet`, `covJomiRandPredictionSet`), budget-constrained knapsack selection
     (`budgetSelection`), and closed-form reference sets for top-`K` (Proposition 6,
     `refSet_topKSelection_eq`), joint quantiles (`refSet_jqSelection_eq`), and calibration quantiles
     (Proposition 7, `refSet_cqSelection_eq`).
   - **Section 4.2 & Appendices D.5, E.2–E.3 (Conformal p-value selection)**: deterministic and
     randomized conformal p-values (`conformalPValue`, `conformalPValueRand`) and Lemma 2
     (`conformalPValue_null_le`, `conformalPValueRand_null_le`, Jin–Candès dominance, repaired
     indicator-score equality); fixed-threshold stopping-time characterization (Lemma 3),
     two-regime identities and reference-set reduction (`refSet_fixedPValSelection_eq`,
     `fixedPValPredictionSet`); Benjamini–Hochberg stopping-time characterization (Lemma 4, proved
     via `Statistics.bhRejectionSet`), two-regime identities and reference-set reduction
     (`refSet_bhPValSelection_eq`, `bhPValPredictionSet`); and general adapted stopping-time
     conformal p-value selection (`IsAdaptedStopThreshold`, `cpStopSelection`), Proposition 4
     (`cpGeneralRefSet`, `refSet_cpStopSelection_eq`, `refSet_cpStopSelection_eq_of_func`), and
     Algorithm 2 (`cpGeneralPredictionSet`, `cpGeneralPredictionSet_hasStrongSelectionCoverage`)
     together with fixed-grid and BH specializations.
   - **Section 4.3 (Preliminary prediction-set selection)**: single-replacement order-statistic
     identities, conservative envelope `prelimSelectivePredictionSet` (Algorithm 3), Proposition 5
     (`jomiPredictionSet_subset_prelimSelectivePredictionSet`,
     `prelimSelectivePredictionSet_diff_subset`), coverage transfer, and a nonempty-reference
     counterexample to omitting `∪ {+∞}`.
   - **Appendix E.4 (Sample splitting)**: `splittingSelection`, closed-form reference set
     `splittingRefSet`, prediction sets (`splittingPredictionSet`, `splittingRandPredictionSet`),
     JOMI reductions, and Proposition 8 (`splitting_hasStrongSelectionCoverage`,
     `splitting_hasWeakSelectionCoverage`, `splitting_hasWeakSelectionCoverage_of_exchangeable`).
   - **Appendix E.5 (Asymptotic calibration reference-set size)**: `thresholdRefSet`, Proposition 9
     (`tendsto_card_thresholdRefSet_div_ae`, `tendsto_card_thresholdRefSet_div_ae_of_continuous`),
     and the two-regime conformal p-value corollary (`pvalTwoRegimeRefSet`,
     `tendsto_card_pvalTwoRegimeRefSet_div_ae`).

Empirical benchmark experiments in Sections 5–6 (`real.tex`) and Appendix C (`appendix.tex:274-640`)
evaluate trained neural networks and random forests on HIV, DAVIS, and MIMIC-IV datasets and are
outside formal theorem scope.

## Module Overview

| Source section / result | Module | Key declarations |
| :--- | :--- | :--- |
| Empirical & augmented quantiles, stopping-time infima | `Papers/arxiv_2403_03868/EmpiricalQuantile.lean` | `empiricalQuantileEReal`, `augmentedQuantile`, `finiteThresholdInf` |
| Section 2 (`setup.tex`), Props 1–3, Apps D.1–D.3 | `Papers/arxiv_2403_03868/SelectiveCoverage.lean` | `HasStrongSelectionCoverage`, `HasWeakSelectionCoverage`, `splicedPredictionSet`, `fcr`, `strong_implies_weak_selection_coverage`, `fcr_le_mul_prob_nonempty_of_strong_coverage`, `exists_weak_selection_coverage_not_fcr_le` |
| Section 3.1–3.2 (`general.tex`), App A.2 | `Papers/arxiv_2403_03868/ReferenceSet.lean` | `swapCalib`, `swapTest`, `refSet`, `jomiPredictionSet`, `jomiRandPredictionSet`, `refSet_eq_mcpRefSet`, `IsCondExchangeableAt`, `conformalPValue` |
| Section 3.3 (`general.tex`), Thm 1(a)–(b), App D.4 | `Papers/arxiv_2403_03868/ConditionalValidity.lean` | `tildeRefSet`, `jomi_hasStrongSelectionCoverage`, `jomi_cond_coverage_le`, `exists_jomi_cond_coverage_gt_unconditional_bound`, `jomiRand_cond_coverage_eq` |
| Section 4.1 (`implementation.tex`), Alg 1, App B Props 6–7, Apps D.7–D.8 | `Papers/arxiv_2403_03868/CovariateSelection.lean` | `IsCovariateDependent`, `covRefSet`, `budgetSelection`, `refSet_topKSelection_eq`, `refSet_jqSelection_eq`, `refSet_cqSelection_eq` |
| Section 4.2, App E.3 Lemma 3, Prop 4 / App D.5 specialization (fixed threshold) | `Papers/arxiv_2403_03868/ConformalPValueFixed.lean` | `fixedPValSelection`, `fixedPValStopTime`, `fixedPValSelection_eq_tilde`, `refSet_fixedPValSelection_eq`, `fixedPValPredictionSet` |
| Section 4.2, App E.3 Lemma 4, Prop 4 / App D.5 specialization (BH threshold) | `Papers/arxiv_2403_03868/ConformalPValueBH.lean` | `bhPValSelection`, `bhPValStopTime`, `bhPValSelection_eq_tilde`, `refSet_bhPValSelection_eq`, `bhPValPredictionSet` |
| Section 4.2, Prop 4, Alg 2, App D.5 | `Papers/arxiv_2403_03868/GeneralConformalPValue.lean` | `IsAdaptedStopThreshold`, `cpStopSelection`, `cpGeneralRefSet`, `refSet_cpStopSelection_eq`, `cpGeneralPredictionSet`, `cpGeneralPredictionSet_hasStrongSelectionCoverage` |
| Section 4.3 (`implementation.tex`), Alg 3, Prop 5, App D.6 | `Papers/arxiv_2403_03868/PreliminarySetSelection.lean` | `prelimPredictionSet`, `prelimSetSelection`, `prelimSelectivePredictionSet`, `jomiPredictionSet_subset_prelimSelectivePredictionSet`, `prelimSelectivePredictionSet_diff_subset` |
| Section 4.2, App E.2 (`appendix.tex:2468-2574`), Lemma 2 | `Papers/arxiv_2403_03868/ConformalPValueValidity.lean` | `conformalPValueRand`, `conformalPValue_null_le`, `conformalPValueRand_null_le`, `conformalPValue_le_jinCandesPValue`, `conformalPValue_eq_jinCandesPValue_of_indicator` |
| App E.1 (`appendix.tex:2338-2466`), Lemma 1 | `Papers/arxiv_2403_03868/AsymptoticFCR.lean` | `IsTestPermEquivariant`, `thresholdSelectionSet`, `relSymmDiff`, `tendsto_fcr_and_condMiscoverage_eq_triangular`, `tendsto_fcr_and_condMiscoverage_eq` |
| App E.4 (`appendix.tex:2668-2716`), Prop 8 | `Papers/arxiv_2403_03868/SampleSplitting.lean` | `splittingSelection`, `splittingRefSet`, `splittingPredictionSet`, `splitting_hasStrongSelectionCoverage`, `splitting_hasWeakSelectionCoverage_of_exchangeable` |
| App E.5 (`appendix.tex:2718-2780`), Prop 9 | `Papers/arxiv_2403_03868/AsymptoticRefSetSize.lean` | `thresholdRefSet`, `tendsto_card_thresholdRefSet_div_ae`, `pvalTwoRegimeRefSet`, `tendsto_card_pvalTwoRegimeRefSet_div_ae` |
| Umbrella export | `Papers/arxiv_2403_03868.lean` | Re-exports all paper modules under `Papers.arxiv_2403_03868` |

## Formalization Notes

Statement discrepancies identified while formalizing Ying Jin and Zhimei Ren, *Confidence on the
Focal: Conformal Prediction with Selection-Conditional Coverage* (`arXiv:2403.03868v3`), together
with repaired Lean statements and compiling counterexamples to the literal printed expressions.

1. **Unconditioned expectation in Theorem 1(a) upper bound (Section 3.3, `general.tex:261-265`)**:
   - *Printed statement*: `general.tex:261-265` writes the upper bound on
     `ℙ(Y_{n+j} ∈ Ĉ_{α,n+j} | j ∈ Ŝ, Ŝ ∈ 𝔖)` as `1 - α + 𝔼[1 / (1 + |R̂_{n+j}(Y_{n+j})|)]` using an
     unconditioned expectation.
   - *Derivation and repaired statement*: The proof in `appendix.tex:936-945` takes expectations with
     respect to the distribution conditional on `{j ∈ Ŝ, Ŝ ∈ 𝔖}`. We prove the repaired conditional
     upper bound `jomi_cond_coverage_le` in `Papers/arxiv_2403_03868/ConditionalValidity.lean`.
   - *Counterexample*: `exists_jomi_cond_coverage_gt_unconditional_bound` constructs an i.i.d.
     `Uniform(0, 1)` instance (`n = 1, m = 1, Y_i = X_i, V(x, y) = y, Ŝ = {0} ↔ X_1 < X_2,
     α = 4 / 5`) satisfying all hypotheses of Theorem 1(a) where the conditional coverage is `1`,
     exceeding the literal unconditioned right-hand side `19 / 20`.

2. **Reversed inequality in Lemma 3 (Appendix E.3, `appendix.tex:2588`)**:
   - *Printed statement*: `appendix.tex:2587-2588` defines the stopping time `T` with
     `1 + ∑_{i ∈ [n]} 1{Ŝ_i ≥ t, Y_i ≤ c_i} ≥ q(n + 1)`.
   - *Derivation and repaired statement*: The proof in `appendix.tex:2597, 2604` uses `≤ q(n + 1)`
     (matching the fixed-threshold stopping-time specialization of Proposition 4 in Section 4.2,
     `implementation.tex:280-288`, formalized via `fixedGridStopThreshold`). We define
     `fixedPValStopTime` with `≤ q(n + 1)` and prove `fixedPValSelection_eq_tilde` in
     `Papers/arxiv_2403_03868/ConformalPValueFixed.lean`.
   - *Counterexample*: `exists_fixedPValSelection_ne_ge_threshold` exhibits an instance with
     `n = 1, m = 1, q = 1 / 4` where `fixedPValSelection` is `∅`, whereas the literal `≥ q(n + 1)`
     threshold yields `{0} ≠ ∅`.

3. **Omitted `∪ {+∞}` in Section 4.3 quantiles (`implementation.tex:612-624`)**:
   - *Printed statement*: `implementation.tex:612-624` defines `q_{j,1}` and `q_{j,2}` as
     `Quantile(1 - α; R̃_{n+j}^{(k)})` without adjoining `{+∞}`.
   - *Derivation and repaired statement*: The proof in `appendix.tex:2175, 2202` includes `∪ {∞}`
     so that `q_{j,1}` and `q_{j,2}` match the JOMI prediction-set quantile definition in
     Section 3.2. We define `prelimQuantile1` and `prelimQuantile2` via `augmentedQuantile` and
     prove Proposition 5 in `Papers/arxiv_2403_03868/PreliminarySetSelection.lean`.
   - *Counterexample*: `exists_not_jomi_subset_unaugmented_prelimSelective` shows for `n = 3, m = 1,
     β = 1 / 2, α = 1 / 5` with nonempty `R̃_{n+1}^{(1)}` (`|R̃| = 3`) that `Ĉ_{α,n+1}` is not
     contained in the unaugmented set.

4. **Parenthesis placement in `p_j^{rand}` (`appendix.tex:2481-2482`)**:
   - *Printed statement*: `appendix.tex:2481-2482` omits the closing parenthesis after the tie-sum,
     yielding `U_{n+j}(1 + E + G^+) / (n + 1)`.
   - *Derivation and repaired statement*: The proof at `appendix.tex:2545` uses the standard
     tie-broken formula `(U_{n+j}(1 + E) + G^+) / (n + 1)`, formalized as `conformalPValueRand` in
     `Papers/arxiv_2403_03868/ConformalPValueValidity.lean` where `conformalPValueRand_null_le`
     holds.
   - *Counterexample*: `exists_literal_conformalPValueRand_gt_t` verifies on i.i.d. `Uniform(0, 1)`
     data (`n = 1, m = 1, t = 1 / 2`) that the literal expression has null probability `3 / 4 > 1 / 2`.

5. **Linear vs. indicator penalty and missing strict margin in Lemma 2 (`appendix.tex:2507,
   2571`)**:
   - *Printed statement*: `appendix.tex:2507` states `S(x, y) = μ̂(x) - (sup_x 2|μ̂(x)|) · y`
     (while `appendix.tex:2571` writes `μ̂(x) - (sup_x 2|μ̂(x)|) · 1{y > c}`) as giving exact
     equality `p_j = p̄_j` and `p_j^{rand} = p̄_j^{rand}`.
   - *Repaired statement*: For the indicator penalty `S(x, y) = μ̂(x) - M · 1{y > c}`, assuming
     `μ̂(x₁) - μ̂(x₂) < M` for all `x₁, x₂` (which holds with `M = sup_x 2|μ̂(x)|` when `μ̂ > 0`
     everywhere, and fails if `μ̂` changes sign or attains `±sup |μ̂|`), equality holds
     (`conformalPValue_eq_jinCandesPValue_of_indicator` and
     `conformalPValueRand_eq_jinCandesPValueRand_of_indicator` in
     `Papers/arxiv_2403_03868/ConformalPValueValidity.lean`).
   - *Counterexamples*: `exists_linear_penalty_conformalPValue_lt` shows `p_0 = 1 / 2 < 1 = p̄_0`
     for the linear penalty at `Y_0 = -1, c = 0`, and `exists_indicator_boundary_conformalPValue_lt`
     shows `p_0 = 1 / 2 < 1 = p̄_0` for the indicator penalty when `μ̂(x_0) - μ̂(x_1) = 2 = M`.
