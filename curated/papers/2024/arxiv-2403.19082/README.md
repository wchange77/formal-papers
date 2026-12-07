# Enhancing Conformal Prediction Using E-Test Statistics (`arXiv:2403.19082v1`)

Lean 4 formalization of the mathematical results of A. A. Balinsky and A. D. Balinsky,
*Enhancing Conformal Prediction Using E-Test Statistics* (`arXiv:2403.19082v1`).

## Formalization Notes

Source version formalized: A. A. Balinsky and A. D. Balinsky, *Enhancing Conformal Prediction Using
E-Test Statistics*, `arXiv:2403.19082v1` (`short_version.tex`).

### 1. Threshold Condition $\alpha > \frac{1}{n + 1}$ in Corollary 1.1 and the BB-Predictor Inequality

- **Location in `arXiv:2403.19082v1`**: Section 2 (*Main Result*), `short_version.tex` lines 126–146,
  in the derivation from the display on line 127 to Corollary 1.1 (Equation (1), lines 130–138) and the BB-predictor bound (Equation (2),
  lines 142–146).
- **Description**: In lines 117–128, the event $F \ge 1 / \alpha$ from Theorem 1 is rewritten as
  $$\left(\alpha + \frac{\alpha - 1}{n}\right) L_{n+1} \ge \frac{L_1 + \cdots + L_n}{n},$$
  where
  $$\alpha + \frac{\alpha - 1}{n} = \alpha\left(1 + \frac{1 - 1 / \alpha}{n}\right)
    = \frac{\alpha(n + 1) - 1}{n}.$$
  Corollary 1.1 and Equation (2) then divide both sides by
  $\alpha\left(1 + \frac{1 - 1 / \alpha}{n}\right)$ to isolate $L_{n+1}$ while stating the result
  "for any positive $\alpha$". Dividing by $\alpha\left(1 + \frac{1 - 1 / \alpha}{n}\right)$
  preserves the inequality direction $\ge$ when this factor is positive, which requires
  $$\alpha > \frac{1}{n + 1}$$
  (a condition that holds in the paper's Section 3.1 calibration setting where $\alpha = 0.05$ and
  $n = 5000$, so $\frac{1}{n + 1} = \frac{1}{5001} < 0.05$). When $0 < \alpha < \frac{1}{n + 1}$,
  however, $\alpha\left(1 + \frac{1 - 1 / \alpha}{n}\right) < 0$, so dividing by it reverses the
  inequality direction: for any strictly positive exchangeable random variables
  $L_1, \ldots, L_{n+1} > 0$, the left-hand side $\frac{L_{n+1}}{(L_1 + \cdots + L_n) / n}$ is
  strictly positive while the right-hand side
  $\frac{1}{\alpha}\left(1 + \frac{1 - 1 / \alpha}{n}\right)^{-1} = \frac{n}{\alpha(n + 1) - 1}$ is
  strictly negative, causing the events in Equations (1) and (2) to hold with probability
  $1 > \alpha$.
- **Lean Counterexamples and Amended Statements**:
  - `Papers.arxiv_2403_19082.measure_calibrationRatio_ge_bbMultiplier_eq_one_of_lt_inv`,
    `Papers.arxiv_2403_19082.counterexample_corollary_main_ineq_small_alpha`, and
    `Papers.arxiv_2403_19082.counterexample_bb_ineq_small_alpha` in
    `Papers/arxiv_2403_19082/ETestConformal.lean` verify that for $0 < \alpha < \frac{1}{n + 1}$
    (e.g., $n = 1$, $\alpha = 1 / 4 < 1 / 2$, and strictly positive exchangeable $L_1, L_2 > 0$,
    where all denominators are nonzero), the probabilities in Corollary 1.1 and Equation (2) equal
    $1 > \alpha$.
  - `Papers.arxiv_2403_19082.measure_calibrationRatio_ge_bbMultiplier_le` and
    `Papers.arxiv_2403_19082.measure_ge_bbMultiplier_mul_calibrationMean_le` in
    `Papers/arxiv_2403_19082/ETestConformal.lean` prove Corollary 1.1 and the BB-predictor bound
    for all $\alpha > \frac{1}{n + 1}$.

## Source & Attribution

- **Title**: *Enhancing Conformal Prediction Using E-Test Statistics*
- **Author(s)**: A. A. Balinsky, A. D. Balinsky
- **Copyright**: Copyright © 2024 A. A. Balinsky, A. D. Balinsky (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.19082 (`arXiv:2403.19082v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, theorems, corollaries, and proofs in Sections 1–3 of
`arXiv:2403.19082v1` are formalized under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(`TauCeti.Probability.ExchangeableAt`, `TauCeti.Probability.Exchangeable`,
`ProbabilityTheory.IdentDistrib`, and `ProbabilityTheory.IsSymmetricTupleLaw`).

- **Formalized mathematical content**:
  - **Section 1 (*Introduction*)**: Permutation-invariance characterization of finite
    exchangeability (`identDistrib_perm_of_exchangeableAt`,
    `exchangeableAt_iff_forall_identDistrib_perm`), the rank statistic
    $U = \#\{i \in \{1, \ldots, n + 1\} : L_i \ge L_{n+1}\}$ (`conformalRankCount`,
    `conformalPValue`), **Lemma 1** (`\label{CP_lemma}`, `measure_conformalPValue_gt_ge`), and
    Markov's inequality for e-test statistics (`IsETestStatistic`,
    `measure_ge_inv_le_of_integral_le_one`, `measure_ge_twenty_le_of_integral_le_one`).
  - **Section 2 (*Main Result*)**: Normalized e-test statistics
    $F_i = \frac{L_i}{(\sum_{j=1}^{n+1} L_j) / (n + 1)}$ and $F = F_{n+1}$ (`eStatisticCoord`,
    `eStatistic`), **Theorem 1** (`\label{main_result}`, `integral_eStatistic_eq_one`,
    `measure_eStatistic_ge_inv_le`, `theorem_main_result`), step-by-step algebraic equivalences
    between $F \ge 1 / \alpha$ and the calibration-mean inequality, **Corollary 1.1**
    (`\label{main_ineq}`, `measure_calibrationRatio_ge_bbMultiplier_le`), and the **BB-predictor**
    inequality (`\label{bb_ineq}`, `measure_ge_bbMultiplier_mul_calibrationMean_le`) in the positive
    multiplier regime $\alpha > \frac{1}{n + 1}$ (see `## Formalization Notes` for the
    regime condition $\alpha > \frac{1}{n + 1}$ and the counterexamples
    `counterexample_corollary_main_ineq_small_alpha` and `counterexample_bb_ineq_small_alpha` when
    $0 < \alpha < \frac{1}{n + 1}$).
  - **Section 3 (*Experiments and Results*)**: The definition of equivariant non-conformity measures
    $A^{(n+1)} : Z^{n+1} \to \mathbb{R}^{n+1}$ (`NonconformityMeasure`) and their equivalence with
    leave-one-out score functions $A_{n+1} : Z^{n+1} \to \mathbb{R}$ invariant under permutations of
    the last $n$ arguments (`LeaveOneOutFamily`, `nonconformityMeasureEquivLeaveOneOut`),
    exchangeability of non-conformity scores under permutation-invariant observation laws
    (`NonconformityMeasure.exchangeableAt_scoreProcess`,
    `NonconformityMeasure.isSymmetricTupleLaw_scores`), inductive loss conformal prediction sets and
    their coverage guarantees (`NonconformityMeasure.ofLoss`, `bbPredictionSet`,
    `pValuePredictionSet`, `measure_mem_bbPredictionSet_ge`, `measure_mem_pValuePredictionSet_ge`),
    the Section 3.1 calibration multiplier at $\alpha = 0.05$ and $n = 5000$
    (`bbMultiplier_section_3_1`), and the Section 3.2 structural comparison showing that strictly
    increasing transformations preserve rank-based p-value statistics while altering the mean and
    e-test statistic (`conformalRankCount_comp_strictMono`, `conformalPValue_comp_strictMono`,
    `exists_strictMono_eStatistic_ne`).
- **Out-of-scope empirical content**: The TensorFlow/Keras MNIST neural network training run and
  empirical test-set image counts and plots in Section 3 (`short_version.tex` lines 185–256) are
  empirical machine-learning experiments outside the scope of mathematical formalization.

## Section-to-Module Mapping

| Source Section (`short_version.tex`) | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1: Introduction (lines 41–82), Lemma 1 | `Papers/arxiv_2403_19082/ConformalPValue.lean` | `identDistrib_perm_of_exchangeableAt`, `exchangeableAt_iff_forall_identDistrib_perm`, `conformalRankCount`, `conformalPValue`, `measure_conformalPValue_gt_ge`, `IsETestStatistic`, `measure_ge_inv_le_of_integral_le_one`, `measure_ge_twenty_le_of_integral_le_one` |
| Section 2: Main Result (lines 85–152), Theorem 1, Corollary 1.1, BB-predictor | `Papers/arxiv_2403_19082/ETestConformal.lean` | `eStatisticCoord`, `eStatistic`, `integral_eStatistic_eq_one`, `measure_eStatistic_ge_inv_le`, `theorem_main_result`, `calibrationMean`, `calibrationRatio`, `bbMultiplier`, `measure_calibrationRatio_ge_bbMultiplier_le`, `measure_ge_bbMultiplier_mul_calibrationMean_le` |
| Section 3: Experiments and Results (lines 154–258), Definition of Non-conformity Measure | `Papers/arxiv_2403_19082/Nonconformity.lean` | `NonconformityMeasure`, `LeaveOneOutFamily`, `nonconformityMeasureEquivLeaveOneOut`, `NonconformityMeasure.ofLoss`, `NonconformityMeasure.exchangeableAt_scoreProcess`, `bbPredictionSet`, `pValuePredictionSet`, `measure_mem_bbPredictionSet_ge`, `measure_mem_pValuePredictionSet_ge`, `conformalPValue_comp_strictMono`, `exists_strictMono_eStatistic_ne`, `joint_nonvacuity_etest_conformal` |
| Root Export Module | `Papers/arxiv_2403_19082.lean` | Re-exports all modules of `Papers.arxiv_2403_19082` |
