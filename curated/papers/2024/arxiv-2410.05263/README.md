# Bias-Aware Conformal Prediction for Metric-Based Imaging Pipelines (`arXiv:2410.05263v2`)

Lean 4 formalization of the mathematical theory from *Bias-Aware Conformal Prediction for Metric-Based Imaging Pipelines* (`notemplate.tex`), `arXiv:2410.05263v2`.

## Formalization Notes

The notes below document one statement-level side-condition refinement relative to `arXiv:2410.05263v2` (`notemplate.tex`), together with two supplementary boundary notes and their Lean witnesses in `Papers/arxiv_2410_05263/Errata.lean`.

### 1. Anti-Concentration Upper Bound in Lemma 1 (Section 2, item 2)

- **Paper statement (`arXiv:2410.05263v2`, `notemplate.tex`, Section 2, Lemma 1, item 2)**:
  Item 2 of Lemma 1 states that $\mathbb{P}[Y_{n+1} \in C(\hat{Y}_{n+1})] \le 1 - \alpha + \frac{1}{n+1}$ "if random variables $Y_1, \dots, Y_{n+1}$ are almost surely distinct."
- **Mathematical note**:
  Almost-sure distinctness of the responses $Y_1, \dots, Y_{n+1}$ does not prevent ties among the non-conformity scores $s_1, \dots, s_{n+1}$. For example, if $\hat{Y}_i = Y_i$ (a zero-error predictor) and $s_i = |Y_i - \hat{Y}_i|$, then $s_1 = \dots = s_{n+1} = 0$ identically even when $Y_1, \dots, Y_{n+1}$ are almost surely distinct, giving coverage probability $1 > 1 - \alpha + \frac{1}{n+1}$. The standard conformal anti-concentration upper bound (Lei et al., 2018, Theorem 2.2) requires the *non-conformity scores* $s_1, \dots, s_{n+1}$ to have no ties almost surely.
- **Formalization**:
  - Counterexample (`Papers.arxiv_2410_05263.counterexample_lem_conformal_upper` in `Papers/arxiv_2410_05263/Errata.lean`): constructs an exchangeable 3-point uniform permutation law on `Fin 3 → ℝ` (`n = 2`, `α = 1/2`) where $Y_1, Y_2, Y_3$ are almost surely distinct while $\hat{Y}_i = Y_i$, yielding coverage $1 > 5/6$.
  - Formalized theorem (`Papers.arxiv_2410_05263.splitCP_coverage_upper` in `Papers/arxiv_2410_05263/Coverage.lean`): assumes almost-sure injectivity of the non-conformity scores $i \mapsto s_i$ and establishes $\mathbb{P}[Y_{n+1} \in C(\hat{Y}_{n+1})] \le 1 - \alpha + \frac{1}{n+1}$.

### 2. Necessity vs. Sufficiency in Corollary 1 (Section 3)

- **Paper statement (`arXiv:2410.05263v2`, `notemplate.tex`, Section 3, Corollary 1)**:
  Corollary 1 establishes the necessary implication $L_{\mathrm{asym}}(\hat{Y}_{n+1}^b) \le L_{\mathrm{sym}}(\hat{Y}_{n+1}^b) \implies 2|b| \ge L_{\mathrm{asym}}(\hat{Y}_{n+1}^0) - L_{\mathrm{sym}}(\hat{Y}_{n+1}^0)$ by substituting Proposition 2 and the upper bound $L_{\mathrm{sym}}(\hat{Y}_{n+1}^b) \le L_{\mathrm{sym}}(\hat{Y}_{n+1}^0) + 2|b|$ (Proposition 1), and explicitly remarks that the converse ($\mathbf{C} \Rightarrow \mathbf{R}$) is not guaranteed in general because its derivation relies on the upper bound from Proposition 1.
- **Mathematical note**:
  To obtain a deterministic sufficiency guarantee for $L_{\mathrm{asym}}(\hat{Y}_{n+1}^b) \le L_{\mathrm{sym}}(\hat{Y}_{n+1}^b)$, one additionally needs either upper-bound saturation $L_{\mathrm{sym}}(\hat{Y}_{n+1}^b) = L_{\mathrm{sym}}(\hat{Y}_{n+1}^0) + 2|b|$ or a complementary lower bound $\underline{L}_{\mathrm{sym}}(\hat{Y}_{n+1}^0) + 2|b| \le L_{\mathrm{sym}}(\hat{Y}_{n+1}^b)$ formed from the lower-envelope score $\min(f_{\mathrm{lo}}(\hat{Y}_i^0) - Y_i, Y_i - f_{\mathrm{hi}}(\hat{Y}_i^0))$.
- **Formalization**:
  - Formalized Corollary 1 and sufficient conditions (`Papers.arxiv_2410_05263.asymLength_le_symLength_imp`, `asymLength_le_symLength_of_largeBias`, and `asymLength_le_symLength_of_lowerSym` in `Papers/arxiv_2410_05263/BiasLengths.lean`): formalize the exact necessary condition of Corollary 1 together with the sufficient condition under upper-bound saturation and an unconditional sufficient condition using `lowerSymLengthOfCal`.
  - Boundary witness for the converse (`Papers.arxiv_2410_05263.counterexample_cor_SymVSAsymLengths` in `Papers/arxiv_2410_05263/Errata.lean`): exhibits a concrete 3-point calibration set $Y = (7, -6, 1)$, $\hat{Y}^0 = (0, 0, 0)$ with $L_1$ non-conformity scores ($\alpha = 1/2$, $\alpha_{\mathrm{lo}} = \alpha_{\mathrm{hi}} = 1/4$) and $b = 1$, where $L_{\mathrm{asym}}(\hat{Y}_4^0) - L_{\mathrm{sym}}(\hat{Y}_4^0) = 13 - 12 = 1 \le 2 = 2|b|$, yet $L_{\mathrm{sym}}(\hat{Y}_4^1) = 12 < 13 = L_{\mathrm{asym}}(\hat{Y}_4^1)$, explicitly confirming the manuscript's remark that the converse is not guaranteed.

### 3. Supplementary Bias Estimation and Subgradient Step Boundary

- **Scope relative to `arXiv:2410.05263v2` (`notemplate.tex`)**:
  Section 1 (Introduction) of `notemplate.tex` defines the prediction bias $b = \frac{1}{n} \sum_{i=1}^n (\mathbb{E}[\hat{Y}_i] - Y_i)$, whereas the debiasing optimization subsection in Section 3 is commented out and the appendix is omitted in the staged `v2` manuscript. `Papers/arxiv_2410_05263/BiasEstimation.lean` formalizes both the Section 1 bias definitions and the supplementary minimax debiasing objective and constant-step subgradient descent analysis.
- **Mathematical note**:
  For constant-step subgradient descent $b_{\mathrm{eff}, k+1} = b_{\mathrm{eff}, k} - \gamma g(b_{\mathrm{eff}, k})$ ($\gamma > 0$) on the shifted absolute-value objective $c \mapsto C_0 + 2|b - c|$, single-step monotone contraction $|b_{\mathrm{eff}, k+1} - b| = |b_{\mathrm{eff}, k} - b| - 2\gamma$ holds precisely when $|b_{\mathrm{eff}, k} - b| \ge 2\gamma$. Inside the $2\gamma$-neighborhood ($|b_{\mathrm{eff}, k} - b| < 2\gamma$), the step overshoots $b$ while remaining inside $[b - 2\gamma, b + 2\gamma]$.
- **Formalization**:
  - Boundary witness (`Papers.arxiv_2410_05263.counterexample_subgradient_step_contraction` in `Papers/arxiv_2410_05263/Errata.lean`): verifies at $b_{\mathrm{eff}, 0} = b + \gamma$ ($\gamma > 0$) that $|b_{\mathrm{eff}, 1} - b| = \gamma > -\gamma = |b_{\mathrm{eff}, 0} - b| - 2\gamma$.
  - Convergence theorems (`Papers.arxiv_2410_05263.subgradientIterate_dist_eq_sub`, `subgradientIterate_dist_le_max`, and `subgradientIterate_convergence_rate` in `Papers/arxiv_2410_05263/BiasEstimation.lean`): prove exact monotone decrease $|b_{\mathrm{eff}, k+1} - b| = |b_{\mathrm{eff}, k} - b| - 2\gamma$ whenever $|b_{\mathrm{eff}, k} - b| \ge 2\gamma$, global boundedness $|b_{\mathrm{eff}, k} - b| \le \max(|b_{\mathrm{eff}, 0} - b| - 2\gamma k, 2\gamma)$, and $O(1/k)$ convergence to within any tolerance $\varepsilon \ge 2\gamma$.

## Source & Attribution

- **Title**: *Bias-Aware Conformal Prediction for Metric-Based Imaging Pipelines*
- **Author(s)**: Matt Y. Cheung, Tucker J. Netherton, Laurence E. Court, Ashok Veeraraghavan, Guha Balakrishnan
- **Copyright**: Copyright © 2024 Matt Y. Cheung, Tucker J. Netherton, Laurence E. Court, Ashok Veeraraghavan, Guha Balakrishnan (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.05263 (`arXiv:2410.05263v2`); arXiv stat.ML (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations in `Papers/arxiv_2410_05263/` are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Included**:
  - Finite-sample order statistics, empirical quantiles $Q_p(S)$, finite-sample adjusted miscoverage rates $\hat{\alpha} = \lfloor \alpha(n+1) \rfloor / (n+1)$, additive shift-equivariance $Q_p(\hat{Y} + b) = Q_p(\hat{Y}) + b$, and identification with the generalized inverse CDF of `TauCeti.Probability.empiricalFiniteMeasure`.
  - Marginal coverage lower bound and anti-concentration upper bound for exchangeable split conformal prediction (Section 2, Lemma 1) and two-sided asymmetric split conformal prediction, built directly on `TauCeti.Probability.ExchangeableAt`.
  - Canonical translation-equivariant non-conformity scores and adjustment functionals covering both $L_1$ absolute-residual scores and Conformalized Quantile Regression (CQR) quantile scores:
    - Proposition 1 (Section 3): upper bound $L_{\mathrm{sym}}(\hat{Y}_{n+1}^b) \le L_{\mathrm{sym}}(\hat{Y}_{n+1}^0) + 2|b|$ under constant additive bias $b \in \mathbb{R}$.
    - Proposition 2 (Section 3): exact bias-invariance $L_{\mathrm{asym}}(\hat{Y}_{n+1}^b) = L_{\mathrm{asym}}(\hat{Y}_{n+1}^0)$ (as well as invariance of the prediction interval itself).
    - Corollary 1 (Section 3): necessary bias condition comparing $L_{\mathrm{asym}}(\hat{Y}_{n+1}^b)$ and $L_{\mathrm{sym}}(\hat{Y}_{n+1}^b)$, together with supplementary sufficient conditions under upper-bound saturation or the lower-envelope score.
  - Empirical bias definitions (Section 1), together with supplementary minimax debiasing objective, large-bias shifted absolute-value reduction, convex subgradient verification, and $O(1/k)$ constant-step subgradient descent convergence analysis (for the commented-out debiasing subsection of Section 3).
  - Compiling boundary witnesses on genuine canonical carriers documented in `## Formalization Notes`.
- **Out of scope**:
  - Numerical experiments and empirical evaluations in Section 4 (sparse-view CT reconstruction for downstream radiotherapy planning).

## Module Overview

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2410_05263.lean` | Umbrella export | Re-exports all modules in `Papers.arxiv_2410_05263` |
| `Papers/arxiv_2410_05263/Quantiles.lean` | §2 (Lemma 1), §3 (translation equivariance) | `orderStat`, `orderStat_add_const`, `le_orderStat_init_iff_le_orderStat`, `adjustedMiscoverage`, `conformalQuantileRank`, `empiricalQuantile`, `empiricalQuantile_eq_measure_quantile`, `conformalQuantile` |
| `Papers/arxiv_2410_05263/Coverage.lean` | §2 (Lemma 1) | `splitCPPredictionSet`, `splitCP_coverage_lower`, `splitCP_coverage_upper`, `asymSplitCPPredictionSet`, `splitCP_asym_coverage_lower` |
| `Papers/arxiv_2410_05263/BiasLengths.lean` | §3 (Proposition 1, Proposition 2, Corollary 1) | `IsTranslationEquivariant`, `symScore`, `symLengthOfCal`, `asymScoreLo`, `asymScoreHi`, `asymLengthOfCal`, `symLength_biased_le`, `symLength_l1_biased_le`, `symLength_cqr_biased_le`, `asymInterval_biased_eq`, `asymLength_biased_eq`, `asymLength_l1_biased_eq`, `asymLength_cqr_biased_eq`, `asymLength_le_symLength_imp`, `asymLength_le_symLength_of_largeBias`, `asymLength_le_symLength_of_lowerSym` |
| `Papers/arxiv_2410_05263/BiasEstimation.lean` | §1 (bias definition) & supplementary debiasing analysis | `empiricalBias`, `expectedEmpiricalBias`, `biasObjective`, `biasObjective_eq_abs`, `isMinOn_shiftedAbsObjective`, `mem_subgradient_shiftedAbsObjective`, `subgradientIterate`, `subgradientIterate_dist_eq_sub`, `subgradientIterate_dist_le_max`, `subgradientIterate_convergence_rate` |
| `Papers/arxiv_2410_05263/Errata.lean` | Statement boundary witnesses | `counterexample_lem_conformal_upper`, `counterexample_cor_SymVSAsymLengths`, `counterexample_subgradient_step_contraction` |
