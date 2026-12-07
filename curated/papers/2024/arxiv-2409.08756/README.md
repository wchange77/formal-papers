# Cubature-Based Uncertainty Estimation for Nonlinear Regression Models

## Source & Attribution

- **Title**: *Cubature-based uncertainty estimation for nonlinear regression models*
- **Author(s)**: Martin Bubel, Jochen Schmid, Maximilian Carmesin, Volodymyr Kozachynskyi, Erik Esche, Michael Bortz
- **Copyright**: Copyright © 2024 Martin Bubel, Jochen Schmid, Maximilian Carmesin, Volodymyr Kozachynskyi, Erik Esche, Michael Bortz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.08756 (`arXiv:2409.08756v1`); arXiv stat.ME (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, lemmas, propositions, and theorems in Sections 1–3 and Appendix A of `arXiv:2409.08756v1` are formalized unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), including full proofs of fifth-degree Gaussian cubature exactness for both the McNamee–Stenger ($2n^2 + 1$ nodes) and Lu–Darmofal ($n^2 + 3n + 3$ nodes) rules.

Empirical simulation outputs in Section 3.2 (plots, `scipy.optimize` numerical trajectory distributions, and Monte Carlo sample tables) are outside the scope of formal proof, while all regression model definitions (generic quadratic, exponential growth, and binary NRTL activity-coefficient models), experimental designs, parameter values, and error metrics in Section 3.2 are formalized.

## Module Structure

| Source Section / Result | Lean Module | Key Declarations |
| --- | --- | --- |
| Section 2.3 — Gaussian cubature framework | [`PaperLib.NumericalAnalysis.Quadrature.GaussianCubature.Basic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Quadrature/GaussianCubature/Basic.lean) | `Quadrature.isotropicGaussianMeasure`, `Quadrature.CubatureRule`, `Quadrature.CubatureRule.IsExactOfDegree` |
| Section 2.3.1 — Julier–Uhlmann sigma points | [`PaperLib.NumericalAnalysis.Quadrature.GaussianCubature.Basic`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Quadrature/GaussianCubature/Basic.lean) | `Quadrature.sigmaPointRule`, `Quadrature.isExactOfDegree_sigmaPointRule`, `Quadrature.not_isExactOfDegree_four_sigmaPointRule` |
| Section 2.3.2 — McNamee–Stenger cubature | [`PaperLib.NumericalAnalysis.Quadrature.GaussianCubature.McNameeStenger`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Quadrature/GaussianCubature/McNameeStenger.lean) | `Quadrature.mcNameeStengerRule`, `Quadrature.card_mcNameeStengerIdx`, `Quadrature.isExactOfDegree_mcNameeStengerRule`, `Quadrature.not_isExactOfDegree_six_mcNameeStengerRule` |
| Section 2.3.3 — Lu–Darmofal cubature | [`PaperLib.NumericalAnalysis.Quadrature.GaussianCubature.LuDarmofal`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Quadrature/GaussianCubature/LuDarmofal.lean) | `Quadrature.regularSimplexVertex`, `Quadrature.luDarmofalRule`, `Quadrature.card_luDarmofalIdx`, `Quadrature.isExactOfDegree_luDarmofalRule`, `Quadrature.not_isExactOfDegree_six_luDarmofalRule` |
| Sections 1–2 — Prediction uncertainty & approximations | [`Papers.arxiv_2409_08756.UncertaintyApproximation`](Papers/arxiv_2409_08756/UncertaintyApproximation.lean) | `expectedPrediction`, `predictionUncertainty`, `mcPredictionUncertainty`, `linearizedPredictionUncertainty`, `variance_linearizedModel_eq_linearizedPredictionUncertainty`, `cubaturePredictionUncertainty_eq_predictionUncertainty_of_poly`, `spPredictionUncertainty`, `msPredictionUncertainty`, `ldPredictionUncertainty` |
| Sections 3.1–3.2 — Regression models, designs, and error metrics | [`Papers.arxiv_2409_08756.Models`](Papers/arxiv_2409_08756/Models.lean) | `quadModel`, `IsOrthogonalCornerDesign`, `fullFactorialDesign`, `fractionalFactorialThreeFour`, `validationFactorialDesign`, `isOrthogonalCornerDesign_dim_two_counts`, `expGrowthModel`, `nrtlModel`, `localUncertaintyError`, `gridRmseUncertaintyError`, `paramEstimationError` |
| Section 3.1 & Appendix A.1 — Lemma 1 & Corollary 2 | [`Papers.arxiv_2409_08756.QuadraticExactness`](Papers/arxiv_2409_08756/QuadraticExactness.lean) | `quadLsEstimate`, `isUniqueLeastSquaresEstimate_quadModel`, `quadModel_quadLsEstimate_eq`, `exact_expectedPrediction_quadModel`, `exact_predictionUncertainty_quadModel`, `biased_quadModel_prediction_of_ne` |
| Appendix A.2 — Lemma 3 & Proposition 4 | [`Papers.arxiv_2409_08756.LinearizedQuadratic`](Papers/arxiv_2409_08756/LinearizedQuadratic.lean) | `quadModelParamGrad`, `quadLinearizedLsEstimate`, `isUniqueLeastSquaresEstimate_quadLinearizedModel`, `quadLinearizedModel_estimate_eq`, `linearized_predictionUncertainty_quadModel` |
| Section 3.1 & Appendix A.2 — Proposition 5 & Corollary 6 | [`Papers.arxiv_2409_08756.CubatureComparison`](Papers/arxiv_2409_08756/CubatureComparison.lean) | `sigmaPoint_expectedPrediction_quadModel`, `sigmaPoint_predictionUncertainty_quadModel`, `quadModel_ms_eq_exact`, `quadModel_ld_eq_exact`, `quadModel_lin_lt_exact_lt_sp`, `validationBenchmark_luDarmofal_exact` |
| Source discrepancies & counterexamples | [`Papers.arxiv_2409_08756.Errata`](Papers/arxiv_2409_08756/Errata.lean) | `counterexample_printedLinearizedQuadTheta0_not_minimizer`, `counterexample_printedLuDarmofalVertex_not_unit_norm`, `counterexample_printedLuDarmofalVertex_sum_ne_zero` |

## Formalization Notes

Two typographical discrepancies in the compiled LaTeX source of Martin Bubel, Jochen Schmid, Maximilian Carmesin, Volodymyr Kozachynskyi, Erik Esche, and Michael Bortz, *"Cubature-based uncertainty estimation for nonlinear regression models"* (`arXiv:2409.08756v1`), were identified during formalization and verified with concrete counterexamples in [`Errata.lean`](Papers/arxiv_2409_08756/Errata.lean).

### 1. Extraneous Exponent in the Linearized Quadratic Least-Squares Intercept

- **Source location**: `arXiv:2409.08756v1`, Appendix A.2 (`appendix.tex`, Lemma 3, least-squares estimator display for the linearized quadratic model).
- **Discrepancy**: The displayed expression for the intercept $\hat{\theta}_0$ of the linearized quadratic model is printed as
  $$\hat{\theta}_0 = \frac{1}{n}\sum_{i=1}^n z_i - \sum_{k=1}^{d_x} \frac{\beta_k}{\alpha_k n}\bar{\theta}_k \left(\sum_{i=1}^n x_{i,k} z_i\right)^2,$$
  carrying an extraneous square on $\sum_{i=1}^n x_{i,k} z_i$ (carried over from the nonlinear estimator in Lemma 1). Because the linearized model $f_{\bar{\theta}}^{\mathrm{LIN}}(x, \theta)$ is affine in $\theta$, the normal equations in the proof of Lemma 3 and the estimated model formula in Lemma 3 both require the linear term $\sum_{i=1}^n x_{i,k} z_i$ without the exponent $2$.
- **Counterexample**: In [`counterexample_printedLinearizedQuadTheta0_not_minimizer`](Papers/arxiv_2409_08756/Errata.lean), on the 1-dimensional quadratic model ($\alpha_1 = \beta_1 = 1$), 4-run orthogonal corner design $\tilde{x} = (-1, -1, 1, 1)$, reference parameter $\bar{\theta} = (0, 1)$, and observations $\tilde{y} = (0, 0, 4, 4)$, the unique global minimizer is $\hat{\theta} = (1/2, 2)$ with sum of squared errors $0$, whereas the printed formula gives $\hat{\theta}_0 = -27/2$ with sum of squared errors $784 > 0$.
- **Repaired formalization**: [`quadLinearizedLsEstimate`](Papers/arxiv_2409_08756/LinearizedQuadratic.lean), [`isUniqueLeastSquaresEstimate_quadLinearizedModel`](Papers/arxiv_2409_08756/LinearizedQuadratic.lean), and [`quadLinearizedModel_estimate_eq`](Papers/arxiv_2409_08756/LinearizedQuadratic.lean).

### 2. Diagonal Coordinate Denominator in the Lu–Darmofal Simplex Generators

- **Source location**: `arXiv:2409.08756v1`, Section 2.3.3 (`text.tex`, display defining the Lu–Darmofal regular-simplex generators $a^{(i)}$).
- **Discrepancy**: For the $n + 1$ regular-simplex generators $a^{(i)} = (a^{(i)}_1, \dots, a^{(i)}_n) \in \mathbb{R}^n$ ($i \in \{0, 1, \dots, n\}$ in 0-based indexing, or $i \in \{1, \dots, n+1\}$ in 1-based indexing), the diagonal coordinate case $k = i$ is printed with denominator $\sqrt{n(n - i + 1)}$ (1-based) instead of $\sqrt{n(n - i + 2)}$ (equivalently $\sqrt{n(n - i)}$ in 0-based indexing instead of $\sqrt{n(n - i + 1)}$ when $i < n$, so the corrected diagonal entry is $a^{(i)}_i = \sqrt{\frac{(n+1)(n-i)}{n(n-i+1)}}$ in 0-based indexing). With the printed denominator, the numerator and denominator factor $(n - i + 1)$ (1-based; $(n - i)$ in 0-based) cancels, leaving $a^{(i)}_i = \sqrt{(n+1)/n}$ for every $i < n$ (0-based).
- **Counterexample**: In [`counterexample_printedLuDarmofalVertex_not_unit_norm`](Papers/arxiv_2409_08756/Errata.lean) and [`counterexample_printedLuDarmofalVertex_sum_ne_zero`](Papers/arxiv_2409_08756/Errata.lean), at $n = 2$ the printed formula yields $\|a^{(0)}\|^2 = 3/2 \ne 1$ and $\sum_{i=0}^2 a^{(i)}_0 = \sqrt{3/2} - \sqrt{1/2} \ne 0$, violating unit norm, zero centroid, and fifth-degree Gaussian cubature exactness.
- **Repaired formalization**: [`Quadrature.regularSimplexVertex`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Quadrature/GaussianCubature/LuDarmofal.lean) and [`Quadrature.isExactOfDegree_luDarmofalRule`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/NumericalAnalysis/Quadrature/GaussianCubature/LuDarmofal.lean).
