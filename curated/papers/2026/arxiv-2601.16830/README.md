# Uncertainty Propagation Through Trained Multi-Layer Perceptrons: Exact Analytical Results

Lean 4 formalization of `arXiv:2601.16830v1`, verified under standard Lean axioms.

## Source & Attribution

- **Title**: *Uncertainty propagation through trained multi-layer perceptrons: Exact analytical results*
- **Author(s)**: Andrew Thompson, Miles McCrory
- **Copyright**: Copyright © 2026 Andrew Thompson, Miles McCrory (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2601.16830 (`arXiv:2601.16830v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, lemmas, theorems, equations, and corner-case
extensions in `arXiv:2601.16830v1` (Sections 3–4 and Appendices A–B) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`), with no external axioms or conditional assumptions.
Sections 1–2 (introduction and related work), Section 5 (numerical Monte Carlo validation on a
lithium-ion battery state-of-health dataset), and Section 6 (conclusions) contain no mathematical
theorems.

Given a trained single-hidden-layer multi-layer perceptron (MLP) with input dimension $m$, hidden
width $p$, weight matrix $A \in \mathbb{R}^{m \times p}$, hidden bias $c \in \mathbb{R}^p$, ReLU
activation $X = W_+ = (\max(W_i, 0))_{i=1}^p$ on $W = A^T V + c$, output weight vector
$\beta \in \mathbb{R}^p$, and output bias $d \in \mathbb{R}$, when the input $V \sim \mathcal{N}(\lambda, \Lambda)$
is multivariate Gaussian with positive-semidefinite covariance $\Lambda$:

1. **Affine and Rectified Layer Propagation (§3–§4)**:
   - $W = A^T V + c \sim \mathcal{N}(\mu, \Sigma)$ with $\mu = A^T \lambda + c$ and
     $\Sigma = A^T \Lambda A \succeq 0$;
   - $\mathbb{E}[Y] = \beta^T \gamma + d$ and $\mathrm{Var}(Y) = \beta^T \Gamma \beta$, where
     $\gamma_i = \mathbb{E}[X_i]$ and $\Gamma_{ij} = \mathrm{Cov}(X_i, X_j) = \mathbb{E}[X_i X_j] - \gamma_i \gamma_j$.
2. **Closed-Form Univariate and Bivariate Rectified Gaussian Moments (§4 & Appendix A)**:
   - **Theorem 1** (Equations (1)–(2)): exact closed-form expressions for
     $\mathbb{E}[X_i]$ and $\mathbb{E}[X_i^2]$ when $\sigma_i = \sqrt{\Sigma_{ii}} > 0$;
   - **Lemma 1** (Equations (5)–(7)): standardization of $(W_i, W_j)$ and
     $\mathbb{P}(X_i > 0 \cap X_j > 0) = \Phi_2(\mu_i / \sigma_i, \mu_j / \sigma_j; \rho_{ij})$;
   - **Theorem 2** (Equations (3)–(4)): exact closed-form expression for
     $\mathbb{E}[X_i X_j]$ when $\sigma_i, \sigma_j > 0$ and $|\rho_{ij}| < 1$, together with the
     conditional cross-moment identities (Equations (8)–(9)) and the $\rho_{ij} = 0$ product
     reduction $\mathbb{E}[X_i X_j] = \mathbb{E}[X_i]\mathbb{E}[X_j]$.
3. **Degenerate Variance and Perfect-Correlation Corner Cases (Appendix B)**:
   - **Appendix B.1**: exact expressions for $\mathbb{E}[X_i]$, $\mathbb{E}[X_i^2]$, and
     $\mathbb{E}[X_i X_j]$ when $\sigma_i = 0$ or $\sigma_j = 0$, together with the $\sigma_i \to 0^+$
     limits of the Theorem 1 formulas;
   - **Appendix B.2**: **Lemma 2** (Equation (10), almost-sure affine dependence for
     $|\rho_{ij}| = 1$), **Lemma 3** (Equations (11)–(18), Gaussian perturbation $W_j(\epsilon)$
     moments, correlation, and $\mathcal{O}(\epsilon)$ expansion of $\hat{\omega}_{ij}(\epsilon)$),
     **Lemma 4** (Equations (19)–(20), limits of $\Phi_2$ as
     $\rho_{ij} \to \pm 1$), the Heaviside limit $\lim_{\epsilon \to 0^+} \Phi(\hat{\omega}_{ij}(\epsilon)) = H(\mu_i \sigma_j - \rho_{ij} \mu_j \sigma_i)$ (Equation (23)),
     **Theorem 3** (Equations (21)–(22), exact closed-form cross-moments for
     $\rho_{ij} = 1$ and $\rho_{ij} = -1$), and the equal-parameter reduction to Equation (2).

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| §3, Figure 1 | `Papers.arxiv_2601_16830.Architecture` | `relu`, `reluVec`, `SingleHiddenLayerMLP`, `SingleHiddenLayerMLP.hiddenPreActivation`, `SingleHiddenLayerMLP.hiddenActivation`, `SingleHiddenLayerMLP.outputFromHidden`, `SingleHiddenLayerMLP.eval` |
| §4 (Affine & covariance propagation) | `Papers.arxiv_2601_16830.Architecture` | `SingleHiddenLayerMLP.hasLaw_W`, `SingleHiddenLayerMLP.hiddenRectifiedMean`, `SingleHiddenLayerMLP.hiddenRectifiedCov`, `SingleHiddenLayerMLP.hiddenRectifiedCov_apply`, `SingleHiddenLayerMLP.hiddenRectifiedCov_diag`, `SingleHiddenLayerMLP.integral_Y`, `SingleHiddenLayerMLP.variance_Y` |
| §4, Theorem 1 (Eqs. (1)–(2)) | `Papers.arxiv_2601_16830.AnalyticalResults` | `integral_X_coord_of_pos`, `integral_X_coord_sq_of_pos`, `SingleHiddenLayerMLP.hiddenRectifiedMean_of_pos`, `SingleHiddenLayerMLP.integral_X_sq_of_pos`, `SingleHiddenLayerMLP.hiddenRectifiedCov_diag_of_pos` |
| §4, Theorem 2 (Eqs. (3)–(4)) & $\rho_{ij} = 0$ reduction | `Papers.arxiv_2601_16830.AnalyticalResults` | `omegaThreshold`, `integral_X_mul_X_of_abs_corr_lt_one`, `integral_X_mul_X_of_corr_zero`, `SingleHiddenLayerMLP.integral_X_mul_X_of_abs_corr_lt_one`, `SingleHiddenLayerMLP.hiddenRectifiedCov_of_abs_corr_lt_one`, `SingleHiddenLayerMLP.hiddenRectifiedCov_of_corr_zero` |
| Appendix A, Lemma 1 (Eqs. (5)–(7)) & Conditional Cross-Moments (Eqs. (8)–(9)) | `Papers.arxiv_2601_16830.AnalyticalResults` | `hasLaw_standardized_hidden_pair`, `prob_W_pos_inter_pos_eq_standardized`, `prob_X_pos_inter_pos`, `condIntegral_X_mul_X_unit_var`, `condIntegral_X_mul_X_of_abs_corr_lt_one`, `integral_X_mul_X_eq_condIntegral_mul_prob` |
| Appendix B.1 ($\sigma_i = 0$ or $\sigma_j = 0$) | `Papers.arxiv_2601_16830.CornerCases` | `integral_X_coord_of_stdDev_zero`, `integral_X_coord_sq_of_stdDev_zero`, `tendsto_rectifiedMean_stdDev_zero`, `tendsto_rectifiedSecondMoment_stdDev_zero`, `integral_X_mul_X_of_stdDev_zero_zero`, `integral_X_mul_X_of_stdDev_zero_left`, `integral_X_mul_X_of_stdDev_zero_right` |
| Appendix B.2, Lemma 2 (Eq. (10)), Lemma 3 (Eqs. (11)–(18)), Lemma 4 (Eqs. (19)–(20)), & Theorem 3 (Eqs. (21)–(23)) | `Papers.arxiv_2601_16830.CornerCases` | `ae_eq_W_of_abs_corr_eq_one`, `perturbedHiddenWj_moments_and_corr`, `perturbedOmegaThreshold_eq`, `perturbedOmegaThreshold_sub_isBigO`, `perturbedHiddenWjOmegaThreshold_sub_isBigO`, `tendsto_bivariateStdNormalCDF_corr_one`, `tendsto_bivariateStdNormalCDF_corr_neg_one`, `tendsto_stdNormalCDF_perturbedOmegaThreshold`, `tendsto_stdNormalCDF_perturbedHiddenWjOmegaThreshold`, `integral_X_mul_X_of_corr_one`, `integral_X_mul_X_of_corr_neg_one`, `integral_X_mul_X_of_corr_one_eq_secondMoment`, `SingleHiddenLayerMLP.integral_Y_eq_closedForm`, `SingleHiddenLayerMLP.variance_Y_eq_closedForm` |
| General Bivariate & Rectified Gaussian Foundations | `PaperLib.Probability.Distributions.BivariateGaussian.{Basic,Limits}`, `PaperLib.Probability.Distributions.RectifiedGaussian.{Univariate,Bivariate}` | `ProbabilityTheory.corrMatrix`, `ProbabilityTheory.bivariateStdGaussianPDF`, `ProbabilityTheory.bivariateStdNormal`, `ProbabilityTheory.bivariateStdGaussianCDF`, `ProbabilityTheory.rectifiedGaussian`, `ProbabilityTheory.symmHeaviside`, `ProbabilityTheory.integral_max_zero_gaussianReal`, `ProbabilityTheory.integral_sq_max_zero_gaussianReal`, `ProbabilityTheory.integral_max_zero_mul_max_zero_of_abs_lt_one`, `ProbabilityTheory.integral_max_zero_mul_max_zero_of_corr_one`, `ProbabilityTheory.integral_max_zero_mul_max_zero_of_corr_neg_one` |
