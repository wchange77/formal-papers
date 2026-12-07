# Fine-Grained Uncertainty Quantification via Collisions (`arXiv:2411.12127v1`)

## Formalization Notes

The notes below record two mathematical discrepancies identified in `main.tex` (`arXiv:2411.12127v1`, *"Fine-Grained Uncertainty Quantification via Collisions"*, Jesse Friedbaum, Sudarshan Adiga, Ravi Tandon) during formalization, along with formalized counterexamples on genuine probability spaces and sharp amended theorems in `Papers/arxiv_2411_12127/PosteriorEstimation.lean`.

### 1. Within-Class Empirical Risk Normalization and Contrastive PAC Deviation Rate (Section 3.2, Eq. (33) and Theorem 2)

- **Location in `main.tex`**: Section 3.2, Eq. (33) (line 538) and Theorem 2 (lines 543–552).
- **Statement in source**:
  1. In Eq. (33), the within-class empirical risk sum over ordered distinct pairs $(x_i^{(k)}, x_j^{(k)})$ with $i \neq j$ across $K$ balanced classes of size $m = n / K$ is normalized by $(n / K)^2 - n = m^2 - K m$:
     $$\hat{R}(V) = \frac{1}{K}\sum_{k=1}^{K} \frac{1}{(n/K)^2 - n} \sum_{i \neq j} \ell(1, V(x_i^{(k)}, x_j^{(k)})) + \cdots$$
  2. Theorem 2 claims a generalization bound with an $O(K / \sqrt{n^2 - K^2 n})$ (i.e., $O(1 / n)$) concentration rate in the sample size $n$, asserting that $n$ need only grow faster than $\sqrt{K}$.
- **Note**:
  1. Each class $k \in \{1, \dots, K\}$ contains $m = n / K$ samples, so there are $m(m - 1) = (n / K)((n / K) - 1)$ ordered distinct pairs in class $k$, not $(n / K)^2 - n = m(m - K)$. For $K \ge 2$, the denominator $(n / K)^2 - n$ vanishes at $n = K^2$ ($m = K$) and is strictly negative for $K < n < K^2$ ($1 < m < K$).
  2. Because the empirical U-statistic averages over $m = n / K$ independent samples per class, its standard deviation scales as $\Theta(1 / \sqrt{m}) = \Theta(\sqrt{K / n}) = \Omega(1 / \sqrt{n})$, not $O(1 / n)$.
- **Formalized counterexamples & adjusted formulations**:
  - `Papers.arxiv_2411_12127.erratum_rawContrastiveEmpiricalRisk_singular_and_biased` constructs a uniform-prior $K = 3$ distribution with population risk $R(V) = 1$ where `rawContrastiveEmpiricalRisk` (using $(n / K)^2 - n$) evaluates to $0$ at $m = 3$ ($n = 9$) and $-1$ at $m = 2$ ($n = 6$).
  - `Papers.arxiv_2411_12127.erratum_pac_rate_counterexample` constructs a continuous two-class $\mathrm{Unif}[0, 1]$ model ($K = 2$, $B_\ell = 1$, $m = 100000$, $n = 200000$, $\delta = 1/12$) where the stated $O(K B_\ell / \sqrt{n^2 - K^2 n})$ bound is strictly smaller than $1 / \sqrt{48 m}$, while Paley–Zygmund lower-tail concentration proves the actual deviation exceeds $1 / \sqrt{48 m}$ with probability at least $1/10 > 1/12$.
  - `Papers.arxiv_2411_12127.contrastiveEmpiricalRisk`, `Papers.arxiv_2411_12127.contrastive_pac_bound_finite`, and `Papers.arxiv_2411_12127.contrastive_pac_bound_covering` establish unbiasedness using $(n / K)((n / K) - 1)$ and the sharp $O(B_\ell \sqrt{\log(2 M / \delta) / (K m)}) = O(B_\ell \sqrt{\log(2 M / \delta) / n})$ stratified pairwise Hoeffding–McDiarmid concentration bounds.

### 2. Posterior Perturbation Stability Hypothesis and Geometric Series Index (Section 4.2, Lemma 2 & Appendix 6.1.3, Eq. (58))

- **Location in `main.tex`**: Section 4.2, Lemma 2 (lines 758–768) and Appendix 6.1.3, Eq. (58) (line 1086).
- **Statement in source**:
  1. Lemma 2 assumes $S$ is strictly diagonally dominant with dominance factor $\varepsilon = \max_i \frac{\sum_{j \neq i} S_{ij}}{S_{ii}} \in [0, 1)$ and asserts unconditionally for any estimate $\hat{S}$ and $\hat{q}(x)$ that $\hat{y}(x) = \hat{S}^{-1}\hat{q}(x)$ satisfies
     $$\|\hat{y}(x) - y(x)\|_\infty \le 2\frac{1 + \varepsilon}{1 - \varepsilon}\left(\|\hat{S} - S\|_\infty + \frac{\|\hat{q}(x) - q(x)\|_\infty}{\|q(x)\|_\infty}\right).$$
  2. Appendix 6.1.3 (Eq. (58)) writes the Neumann geometric series upper bound as $\sum_{i=1}^\infty \varepsilon^i = \frac{1}{1 - \varepsilon}$.
- **Note**:
  1. Without a small-perturbation hypothesis on $\|\hat{S} - S\|_\infty$ (specifically $\|S^{-1}\|_\infty \|\hat{S} - S\|_\infty \le 1 / 2$, ensured by $\frac{1 + \varepsilon}{1 - \varepsilon} \|\hat{S} - S\|_\infty \le 1 / 2$), $\hat{S}$ need not be invertible, and even when $\hat{S}$ is invertible, $(\mathrm{Id} + S^{-1}(\hat{S} - S))^{-1}$ can amplify errors beyond the factor of $2$.
  2. The geometric series summing to $\frac{1}{1 - \varepsilon}$ starts at $i = 0$ ($\sum_{i=0}^\infty \varepsilon^i = \frac{1}{1 - \varepsilon}$), whereas $\sum_{i=1}^\infty \varepsilon^i = \frac{\varepsilon}{1 - \varepsilon}$.
- **Formalized counterexample & adjusted formulation**:
  - `Papers.arxiv_2411_12127.erratum_lemma_error_bound_counterexamples` constructs a genuine uniform-prior two-class distribution on `Fin 2 × Fin 2` with $S = I_2$ ($\varepsilon = 0$) and $y(0) = q(0) = (1, 0)^\top$, exhibiting:
    - $\hat{S}_1 = \mathrm{diag}(0, 1)$ ($\|\hat{S}_1 - S\|_\infty = 1$), which is singular (`¬ IsUnit Shat₁`);
    - $\hat{S}_2 = \mathrm{diag}(1/2, 1)$ ($\|\hat{S}_2 - S\|_\infty = 1/2$, on the half-budget boundary), where $\|\hat{y}_2 - y\|_\infty = 1 > 1/2 = \kappa_\infty(S)\|\hat{S}_2 - S\|_\infty$, confirming that the factor of $2$ is sharp;
    - $\hat{S}_3 = \mathrm{diag}(1/4, 1)$ ($\|\hat{S}_3 - S\|_\infty = 3/4$, outside the half-budget), where $\|\hat{y}_3 - y\|_\infty = 3 > 3/2$, violating the perturbation bound of Lemma 2.
  - `Papers.arxiv_2411_12127.posterior_estimate_error_bound` proves invertibility of $\hat{S}$ and the factor-$2$ relative perturbation bound under the sharp half-budget hypothesis $\frac{1 + \varepsilon}{1 - \varepsilon} \|\hat{S} - S\|_\infty \le 1 / 2$.

## Source & Attribution

- **Title**: *Fine-Grained Uncertainty Quantification via Collisions*
- **Author(s)**: Jesse Friedbaum, Sudarshan Adiga, Ravi Tandon
- **Copyright**: Copyright © 2026 Jesse Friedbaum, Sudarshan Adiga, Ravi Tandon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.12127 (`arXiv:2411.12127v1`); DOI: https://doi.org/10.1109/tit.2026.3675977; IEEE Transactions on Information Theory
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical definitions, propositions, lemmas, theorems, algorithms, and analytical Gaussian case studies in Jesse Friedbaum, Sudarshan Adiga, and Ravi Tandon, *"Fine-Grained Uncertainty Quantification via Collisions"* (`arXiv:2411.12127v1`, `main.tex`). All declarations are encapsulated inside `namespace Papers.arxiv_2411_12127` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## File Structure

- `Papers/arxiv_2411_12127.lean` — Umbrella module re-exporting all six formalization modules.
- `Papers/arxiv_2411_12127/PosteriorAndMatrix.lean` — Definitions 1–3 (`IsOneHotPosterior`, `classPrior`, `classCondMeasure`, `posteriorSliceMeasure`, `posteriorProb`, `IsClassCollision`, `collisionMatrix`), Proposition 1 (row stochasticity, prior-weighted symmetry, and uniform-prior double stochasticity), and Appendix 6.1.1 Besicovitch closed-ball posterior differentiation and density integral formulas.
- `Papers/arxiv_2411_12127/BayesAndCaseStudy.lean` — Definitions 4–9 (`confusionRecall`, `confusionPrecision`, `pbcKernel`, `probBayesErrorRate`, `bayesOptimalClassifier`, `bayesErrorRate`, `posteriorSim`, `collisionGramian`, `expectedSimVec`), confusion precision/recall identities, Cover–Hart bounds $\mathrm{BER} \le \mathrm{PBER} \le 2\,\mathrm{BER}$, and the binary uniform-prior collision-distance identity $D_{\mathrm{collision}}(f_1, f_2) = 1 - 2 S_{1, 2}$ connecting `collisionMatrix` to `InformationTheory.collisionDiv`.
- `Papers/arxiv_2411_12127/GramianRecovery.lean` — Stratified baseline collision matrix estimator and Algorithm 3 (`baselineCollisionStratified`, `integral_baselineCollisionStratified_eq_collisionMatrix`), strict diagonal dominance equivalences, the non-uniform 3-class non-uniqueness counterexample (`nonUniform_gramian_nonunique`), Gerschgorin circle theorem, positive semidefinite square-root uniqueness, Lemma 1 (`unique_diagDom_nonneg_symm_of_mul_transpose_eq`), and Theorem 1 (`collisionMatrix_eq_of_isRowDiagDominant_of_uniform`).
- `Papers/arxiv_2411_12127/ContrastiveEstimation.lean` — Row Gramian Fubini and pairwise Bayes classifier expectations, contrastive difference dataset cardinality $n^2$ and $1 - 1/K$ class imbalance (`differenceTrainingData_card`, `balanced_differenceTrainingData_zero_proportion`), population and empirical contrastive risks, unbiasedness of empirical row Gramians (`integral_empiricalGramianStratified_eq_of_posteriorSim`), and global minimizer uniqueness for Frobenius Gramian recovery (`unique_minimizer_gramianFitObjective_of_uniform`, Algorithm 1).
- `Papers/arxiv_2411_12127/PosteriorEstimation.lean` — Calibration insufficiency (`isWellCalibrated_const_classPrior`, `const_classPrior_ne_posteriorProb_nonUniformMeasureThree`), expected similarity vector estimator (`expectedSimVec_eq_collisionMatrix_mulVec`, `measureReal_abs_empiricalSimVec_sub_le_ge`), Theorem 3 (`posteriorProb_eq_inv_collisionMatrix_mulVec`), Algorithm 2 (`estimatePosterior`), Varah $\ell_\infty$ conditioning (`collisionMatrix_linfty_opNorm_inv_le`, `collisionMatrix_linftyCondNumber_le`), amended Lemma 2 perturbation bound (`posterior_estimate_error_bound`), amended Theorem 2 PAC generalization bounds (`contrastive_pac_bound_finite`, `contrastive_pac_bound_covering`), and formalized counterexamples (`erratum_rawContrastiveEmpiricalRisk_singular_and_biased`, `erratum_pac_rate_counterexample`, `erratum_lemma_error_bound_counterexamples`).
- `Papers/arxiv_2411_12127/GaussianWitnesses.lean` — Univariate symmetric Gaussians $\mathcal{N}(\pm \mu, 1)$ (hyperbolic-secant integral representation, $S_{0, 1}(0) = 1/2$, and $0 < S_{0, 1}(\mu) < 1/2$ for $\mu \ne 0$), multivariate isotropic Gaussian mixtures $\mathcal{N}(\mu_k, I_d)$ and Synthetic Scenario A ($d = 4, K = 3$), and a concrete well-separated 4D 3-class Gaussian mixture (`joint_main_theorems_witness`) jointly satisfying the hypotheses and conclusions of the main recovery, estimation, perturbation, and PAC theorems.
- `## Formalization Notes` — Detailed summary of the two formalization notes in `arXiv:2411.12127v1` and their formalized counterexamples and repairs.

## Source Correspondence

| Source Reference (`main.tex`) | Mathematical Content | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section 2.1, Defs. 1–2 | Posterior distribution $y(x)$ and one-hot class condition | `posteriorProb`, `posteriorProb_mem_stdSimplex`, `IsOneHotPosterior` |
| Section 2.1, Def. 3 & Prop. 1 | Collision matrix $S$, row/double stochasticity, symmetry | `IsClassCollision`, `collisionMatrix`, `collisionMatrix_mem_rowStochastic`, `collisionMatrix_isSymm_of_uniform`, `collisionMatrix_mem_doublyStochastic_of_uniform` |
| Appendix 6.1.1 | Besicovitch closed-ball differentiation & density formulas | `ae_tendsto_closedBall_posterior_mixtureJointMeasure`, `collisionMatrix_mixtureJointMeasure`, `collisionMatrix_mixtureJointMeasure_euclidean` |
| Section 2.2, Defs. 4–7 | Confusion precision/recall, PBC kernel, BER vs. PBER bounds | `confusionRecall_collisionMatrix`, `confusionPrecision_collisionMatrix`, `pbcKernel`, `bayesErrorRate_le_probBayesErrorRate`, `probBayesErrorRate_le_two_mul_bayesErrorRate` |
| Section 2.3, Def. 8 & Eq. (12) | Binary uniform-prior collision-distance identity | `collisionMatrix_binary_uniform_zero_one`, `one_sub_two_mul_collisionMatrix_binary_uniform_eq_collisionDiv` |
| Section 2.4, Def. 9 | Posterior similarity, row Gramian $G = S S^\top$, expected similarity $q(x)$ | `posteriorSim`, `collisionGramian`, `expectedSimVec` |
| Section 3.1, Alg. 3 | Baseline stratified collision matrix estimator | `baselineCollisionStratified`, `integral_baselineCollisionStratified_eq_collisionMatrix` |
| Section 3.1, App. 6.1.2 | Diagonal dominance, non-uniform counterexample, Gerschgorin, PSD $\sqrt{G}$ | `isStrictlyRowDiagDominant_collisionMatrix_iff_half_lt`, `nonUniform_gramian_nonunique`, `gershgorin_circle_theorem`, `unique_posSemidef_sqrt_of_sq_eq` |
| Section 3.1, Lemma 1 & Thm. 1 | Uniqueness of diagonally dominant symmetric Gramian root $S$ | `unique_diagDom_nonneg_symm_of_mul_transpose_eq`, `collisionMatrix_eq_of_isRowDiagDominant_of_uniform` |
| Section 3.2, Alg. 1 | Difference dataset imbalance, unbiased Gramians, Frobenius minimizer | `differenceTrainingData_card`, `balanced_differenceTrainingData_zero_proportion`, `integral_empiricalGramianStratified_eq_of_posteriorSim`, `unique_minimizer_gramianFitObjective_of_uniform` |
| Section 3.2, Thm. 2 | Repaired finite-class and covering-number contrastive PAC bounds | `contrastive_pac_bound_finite`, `contrastive_pac_bound_covering` |
| Section 4.1 | Calibration insufficiency ($y(x) \equiv \pi$ is well-calibrated) | `isWellCalibrated_const_classPrior`, `const_classPrior_ne_posteriorProb_nonUniformMeasureThree` |
| Section 4.2, Thm. 3 & Alg. 2 | $q(x) = S y(x)$, $y(x) = S^{-1} q(x)$, empirical $q(x)$ concentration | `expectedSimVec_eq_collisionMatrix_mulVec`, `posteriorProb_eq_inv_collisionMatrix_mulVec`, `estimatePosterior_eq_posteriorProb`, `measureReal_abs_empiricalSimVec_sub_le_ge` |
| Section 4.2, Lemma 2 & App. 6.1.3 | Varah conditioning $\kappa_\infty(S) \le \frac{1 + \varepsilon}{1 - \varepsilon}$ and repaired perturbation bound | `collisionMatrix_linftyCondNumber_le`, `posterior_estimate_error_bound` |
| Section 2.3 Fig. 3 & App. 6.2.1 | Univariate symmetric Gaussians $\mathcal{N}(\pm\mu, 1)$, Scenario A, joint witness | `collisionMatrix_gaussianSymmetricMixture_zero_one_eq_cosh`, `collisionMatrix_scenarioAMixtureThree_mem_doublyStochastic`, `joint_main_theorems_witness` |

## Scope and Notes

- **Empirical evaluations**: Numerical neural-network and CIFAR-10/100 benchmark plots in Section 5 and Appendix 6.2.1 (`Table I`, `Figs. 4–9`) report empirical experiments rather than mathematical theorems and are not formalized.
- **Formalization notes**: Two mathematical inaccuracies in the source preprint (Eq. (33) / Theorem 2 and Lemma 2 / Eq. (58)) are documented with formalized counterexamples and adjusted formulations in `## Formalization Notes`.
