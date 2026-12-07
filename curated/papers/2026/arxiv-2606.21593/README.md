# Geometric and Information Compression of Representations in Deep Learning (`arXiv:2606.21593v1`)

## Source & Attribution

- **Title**: *Geometric and Information Compression of Representations in Deep Learning*
- **Author(s)**: Linara Adilova, Henning Petzka, Asja Fischer, Bernhard C. Geiger
- **Copyright**: Copyright © 2026 Linara Adilova, Henning Petzka, Asja Fischer, Bernhard C. Geiger (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.21593 (`arXiv:2606.21593v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This package formalizes the theoretical definitions, propositions, theorems, variational decompositions, neural collapse clustering metrics, Difference-of-Entropies (DoE) estimator identities, rank correlation normalizations, and two-dimensional Gaussian toy encoder formulas from Adilova, Petzka, Fischer, and Geiger (*Geometric and Information Compression of Representations in Deep Learning*, `arXiv:2606.21593v1`). All declarations live strictly in `namespace Papers.arxiv_2606_21593`, built upon canonical `Mathlib`, `TauCeti`, and paper-independent `PaperLib` carriers.

Empirical deep-learning training runs and benchmark plots from `experiments.tex` and `appendix.tex` (`fig:mi_nc_ceb`, `fig:observations`, `fig:other_mi_correl`, `fig:other_mi_converg`, `fig:doe`, Tables 1–2, and `app:tab:seed_correlations`) are experimental rather than mathematical theorems; the mathematical framework underlying the theoretical plots (`fig:theoretical`) and DoE/CEB/NC1 equations is formalized in full.

## Formalization Notes

None.

## Reusable `PaperLib` Contributions

Two paper-independent `PaperLib` leaf modules were authored/used for this formalization:

- `PaperLib.NumericalAnalysis.NeuralNetwork.Analytic`: real-analyticity of `Real.tanh`, `Real.exp`, logistic sigmoid, coordinatewise `NeuralNetwork.multidimAct`, `AffineLayer.eval`, `ANNChain.realize`, and `ANN.realize`.
- `PaperLib.Geometry.RealAnalytic.LogIntegrability`: local and compact-set Lebesgue integrability of $\log |f(x)|$ against bounded compactly supported densities for non-identically-zero real-analytic functions $f : \mathbb{R}^n \to \mathbb{R}$.

## Package Modules

- `Papers/arxiv_2606_21593.lean` — root export importing all submodules
- `Papers/arxiv_2606_21593/Defs.lean` — paper-specific definitions (`sigmoid`, `hadamardProd`, `dropoutRepresentation`, `classMean`, `classVariance`, `ncStatistic`, `geometricRegularizer`, `cebExpectedVariationalKL`, `doeMarginalEntropyEst`, `doeCondEntropyEst`, `doeMutualInfoEst`, `softplus`, `logisticPDF`, `factorizedLogisticPDF`, `logisticBatchNLL`, `gaussianToyCondMI`, `minMaxNormalizedRank`, `samplePearsonCorr`)
- `Papers/arxiv_2606_21593/FiniteMI.lean` — Proposition 1, Theorem 1, Data Processing Remark, and joint-hypothesis witness
- `Papers/arxiv_2606_21593/VariationalAndDoE.lean` — CEB variational KL decomposition, Markov class-cardinality bound, DoE entropy/MI bounds, Logistic NLL & normalization, contrastive DoE objective, and CEB/Markov witness
- `Papers/arxiv_2606_21593/NeuralCollapseAndToyModel.lean` — NC1 clustering properties, bounded `tanh` regularizer, 2D Gaussian toy encoder mutual information & total variance (plus bijection invariance), rank/Pearson bounds, and NC/Gaussian witness

## Claim-to-Formalization Correspondence

| Source Reference (`arXiv:2606.21593v1`) | Mathematical Content | Lean 4 Declaration (`Papers.arxiv_2606_21593.*`) |
| --- | --- | --- |
| `appendix.tex:51-53` | $\mathbb{E}[\log |f(X)|]$ is finite for nonzero real-analytic $f$ / DNN `Φ` and bounded compactly supported density $p$ | `prop_finiteExp`, `prop_finiteExp_ann` (`FiniteMI.lean`) |
| `methodology.tex:41-44` | $I(X; Z) < \infty$ for $Z = f(X) \circ D(X)$ under real-analytic $f$ / `Φ` and bounded conditional second moments & differential entropies | `thm_finiteMI_analytic`, `thm_finiteMI`, `productCoordinateKernel` (`FiniteMI.lean`) |
| `methodology.tex:55` (Remark) | Data processing finiteness $I(X; W) < \infty$ for Markov $X \to Z \to W$ or deterministic $W = g(Z)$ | `dataProcessing_dropout_finiteMI`, `dataProcessing_dropout_comp_finiteMI` (`FiniteMI.lean`) |
| `methodology.tex:67-75` | $\mathbb{E}[D_{\mathrm{KL}}(e_{Z \mid X} \Vert q_{Z \mid Y})] = I(X; Z \mid Y) + \mathbb{E}[D_{\mathrm{KL}}(p_{Z \mid Y} \Vert q_{Z \mid Y})]$ and tightness iff | `cebExpectedVariationalKL_eq_condMutualInfoRV_add`, `condMutualInfoRV_le_cebExpectedVariationalKL`, `cebExpectedVariationalKL_eq_condMutualInfoRV_iff` (`VariationalAndDoE.lean`) |
| `methodology.tex:103-104` | Markov chain $Y \to X \to Z$ identity $I(X; Z) = I(Z; Y) + I(X; Z \mid Y)$ and bound $I(Z; Y) \le \log c$ | `markov_mutualInfoRV_eq_add`, `mutualInfoRV_le_log_card`, `condMutualInfoRV_le_mutualInfoRV_of_markov`, `mutualInfoRV_le_condMutualInfoRV_add_log_card` (`VariationalAndDoE.lean`) |
| `appendix.tex:207-263` (`Why DoE?`) | DoE negative cross-entropy estimators, marginal & conditional KL decompositions, entropy upper bounds, and MI lower-bound bias identity | `doeMarginalEntropyEst_eq_relDiffEntropy_add_klDiv`, `doeMarginalEntropyEst_eq_toReal_add_toReal`, `relDiffEntropy_le_doeMarginalEntropyEst`, `relDiffEntropy_eq_doeMarginalEntropyEst_iff`, `doeCondEntropyEst_eq_condDiffEntropyReal_add_klDiv`, `doeCondEntropyEst_ge`, `doeCondEntropy_le_add_expected_klDiv`, `doeMutualInfoEst_decomp`, `doeMutualInfoEst_le_toReal_mutualInfo_euclidean`, `doeMutualInfoEst_le_of_kl_le` (`VariationalAndDoE.lean`) |
| `appendix.tex:274-318` (`Why DoE?`) | Logistic PDF, factorized negative log-likelihood, batch softplus identity, and normalization $\int p = 1$ | `neg_log_logisticPDF`, `neg_log_factorizedLogisticPDF`, `logisticBatchNLL_eq_mean_neg_log_factorizedLogisticPDF`, `integral_logisticPDF_eq_one` (`VariationalAndDoE.lean`) |
| `appendix.tex:406-419` (eq. (10)) | Multi-sample contrastive conditional DoE objective $\mathcal{L}_{\mathrm{cond}} \le 0$ | `doeContrastiveObj`, `doeContrastiveObj_nonpos` (`VariationalAndDoE.lean`) |
| `methodology.tex:111-114` | NC1 clustering statistic: non-negativity, zero-collapse iff, translation & scale invariance | `classVariance_nonneg`, `classVariance_eq_zero_iff`, `ncStatistic_nonneg`, `ncStatistic_eq_zero_of_collapsed`, `ncStatistic_eq_zero_iff`, `ncStatistic_translation_invariant`, `ncStatistic_scale_invariant` (`NeuralCollapseAndToyModel.lean`) |
| `methodology.tex:136` | Geometric regularizer $\lambda \tanh(\alpha\,\mathrm{NC})$ boundedness and monotonicity | `abs_geometricRegularizer_le`, `abs_geometricRegularizer_lt`, `geometricRegularizer_strictMono` (`NeuralCollapseAndToyModel.lean`) |
| `appendix.tex:460-476` (, eq. (11), `fig:theoretical`) | 2D Gaussian toy encoder $I(X; Z \mid Y) = I(U; Z \mid Y) = I(U; Z) = \log(1 + \sigma_z^2 / \sigma_n^2)$, total variance $2(\sigma_z^2 + \sigma_n^2)$, monotonicity, and limits | `gaussianToyEncoderLaw`, `mutualInfo_gaussianToyModel`, `condMutualInfoRV_gaussianToyModel`, `condMutualInfoRV_comp_measurableEquiv_left`, `gaussianToyTotalVariance`, `gaussianToyCondMI_pos`, `gaussianToyCondMI_strictMono_left`, `gaussianToyCondMI_strictAnti_right`, `tendsto_gaussianToyCondMI_atTop_right`, `tendsto_gaussianToyCondMI_zero_left` (`NeuralCollapseAndToyModel.lean`) |
| `appendix.tex:115-119` | Min-max rank normalization in $[0, 1]$ and Pearson correlation bounds in $[-1, 1]$ | `minMaxNormalizedRank_mem_Icc`, `samplePearsonCorr_mem_Icc`, `samplePearsonCorr_self`, `samplePearsonCorr_neg_right` (`NeuralCollapseAndToyModel.lean`) |
| Joint-hypothesis witnesses | Non-degenerate joint witnesses for Theorem 1, CEB/Markov, and NC1/Gaussian toy model | `exists_finiteMI_witness` (`FiniteMI.lean`), `exists_ceb_and_markov_witness` (`VariationalAndDoE.lean`), `exists_nc_and_gaussian_toy_witness` (`NeuralCollapseAndToyModel.lean`) |
