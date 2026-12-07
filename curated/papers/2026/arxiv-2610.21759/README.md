# Model-Driven Deep Learning for Distributed Detection with Low-Bit Quantization

Lean 4 formalization of Wei Guo, Meng He, Chuan Huang, Hengtao He, Shenghui Song, Jun Zhang, and Khaled B. Letaief, *Model-Driven Deep Learning for Distributed Detection with Low-Bit Quantization* (`arXiv:2610.21759v1`).

## Source & Attribution

- **Title**: *Model-Driven Deep Learning for Distributed Detection with Low-Bit Quantization*
- **Author(s)**: Wei Guo, Meng He, Chuan Huang, Hengtao He, Shenghui Song, Jun Zhang, Khaled B. Letaief
- **Copyright**: Copyright © 2026 Wei Guo, Meng He, Chuan Huang, Hengtao He, Shenghui Song, Jun Zhang, Khaled B. Letaief (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.21759 (`arXiv:2610.21759v1`); arXiv cs.IT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations are isolated inside `namespace Papers.arxiv_2610_21759`.
- **Formalized mathematical scope**: Covers all theoretical definitions, derivations, lemmas, propositions, and theorems in Sections II–V (`sec:model_problem`, `sec:quantizer_FC_design`, `sec:multi_bit`, `sec:training_pmf_estimation`) and Appendices A–E of `arXiv:2610.21759v1` (`jsac_final.tex`), together with the analytical random-polarity Gaussian mixture signal-presence model in Section VI (`sec:simulation`, eqs. (47)–(49)). Empirical Monte Carlo error-rate simulations and PyTorch/Adam neural training experiments reported in Section VI are empirical benchmarks and are not formalized.

## Module Overview

| Paper Section / Appendix | Lean Module | Key Formalized Results |
|:--- |:--- |:--- |
| Section II (`sec:model_problem`), Appendix A | [`SystemModel.lean`](Papers/arxiv_2610_21759/SystemModel.lean) | Probabilistic quantizer Markov kernels, product message factorization (`jointCondMsgProb_eq_prod`), MAP decision rule and MAPDEP (`mapDetectionErrorProb`), Bayesian optimality of MAP (`mapDetectionErrorProb_le_detectionErrorProb`), network Chernoff information (`networkChernoffInfo`), identical-quantizer supremum invariance (**Lemma 1**, `identical_quantizer_sup_networkChernoffInfo`), and `Uniform(0, 1)` dithered thresholding (`real_measure_binaryDitherQuantize_eq_one`). |
| Section III (`sec:quantizer_FC_design`), Appendices B–C | [`BinaryQuantization.lean`](Papers/arxiv_2610_21759/BinaryQuantization.lean) | Binomial closed-form MAPDEP under identical binary quantization (**Proposition 1**, `mapdep_binary_eq_binomial_sum`), binary probability-controller Markov kernel (`binaryControllerKernel`) and training loss (`binaryTrainingLoss`), sample-mean fusion optimality (**Theorem 1**, `binary_mean_fusion_opt`), and analytical MAP posterior and log-posterior odds detector (`binaryAnalyticalMapRule_eq_mapDecisionRule`). |
| Section IV.A (`sec:multi_bit`), Appendix D | [`TreeQuantizer.lean`](Papers/arxiv_2610_21759/TreeQuantizer.lean) | Index-to-bit bijection (`codewordEquivIndex`), level-order complete binary decision tree traversal (`treeNodeAt`) and prefix injectivity (`treeNodeAt_eq_iff`), model-induced codeword and level PMFs (`treeLevelProb`), equivalence of sequential dithering with independent `Uniform(0, 1)` dither variables (**Proposition 2**, `sequential_dithering_eq_treeLevelProb`), and tree-controller Markov kernels (`treeControllerKernel`). |
| Section IV.A–B (`sec:multi_bit`), Appendix E | [`MultiBitDetection.lean`](Papers/arxiv_2610_21759/MultiBitDetection.lean) | Count-vector simplex cardinality (`card_countSimplex`), multinomial likelihood and fiber counting (`card_levelCountVec_fiber`), multi-bit MAPDEP (`mapdep_multibit_eq_count_sum`), general Chernoff bound (`multibitMapdep_le_chernoff`), Bhattacharyya upper bound (`multibitMapdep_le_bhattacharyya`), mean one-hot fusion optimality (**Theorem 2**, `multibit_mean_fusion_opt`), and analytical multi-bit MAP posterior and log-posterior odds detector (`multibitAnalyticalMapRule_eq_mapDecisionRule`). |
| Sections V & VI (`sec:training_pmf_estimation`, `sec:simulation`) | [`TrainingAndPlugIn.lean`](Papers/arxiv_2610_21759/TrainingAndPlugIn.lean) | Mini-batch empirical PMFs and training objectives (`binaryEmpiricalLoss`, `multibitEmpiricalLoss`), monotone equivalence to the Bhattacharyya surrogate (`multibitEmpiricalLoss_le_iff_bhattacharyya_le`), post-training Laplace-smoothed PMF estimation (`smoothedPMFEstimate`), plug-in log-posterior odds and MAP rule (`pluginLogPosteriorOdds_two_eq_binary`, `pluginMapRule_eq_analytical_of_exact`), and random-polarity Gaussian mixture signal-presence instantiation (`randomPolarity_intended_domain_nonvacuity`). |
| Top-level export | [`../arxiv-2610.21759.lean`](Papers/arxiv_2610_21759/) | Re-exports all five modules. |
