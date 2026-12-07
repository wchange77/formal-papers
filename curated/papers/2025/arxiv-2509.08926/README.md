# Similarity-based Outlier Detection for Noisy Object Re-Identification Using Beta Mixtures

- **Authors**: Waqar Ahmad, Evan Murphy, Vladimir A. Krylov
- **Source**: [`arXiv:2509.08926v1`](https://arxiv.org/abs/2509.08926)

## Overview and Scope

This directory contains a complete Lean 4 formalization of the mathematical definitions, lemmas,
propositions, and theorems of *"Similarity-based Outlier Detection for Noisy Object
Re-Identification Using Beta Mixtures"* (`arXiv:2509.08926v1`), verified in Lean under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

The formalization covers:

1. **Section III — Outlier Detection (`\label{sec:OD}`, `OutlierDetection.lean`)**:
   - Pairwise cosine similarity $\mathrm{sim}(x, y) = \langle x, y \rangle / (\|x\|\,\|y\|)$ on
     any real inner product space (`cosineSimilarity`), symmetry, scale invariance, self-similarity,
     angle-cosine identity (`cosineSimilarity_eq_cos_angle`), positive-collinearity characterization
     (`cosineSimilarity_eq_one_iff`), Cauchy–Schwarz bounds in $[-1, 1]$, and $[0, 1]$ bounds for
     non-negative inner products and non-negative `EuclideanSpace` vectors
     (`cosineSimilarity_mem_Icc_of_nonneg`).
   - **Eq. (1)**: the Beta density $f(x; \alpha, \beta)$ via the Gamma
     function (`betaPDFReal_eq_gamma_div_gamma`), integral normalization on $[0, 1]$, explicit forms
     for the skewed initializations $\mathrm{Beta}(1, 5)$ and $\mathrm{Beta}(5, 1)$, and their means
     $1/6$ and $5/6$ (`integral_id_betaMeasure_one_five`, `integral_id_betaMeasure_five_one`).
   - **Eq. (2)**: two-component Beta mixture density and measure
     $F_{\mathrm{observed}}(x) = \omega_0 f(x; \alpha_0, \beta_0) + \omega_1 f(x; \alpha_1, \beta_1)$
     (`betaMixturePDF`, `twoBetaMixture`, `twoBetaMixtureMeasure`), probability-simplex bridge to
     `TauCeti.Probability.finiteMixtureMeasure` (`twoWeightSimplex`,
     `twoBetaMixtureMeasure_eq_finiteMixtureMeasure`), density and CDF characterizations
     (`twoBetaMixtureMeasure_eq_withDensity`, `cdf_twoBetaMixtureMeasure`), component-swap and
     $x \mapsto 1 - x$ reflection symmetries, positivity on $(0, 1)$, and integral normalization.
   - **Eqs. (3)–(5)**:
     E-step posterior responsibilities $\gamma_0(x_i), \gamma_1(x_i)$ (`posteriorProb0`,
     `posteriorProb1`), partition of unity $\gamma_0 + \gamma_1 = 1$, strict $(0, 1)$ bounds,
     $0.5$-threshold likelihood-ratio equivalence (`one_half_le_posteriorProb0_iff`), M-step sample
     log-likelihood (`betaLogLikelihood`, `betaLogLikelihood_eq`), digamma score derivatives and
     MLE stationarity (`hasDerivAt_betaLogLikelihood_left`, `hasDerivAt_betaLogLikelihood_right`,
     `betaMleStationarity_left`, `betaMleStationarity_right`), method-of-moments inversion
     (`betaMomConcentration`, `betaMomAlpha`, `betaMomBeta`, `betaMomAlpha_betaMeasure`,
     `betaMomBeta_betaMeasure`), hard-thresholded component assignment (`assignedComponent`), and
     updated class priors (`updatedMixtureWeight`).
   - **Algorithm 1**: initial weights and skewed Beta parameters
     (`odInitWeight`, `odInitAlpha`, `odInitBeta`), selective component shape updates
     (`selectiveShapeUpdate`, freezing component $0$ on `D₀` and component $1$ on `D₁`), EM weight
     steps (`emWeightStep`), trim count $\lfloor \omega n \rfloor$ (`outlierTrimCount`), and tail
     filtering (`IsTopTailFilter`, `IsBottomTailFilter`, `topTailFiltered`, `bottomTailFiltered`,
     `exists_topTailFilter`, `exists_bottomTailFilter`).
2. **Section IV — Beta Mixtures Identifiability (`\label{sec:Beta}`, `GammaMellin.lean`,
   `Identifiability.lean`)**:
   - **Lemma 1**: the iterated Gamma functional equation and residue limit
     $$\lim_{\varepsilon \to 0^+} \varepsilon \Gamma(-n + \varepsilon) = \frac{(-1)^n}{n!}$$
     for all $n \in \mathbb{N}$ (`gamma_one_add_eq_prod_mul_gamma_neg_add`, `mul_gamma_neg_add_eq`,
     `tendsto_mul_gamma_neg_add`).
   - **Eq. (6)** **and analytic continuation**: real and complex Beta Mellin
     transforms (`betaMellin`, `integral_Icc_rpow_mul_betaPDFReal`, `betaMellinC`,
     `mellin_indicator_Icc_betaPDFReal`) and mixture Mellin transforms (`twoBetaMixtureMellin`,
     `integral_Icc_rpow_mul_twoBetaMixture`, `twoBetaMixtureMellinC`,
     `mellin_indicator_Icc_twoBetaMixture`), complex-analyticity off the real pole lattice
     (`realPoleSet`, `analyticOnNhd_betaMellinC`, `analyticOnNhd_twoBetaMixtureMellinC`),
     preconnectedness of $\mathbb{C} \setminus P$ (`isPreconnected_compl_ofReal_image`), and
     Identity Theorem transfer (`twoBetaMixtureMellinC_eqOn_of_density_eqOn`,
     `eventuallyEq_twoBetaMixtureMellin_nhdsGT`).
   - **Singularity sets and Mellin residue recovery**: rational Gamma reduction and cardinality
     $|S_{\alpha, \beta}| = \beta$ when $\beta \in \mathbb{Z}_{>0}$ (`gamma_div_gamma_add_nat`,
     `betaMellinSingularities_natCast`, `ncard_betaMellinSingularities_natCast`), disjointness
     when $a_1 - a_2 \notin \mathbb{Z}$ (`disjoint_betaMellinSingularities`), pole-maximum
     identities (`isGreatest_union_betaMellinSingularities`,
     `isGreatest_sdiff_betaMellinSingularities`), residue limits at $t_n = 1 - a_1 - n$
     (`tendsto_sub_mul_twoBetaMixtureMellin`), and parameter recovery formulas $b_1 = 1 - R_1 / R_0$
     and $\pi = R_0 \Gamma(a_1)\Gamma(b_1)/\Gamma(a_1 + b_1)$ (`mellinResidueValue_one_div_zero`,
     `recoverB_from_mellinResidueValue`, `recoverPi_from_mellinResidueValue`).
   - **Theorem 1** **and sharpness counterexample**: unique identifiability of two
     Beta components up to label permutation whenever $(a_1, b_1), (a_2, b_2) \in \mathbb{R}_{>0}^2$,
     $\pi \in (0, 1)$, and $(a_1, b_1) - (a_2, b_2) \notin \mathbb{Z}^2$, proved via Mellin
     analytic continuation and residue recovery (`IsIdentifiableTwoBetaMixture`,
     `isIdentifiableTwoBetaMixture_of_sub_notMem_int_prod`, `twoBetaMixture_eq_iff`,
     `twoBetaMixtureMeasure_eq_iff`), impossibility of collapsing to a single Beta distribution
     (`not_exists_single_betaPDFReal_eq_twoBetaMixture`), and the explicit counterexample
     $$\frac{1}{2} f(x; 2, 2) + \frac{1}{2} f(x; 2, 3)
       = \frac{1}{4} f(x; 3, 2) + \frac{3}{4} f(x; 2, 3)$$
     (`twoBetaMixture_nonidentifiable_counterexample`,
     `not_isIdentifiableTwoBetaMixture_two_two_two_three`).
   - **Theorem 2**: countability, measurability, and Lebesgue measure zero of
     `integerShiftSet` and `jointIntegerShiftSet` (`countable_integerShiftSet`,
     `volume_integerShiftSet`, `volume_jointIntegerShiftSet`), Lebesgue almost-everywhere
     identifiability (`ae_isIdentifiableTwoBetaMixture`, `ae_isIdentifiableTwoBetaMixture_joint`,
     `ae_isIdentifiableTwoBetaMixture_joint_forall`), probability-$1$ identifiability across
     atomless, absolutely continuous, product 4D, and 5D parameter distributions
     (`prob_isIdentifiableTwoBetaMixture_eq_one`,
     `prob_isIdentifiableTwoBetaMixture_eq_one_of_absolutelyContinuous`,
     `prob_isIdentifiableTwoBetaMixture_joint_eq_one_of_absolutelyContinuous`,
     `prob_isIdentifiableTwoBetaMixture_joint_eq_one_of_prod`,
     `prob_isIdentifiableTwoBetaMixture_joint5_eq_one_of_absolutelyContinuous`), and an explicit
     intended-domain witness (`isIdentifiableTwoBetaMixture_witness`).
3. **Section V — Siamese Architecture and Loss Functions (`\label{sec:arch}`,
   `LossesAndMetrics.lean`)**:
   - **Eq. (7)**: Binary Cross-Entropy (`bceSampleLoss`,
     `binaryCrossEntropyLoss`), non-negativity, binary specializations, and Gibbs/KL optimality
     (`bceSampleLoss_self_le`, `bceSampleLoss_eq_self_iff`).
   - **Eq. (8)**: Contrastive loss (`contrastiveSampleLoss`,
     `contrastiveLoss`), feature-space norm bridges (`contrastiveFeatureSampleLoss`,
     `contrastiveFeatureLoss`), zero-loss characterizations, and the unit-sphere identity
     $\|u - v\|^2 = 2(1 - \mathrm{sim}(u, v))$ (`norm_sub_sq_eq_two_mul_one_sub_cosineSimilarity`).
   - **Eq. (9)**: Cosine Embedding loss
     (`cosineEmbeddingSampleLoss`, `cosineEmbeddingLoss`), feature-space bridges, non-negativity
     via Cauchy–Schwarz, and collinearity / zero-loss characterizations
     (`cosineEmbeddingFeatureSampleLoss_one_eq_zero_iff`).
   - **Eq. (10)**: Weighted total loss (`totalLoss`, `datasetTotalLoss`,
     `datasetTotalFeatureLoss`), non-negativity, and zero-loss equivalence for
     $\lambda \in (0, 1)$ (`totalLoss_eq_zero_iff`).
4. **Section VI-A — Evaluation Metrics (`\label{sec:exp}`, `LossesAndMetrics.lean`)**:
   - Precision at rank $k$ (`precisionAt`), Average Precision (`averagePrecision`, $[0, 1]$ bounds
     and perfect-ranking optimality `averagePrecision_eq_one_of_top_ranked`), Mean Average Precision
     (`meanAveragePrecision`), Rank-$k$ matching accuracy (`rankKAccuracy`), and ranked-list hit
     indicators (`rankKHit`, range bounds, and monotonicity in $k$).

Sections VI-A (post-metrics) through VII describe benchmark datasets (CUHK03, Market1501, and
VeRi-776), synthetic random and pattern label-noise protocols, PyTorch architecture hyperparameters,
experimental tables, and future-work discussion, which contain no formal mathematical statements.

## Section-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section III (Cosine similarity) | `Papers/arxiv_2509_08926/OutlierDetection.lean` | `cosineSimilarity`, `cosineSimilarity_eq_cos_angle`, `cosineSimilarity_eq_one_iff`, `abs_cosineSimilarity_le_one`, `cosineSimilarity_mem_Icc_of_nonneg` |
| Section III, Eq. (1) | `Papers/arxiv_2509_08926/OutlierDetection.lean` | `betaPDFReal_eq_gamma_div_gamma`, `integral_Icc_betaPDFReal_eq_one`, `betaPDFReal_one_five`, `betaPDFReal_five_one`, `integral_id_betaMeasure_one_five`, `integral_id_betaMeasure_five_one` |
| Section III, Eq. (2) | `Papers/arxiv_2509_08926/OutlierDetection.lean` | `betaMixturePDF`, `twoBetaMixture`, `twoBetaMixtureMeasure`, `twoWeightSimplex`, `twoBetaMixtureMeasure_eq_finiteMixtureMeasure`, `twoBetaMixtureMeasure_eq_withDensity`, `cdf_twoBetaMixtureMeasure` |
| Section III, Eqs. (3)–(5) (EM E/M-step) | `Papers/arxiv_2509_08926/OutlierDetection.lean` | `posteriorProb0`, `posteriorProb1`, `one_half_le_posteriorProb0_iff`, `betaLogLikelihood`, `hasDerivAt_betaLogLikelihood_left`, `betaMleStationarity_left`, `betaMomAlpha_betaMeasure`, `assignedComponent`, `updatedMixtureWeight` |
| Section III, Alg. 1 | `Papers/arxiv_2509_08926/OutlierDetection.lean` | `odInitWeight`, `odInitAlpha`, `odInitBeta`, `selectiveShapeUpdate`, `emWeightStep`, `outlierTrimCount`, `topTailFiltered`, `bottomTailFiltered`, `exists_topTailFilter`, `exists_bottomTailFilter` |
| Section IV, Lemma 1 | `Papers/arxiv_2509_08926/GammaMellin.lean` | `gamma_one_add_eq_prod_mul_gamma_neg_add`, `mul_gamma_neg_add_eq`, `prod_range_neg_succ`, `tendsto_mul_gamma_neg_add` |
| Section IV, Eq. (6) & residues | `Papers/arxiv_2509_08926/GammaMellin.lean` | `betaMellin`, `betaMellinC`, `integral_Icc_rpow_mul_betaPDFReal`, `mellin_indicator_Icc_betaPDFReal`, `twoBetaMixtureMellinC_eqOn_of_density_eqOn`, `eventuallyEq_twoBetaMixtureMellin_nhdsGT`, `betaMellinSingularities`, `tendsto_sub_mul_twoBetaMixtureMellin`, `recoverB_from_mellinResidueValue`, `recoverPi_from_mellinResidueValue` |
| Section IV, Theorem 1 | `Papers/arxiv_2509_08926/Identifiability.lean` | `IsIdentifiableTwoBetaMixture`, `isIdentifiableTwoBetaMixture_of_sub_notMem_int_prod`, `twoBetaMixture_eq_iff`, `twoBetaMixtureMeasure_eq_iff`, `not_exists_single_betaPDFReal_eq_twoBetaMixture` |
| Section IV, Non-identifiability counterexample | `Papers/arxiv_2509_08926/Identifiability.lean` | `twoBetaMixture_nonidentifiable_counterexample`, `not_isIdentifiableTwoBetaMixture_two_two_two_three` |
| Section IV, Theorem 2 | `Papers/arxiv_2509_08926/Identifiability.lean` | `integerShiftSet`, `jointIntegerShiftSet`, `volume_integerShiftSet`, `volume_jointIntegerShiftSet`, `ae_isIdentifiableTwoBetaMixture_joint`, `prob_isIdentifiableTwoBetaMixture_eq_one`, `prob_isIdentifiableTwoBetaMixture_joint_eq_one_of_absolutelyContinuous`, `prob_isIdentifiableTwoBetaMixture_joint_eq_one_of_prod`, `prob_isIdentifiableTwoBetaMixture_joint5_eq_one_of_absolutelyContinuous`, `isIdentifiableTwoBetaMixture_witness` |
| Section V, Eqs. (7)–(10) | `Papers/arxiv_2509_08926/LossesAndMetrics.lean` | `bceSampleLoss`, `bceSampleLoss_self_le`, `binaryCrossEntropyLoss`, `contrastiveLoss`, `contrastiveFeatureLoss`, `norm_sub_sq_eq_two_mul_one_sub_cosineSimilarity`, `cosineEmbeddingLoss`, `cosineEmbeddingFeatureSampleLoss_one_eq_zero_iff`, `totalLoss`, `datasetTotalFeatureLoss`, `totalLoss_eq_zero_iff` |
| Section VI-A (Evaluation metrics) | `Papers/arxiv_2509_08926/LossesAndMetrics.lean` | `precisionAt`, `averagePrecision`, `averagePrecision_eq_one_of_top_ranked`, `meanAveragePrecision`, `rankKAccuracy`, `rankKHit`, `rankKAccuracy_list_mono` |

## Source & Attribution

- **Title**: *Similarity-based Outlier Detection for Noisy Object Re-Identification Using Beta Mixtures*
- **Authors**: Waqar Ahmad, Evan Murphy, Vladimir A. Krylov
- **Source**: [https://arxiv.org/abs/2509.08926](https://arxiv.org/abs/2509.08926) (formalized version: `arXiv:2509.08926v1`)
- **Copyright**: Copyright © 2025 Waqar Ahmad, Evan Murphy, and Vladimir A. Krylov, retained under CC BY 4.0.
- **License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) (full legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Disclaimer of Warranties**: The original work is provided "as-is" and "as-available" without warranties of any kind, as set forth in Section 5 of the [CC BY 4.0 Legal Code](https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2509_08926/`, the umbrella file `Papers/arxiv_2509_08926.lean`, and the accompanying documentation (`README.md`) are an AI-generated formalization adapted from the source preprint by translating its mathematical definitions, lemmas, and theorems into machine-checked Lean 4 code.
- **Non-Endorsement**: Nothing in this formalization constitutes or implies permission to assert or imply that the original authors or attribution parties endorse this adaptation or its use.
