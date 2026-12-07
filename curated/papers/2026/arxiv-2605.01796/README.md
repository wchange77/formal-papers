# Beyond ECE: Calibrated Size Ratio, Risk Assessment, and Confidence-Weighted Metrics (`arXiv:2605.01796v1`)

Lean 4 formalization of the mathematical theory in *"Beyond ECE: Calibrated Size Ratio, Risk Assessment, and Confidence-Weighted Metrics"* (`arXiv:2605.01796v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

- **Paper**: Fernando Martin-Maroto, Nabil Abderrahaman, Gonzalo G. de Polavieja, *"Beyond ECE: Calibrated Size Ratio, Risk Assessment, and Confidence-Weighted Metrics"*, `arXiv:2605.01796v1` (https://arxiv.org/abs/2605.01796).

None.

## Source & Attribution

- **Title**: *Beyond ECE: Calibrated Size Ratio, Risk Assessment, and Confidence-Weighted Metrics*
- **Author(s)**: Fernando Martin-Maroto, Nabil Abderrahaman, Gonzalo G. de Polavieja
- **Copyright**: Copyright © 2026 Fernando Martin-Maroto, Nabil Abderrahaman, Gonzalo G. de Polavieja (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.01796 (`arXiv:2605.01796v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification

- **Axiom footprint**: Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero external megatheorems and zero open-conjecture hypotheses.
- **Formalized mathematical scope**: Covers all 8 numbered Definitions, all 16 numbered Propositions, and the numbered Corollary across Section 2 (Methodology) and the Appendix of `BeyondECE.tex`, together with the inline analytical bounds, sharpness remarks, and counterexamples. Empirical benchmark experiments on synthetic distributions and UCI/CIFAR-10/MNIST datasets (Section 3 and Appendix tables/figures) are numerical evaluations outside formal theorem scope.
- **Formalization notes**: None; see `## Formalization Notes`.

## Module Map

All declarations reside in `namespace Papers.arxiv_2605_01796` and are exported by [`Papers/arxiv_2605_01796.lean`](Papers/arxiv_2605_01796/):

- [`Defs.lean`](Papers/arxiv_2605_01796/Defs.lean): Multi-class confidence assignments (`def:conf_assignment_setup`), Calibrated Size Ratio (`def:cal_dif`) and Gaussian risk score $P_{\mathrm{risk}} = \Phi(z)$, perfect limitwise calibration (`def:limit_calibration`), perfect pointwise calibration (`def:perfect_pointwise_calibration`), confidence-weighted accuracy (`def:cwA`), and the confidence-weighted confusion matrix (`definition:cw_CM`), bridged to `ProbabilityTheory.uniformOn`, `ProbabilityTheory.covariance`, `ProbabilityTheory.classificationAccuracy`, `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.cdf`, and `Statistics.binaryAccuracy`.
- [`CalibratedSizeRatio.lean`](Papers/arxiv_2605_01796/CalibratedSizeRatio.lean): Conditional confidence-fiber expansion (`eq:CSR_conditional`), pointwise calibration implying $\mathrm{CSR} = 1$ (`theorem:PerfectCal_is_CSR_one`), sharpness of $\mathrm{conf}_i < 1$, Jensen inequality lower bound on CSR (`proposition:jensen_CSR`), and upper bound $\mathbb{E}_{\mathcal{D}}[\mathrm{conf}_i \mid \hat{y}_i \neq y_i] \le \bar{p}$ when $\mathrm{CSR} = 1$ (`proposition:_average_of_confidences for_incorrect_under_CSR_one`).
- [`ExpectedCalibrationError.lean`](Papers/arxiv_2605_01796/ExpectedCalibrationError.lean): Empirical bin accuracy and confidence, equal-width interval partitions and Expected Calibration Error (`def:ece_bins`), indicator-sum representation (`theorem:ECE_from_indicator`), zero-bin-width limit implying $\mathrm{CSR} = 1$ (`theorem:bin_size_zero_and_ECE_zero_is_CSR_one`), and existence of strict confidence profiles achieving $\mathrm{ECE} < 1/N$ while $\mathrm{CSR} > \Lambda$ (`theorem:csr_and_ece_ortogonality`).
- [`LimitwiseCalibration.lean`](Papers/arxiv_2605_01796/LimitwiseCalibration.lean): Measure-theoretic properties under perfect limitwise calibration, including automatic $L^1$ integrability of single-sample CSR scores, conditional and finite-sample unbiasedness $\mathbb{E}[\mathrm{CSR}] = 1$ plus strong-law convergence $\mathrm{CSR}_N \to 1$ a.s. (`theorem:PerfectCal_is_CSR_one_limitwise`), exact variance and standard deviation via `ProbabilityTheory.condVar` and the law of total variance (`theorem:std_csr_under_perfect_limitwise`), and strong-law consistency of the empirical plug-in standard deviation.
- [`ConfusionMetrics.lean`](Papers/arxiv_2605_01796/ConfusionMetrics.lean): Covariance representation of $\mathrm{cwA}$ (`prop:cwA_covariance`), simultaneous pointwise calibration and zero covariance of flat $\bar{p}$ confidences (`corollary:calibrated_yet_uselss`), the four structural confusion-matrix identities (`proposition:cw_basic_relations`), Zariski-density polynomial and rational identity transfer from classical to confidence-weighted confusion metrics (`theorem:generalized_metrics`), per-class sum expression for $\mathrm{cwA}$ (`cwa_from_standard_metrics` / `theorem:cwA_sum_of_TP`), and macro-averaged per-class accuracy $\sum_{k=1}^K \mathrm{cwAcc}^{(k)} = (K - 2) + 2\,\mathrm{cwA}$ (`theorem:cwA_macro`).
- [`ConfidenceWeightedAuc.lean`](Papers/arxiv_2605_01796/ConfidenceWeightedAuc.lean): Confidence-weighted ROC curves and Lebesgue–Stieltjes definition of $\mathrm{cwAUC}$ via `StieltjesFunction.measure`, equivalence with the confidence-weighted pairwise ranking probability and `ProbabilityTheory.distributionalAuc` (`thorem:AUC`), covariance decomposition of $\mathrm{cwAUC}^{(k)} - \mathrm{AUC}^{(k)}$ (`thorem:AUC_diffs`), invariance of classical $\mathrm{AUC}^{(k)}$ under strictly increasing rescalings (`cor:auc_invariance`), sharpness counterexamples for weakly monotone and cross-class renormalized calibrators, and joint multi-class non-vacuity witnesses.
