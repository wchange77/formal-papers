# Full-range Binary Classifier Calibration for Stable Model Updates in Production

## Source & Attribution

- **Title**: *Full-range Binary Classifier Calibration for Stable Model Updates in Production*
- **Author(s)**: Konstantin Berlin
- **Copyright**: Copyright © 2026 Konstantin Berlin (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.05481 (`arXiv:2607.05481`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes the mathematical definitions, probability-theoretic bounds, order-statistic
bias analysis, monotone piecewise-linear spline constructions, fixed-size artifact storage bounds,
and cross-release FPR contract invariance from Konstantin Berlin, *Full-range Binary Classifier
Calibration for Stable Model Updates in Production* (`arXiv:2607.05481`), verified in Lean 4 under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) inside
`namespace Papers.arxiv_2607_05481`.

**Scope boundary:** All mathematical formulas, distributional properties, algorithmic invariants,
and exact numeric tables in Sections 1–4, Section 7, and Appendices A.1–A.2 are formally proved.
Empirical experiments on the Credit Card Fraud Detection dataset (Section 5, Table 3, Figure 2),
measured `joblib.dump` disk sizes (Section 4), and Monte Carlo simulation plots (Appendix A.2,
Figures 3–4) are empirical/computational evaluations outside the scope of formal mathematical proof.

## Module Guide

- [Papers/arxiv_2607_05481.lean](Papers/arxiv_2607_05481/): Root export module importing all four
  submodules.
- [SamplingVariance.lean](Papers/arxiv_2607_05481/SamplingVariance.lean): Empirical FPR `empiricalFPR`, survival FPR
  `survivalFPR`, exact binomial law (`hasLaw_firingCount_binomial`), exact mean and variance
  (`integral_empiricalFPR_eq_survivalFPR`, `variance_empiricalFPR_eq`), normal-approximation
  half-width and sample-size planning rule `sampleSizeRule` (Table 1 verification
  `table_sample_sizes`), and the Section 7 score-granularity floor (`score_granularity_floor`).
- [OrderStatisticsBias.lean](Papers/arxiv_2607_05481/OrderStatisticsBias.lean): Rank-selected thresholds `rankThreshold`
  (built on `TauCeti.orderStatistic`), fresh-sample FPR `rankFreshFPR`, naive/mean/Filliben
  plotting positions, exact `\mathrm{Beta}(k, n + 1 - k)` distribution (`hasLaw_rankFreshFPR_beta`)
  for any continuous (atomless) benign score distribution, exact expectation `k / (n + 1)`
  (`integral_rankFreshFPR_eq_meanPlottingPos`), exact variance (`variance_rankFreshFPR`), exact
  endpoint medians `1 - 0.5^{1/n}` and `0.5^{1/n}` (`isMedian_rankFreshFPR_largest`,
  `isMedian_rankFreshFPR_smallest`), strict monotonicity, reflection symmetry, and upper-tail bias
  ordering of Filliben plotting positions.
- [PiecewiseLinearSpline.lean](Papers/arxiv_2607_05481/PiecewiseLinearSpline.lean): Clipped piecewise-linear splines
  (`SplineKnots`, `SplineKnots.eval`) with interpolation, continuity, monotonicity, antitonicity,
  and range preservation, plus tie-block averaged isotonic regression (`tieBlockSpline`) proving
  monotonicity preservation (`tieBlockSpline_monotone_of_ordered`) and global least-squares
  optimality (`tieBlockSpline_minimizes_sse`).
- [CalibrationPipeline.lean](Papers/arxiv_2607_05481/CalibrationPipeline.lean): Log-scale output anchor contract
  (`LogAnchorContract`, `defaultAnchorContract` verifying all 8 rows of Table 2), `MinMaxScaler`
  rescaling (`rescaleScore`), Spline 1 and clipped below-floor linear extrapolation
  (`spline1Eval`, `spline1Extrap`), deterministic 999-points-per-decade base grid
  (`decadeBaseGrid`, `paperBaseGrid`), augmented synthetic grid and Spline 2 (`spline2Knots`,
  `spline2Eval`), shipped production pipeline (`calibrationPipeline`), sample-size-independent
  breakpoint and `float64` byte storage bounds (`spline2_breakpoint_count_le`,
  `paperPipeline_storage_bound`), and exact population cross-retraining FPR contract invariance
  (`population_calibration_exact_fpr`, `population_calibration_cross_release_stability`).

## Source-to-Lean Correspondence

| Source Reference (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2607_05481.*`) |
| :--- | :--- |
| §1 (`sec:intro`, L86–87, L121–122): cross-release FPR contract stability | `populationCalibrator`, `population_calibration_exact_fpr`, `population_calibration_cross_release_stability` |
| §2.1 (`eq:fixed-threshold-binomial`, L141): empirical FPR & binomial count | `empiricalFPR`, `firingCount`, `hasLaw_firingCount_binomial`, `integral_empiricalFPR_eq_survivalFPR`, `variance_empiricalFPR_eq` |
| §2.1 & App. A.1 (`eq:normal-binomial-interval`, `eq:relative-sample-size-rule`, `eq:appendix-sample-size-solve`, `tab:sample-sizes`) | `normalHalfWidth`, `tailHalfWidth`, `sampleSizeRule`, `normalHalfWidth_le_tailHalfWidth`, `tailHalfWidth_eq_iff_eq_sampleSizeRule`, `tailHalfWidth_le_iff_sampleSizeRule_le`, `normalHalfWidth_le_of_sampleSizeRule_le`, `table_sample_sizes` |
| §2.2 & App. A.2 (`eq:true-deployment-fpr`, `eq:rank-selected-fpr`, `eq:uncorrected-rank-position`, `eq:mean-rank-position`, L188–212, L536–537) | `survivalFPR`, `rankThreshold`, `rankFreshFPR`, `survivalFPR_uniformMeasure_zero_one`, `samplePlottingPos`, `meanPlottingPos`, `samplePlottingPos_le_empiricalFPR_rankThreshold`, `empiricalFPR_rankThreshold_eq_samplePlottingPos`, `hasLaw_rankFreshFPR_beta`, `integral_rankFreshFPR_eq_meanPlottingPos`, `variance_rankFreshFPR`, `meanPlottingPos_lt_samplePlottingPos` |
| §2.2 (`eq:filliben-position`, L219–228): Filliben plotting positions & exact endpoint medians | `fillibenPlottingPos`, `isMedian_rankFreshFPR_largest`, `isMedian_rankFreshFPR_smallest`, `isMedian_rankFreshFPR_center`, `fillibenPlottingPos_strictMono`, `fillibenPlottingPos_symm`, `fillibenPlottingPos_mem_Ioo`, `fillibenPlottingPos_lt_meanPlottingPos`, `filliben_vs_sampling_noise_50k` |
| §3 (`sec:method`, `tab:anchors`, L242–268): log-scale output anchor map | `LogAnchorContract`, `defaultAnchorContract`, `defaultAnchorContract_anchors` |
| §3 (L270–288): `MinMaxScaler`, Spline 1, below-floor linear extrapolation | `rescaleScore`, `spline1Knots`, `spline1Eval`, `spline1Eval_minimizes_sse`, `spline1Extrap`, `continuous_spline1Extrap`, `antitone_spline1Extrap`, `spline1Extrap_mem_Icc`, `spline1Extrap_gt_max_of_lt_floor` |
| §3–§4 (`sec:artifact`, L283–313): deterministic log base grid, Spline 2 tie-averaging, fixed-size pipeline | `decadeBaseGrid`, `paperBaseGrid`, `decadeBaseGrid_contains_decade`, `decadeBaseGrid_count_per_decade`, `tieBlockSpline`, `tieBlockSpline_monotone_of_ordered`, `tieBlockSpline_minimizes_sse`, `spline2Knots`, `spline2Eval`, `calibrationPipeline`, `continuous_calibrationPipeline`, `monotone_calibrationPipeline`, `calibrationPipeline_mem_Icc`, `calibrationPipeline_lt_one_of_mem_Icc`, `spline2_minimizes_isotonic_sse`, `spline2_breakpoint_count_le`, `paperPipeline_storage_bound` |
| §7 (`sec:limitations`, L426–428): score-granularity floor | `score_granularity_floor`, `score_granularity_floor_example` |

## Formalization Notes

- **Log-anchor extension below `10^{-6}`:** Table 2 (`tab:anchors`) specifies positive-FPR anchors
  at `10^0, 10^{-1}, ..., 10^{-6}` (calibrated scores `0.00` through `0.95`) and `0% ↦ 1.00`,
  while Section 3 states that the shipped pipeline emits calibrated scores in `[0, 0.99]`. Our
  general `LogAnchorContract` structure accommodates any finite strictly increasing log-FPR knot
  table with outputs in `[0, 0.99]`; the concrete `defaultAnchorContract` clips positive FPRs
  below `10^{-6}` at `0.95` without introducing unspecified intermediate knots, and all pipeline
  theorems hold for arbitrary `LogAnchorContract` instances (including customized domain anchors
  per Section 8).
- **1-based downward rank indexing:** In `OrderStatisticsBias.lean`, downward ranks
  `k ∈ {1, ..., n}` from `main.tex` (Section 2.2, line 192) are indexed by `k : Fin n` with
  1-based rank `(k : ℕ) + 1`, so `k = 0` is the largest benign score and `k = Fin.last (n - 1)`
  is the smallest benign score.
