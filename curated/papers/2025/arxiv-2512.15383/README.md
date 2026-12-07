# Interpretable Multivariate Conformal Prediction with Fast Transductive Standardization

Lean 4 formalization of Yunjie Fan and Matteo Sesia, *Interpretable Multivariate Conformal
Prediction with Fast Transductive Standardization* (`arXiv:2512.15383v1`).

## Formalization Notes

1. **Absolute value vs. zero-truncation for quantile-regression residuals in `eq:pred-abs-qr` (`arXiv:2512.15383v1`, `body.tex`, lines 208–212)**
   - **Source statement**: After discussing zero-truncation of negative quantile-regression residuals at `body.tex:128` ($\max\{0, \cdot\}$), `body.tex:208–212` writes
     $$E_j(X,Y) = \lvert\max\{\hat{f}_j^{\mathrm{lo}}(X) - Y_j,\; Y_j - \hat{f}_j^{\mathrm{hi}}(X)\}\rvert$$
     and states that $\hat{C}(X^{n+1}) = \{y \in \mathbb{R}^d : 0 \le E_j(X^{n+1}, y) \le W_j\ \forall j\}$ equals $\bigtimes_{j=1}^d [\hat{f}_j^{\mathrm{lo}}(X^{n+1}) - W_j, \hat{f}_j^{\mathrm{hi}}(X^{n+1}) + W_j]$.
   - **Note**: With the outer absolute value $\lvert \cdot \rvert$, any interior target $y_j$ deep inside $[\hat{f}_j^{\mathrm{lo}}(x), \hat{f}_j^{\mathrm{hi}}(x)]$ yields a negative signed residual whose absolute value exceeds $W_j$ whenever $\hat{f}_j^{\mathrm{hi}}(x) - \hat{f}_j^{\mathrm{lo}}(x) > 2 W_j$. For instance, with $d = 1$, $\hat{f}_1^{\mathrm{lo}}(x) = -2$, $\hat{f}_1^{\mathrm{hi}}(x) = 2$, and $W_1 = 1$, the point $y = 0$ lies in $[-3, 3]$ while $\lvert\max\{-2 - 0, 0 - 2\}\rvert = 2 > 1$. Replacing $\lvert \cdot \rvert$ by the zero-truncated residual $\max\{0, \max\{\hat{f}_j^{\mathrm{lo}}(X) - Y_j, Y_j - \hat{f}_j^{\mathrm{hi}}(X)\}\}$ from `body.tex:128` restores the stated hyper-rectangular equivalence for all $W_j \ge 0$.
   - **Lean counterexample & amended statement**:
     - Counterexample witness: [`thresholdPredSet_abs_signedCqrResidual_ne_hyperRectSet`](Papers/arxiv_2512_15383/Defs.lean#L448-L465) proves that `thresholdPredSet (fun x y j ↦ |signedCqrResidual fLo fHi x y j|) (fun j ↦ (W j : EReal)) () ≠ hyperRectSet (fun j ↦ fLo () j - W j) (fun j ↦ fHi () j + W j)` for `fLo _ _ = -2`, `fHi _ _ = 2`, and `W _ = 1`.
     - Amended identity: [`thresholdPredSet_truncatedCqrResidual_eq_hyperRectSet`](Papers/arxiv_2512_15383/Defs.lean#L431-L442) proves exact equality for `truncatedCqrResidual` whenever `∀ j, 0 ≤ W j`.

2. **Non-strict coordinate inequality $h_j \ge h^{[j]}_j$ in Lemma 5 (`arXiv:2512.15383v1`, `body.tex`, lines 600–610)**
   - **Source statement**: Lemma 5 (`\label{lem:reduction-search}`, `body.tex:606`) states that whenever $\mathcal{Y}^{h^*} \neq \emptyset$, the optimizer $h^{[j]} \in \mathrm{Row}_j(h^*)$ satisfies both $B^{h^{[j]}}_j > 0$ and "$B^h_j = 0$ for any $h \in \mathrm{Row}_j(h^*)$ with $h_j \ge h^{[j]}_j$."
   - **Note**: At $h = h^{[j]}$ itself, $h \in \mathrm{Row}_j(h^*)$ and $h_j \ge h^{[j]}_j$ holds with equality, so the stated conditions assert both $B^{h^{[j]}}_j > 0$ and $B^{h^{[j]}}_j = 0$. The intended condition—matching the proof in `supplementary.tex:605`, which defines $h^{[j]}$ as the rightmost nonzero index—is the strict inequality $h_j > h^{[j]}_j$.
   - **Lean counterexample & amended statement**:
     - Counterexample witness: [`exists_counterexample_lemma5_nonstrict`](Papers/arxiv_2512_15383/ShortcutAndMainCoverage.lean#L817-L899) constructs a concrete heterogeneous Gaussian probability model ($n = 3$, $d = 2$, $\alpha = 1/4$) satisfying exchangeability and `ScoreAssumption`, together with a nonempty open positive-measure event $A$ on which $\mathcal{Y}^{h^*} \neq \emptyset$, $h^{[j]} \in \mathrm{Row}_j(h^*)$, $B^{h^{[j]}}_j > 0$, and no $h_0 \in \mathrm{Row}_j(h^*)$ can simultaneously satisfy $B^{h_0}_j > 0$ and $B^h_j = 0$ for all $h \in \mathrm{Row}_j(h^*)$ with $h_j \ge (h_0)_j$.
     - Amended statement: [`rectWiseBound_eq_zero_of_gt_optRowIndex`](Papers/arxiv_2512_15383/ShortcutAndMainCoverage.lean#L292-L298) establishes $B^h_j = 0$ for all $h \in \mathrm{Row}_j(h^*)$ with strict inequality $h_j > h^{[j]}_j$, and [`lwcBoundary_eq_rectWiseBound_optRowIndex`](Papers/arxiv_2512_15383/ShortcutAndMainCoverage.lean#L300-L313) proves the full Lemma 5 boundary identity $\mathcal{L}_j = B^{h^{[j]}}_j$.

## Source & Attribution

- **Title**: *Interpretable Multivariate Conformal Prediction with Fast Transductive Standardization*
- **Author(s)**: Yunjie Fan, Matteo Sesia
- **Copyright**: Copyright © 2025 Yunjie Fan, Matteo Sesia (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2512.15383 (`arXiv:2512.15383v1`); arXiv stat.ME (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of
  CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion
  `README.md` files are an AI-generated mathematical formalization adapted from the
  source preprint, proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
  No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Verification

All theoretical definitions, lemmas, propositions, theorems, algorithms, and complexity bounds in
the paper are verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
without extra axioms or external assumptions:

1. **Conformal Quantiles, Residual Forms & Exchangeable Coverage (`body.tex` §2, `supplementary.tex`
   §A.1, §B.1)**:
   - Finite-sample empirical $(1 - \alpha)$ conformal quantiles on `EReal` built on
     `Statistics.weightedConformalQuantile` and identified with `TauCeti.orderStatistic` of
     $\{s_1, \dots, s_n, +\infty\}$.
   - Hyper-rectangular prediction sets for absolute mean-regression residuals and zero-truncated
     conformalized quantile regression residuals, plus Bonferroni and unscaled $\ell_\infty$
     baselines (`Algorithms S1–S2`).
   - Standing score assumptions (`ScoreAssumption`: measurability, atomless marginals, almost-sure
     non-negativity, $L^2$ integrability, positive variance, and almost-sure distinctness from
     `body.tex:120-124`), verified automatically for i.i.d. data (`scoreAssumption_of_iid`).
   - One-point variance update (`Lemma S1`), monotonicity (`Lemma S2`), and strict Bessel Samuelson
     z-score bounds (`Lemma S3`) built on `ProbabilityTheory.unbiasedSampleStdDev` and
     `abs_centerVec_div_unbiasedSampleStdDev_le`.
   - Fixed-map marginal lower and upper coverage bounds (`Theorem 1`), conditional exchangeability
     via `ProbabilityTheory.condDistrib` (covering both permutation-invariant transductive
     statistics and independent data splitting), and coverage guarantees for Bonferroni, unscaled
     $\ell_\infty$, population oracle, data-splitting (`Algorithm S4`), and transductive oracle
     prediction sets.
2. **Transductive Link Functions & Global-Worst-Case Standardization (`body.tex` §3.1–§3.3,
   `supplementary.tex` §A.2, §B.2)**:
   - Explicit monotone piecewise link functions $\omega_j(c)$ (`Lemma 1`), exact test-point duality
     between `oraclePredSet` and `oracleLinkPredSet`, and almost-sure finiteness
     $\hat{Q}^{\mathrm{oracle}}_{1-\alpha} < n / \sqrt{n + 1}$ for $n \ge 1 / \alpha - 1$
     (`Lemma 2`).
   - Global-worst-case transformation $\hat{\Phi}^{\mathrm{gwc}}$, its closed-form optimization
     over $z_j \ge 0$ (`Lemma 3`), quantile dominance, and finite-sample coverage of `gwcPredSet`
     (`Algorithm S5`, `Theorem 2`).
3. **Order-Statistic Partition, Local-Worst-Case Sets & Fast Shortcut Search (`body.tex` §3.4,
   `supplementary.tex` §A.2–A.3, §B.2)**:
   - Abstract local approximation and residual-space rectangular enclosure (`Proposition 3`).
   - Half-open order-statistic partition cells $R^h$ covering $\prod_j [0, \omega_j(\hat{Q}^{\mathrm{gwc}}))$,
     closed-form local-worst-case transformation $\hat{\Phi}^{\mathrm{lwc}}(t; h)$ including the
     $\omega_j = +\infty$ limit (`Lemma 4`), Step 2 local sets (`Algorithm 1`), Step 3 cell-wise
     bounds $B^h_j$ and coordinatewise boundaries $\mathcal{L}_j$, and marginal coverage of
     `lwcPredSet` including upper-boundary test residuals.
   - Surface and row-slice reduction (`Lemma 5`), backward and binary shortcut searches
     (`Algorithms 3–4`), total evaluation complexity across coordinates (`Appendix A.3`), and TSCP
     marginal coverage (`Algorithm 2`, `Theorem 4`), verified jointly on the heterogeneous Gaussian
     regression data-generating process (`body.tex:694-707`).

Empirical experiments and plots (`body.tex` §4, `supplementary.tex` §C) are simulation/real-data
evaluations outside the theorem-proving scope, with the Gaussian simulation distribution formalized
as a joint non-vacuity witness (`gaussianRegression_joint_witness`). Two minor source discrepancies
(the absolute-value notation in `eq:pred-abs-qr` at `body.tex:208` and the non-strict index
inequality $h_j \ge h^{[j]}_j$ in Lemma 5 at `body.tex:606`) are documented with compiling
counterexamples and amended theorems in `## Formalization Notes`.

## Section-to-Module Map

| Paper Section / Result | Lean Module | Key Declarations |
| --- | --- | --- |
| §2.1–§2.4 (`eq:rectangle`, `eq:pred-abs-res`, `eq:pred-abs-qr`, `Algorithms S1–S2`) | [`Defs.lean`](Papers/arxiv_2512_15383/Defs.lean) | `conformalQuantile`, `conformalQuantile_eq_orderStatistic`, `hyperRectSet`, `thresholdPredSet`, `absMeanResidual`, `truncatedCqrResidual`, `bonferroniPredSet`, `unscaledMaxPredSet` |
| §2.3–§2.6, §B.1 (`Assumption 1`, `Lemmas S1–S3`, `Algorithms S3–S4`) | [`StandardizationStats.lean`](Papers/arxiv_2512_15383/StandardizationStats.lean) | `ScoreAssumption`, `scoreAssumption_of_iid`, `stdMaxScore`, `popOraclePredSet`, `plugInPredSet`, `dataSplitPredSet`, `oraclePredSet`, `placeholderStd_sq_eq`, `abs_zscore_lt_ae` |
| §2.4–§3.1 (`Theorem 1`, baseline & oracle coverage) | [`ConformalCoverage.lean`](Papers/arxiv_2512_15383/ConformalCoverage.lean) | `fixed_transformation_coverage_ge`, `fixed_transformation_coverage_le`, `CondExchangeableScores`, `cond_transformation_coverage_ge`, `bonferroniPredSet_coverage_ge`, `popOraclePredSet_coverage_ge`, `dataSplitPredSet_coverage_ge`, `oraclePredSet_coverage_ge` |
| §3.2–§3.3 (`Lemmas 1–3`, `Algorithm S5`) | [`LinkAndGlobalWorstCase.lean`](Papers/arxiv_2512_15383/LinkAndGlobalWorstCase.lean) | `samuelsonBound`, `linkFun`, `linkFun_mono`, `oracleScore_last_le_iff_ae`, `oracleQuantile_lt_samuelsonBound_ae`, `gwcPhiSup_eq_gwcPhiClosed`, `gwcPredSet`, `oracleLinkPredSet_subset_gwcPredSet_ae` |
| §3.4 Steps 1–2 (`Lemma 4`, order-statistic cells) | [`LocalRescaling.lean`](Papers/arxiv_2512_15383/LocalRescaling.lean) | `extOrderStat`, `residualCell`, `outcomeRegion`, `meanIndex`, `iUnion_residualCell_eq`, `exists_cell_closure_of_mem_gwcBox`, `lwcPhiSup_eq_lwcPhiClosed`, `stdMaxScore_le_lwcPhiClosed_of_mem_closure` |
| §3.3–§3.4 (`Theorem 2`, `Proposition 3`, `Algorithm 1`, LWC coverage) | [`LocalWorstCase.lean`](Papers/arxiv_2512_15383/LocalWorstCase.lean) | `tscp_gwc_coverage_ge`, `lwcResidualRectEnclosure`, `lwc_approximation_rect_coverage_ge`, `lwcLocalPredSet`, `oracleLinkPredSet_inter_subset_lwcLocalPredSet`, `rectWiseBound`, `lwcBoundary`, `lwcPredSet`, `lwcPredSet_coverage_ge` |
| §3.4 Step 3, §4, §A.2–A.3 (`Lemma 5`, `Algorithms 2–4`, `Theorem 4`, Gaussian witness & Lemma 5 counterexample) | [`ShortcutAndMainCoverage.lean`](Papers/arxiv_2512_15383/ShortcutAndMainCoverage.lean) | `rowSlice`, `surfaceSlice`, `lwcBoundary_eq_rectWiseBound_optRowIndex`, `rectWiseBound_eq_zero_of_gt_optRowIndex`, `backwardSearch_eq_optRowIndex`, `binarySearch_eq_optRowIndex`, `tscpShortcutSteps_sum_le`, `tscpPredSet`, `tscp_coverage_ge`, `gaussianRegression_joint_witness`, `exists_counterexample_lemma5_nonstrict` |
| Root umbrella module | [`../arxiv-2512.15383.lean`](Papers/arxiv_2512_15383/) | Re-exports all modules in `Papers.arxiv_2512_15383` |
