# Formalization of `arXiv:2403.12295v2` — *Selecting informative conformal prediction sets with false coverage rate control*

## Formalization Notes

Statement discrepancies noted while formalizing `GHRM24_Rev.tex`
(`arXiv:2403.12295v2`). Each item records the compiled source location, a mathematical explanation,
a compiling Lean 4 counterexample on a probability model satisfying all standing and local
assumptions of the paper, and the corresponding sharp amended theorem(s) in
`namespace Papers.arxiv_2403_12295`.

---

### 1. Truncation condition in the exact FCR formula for binary non-trivial classification (`arXiv:2403.12295v2`, Section 5.3, Proposition 5.1, lines 901--906, and Appendix F.4, line 1480)

1. **Source location**: `GHRM24_Rev.tex` (`arXiv:2403.12295v2`), Section 5.3, Proposition 5.1 (lines 901--906), and Proof Appendix F.4 (line 1480).
2. **Mathematical explanation**: Proposition 5.1 states that in the i.i.d. binary classification model ($K = 2$) with $\mathcal{I} = \{C \subset \{1, 2\} : |C| \le 1\}$, score functions $S_1(x) + S_2(x) = 1$, $S_k(x) \ge 0$, no ties a.s., $p_0 = \mathbb{P}(S_{Y_i}(X_i) = \max\{S_1(X_i), S_2(X_i)\})$, and $(n + 1)\alpha / m \in \mathbb{Z}$, the exact identity
   $$\mathrm{FCR}(\mathcal{R}_\alpha^{\mathrm{InfoSP}}(\overline{\mathbf{p}}), P_{X,Y}) = \alpha \bigl(1 - (1 - p_0)^{n+1}\bigr)$$
   holds. In the proof (line 1480), the conditional probability is written
   $$\mathbb{P}\bigl(\breve{p}_i^{(Y_{n+i})} \le t \mid W_i, \xi, R_{n+i} > 1\bigr) = \frac{\lfloor (n + 1) t \rfloor}{n' + 1}$$
   for $t = \alpha K_i / m$ and $n' = \sum_{j=1}^n \mathbf{1}\{R_j > 1\}$. Because $\breve{p}_i^{(Y_{n+i})}$ takes values in $\{1/(n+1), \dots, (n'+1)/(n+1)\}$ and a probability is bounded above by $1$, the conditional probability is
   $$\frac{\min\bigl(\lfloor (n + 1) t \rfloor,\, n' + 1\bigr)}{n' + 1}.$$
   Whenever $(n + 1)\alpha > 1$ and $p_0 < 1$, the calibration count $n'$ takes values strictly smaller than $k K_i - 1$ with positive probability (including $n' = 0$ with probability $(1 - p_0)^n > 0$), so the truncation is strict and the FCR is strictly smaller than $\alpha(1 - (1 - p_0)^{n+1})$.

   Concretely, for $n = 3$, $m = 1$, $\alpha = 1/2$, independent $X_j \sim \mathrm{Unif}([0, 1])$ and $Y_j \sim \mathrm{Unif}(\{0, 1\})$ ($j \in \{0, 1, 2, 3\}$), and scores $S_0(x) = \min(1, \max(0, x))$, $S_1(x) = 1 - S_0(x)$, all hypotheses of Proposition 5.1 hold: $S_0(x) + S_1(x) = 1$, $S_k(x) \ge 0$, scores have no ties a.s., $p_0 = 1/2$, and $(3 + 1) \cdot (1/2) / 1 = 2 \in \mathbb{Z}$. With $m = 1$, $K_0 = 1$ identically and $N' \sim \mathrm{Bin}(3, 1/2)$, yielding
   $$\mathrm{FCR} = \frac{1}{2}\sum_{r=0}^3 \binom{3}{r} \frac{1}{8} \frac{\min(2, r + 1)}{r + 1} = \frac{13}{32} \ne \frac{15}{32} = \frac{1}{2}\bigl(1 - (1 - 1/2)^4\bigr).$$
   Meanwhile, the upper bound $\mathrm{FCR} \le \alpha(1 - (1 - p_0)^{n+1})$ holds for all $n, m, \alpha$, and exact equality holds if and only if $k K_i \le n' + 1$ a.s. on $\{R_{n+i} > 1\}$ (in particular whenever $(n + 1)\alpha \le 1$, or whenever $p_0 = 1$).
3. **Compiling Lean counterexample** (`Papers/arxiv-2403.12295/BinaryClassificationCounterexample.lean`):
   - `Papers.arxiv_2403_12295.prop_InfoSPClassif_counterexample` (`selectiveFCR = 13 / 32 ≠ 15 / 32`)
4. **Amended theorems** (`Papers/arxiv-2403.12295/BinaryClassificationExactFCR.lean`, `Papers/arxiv-2403.12295/BinaryClassificationCounterexample.lean`):
   - `Papers.arxiv_2403_12295.infoSP_binaryClassif_fcr_eq_truncated`, `Papers.arxiv_2403_12295.infoSP_binaryClassif_fcr_eq_truncated_iid` (exact truncated formula for all $n, m, \alpha$)
   - `Papers.arxiv_2403_12295.infoSP_binaryClassif_fcr_le` (upper bound $\le \alpha (1 - (1 - p_0)^{n+1})$)
   - `Papers.arxiv_2403_12295.infoSP_binaryClassif_fcr_eq_of_ae_le` (necessary and sufficient condition $k K_i \le n' + 1$ a.s. on $\{R_{n+i} > 1\}$)
   - `Papers.arxiv_2403_12295.infoSP_binaryClassif_fcr_eq_of_mul_le_one` (equality under $(n + 1)\alpha \le 1$, witnessed at $n = 1, m = 1, \alpha = 1/2$ by `Papers.arxiv_2403_12295.binary_classif_exact_fcr_nonvacuous` with exact FCR $3/8$)
   - `Papers.arxiv_2403_12295.infoSP_binaryClassif_fcr_eq_of_prob_eq_one` (equality under $p_0 = 1$)

---

### 2. Score-comparison vs. $p$-value-comparison directional decision rule under class-conditional calibration (`arXiv:2403.12295v2`, Appendix B, Corollary B.1, line 1042)

1. **Source location**: `GHRM24_Rev.tex` (`arXiv:2403.12295v2`), Appendix B, Corollary B.1, line 1042.
2. **Mathematical explanation**: Corollary B.1 states that in the 3-class class-conditional model, selecting $\mathcal{S} = \mathrm{BH}(\mathbf{q})$ with $q_i = \max(\tilde{p}_i^{(2)}, \min(\tilde{p}_i^{(1)}, \tilde{p}_i^{(3)}))$ and deciding
   $$\widehat{Y}_{n+i} = \mathbf{1}\{S_1(X_{n+i}) \ge S_3(X_{n+i})\} + 3\,\mathbf{1}\{S_3(X_{n+i}) > S_1(X_{n+i})\}$$
   controls directional FDR at level $\alpha$. Two separate issues arise in this rule:
   - *(a) Direction of score comparison*: $S_k$ is a nonconformity score (larger values indicate greater nonconformity with class $k$), so selecting the larger score chooses against the conformal singleton $\mathcal{C}_{n+i}^{\alpha |\mathcal{S}|/m}$.
   - *(b) Class-specific calibration scales*: Even after reversing the inequality to $\arg\min_{k \in \{1, 3\}} S_k(X_{n+i})$, the class-calibrated $p$-values $\tilde{p}_i^{(1)}$ and $\tilde{p}_i^{(3)}$ rank $S_1(X_{n+i})$ and $S_3(X_{n+i})$ against separate class-specific calibration sets, so $S_3(x) < S_1(x)$ does not preclude $\tilde{p}_i^{(3)} \le \alpha |\mathcal{S}|/m < \tilde{p}_i^{(1)}$ (where the conformal prediction set is $\{1\}$, not $\{3\}$).

   Both phenomena occur on $K = 3$, $n = 6$ (two calibration points per class), $m = 1$ (test point with true label $Y_6 = 0$, corresponding to class $1$), $\alpha = 1/2$, independent continuous uniform covariates $X_k \sim P_{X \mid Y = Y_k}$, and smooth tie-free scores:
   - For the literal rule: take $P_{X\mid Y=0} = \mathrm{Unif}([0, 1])$, $P_{X\mid Y=1} = \mathrm{Unif}([10, 11])$, $P_{X\mid Y=2} = \mathrm{Unif}([20, 21])$ and $S_0(x) = x$, $S_1(x) = 11 - x$, $S_2(x) = 21 - x$. Then $\tilde{p}_0^{(1)} = \tilde{p}_0^{(2)} = 1/3$, so $q_0 = 1/3 \le 1/2$ and index $0$ is selected, while $S_0(X_6) \le 1 < 20 \le S_2(X_6)$ outputs $2 \ne 0$, giving directional FDR $= 1 > 1/2$.
   - For the reversed (`argmin`) score rule: take $P_{X\mid Y=0} = \mathrm{Unif}([10, 11])$, $P_{X\mid Y=1} = \mathrm{Unif}([100, 101])$, $P_{X\mid Y=2} = \mathrm{Unif}([0, 1])$ and $S_0(x) = x$, $S_1(x) = 101 - x$, $S_2(x) = x - 1$. Again $\tilde{p}_0^{(1)} = \tilde{p}_0^{(2)} = 1/3$ a.s. so index $0$ is selected, while $S_2(X_6) = X_6 - 1 < X_6 = S_0(X_6)$ causes $\arg\min$ to output $2 \ne 0$, giving directional FDR $= 1 > 1/2$.

   Comparing the class-calibrated $p$-values directly (`pvalueDirectionalDecision`: output $0$ if $\tilde{p}_i^{(0)} \ge \tilde{p}_i^{(2)}$ and $2$ if $\tilde{p}_i^{(2)} > \tilde{p}_i^{(0)}$) ensures $\mathcal{C}_{n+i}^{\alpha |\mathcal{S}|/m}(\tilde{\mathbf{p}}) \subseteq \{\widehat{Y}_{n+i}\}$ and establishes class-conditional directional FDR control at level $\alpha$; meanwhile `argminDirectionalDecision` controls directional FDR under full calibration (`fullCalibP`), where all classes share a common calibration sample.
3. **Compiling Lean counterexamples** (`Papers/arxiv-2403.12295/DirectionalFDR.lean`):
   - `Papers.arxiv_2403_12295.cor_dFDR_literal_counterexample` (`directionalFDR = 1 > 1 / 2`)
   - `Papers.arxiv_2403_12295.cor_dFDR_argmin_counterexample` (`directionalFDR = 1 > 1 / 2`)
4. **Amended theorems** (`Papers/arxiv-2403.12295/DirectionalFDR.lean`):
   - `Papers.arxiv_2403_12295.conformalPredSet_subset_singleton_pvalueDirectionalDecision`
   - `Papers.arxiv_2403_12295.cor_dFDR_classCond`, `Papers.arxiv_2403_12295.cor_dFDR_classCond_of_iIndepFun`
   - `Papers.arxiv_2403_12295.cor_dFDR_fullCalib_argmin`, `Papers.arxiv_2403_12295.cor_dFDR_fullCalib_iid_argmin`

---

### 3. Strictly positive interval width $0 < b - a \le 2\lambda_0$ in length-restricted conformal regression (`arXiv:2403.12295v2`, Section 4.2, lines 765, 769, and CQR remark on lines 790--795)

1. **Source location**: `GHRM24_Rev.tex` (`arXiv:2403.12295v2`), Section 4.2, lines 765, Corollary 4.2 (line 769), and the conformalized quantile regression (CQR) remark (lines 790--795), compared with Example 1.1(2) (line 303) and Section 7 (line 1515).
2. **Mathematical explanation**: Section 4.2 writes the length-restricted informative family as
   $$\mathcal{I}_{>0} = \{[a, b] \subset \mathbb{R} : 0 < b - a \le 2\lambda_0\}$$
   with strict inequality $0 < b - a$, rather than $\{I \text{ interval of } \mathbb{R} : |I| \le 2\lambda_0\}$ as in Example 1.1(2) and Section 7 (line 1515).
   - Because $\varnothing$ and singleton intervals $[c, c]$ have width $0$, $\mathcal{I}_{>0}$ does not satisfy interval downward closure (Assumption 2(i): $\varnothing \subset [0, \lambda_0] \in \mathcal{I}_{>0}$ while $\varnothing \notin \mathcal{I}_{>0}$), and when a locally weighted calibration score vanishes ($n = 1, \lambda_0 = 1, \mu \equiv 0, \sigma \equiv 1, Y_1 = 0$), Eq. (11) gives $q_1 = 1 \ne 1/2$.
   - In the i.i.d. locally weighted model of Corollary 4.2 (`GHRM24_Rev.tex:767-778`), i.i.d. sampling together with Assumption 1 implies that all calibration scores $|Y_j - \mu(X_j)|/\sigma(X_j)$ are strictly positive $P$-a.s., so `adjustedPValue` and `InfoSP` for $\mathcal{I}_{>0}$ agree $P$-a.s. with `{C | volume C ≤ 2 * λ_0}` and all three claims of Corollary 4.2 hold ($P$-a.s. for (i)--(ii) and in expectation for (iii)).
   - In the CQR remark immediately following Corollary 4.2 (`GHRM24_Rev.tex:790-795`), however, the quantile score $S_y(x) = \max(q_{\beta_0}(x) - y, y - q_{\beta_1}(x))$ takes strictly negative values for $y \in (q_{\beta_0}(x), q_{\beta_1}(x))$. Consequently, on a continuous i.i.d. probability model satisfying all standing and local assumptions ($n = 1$, $m = 1$, $X_k \stackrel{\mathrm{i.i.d.}}{\sim} \mathrm{Unif}([0, 1])$, $Y_k = 0$, smooth strictly ordered quantiles $q_{\beta_0}(x) = -e^x < e^x = q_{\beta_1}(x)$, $\lambda_0 = 1$, $\alpha = 3/4$, a.s. no score ties), on the event $\{X_2 < X_1\}$ of probability $1/2$, every conformal prediction set $\mathcal{C}_2^t$ ($t \in (0, 1]$) is either $\mathbb{R}$ ($t < 1/2$) or $\varnothing$ ($t \ge 1/2$), so Eq. (11) under $\mathcal{I}_{>0}$ yields $q_1 = 1$ and $\mathcal{S} = \varnothing$, whereas the Example 2.1 CQR formula yields $1/2$ and $\mathrm{BH}(\mathbf{q}) = \{1\}$.

   Using the downward-closed volume collection $\mathcal{I} = \{C \subseteq \mathbb{R} : \mathrm{vol}(C) \le 2\lambda_0\}$ (matching Example 1.1(2) and line 1515) establishes all three guarantees for both locally weighted and CQR scores under general exchangeability.
3. **Compiling Lean counterexamples** (`Papers/arxiv-2403.12295/RegressionApplications.lean`):
   - `Papers.arxiv_2403_12295.lengthPosInterval_not_intervalDownwardClosed`
   - `Papers.arxiv_2403_12295.adjustedPValue_lengthPos_ne_formula_at_zero_score`
   - `Papers.arxiv_2403_12295.rem_length_cqr_literal_iid_counterexample` (continuous i.i.d. CQR model where part (i) fails on an event of exact probability $1/2$)
4. **Repaired and literal theorems** (`Papers/arxiv-2403.12295/RegressionApplications.lean`):
   - `Papers.arxiv_2403_12295.cor_length_literal_iid_infoSP` (literal Corollary 4.2 under $\mathcal{I}_{>0}$ in the i.i.d. locally weighted model)
   - `Papers.arxiv_2403_12295.cor_length_infoSP`, `Papers.arxiv_2403_12295.cor_length_infoSP_iid`, `Papers.arxiv_2403_12295.rem_length_cqr_infoSP`
   - `Papers.arxiv_2403_12295.width_pos_infoSPProc_length_locallyWeighted`

## Source & Attribution

- **Title**: *Selecting informative conformal prediction sets with false coverage rate control*
- **Author(s)**: Ulysse Gazin, Ruth Heller, Ariane Marandon, Etienne Roquain
- **Copyright**: Copyright © 2024 Ulysse Gazin, Ruth Heller, Ariane Marandon, Etienne Roquain (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.12295 (`arXiv:2403.12295v2`, `arXiv:2403.12295`, `GHRM24_Rev.tex`); DOI: https://doi.org/10.1093/jrsssb/qkae120
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Root umbrella**: `Papers/arxiv-2403.12295.lean` (`namespace Papers.arxiv_2403_12295`)
- **Axioms**: Formalized under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `megatheorem`s and zero open-conjecture assumptions.
- **Shared mathematical foundations**:
  - `PaperLib.Statistics.MultipleTesting.PRDS` — positive regression dependence on a subset (`Statistics.IsPRDSOn`), deterministic and conditional Blanchard--Roquain inverse-expectation bounds (`Statistics.integral_inv_le_of_superUniform_antitone`, `Statistics.integral_inv_le_of_superUniform_Icc_cond_monotoneOn`), exact Benjamini--Krieger--Yekutieli binomial inverse-moment identity (`Statistics.integral_binomial_inv_add_one`), step-up majorization stability (`Statistics.stepUpCount_eq_and_le_iff_of_majorized`, `Statistics.bhCount_eq_and_le_iff_of_majorized`), and Benjamini--Yekutieli FDR control under PRDS (`Statistics.fdr_bhRejectionSet_le_of_isPRDSOn`).
  - `PaperLib.Statistics.MultipleTesting.{StepUp,BenjaminiHochberg}`, `PaperLib.Probability.Exchangeability.Randomization`, and `Mathlib.Probability.*`.
- **Scope**: Formalizes all mathematical definitions, propositions, lemmas, theorems, corollaries, and analytical remarks across Sections 2--5, Section 7, and Appendices B, C, D, F, G, H, and I of `GHRM24_Rev.tex` (`arXiv:2403.12295v2`); empirical simulation figures and benchmark tables (Sections 6 and Appendix E) have no separate theorem statements.

## Mathematical Overview

1. **Core Conformal Definitions, Conformal Sets & $\mathcal{I}$-Adjusted $p$-Values (`Defs.lean`, `ConformalSets.lean`, `AdjustedPValues.lean`)**:
   - Formalizes split/inductive conformal prediction sets (`conformalPredSet`, `conformalFinPredSet`), marginal coverage (`marginal_coverage_of_superUniform`), full-selection FCR control (`fullSelection_fcr_le`), no-ties and càdlàg regularity (`HasNoScoreTies`, `IsCadlagScore`), full- and class-calibrated conformal $p$-values (`fullCalibratedPValue`, `classCalibratedPValue`), and finite-sample order-statistic thresholds (`conformalPredSet_fullCalibratedPValue_eq_setOf_le`).
   - Formalizes downward-closed and interval-downward-closed informative families (`IsDownwardClosed`, `IsIntervalDownwardClosed`), right-continuity (`IsRightContInformativeAt`), $\mathcal{I}$-adjusted $p$-values (`adjustedPValue`), null super-uniformity (`measureReal_adjustedPValue_le_of_notMem_sUnion`), FCP/FCR/FDP/FDR dominance (`informativeFDP_le_selectiveFCP`), `InfoSP` (`infoSPSelection`, `infoSPProc`, `infoSPProc_isInformative`), classification post-processing (`postProcessClassif`, `postProcessClassifFull`), and the iterative Benjamini--Hochberg equivalence (`iterativeBH_eq_infoSPSelection`).
   - Derives closed-form $q_i$ formulas for intersecting criteria, label exclusions, non-trivial and $k_0$-sized classification, locally weighted and CQR interval exclusions, length-restricted regression intervals, and Weinstein--Ramdas signal localization (`AdjustedPValues.lean`).
2. **General BY FCR Control & Conformal Dependence (`GeneralFCR.lean`, `ConformalDependence.lean`)**:
   - Formalizes leave-one-out minimal selection cardinality (`selMinCard`), concordance (`IsConcordantSel`), conditional super-uniformity (`IsCondSuperUniform`) via Markov-kernel disintegration, and general BY FCR control (`generalBY_fcr_le`, Theorem C.1).
   - Proves concordance for `InfoSP` (`isConcordantSel_infoSPSelection`), monotone $p$-value thresholding rules (`isConcordantSel_monotoneThresholdSel`), and tie-free surjective top-$k$ selection (`selMinCard_eq_const_of_topK_surjective`), together with a discrete tie counterexample (`exists_topK_not_isConcordantSel`).
   - Proves conditional rank independence and discrete uniformity (`exchangeable_descRank_indepFun_and_uniform`) for permutation-invariant scores (`IsPermInvariantScore`), establishing the general $p$-value model assumption (Appendix C) for full-calibrated (`fullCalibP`, Proposition C.2) and class-calibrated (`classCalibP`, Proposition C.3) conformal $p$-values.
3. **`InfoSP`, PRDS, `InfoSCOP`, and `Adapt-InfoSP` Guarantees (`InfoSPResults.lean`, `AlternativePRDSProof.lean`, `CalibrationSplitting.lean`, `MainResults.lean`, `AdaptiveInfoSP.lean`)**:
   - Proves `InfoSP` FCR and informative FDR control (Theorem 3.1 and Corollary 3.2) for full-calibrated exchangeable/i.i.d., interval-downward regression, class-calibrated class-conditional, and post-processed classification settings (`InfoSPResults.lean`).
   - Proves coordinatewise PRDS of adjusted conformal $p$-values (`isPRDSOn_fullCalib_adjustedPValue`, `isPRDSOn_classCalib_adjustedPValue`, Theorem G.1) and the alternative PRDS proof of `InfoSP` FCR control (`infoSP_fullCalib_fcr_le_via_PRDS`, `infoSP_classCalib_fcr_le_via_PRDS`, Appendix H) in `AlternativePRDSProof.lean`.
   - Formalizes permutation-preserving initial selection (`IsPermPreservingSel`), calibration splitting (`calibrationSplitting_cond_error_le`, `calibrationSplitting_error_le`, Lemma H.5), pre-processed $p$-values (`preprocessedPValue`), and `InfoSCOP` FCR/FDR control (`infoSCOP_fcr_le`, `infoSCOP_iid_fcr_le`, `infoSCOP_fdr_le`, Theorem 3.3).
   - Formalizes weighted class-calibrated `Adapt-InfoSP` (`calibClassPropEst`, `storeyClassPropEst`, `adaptCalibP`) and proves both the class-conditional weighted bound and i.i.d. FCR control (`adaptInfoSP_classCond_fcr_le`, `adaptInfoSP_iid_fcr_le`, Proposition D.1).
4. **Regression, Binary Classification, and Directional FDR Applications (`RegressionExclusion.lean`, `RegressionApplications.lean`, `BinaryClassificationZhao.lean`, `BinaryClassificationExactFCR.lean`, `BinaryClassificationCounterexample.lean`, `DirectionalFDR.lean`)**:
   - Proves regression interval-exclusion corollaries (`cor_abexcluded_infoSP`, `rem_excludingIntervals_cqr_infoSP`, `rem_predictionInterval_dirFDR_le`), length-restricted interval corollaries (`cor_length_infoSP`, `cor_length_literal_iid_infoSP`, `rem_length_cqr_infoSP`, together with `lengthPosInterval_not_intervalDownwardClosed` and `rem_length_cqr_literal_iid_counterexample`), one-sided Jin--Candès selection (`cor_JConesided_infoSP`), and yeast promoter half-line exclusion (`adjustedPValue_excludeIci_locallyWeighted`).
   - Proves Zhao coincidence (`postProcessClassif_infoSP_fullCalib_eq_zhaoPValue`), the exact truncated FCR identity (`infoSP_binaryClassif_fcr_eq_truncated_iid`), the unconditional upper bound (`infoSP_binaryClassif_fcr_le`), sharp equality conditions (`infoSP_binaryClassif_fcr_eq_of_ae_le`, `infoSP_binaryClassif_fcr_eq_of_mul_le_one`, `infoSP_binaryClassif_fcr_eq_of_prob_eq_one`), and the counterexample `prop_InfoSPClassif_counterexample`.
   - Formalizes Appendix B directional FDR (`cor_dFDR_classCond`, `cor_dFDR_fullCalib_argmin`, `cor_dFDR_twoClass_classCond`) and the counterexamples `cor_dFDR_literal_counterexample` and `cor_dFDR_argmin_counterexample`.

## Source-to-Lean Correspondence

| Paper Item (`GHRM24_Rev.tex`, `arXiv:2403.12295v2`) | Lean Module(s) | Key Declarations (`namespace Papers.arxiv_2403_12295`) |
|:--- |:--- |:--- |
| Sec. 2 (Eqs. (4), (6), (9), Assumptions 1--2, Remarks 2.1, 2.4, Lemma 2.1) | `Defs.lean`, `ConformalSets.lean` | `conformalPredSet`, `marginal_coverage_of_superUniform`, `fullSelection_fcr_le`, `HasNoScoreTies`, `IsCadlagScore`, `conformalPredSet_fullCalibratedPValue_eq_setOf_le`, `adjustedPValue`, `measureReal_adjustedPValue_le_of_notMem_sUnion`, `informativeFDP_le_selectiveFCP` |
| Sec. 2.3 & Sec. 7 (Examples 2.1--2.3, Remark 2.3) | `AdjustedPValues.lean` | `adjustedPValue_inter`, `adjustedPValue_excludeFinset`, `adjustedPValue_nontrivialClassif`, `adjustedPValue_cardLeClassif`, `adjustedPValue_excludeSet`, `adjustedPValue_excludeIcc_locallyWeighted`, `adjustedPValue_excludeIcc_cqr`, `adjustedPValue_length_locallyWeighted`, `adjustedPValue_length_cqr`, `adjustedPValue_localizing` |
| Sec. 3.1 (Definition 1, Theorem 3.1, Corollary 3.2, Remark 3.1) & App. F.1 | `Defs.lean`, `ConformalSets.lean`, `InfoSPResults.lean` | `infoSPSelection`, `infoSPProc`, `iterativeBH_eq_infoSPSelection`, `infoSP_fullCalib_fcr_le`, `infoSP_fullCalib_fcr_le_of_finite`, `infoSP_fullCalib_fcr_le_of_intervalDownward`, `infoSP_classCalib_fcr_le`, `infoSP_fullCalib_fdr_le`, `infoSP_classCalib_fdr_le` |
| Sec. 3.2 (Assumption 3, Definition 2, Theorem 3.3), App. F.2, App. G (Lemma H.5) | `CalibrationSplitting.lean`, `MainResults.lean` | `IsPermPreservingSel`, `calibrationSplitting_cond_error_le`, `calibrationSplitting_error_le`, `preprocessedPValue`, `infoSCOPProc`, `infoSCOP_fcr_le`, `infoSCOP_iid_fcr_le`, `infoSCOP_fdr_le`, `main_results_nonvacuous` |
| Sec. 4.1 (Corollary 4.1, Remark 4.1) & App. B (Remark B.2) | `RegressionExclusion.lean` | `cor_abexcluded_infoSP`, `cor_abexcluded_infoSP_iid`, `rem_excludingIntervals_cqr_infoSP`, `regressionDirRule`, `regressionDirFDP`, `regressionDirFDR`, `rem_predictionInterval_dirFDR_le` |
| Sec. 4.2 (Corollary 4.2, CQR remark) & App. I (Corollary I.1, Yeast promoter application) | `RegressionApplications.lean` | `lengthPosInterval_not_intervalDownwardClosed`, `adjustedPValue_lengthPos_ne_formula_at_zero_score`, `cor_length_infoSP`, `cor_length_literal_iid_infoSP`, `rem_length_cqr_infoSP`, `rem_length_cqr_literal_iid_counterexample`, `cor_JConesided_infoSP`, `oneSidedResidualScore`, `adjustedPValue_excludeIci_locallyWeighted`, `regression_applications_nonvacuous` |
| Sec. 5.3 (Proposition 5.1) & App. F.4 | `BinaryClassificationZhao.lean`, `BinaryClassificationExactFCR.lean`, `BinaryClassificationCounterexample.lean` | `zhaoPValue`, `postProcessClassif_infoSP_fullCalib_eq_zhaoPValue`, `infoSP_binaryClassif_fcr_eq_truncated_iid`, `infoSP_binaryClassif_fcr_le`, `infoSP_binaryClassif_fcr_eq_of_ae_le`, `infoSP_binaryClassif_fcr_eq_of_mul_le_one`, `infoSP_binaryClassif_fcr_eq_of_prob_eq_one`, `prop_InfoSPClassif_counterexample`, `binary_classif_exact_fcr_nonvacuous` |
| App. B (Eq. (24), Corollary B.1, Remark B.1) | `DirectionalFDR.lean` | `trichotomyLabel`, `directionalFDP`, `directionalFDR`, `directionalInfoSet`, `adjustedPValue_directionalInfoSet`, `cor_dFDR_literal_counterexample`, `cor_dFDR_argmin_counterexample`, `cor_dFDR_classCond`, `cor_dFDR_fullCalib_argmin`, `cor_dFDR_twoClass_classCond`, `directional_fdr_nonvacuous` |
| App. C (Theorem C.1, Propositions C.2--C.4, Lemma C.5) | `GeneralFCR.lean`, `ConformalDependence.lean` | `selMinCard`, `IsConcordantSel`, `IsGeneralPValueModel`, `generalBY_fcr_le`, `isConcordantSel_infoSPSelection`, `isConcordantSel_monotoneThresholdSel`, `exists_topK_not_isConcordantSel`, `fullCalibP`, `classCalibP`, `general_by_infoSP_nonvacuous`, `conformal_dependence_nonvacuous` |
| App. D (Proposition D.1) & App. F.3 | `AdaptiveInfoSP.lean` | `calibClassPropEst`, `storeyClassPropEst`, `adaptCalibP`, `adaptInfoSPProc`, `adaptInfoSP_classCond_fcr_le`, `adaptInfoSP_iid_fcr_le`, `adapt_infoSP_nonvacuous` |
| App. G (Lemmas H.1--H.4) & App. H (Theorem G.1, alternative proof) | `PaperLib.Statistics.MultipleTesting.PRDS`, `AlternativePRDSProof.lean` | `Statistics.integral_inv_le_of_superUniform_antitone`, `Statistics.integral_inv_le_of_superUniform_Icc_cond_monotoneOn`, `Statistics.integral_binomial_inv_add_one`, `Statistics.stepUpCount_eq_and_le_iff_of_majorized`, `isPRDSOn_fullCalib_adjustedPValue`, `isPRDSOn_classCalib_adjustedPValue`, `infoSP_fullCalib_fcr_le_via_PRDS`, `infoSP_classCalib_fcr_le_via_PRDS` |

## Module Breakdown

| Module | Lines |
|:--- | ---: |
| `Papers/arxiv-2403.12295/Defs.lean` | 700 |
| `Papers/arxiv-2403.12295/ConformalSets.lean` | 874 |
| `Papers/arxiv-2403.12295/AdjustedPValues.lean` | 602 |
| `Papers/arxiv-2403.12295/GeneralFCR.lean` | 1,308 |
| `Papers/arxiv-2403.12295/ConformalDependence.lean` | 1,389 |
| `Papers/arxiv-2403.12295/CalibrationSplitting.lean` | 906 |
| `Papers/arxiv-2403.12295/InfoSPResults.lean` | 1,150 |
| `Papers/arxiv-2403.12295/AlternativePRDSProof.lean` | 453 |
| `Papers/arxiv-2403.12295/MainResults.lean` | 1,396 |
| `Papers/arxiv-2403.12295/AdaptiveInfoSP.lean` | 1,308 |
| `Papers/arxiv-2403.12295/BinaryClassificationZhao.lean` | 1,175 |
| `Papers/arxiv-2403.12295/BinaryClassificationExactFCR.lean` | 1,430 |
| `Papers/arxiv-2403.12295/BinaryClassificationCounterexample.lean` | 619 |
| `Papers/arxiv-2403.12295/RegressionExclusion.lean` | 1,020 |
| `Papers/arxiv-2403.12295/RegressionApplications.lean` | 1,352 |
| `Papers/arxiv-2403.12295/DirectionalFDR.lean` | 1,210 |
| `Papers/arxiv-2403.12295.lean` | 132 |
| **Total (`Papers/arxiv-2403.12295*`)** | **17,024** |
