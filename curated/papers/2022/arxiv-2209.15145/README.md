# Batch Multivalid Conformal Prediction (`arXiv:2209.15145v1`)

Formalization in Lean 4 (`v4.36.0`) of the algorithms, convergence theorems, concentration
inequalities, out-of-sample generalization bounds, and sample complexity guarantees from *Batch
Multivalid Conformal Prediction*, proved strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Batch Multivalid Conformal Prediction*
- **Author(s)**: Christopher Jung, Georgy Noarov, Ramya Ramalingam, Aaron Roth
- **Copyright**: Copyright © 2022 Christopher Jung, Georgy Noarov, Ramya Ramalingam, Aaron Roth (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2209.15145 (`arXiv:2209.15145v1`); arXiv cs.LG (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, propositions, theorems, claims, remarks,
algorithms, and the mathematical diagram (`fig:lipschitz-distr-area-bound`) from the compiled
source `main.tex` (`\fulltrue`, `arXiv:2209.15145v1`). Empirical
experiment plots (`sec:experiments`, `app:experiments`) are outside the theorem scope.

Every theorem is proved strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`), reusing canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers (probability
kernels, empirical measures, conformal prediction sets, quantile pinball loss, De Finetti
exchangeability, covering numbers, VC-dimension uniform convergence, and multiplicative Chernoff
bounds). Statement discrepancies discovered during formalization (along with compiling
counterexamples on genuine atomless/discrete score distributions and an overlapping multi-group
intended-domain conformal witness on $\mathbb{R} \times \mathbb{R}$) are documented in
[Formalization Notes](#formalization-notes) and proved in [`Errata.lean`](Papers/arxiv_2209_15145/Errata.lean).

## Module Map

* [`Papers/arxiv_2209_15145.lean`](Papers/arxiv_2209_15145/) — Umbrella module re-exporting all
  ten paper modules.
* [`Basic.lean`](Papers/arxiv_2209_15145/Basic.lean) — Prediction sets `predictionSet` (aliasing
  `Statistics.conformalPredictionSetReal`), conditional nonconformity score kernels `scoreKernel`,
  quantile and $\rho$-Lipschitz conditions (`IsLipschitzCondScore`, `IsLipschitzScoreKernel`),
  expected pinball risk `pinballRisk` (over `ProbabilityTheory.pinballLoss`), marginal quantile
  consistency (`marginalQuantileError`, `IsMarginalQuantileConsistent`), region patching
  `patchModel`, and the `BatchGCP` linear group-offset model (`gcpModel`, `IsBatchGCPSolution`).
* [`Defs.lean`](Papers/arxiv_2209_15145/Defs.lean) — Uniform grid `unitGrid` ($[1/m]$), rounding `roundToGrid`, quantile
  calibration error `quantileCalibError`, approximate quantile multicalibration
  `IsApproxQuantileMulticalibrated`, iterative `BatchMVP` steps (`batchMVPStep`, `batchMVPRun`,
  and literal `literalBatchMVPStep`), reachable model finset `mvpModelFinset`, and empirical score
  distribution `empiricalScoreMeasure`.
* [`PinballProgress.lean`](Papers/arxiv_2209_15145/PinballProgress.lean) — Expected pinball derivative (`Lemma A.1`:
  `expected_pinballLoss_deriv`, `hasDerivAt_expected_pinballLoss`), $\rho$-Lipschitz shifted CDF
  envelopes (`Lemma A.2` and `fig:lipschitz-distr-area-bound`: `upperLipschitzCDFEnvelope`,
  `lowerLipschitzCDFEnvelope`, `shiftedScoreCDF_integral_bounds`), and progress/anti-progress
  lemmas (`Lemma 3.1`: `pinballRisk_shift_bounds`; `Lemma 3.2`: `pinballRisk_patchModel_le`).
* [`Algorithms.lean`](Papers/arxiv_2209_15145/Algorithms.lean) — Existence of `BatchGCP` minimizers
  (`exists_isBatchGCPSolution`), exact group-conditional score and conformal prediction-set
  coverage (`Theorem 3.1`: `batchGCP_group_conditional_predictionSet_coverage`), calibration-to-coverage
  transfer (`Claim 3.1`: `approxQuantileMulticalibrated_predictionSet_bound`), and distributional
  convergence of `BatchMVP` within $T \le 32\rho^3 / \alpha^2$ rounds (`Theorem 3.2`:
  `batchMVP_convergence`, `batchMVP_predictionSet_convergence`).
* [`Concentration.lean`](Papers/arxiv_2209_15145/Concentration.lean) — De Finetti transfer from i.i.d. finite-sample bounds
  to infinite exchangeable sequences (`Remark B.1`: `exchangeable_prefix_prob_le_of_iid`),
  additive Chernoff / Hoeffding concentration (`Theorem B.1` and eq. (4):
  `additive_chernoff_bound`, `empirical_mean_hoeffding_bound`), multiplicative Chernoff bounds for
  $\eta \le 1$, and unconditional rational Bernstein inequalities (`Theorem B.2`:
  `multiplicative_chernoff_bound`, `multiplicative_chernoff_unconditional`,
  `empirical_measure_bernstein_bound`).
* [`EmpiricalCalibration.lean`](Papers/arxiv_2209_15145/EmpiricalCalibration.lean) — Empirical bucket-mass concentration
  (`Lemma B.1`: `prob_measure_mult_chernoff`), joint bucket-CDF concentration (`Lemma B.2`:
  `prob_measure_cdf_mult_chernoff`), conditional CDF concentration (`Lemma B.3`:
  `add_cdf_chernoff`), squared quantile-deviation concentration (`Lemma B.4`:
  `quantile_difference_squared_chernoff`), and unconditional single-bucket quantile calibration
  concentration (`Lemma B.5`: `quantile_error_add_chernoff`, `bucketQuantileError_bernstein_bound`).
* [`GeneralizationGCP.lean`](Papers/arxiv_2209_15145/GeneralizationGCP.lean) — Finite Euclidean $\varepsilon$-nets
  (`Lemma B.6`: `exists_euclidean_closedBall_epsNet`) and high-probability out-of-sample
  group-conditional score and prediction-set coverage guarantees for empirical `BatchGCP`
  (`Theorem B.3`: `batchGCP_generalization`, `batchGCP_generalization_predictionSet`).
* [`GeneralizationMVP.lean`](Papers/arxiv_2209_15145/GeneralizationMVP.lean) — Reachable model-class cardinality upper
  bounds (`Lemma B.7`: `card_mvpModelFinset_le`, `card_mvpModelFinset_le_four_mul`) and uniform
  out-of-sample quantile multicalibration and prediction-set coverage guarantees (`Theorem 4.1`:
  `batchMVP_alpha_prime_bound`, `batchMVP_literal_alpha_prime_bound`,
  `batchMVP_alpha_prime_bound_all_rounds`, `batchMVP_alpha_prime_predictionSet_bound`).
* [`SampleComplexityMVP.lean`](Papers/arxiv_2209_15145/SampleComplexityMVP.lean) — Finite-sample halting complexity
  guarantee for `BatchMVP` with $m = \rho^2 / (2\alpha)$ (`Theorem 4.2`: `batchMVPSampleBound`,
  `batchMVP_sample_complexity`) and end-to-end PAC conformal prediction-set coverage corollary
  (`batchMVP_sample_complexity_predictionSet`).
* [`Errata.lean`](Papers/arxiv_2209_15145/Errata.lean) — Concrete counterexample theorems on continuous and discrete score
  distributions verifying every discrepancy logged in [Formalization Notes](#formalization-notes), together with the
  joint intended-domain conformal witness `intended_domain_conformal_witness`.

## Formalization Notes

This section logs statement and proof discrepancies observed while formalizing Christopher Jung,
Georgy Noarov, Ramya Ramalingam, and Aaron Roth, *Batch Multivalid Conformal Prediction*
(`arXiv:2209.15145v1`, `main.tex`, compiled under `\fulltrue`), all proved strictly under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All standing measurability, positivity, atomlessness, $[0, 1]$-support, and Lipschitz
assumptions of the paper are jointly verified on a continuous overlapping two-group conformal
regression instance on $\mathbb{R} \times \mathbb{R}$ by
`Papers.arxiv_2209_15145.intended_domain_conformal_witness` (`Papers/arxiv_2209_15145/Errata.lean`).

### 1. `BatchMVP` Initialization and Patch-Update Rule (Algorithm 2, `alg:batch-quantile-multicalibrator`)

* **Compiled source location**: `main.tex`, lines 576, 586, and
  1496 (`arXiv:2209.15145v1`).
* **Discrepancies**:
  1. Line 576 writes $f_0(x) = \min_{v \in [1/m]} |v - f(x)|$ rather than an
     $\mathrm{argmin}_{v \in [1/m]} |v - f(x)|$ (nearest grid-point rounding).
  2. Line 586 restricts the patch step $\Delta_t$ to the nonnegative grid $[1/m] \subseteq [0, 1]$
     rather than choosing a replacement grid threshold $v'_t \in [1/m]$ (equivalently, a signed
     shift $\Delta_t = v'_t - v_t$ keeping $f_{t+1}(x) \in [1/m]$). For any over-covering grid
     predictor (such as $f_0 \equiv 1$ with $q = 1/4$), nonnegative shifts $\Delta_t \in [1/m]$
     leave predictions $\ge 1$, never achieve $\alpha$-approximate $q$-quantile multicalibration,
     and never reduce population pinball risk.
  3. Line 1496 in the proof of Theorem 4.2 (`thm:BatchMVP_sample_complexity`) asserts that
     minimizing the absolute derivative of empirical conditional pinball loss over the discrete
     grid $[1/m]$ minimizes empirical conditional pinball risk over $[1/m]$. On finite empirical
     score distributions, the unique grid minimizer of $|\tilde{F}(v') - q|$ can strictly fail to
     minimize empirical `pinballRisk` over $[1/m]$.
* **Counterexamples**:
  * `Papers.arxiv_2209_15145.literalBatchMVPStep_nonneg_shift_counterexample`
    (`Papers/arxiv_2209_15145/Errata.lean`): witnesses the failure of nonnegative shifts
    $\Delta_t \in [1/m]$ under all standing and local hypotheses including $m = 8\rho^2 / \alpha$.
  * `Papers.arxiv_2209_15145.empirical_deriv_argmin_not_pinballRisk_min`
    (`Papers/arxiv_2209_15145/Errata.lean`): constructs a $3$-point empirical score distribution on
    which the unique grid minimizer of $|\tilde{F}(v') - q|$ strictly fails to minimize empirical
    `pinballRisk`.
* **Formalization resolution**: `Papers/arxiv_2209_15145/Defs.lean` defines nearest-grid
  rounding `roundToGrid` / `mvpInitModel` and defines `batchMVPStep` to select $v'_t \in [1/m]$
  directly minimizing `pinballRisk` on the patched model (`mvpSelectedNewVal`), while preserving
  `literalBatchMVPStep` for the counterexamples above.

### 2. Reachable Model-Class Cardinality (Lemma B.7, `lem:total-num-models`)

* **Compiled source location**: `main.tex`, lines 1374--1383
  (`arXiv:2209.15145v1`).
* **Discrepancy**: Line 1378 prints the equality $|\mathcal{C}_t| = ((m + 1)^2 |\mathcal{G}|)^t$
  (and line 1382 asserts $|\mathcal{C}_{t+1}| = (m + 1)^2 |\mathcal{G}| |\mathcal{C}_t|$), whereas
  different patch tuples $(f_t, v, g, v')$ can produce identical functions (for instance, on empty
  level-group buckets $B(f_t, v, g) = \emptyset$ or zero-shift updates $v' = v$), so
  $((m + 1)^2 |\mathcal{G}|)^t$ is an upper bound rather than an exact equality.
* **Counterexample**:
  * `Papers.arxiv_2209_15145.card_mvpModelFinset_lt_counterexample`
    (`Papers/arxiv_2209_15145/Errata.lean`): shows $|\mathcal{C}_1| = 2 < 4 = ((m + 1)^2
    |\mathcal{G}|)^1$ for $m = 1$, $|\mathcal{G}| = 1$, and $f_0 \equiv 0$.
* **Formalization resolution**: `Papers.arxiv_2209_15145.card_mvpModelFinset_le` and
  `Papers.arxiv_2209_15145.card_mvpModelFinset_le_four_mul`
  (`Papers/arxiv_2209_15145/GeneralizationMVP.lean`) prove the upper bounds
  $|\mathcal{C}_t| \le ((m + 1)^2 |\mathcal{G}|)^t \le (4 m^2 |\mathcal{G}|)^t$.

### 3. Multiplicative Chernoff Bounds (Theorem B.2, Lemmas B.1--B.2)

* **Compiled source location**: `main.tex`, lines 1074--1101
  (`arXiv:2209.15145v1`; `thm:mult-chernoff-bound`, `lem:prob-measure-mult-chernoff`,
  `lem:prob-measure-cdf-mult-chernoff`).
* **Discrepancies**:
  1. Theorem B.2 (`main.tex`, lines 1076--1079) asserts the two-sided tail bound
     $\Pr[|S_n - \mathbb{E}[S_n]| \ge \eta \mathbb{E}[S_n]] \le 2\exp(-\mathbb{E}[S_n]\eta^2 / 3)$
     for all $\eta > 0$, omitting the $\eta \le 1$ restriction required for the upper tail exponent
     $\eta^2 / 3$ (without $\eta \le 1$, the exponent grows linearly rather than quadratically in
     $\eta$, as in Bernstein's inequality $\eta^2 / (2 + 2\eta / 3)$).
  2. Lemmas B.1 and B.2 (`main.tex`, lines 1082--1101) omit the "with probability at least
     $1 - \delta$" quantifier from the displayed inequalities and inherit the missing $\eta \le 1$
     restriction when invoked with
     $\eta = \sqrt{3\ln(2/\delta) / (n p)}$.
* **Counterexamples**:
  * `Papers.arxiv_2209_15145.multiplicative_chernoff_gt_one_counterexample`
    (`Papers/arxiv_2209_15145/Errata.lean`): counterexample for Theorem B.2 with $n = 1$,
    mean $\mu = 1/100$, and $\eta = 99 > 1$.
  * `Papers.arxiv_2209_15145.prob_measure_mult_chernoff_gt_one_counterexample` and
    `Papers.arxiv_2209_15145.prob_measure_cdf_mult_chernoff_gt_one_counterexample`
    (`Papers/arxiv_2209_15145/Errata.lean`): atomless $1$-Lipschitz $[0, 1]$ counterexamples
    with $n = 1$ and $\delta = 1/200$ showing that both the deterministic inequality and the
    $(1 - \delta)$ probabilistic event fail when $\eta > 1$.
* **Formalization resolution**: `Papers/arxiv_2209_15145/Concentration.lean` and
  `Papers/arxiv_2209_15145/EmpiricalCalibration.lean` formalize both the $\eta \le 1$
  $(1 - \delta)$-probability Chernoff bounds (`multiplicative_chernoff_bound`,
  `prob_measure_mult_chernoff`, `prob_measure_cdf_mult_chernoff`) and unconditional rational
  Bernstein inequalities (`multiplicative_chernoff_unconditional`,
  `empirical_measure_bernstein_bound`) valid for all $\eta > 0$. The unconditional Bernstein
  bounds yield Lemmas B.3--B.5 without assuming $\eta \le 1$ on joint bucket-CDF masses and make
  Lemma B.5 unconditional across all bucket masses.

### 4. Proof and Formula Notes (Theorem 4.1, Theorem B.3, Theorem 4.2)

* **Out-of-sample `BatchMVP` bound (Theorem 4.1, `thm:BatchMVP_alpha_prime_bound`, `main.tex`,
  lines 660--666, 1318, 1341, 1348)**: The displayed theorem statement (`main.tex`, lines 660--666)
  omits the grid-resolution hypothesis $m = \rho^2 / (2\alpha)$ while using it in the proof
  (`main.tex`, line 1341); `batchMVP_alpha_prime_bound` and `batchMVP_literal_alpha_prime_bound`
  make $m = \rho^2 / (2\alpha)$ explicit. In addition, the displays in lines 664 and 1348 omit
  $\ln$ before $(\frac{4\pi^2 T^2}{3\delta})$ in the second additive term of $\alpha'$. Since
  $\ln x \le x$ for all $x \ge 0$, the printed expression (`batchMVPLiteralAlphaPrime`) is weaker
  than the $\ln$-tightened bound (`batchMVPAlphaPrime ≤ batchMVPLiteralAlphaPrime`) for $T \ge 1$,
  so both formulas hold verbatim for all $T \ge 1$ (`batchMVP_alpha_prime_bound`,
  `batchMVP_literal_alpha_prime_bound`). Because the union bound at line 1318 sums
  $\delta_t = \frac{6\delta}{\pi^2 t^2}$ over $t \ge 1$, `GeneralizationMVP.lean` also proves
  $(T + 1)$-indexed variants (`batchMVP_alpha_prime_bound_all_rounds`,
  `batchMVP_alpha_prime_stopping_bound_all_rounds`) covering halting at $T = 0$ without invoking
  $\ln(0)$.
* **`BatchGCP` generalization proof (Theorem B.3, `app:BatchGCP_generalization`, `main.tex`, lines
  1221, 1223, 1266, 1273)**: In the proof of Theorem B.3, the intermediate pinball-loss Hoeffding
  and Lipschitz-net estimates omit a $\sqrt{|\mathcal{G}|}$ factor in
  $\max_x |\hat{f}(x; \lambda) - f(x)| \le \sqrt{|\mathcal{G}|} \|\lambda\|_2$, and the final
  step invoking Lemma 3.2 (`lem:patch-pinball-loss-change`) relies on an unquantified
  "sufficiently large $n$" condition. The stated theorem itself (`main.tex`, lines 1211--1217)
  holds verbatim for all $n \ge 1$ and is proved in
  `Papers/arxiv_2209_15145/GeneralizationGCP.lean` (`batchGCP_generalization`,
  `batchGCP_generalization_predictionSet`) via VC uniform convergence of `gcpThresholdClass`,
  almost-sure empirical tie bounds (`ae_card_gcp_eq_le`), empirical KKT conditions
  (`empirical_gcp_kkt_bounds`), and Hoeffding group-frequency concentration.
* **`BatchMVP` sample complexity (Theorem 4.2, `thm:BatchMVP_sample_complexity`, `main.tex`, lines
  673, 1456, 1500)**: Line 673 (in the `\iffull` branch) prints $\delta'$ instead of $\delta$
  (while line 675 and line 676 use $\delta$), and lines 1456 and 1500 evaluate
  $\frac{\rho}{8m^2} - \frac{\alpha}{8m\rho}$ as $-\frac{\alpha^2}{4\rho^3}$ when
  $m = \frac{\rho^2}{2\alpha}$, whereas substituting $m = \frac{\rho^2}{2\alpha}$ gives
  $\frac{\rho}{8m^2} - \frac{\alpha}{8m\rho} = 0$. The printed sample complexity lower bound
  `batchMVPSampleBound` (`92928 * ...`, Theorem 4.2) still holds:
  `Papers/arxiv_2209_15145/SampleComplexityMVP.lean` proves `batchMVP_sample_complexity` under
  `batchMVPSampleBound` by sharpening the discrete bucket-error lower bound to
  $\frac{2\alpha}{3m}$ for $m \ge 2$ and establishing direct $[0, 1]$-endpoint pinball progress for
  $m = 1$, obtaining net empirical pinball-risk reduction at least $\frac{\alpha^2}{8\rho^3}$ per
  round.
