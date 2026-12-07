# Finite-Horizon Quickest Change Detection Balancing Latency with False Alarm Probability

Lean 4 formalization of every mathematical definition, lemma, theorem, corollary, and analytical
remark in Yu-Han Huang and Venugopal V. Veeravalli, *"Finite-Horizon Quickest Change Detection
Balancing Latency with False Alarm Probability"* (`arXiv:2511.12803v1`). All declarations are
proved inside `namespace Papers.arxiv_2511_12803` under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with no external preprint hypotheses or custom axioms.

## Formalization Notes

All main asymptotic and non-asymptotic results of `arXiv:2511.12803v1` hold under standard Lean
axioms after two minor local statement repairs (each accompanied by a compiling counterexample and
joint non-vacuity witness `Papers.arxiv_2511_12803.section5_gaussian_benchmark_nonvacuous` in
`Papers/arxiv_2511_12803/GaussianBenchmark.lean`).

### 1. Integer Ceiling on the CGF Infimum in Theorem 2 (Equation (18))

- **Compiled statement (Theorem 2, `main.tex:258–272`, `arXiv:2511.12803v1`)**: Equation (2)
  (`main.tex:113`) defines the finite-horizon latency $\ell$ over integers $d \in [T] = \{1, \dots, T\}$,
  so $\ell \ge 1$ whenever $T \ge 1$. Equation (18) (`main.tex:268`) states the real-valued upper bound
  $$\ell \le \inf_{\theta \in (0, 1)} \left\{ \frac{1}{\lvert \Lambda(\theta) \rvert} \left[ \log\left(\frac{1}{\delta_{\mathrm{D}}}\right) + \theta \beta(T, \delta_{\mathrm{F}}, r) \right] \right\}$$
  without an outer ceiling $\lceil \cdot \rceil$ (compare Equation (30) at `main.tex:449` and
  Corollary 1 at `main.tex:464`, where $\lceil \cdot \rceil$ is written explicitly).
- **Counterexample under all standing and local hypotheses**: When the post-change Kullback–Leibler
  separation is sufficiently large, the real infimum lies in $(0, 1)$, whereas every integer delay
  satisfies $\ell \ge 1$. Specifically, for $f_0 = \mathcal{N}(0, 1)$, $f_1 = \mathcal{N}(10, 1)$,
  $T = 10$, $r = 2$, and $\delta_{\mathrm{F}} = \delta_{\mathrm{D}} = 1/4$ (with $K = 100 < \infty$,
  $\delta_{\mathrm{F}} + \delta_{\mathrm{D}} = 1/2 < 1$, and non-empty admissible change-point set
  $[1, 9]$), evaluating at $\theta = 1/2$ gives $\lvert \Lambda(1/2) \rvert = 25/2$ and CGF infimum
  $< 1 \le \ell$ for both TVT-CuSum and TVT-SR:
  - `Papers.arxiv_2511_12803.tvtCusum_latency_not_le_unceiled`
  - `Papers.arxiv_2511_12803.tvtSr_latency_not_le_unceiled`
- **Formalization**: Applying `Nat.ceil` ($\lceil \cdot \rceil$) to the CGF infimum over
  $\theta \in (0, 1)$ makes the bound valid for all $T \ge 1$, $r > 1$, and
  $\delta_{\mathrm{F}}, \delta_{\mathrm{D}} \in (0, 1)$ without requiring an interior minimizer,
  and preserves the $\mathcal{O}(\log T)$ scaling in Remark 1 (`main.tex:276–277`):
  - `Papers.arxiv_2511_12803.tvtCusum_latency_le`
  - `Papers.arxiv_2511_12803.tvtSr_latency_le`

### 2. Strict Pre-Change Window Inequality in Theorem 3 (Equations (29) and (30))

- **Compiled statement (Theorem 3, `main.tex:433–454`, `arXiv:2511.12803v1`)**: Equation (29)
  (`main.tex:443`) states the non-strict pre-change window condition
  $m \ge \frac{8\sigma^2}{\Delta^2} \beta(T, \delta_{\mathrm{F}})$, whereas the latency bound in
  Equation (30) (`main.tex:449`) contains the fraction
  $$\frac{8\sigma^2 m \beta(T, \delta_{\mathrm{F}})}{\Delta^2 m - 8\sigma^2 \beta(T, \delta_{\mathrm{F}})},$$
  whose denominator vanishes at boundary equality $m = \frac{8\sigma^2}{\Delta^2} \beta(T, \delta_{\mathrm{F}})$.
  In Appendix D (`main.tex:1010` and `main.tex:1109`), the authors' proofs state the intended
  strict inequality $m > \frac{8\sigma^2}{\Delta^2} \beta(T, \delta_{\mathrm{F}})$.
- **Boundary witness**: For $\sigma = 1$, $T = 10$, $\delta_{\mathrm{F}} = \delta_{\mathrm{D}} = 1/4$,
  $m = 1$, $\mu_0 = 0$, and $\mu_1 = \sqrt{8 \beta(10, 1/4)}$ on Gaussian densities
  $f_0 = \mathcal{N}(0, 1)$ and $f_1 = \mathcal{N}(\mu_1, 1)$, all standing sub-Gaussian hypotheses
  and the non-strict condition $m \ge \frac{8\sigma^2}{\Delta^2} \beta(T, \delta_{\mathrm{F}})$ hold,
  while the numerator $8\sigma^2 m \beta(T, \delta_{\mathrm{F}})$ is strictly positive and the
  denominator $\Delta^2 m - 8\sigma^2 \beta(T, \delta_{\mathrm{F}})$ equals zero:
  - `Papers.arxiv_2511_12803.glr_boundary_window_denom_zero_and_not_le`
  - `Papers.arxiv_2511_12803.gsr_boundary_window_denom_zero_and_not_le`
- **Formalization**: Requiring the strict inequality
  $m > \frac{8\sigma^2}{\Delta^2} \beta(T, \delta_{\mathrm{F}})$ (matching Appendix D,
  `main.tex:1010,1109`) ensures a strictly positive denominator in Equation (30) and implies
  Corollary 1 (`main.tex:459–469`), where
  $m = \left\lceil \frac{16\sigma^2}{\Delta^2} \beta(T, \delta_{\mathrm{F}}) \right\rceil$
  automatically satisfies the strict bound:
  - `Papers.arxiv_2511_12803.glr_latency_le` and `Papers.arxiv_2511_12803.glr_latency_le_subGaussian`
  - `Papers.arxiv_2511_12803.gsr_latency_le` and `Papers.arxiv_2511_12803.gsr_latency_le_subGaussian`

## Source & Attribution

- **Title**: *Finite-Horizon Quickest Change Detection Balancing Latency with False Alarm Probability*
- **Author(s)**: Yu-Han Huang, Venugopal V. Veeravalli
- **Copyright**: Copyright © 2025 Yu-Han Huang, Venugopal V. Veeravalli (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2511.12803 (`arXiv:2511.12803v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Module Map

- **`Papers/arxiv-2511.12803.lean`** (`Papers.arxiv_2511_12803`): Umbrella module re-exporting all six formalization modules.
- **`Papers/arxiv-2511.12803/ProblemFormulation.lean`** (Section 2, Section 3 Equation (4), Appendix B Radon–Nikodym identities):
  - Positive densities `IsPositiveDensity`, induced probability measures `densityMeasure`, likelihood ratios `lrRatio`, and log-likelihood ratios `llr`.
  - Infinite-horizon product trajectory measures `probInfty` ($\mathbb{P}_\infty$) and `probChange` ($\mathbb{P}_\nu$) on `ℕ → 𝓧`, 1-indexed causal prefix filtration `obsFiltration`, pre-change measure agreement, and finite-window Radon–Nikodym change of measure.
  - Finite-horizon `admissibleDelays`, `latency` ($\ell$, Equation (2)), and `falseAlarmProb` ($\mathbb{P}_\infty(\tau \le T)$, Equation (3)), together with Kullback–Leibler divergence `klDivergenceDensity` and second-moment log-likelihood constant `kConst` ($K$, Equation (4)).
- **`Papers/arxiv-2511.12803/LatencyLowerBound.lean`** (Section 3 Theorem 1, Remark 1 lower bound, Appendix B Lemma 3 and Lemma 4):
  - Bridge `toReal_klDiv_densityMeasure` to `InformationTheory.klDiv` and strict inequalities $0 < D(f_1 \Vert f_0) < K$ (`klDivergenceDensity_pos`, `klDivergenceDensity_lt_kConst`, `kConst_pos`).
  - False-alarm window pigeonhole Lemma 3 (`exists_window_measureReal_le_div_floor`, `exists_pos_window_measureReal_le`), finite-window event decomposition (`eventHighLLR`, `eventLowLLR`, `nonasymptotic_delay_tradeoff`, `latency_ge_div_tilde_c`), divergence of latency as $T \to \infty$ in Lemma 4 (`tendsto_latency_atTop`), Theorem 1 universal asymptotic latency lower bound (`asymptotic_lower_bound_latency`, `asymptotic_lower_bound_latency_const`, `eventually_latency_ge_mul_log`), and Remark 1 polynomial-decay $\Omega(\log T)$ lower bound (`log_isBigO_latency_of_poly`).
- **`Papers/arxiv-2511.12803/KnownDistributions.lean`** (Section 4.1 Theorem 2, Remark 1 upper bound, Appendix A Lemma 2):
  - Page's CuSum (`cusumStat`, `cusumStat_succ`, `cusumStoppingTime`) and Shiryaev–Roberts (`srStat`, `srStat_succ`, `srStoppingTime`) procedures, Dirichlet series `zetaSeries` (bridged to `riemannZeta` via `zetaSeries_eq_riemannZeta_re`), and time-varying threshold procedures TVT-CuSum and TVT-SR (`tvtCusumThreshold`, `tvtCusumStoppingTime`, `tvtSrThreshold`, `tvtSrStoppingTime`).
  - Reverse log-likelihood cumulant generating function `llrNegCGF` (bridged to `ProbabilityTheory.cgf` via `llrNegCGF_eq_cgf`), strict negativity on $(0, 1)$ (`llrNegCGF_neg`), Appendix A weighted likelihood-ratio supermartingale Lemma 2 (`supermartingale_weightedLRProcess`, `supermartingale_prependedWeightedLRProcess`), Theorem 2 false-alarm and latency upper bounds (`tvtCusum_false_alarm_le`, `tvtSr_false_alarm_le`, `tvtCusum_latency_le`, `tvtSr_latency_le`), and Remark 1 polynomial-decay $\mathcal{O}(\log T)$ scaling (`tvtCusum_latency_isBigO_log_of_poly`, `tvtSr_latency_isBigO_log_of_poly`).
- **`Papers/arxiv-2511.12803/SubGaussianConcentration.lean`** (Section 4.2 Lemma 1, Appendix C, Appendix D Lemmas 5, 6, and 7):
  - Univariate Gaussian density `gaussianDensity`, Gaussian KL divergence `gaussianKL`, empirical mean `empiricalMean`, change gap `changeGap`, and closed-form GLR split identity of Lemma 1 (`log_glr_split_eq_gaussianKL`, `glr_split_ratio_eq_exp_glrSplitStat`).
  - Explicit countable geometric-grid mixture supermartingale `kaufmannKoolenMixtureProcess`, Kaufmann–Koolen Lemma 13 level-set inclusion (Lemma 6, `exists_mixture_supermartingale_inclusion`), time-uniform sub-Gaussian empirical-mean concentration (Lemma 5, `measureReal_exists_mixProcess_gt_le`, `measureReal_exists_shifted_mixProcess_gt_le`), and Besson et al. Lemma 10 two-sample sub-Gaussian concentration (Lemma 7, `measureReal_twoSample_subGaussian_diff_gt_le`, `measureReal_twoSample_subGaussian_diff_ge_le`).
- **`Papers/arxiv-2511.12803/UnknownDistributions.lean`** (Section 4.2 Theorem 3, Corollary 1, Remark 2, Appendix D):
  - Generalized Likelihood Ratio (`glrStat`, `glrThreshold`, `glrStoppingTime`) and Generalized Shiryaev–Roberts (`gsrStat`, `gsrThreshold`, `gsrStoppingTime`) detectors.
  - Theorem 3 false-alarm and latency bounds (`glr_false_alarm_le`, `gsr_false_alarm_le`, `glr_latency_le`, `gsr_latency_le`), Corollary 1 $\mathcal{O}(\log T)$ order-optimality (`corollary_glr_latency_isBigO_log`, `corollary_gsr_latency_isBigO_log`), and Remark 2 non-i.i.d. sub-Gaussian generalizations (`glr_false_alarm_le_subGaussian`, `gsr_false_alarm_le_subGaussian`, `glr_latency_le_subGaussian`, `gsr_latency_le_subGaussian`, `corollary_glr_latency_isBigO_log_subGaussian`, `corollary_gsr_latency_isBigO_log_subGaussian`).
- **`Papers/arxiv-2511.12803/GaussianBenchmark.lean`** (Section 5 analytical constructions and Gaussian benchmark):
  - Canonical bridges to `ProbabilityTheory.gaussianPDFReal`, `ProbabilityTheory.gaussianReal`, and `InformationTheory.klDiv`, plus closed-form Gaussian formulas for `klDivergenceDensity`, `kConst`, and `llrNegCGF`.
  - Double-supremum profile likelihood identity (`glrProfileRatio_eq_biSup`) and Section 5's downsampled GLR detector (`downsampledGlrStat`, `downsampledGlrStoppingTime`, `downsampledGlr_false_alarm_le`, `downsampledGlr_latency_le`).
  - Gaussian counterexamples for the two minor statement repairs documented in `## Formalization Notes` (`tvtCusum_latency_not_le_unceiled`, `tvtSr_latency_not_le_unceiled`, `glr_boundary_window_denom_zero_and_not_le`, `gsr_boundary_window_denom_zero_and_not_le`) and joint $\mathcal{N}(0, 1) \to \mathcal{N}(1, 1)$ benchmark verification (`section5_gaussian_benchmark_divergences`, `section5_gaussian_benchmark_nonvacuous`). Empirical Monte Carlo percentiles plotted in Figure 1 ($2 \times 10^5$ simulated trajectories) are numerical simulations rather than deductive theorems.

## Statement Repairs Summary

Two minor boundary/rounding repairs are documented in `## Formalization Notes` alongside compiling Gaussian counterexamples and full downstream proofs:

1. **Integer rounding in Theorem 2 (Equation (18), `main.tex:268`)**: `Papers.arxiv_2511_12803.tvtCusum_latency_le` and `Papers.arxiv_2511_12803.tvtSr_latency_le` wrap the real CGF infimum in `Nat.ceil` (witnessed necessary on $\mathcal{N}(0, 1) \to \mathcal{N}(10, 1)$ by `Papers.arxiv_2511_12803.tvtCusum_latency_not_le_unceiled` and `Papers.arxiv_2511_12803.tvtSr_latency_not_le_unceiled`).
2. **Strict pre-change window inequality in Theorem 3 (Equations (29) and (30), `main.tex:443,449`)**: `Papers.arxiv_2511_12803.glr_latency_le` and `Papers.arxiv_2511_12803.gsr_latency_le` use the strict pre-change window condition $m > (8\sigma^2 / \Delta^2)\beta(T, \delta_{\mathrm{F}})$ stated in Appendix D (`main.tex:1010,1109`) so the denominator $\Delta^2 m - 8\sigma^2 \beta(T, \delta_{\mathrm{F}})$ in Equation (30) is strictly positive (witnessed at boundary equality by `Papers.arxiv_2511_12803.glr_boundary_window_denom_zero_and_not_le` and `Papers.arxiv_2511_12803.gsr_boundary_window_denom_zero_and_not_le`).
