# Wireless Human-Machine Collaboration in Industry 5.0 (`arXiv:2410.14153v1`)

Lean 4 formalization of *Wireless Human-Machine Collaboration in Industry 5.0* by Gaoyang Pang,
Wanchun Liu, Dusit Niyato, Daniel Quevedo, Branka Vucetic, and Yonghui Li
(`arXiv:2410.14153v1`, October 2024).

All definitions, theorems, and proofs live inside `namespace Papers.arxiv_2410_14153` on
canonical types from `Mathlib`, `TauCeti`, and `PaperLib`, and are proved with zero `sorry`s
under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Module Map

| Module | Source Coverage | Key Declarations |
| --- | --- | --- |
| [Papers/arxiv_2410_14153.lean](Papers/arxiv_2410_14153/) | Root export umbrella | Public re-export of all submodules |
| [Defs.lean](Papers/arxiv_2410_14153/Defs.lean) | Sec. II, Sec. III-A.1, Sec. III-B Def. 1 & Assump. 1, Sec. IV-B Def. 2 | `plantTrajectory`, `machineControlInput`, `humanControlInput`, `humanLoopDuration`, `fblBlockErrorRate`, `tiHarqErrorProb`, `ccHarqErrorProb`, `irHarqErrorProb`, `openMachineProb`, `openHumanProb`, `IsLyapunovLike`, `IsStochasticallyStable`, `ControlLoopCase`, `IsLyapunovGainBound`, `machineStepFactor`, `humanStepFactor`, `controlPerformanceCost` |
| [HarqChannelDistributions.lean](Papers/arxiv_2410_14153/HarqChannelDistributions.lean) | Sec. III-A.2 Eqs. (12)–(14), Sec. III-C fading model | `freeSpacePathLoss`, `rayleighSnr`, `hasLaw_rayleighSnr`, `hasLaw_sum_rayleighSnr_gammaMeasure`, `pdf_sum_rayleighSnr_eq_erlang`, `fblBlockErrorRate_strictAntiOn_snr`, `tiHarqErrorProb_zero`, `tiHarqErrorProb_antitone`, `ccHarqErrorProb_antitone`, `irHarqErrorProb_mem_Ioo`, `shDelayProb`, `hasSum_shDelayProb_eq_one`, `shDelayPMF`, `shDelayProb_tail_mono`, `shDelayProb_errorFree` |
| [ControlLoopDistributions.lean](Papers/arxiv_2410_14153/ControlLoopDistributions.lean) | Sec. III-A.3 Eqs. (15)–(20) | `openHumanCountProb`, `tsum_nat_mul_openHumanCountProb`, `openHumanCountProb_eq_geometricMeasure`, `shDelayConv`, `paperShDelayConv`, `hasSum_shDelayConv_eq_one`, `pmf_sum_eq_shDelayConv`, `lagSumProb`, `lagSumProb_eq_markovChainLaw`, `closedLoopIntervalCondProb`, `paperClosedLoopIntervalCondProb`, `prob_sum_shDelay_add_markovLag_add_eq_closedLoopIntervalCondProb`, `closedLoopIntervalProb`, `hasSum_closedLoopIntervalProb_eq_one`, `summable_rpow_mul_closedLoopIntervalProb`, `summable_nat_mul_closedLoopIntervalProb`, `tsum_nat_mul_closedLoopIntervalProb` |
| [StabilityAnalysis.lean](Papers/arxiv_2410_14153/StabilityAnalysis.lean) | Sec. III-B.1 Thm. 1 Eq. (22), Eqs. (25)–(27), Prop. 1, Apps. A & C | `lyapunovTrajectoryEnvelope`, `integrable_lyapunov_cost`, `whmc_stochastic_stability`, `whmc_stochastic_stability_of_paper_condition`, `whmc_stochastic_stability_of_closedLoopIntervalProb`, `error_free_stochastic_stability`, `human_only_stochastic_stability`, `human_only_stochastic_stability_of_one_le`, `machine_only_stochastic_stability` |
| [StabilityRegion.lean](Papers/arxiv_2410_14153/StabilityRegion.lean) | Sec. III-B.2 Cor. 1(i)-(iii), Sec. III-C Markov models, App. B | `IsInStabilityRegion`, `IsInCorrectedStabilityRegion`, `stabilityRegion_mono_of_shDelay_tail`, `isInCorrectedStabilityRegion_mono_of_shDelay_tail`, `stability_boundary_alphaHM_affine`, `exists_unique_omegaStar`, `stability_boundary_alphaM_linear`, `strictConvexOn_oneLinearEq`, `strictConvexOn_crossPairBoundary`, `not_convex_stableRegion_alphaH_alphaM`, `prolongedResponseMatrix`, `randomResponseMatrix`, `variableResponseMatrix`, `twoStep_lagMoment_variable_lt_random_lt_prolonged` |
| [CartPoleExperiment.lean](Papers/arxiv_2410_14153/CartPoleExperiment.lean) | Sec. IV-A–IV-C Eqs. (29)–(34) | `cartPoleRotationalEq`, `cartPoleHorizontalEq`, `cartPole_accel_eqs_iff`, `cartPoleWeightNext_of_human_closed`, `cartPole_euler_angle_decay`, `cartPole_euler_prose_typo_ne`, `cartPolePerfCost_eq`, `not_isLyapunovLike_cartPoleThresholdCost`, `cartPoleHumanMatrix`, `cartPoleHumanStationary_unique`, `cartPole_whmc_stability_criteria_lt_one`, `cartPole_humanOnly_stability_criteria_gt_one` |
| [Counterexamples.lean](Papers/arxiv_2410_14153/Counterexamples.lean) | Non-vacuity witnesses & Sec. III-A/B/C & Apps. A-B counterexamples | `whmc_stochastic_stability_witness`, `machine_only_stochastic_stability_witness`, `cartPole_machineStepFactor_lt_one`, `erratum_eq7_openMachineProb_ne_closed`, `erratum_eq17_paperShDelayConv_invalid`, `erratum_eq19_paperClosedLoopIntervalCondProb_invalid`, `erratum_eq38_markov_lag_nonmultiplicative`, `erratum_threm1_markov_unbounded`, `erratum_threm1_lt_one_exponent_shift`, `erratum_coro1_eq23_false_boundary`, `erratum_coro1_part3_boundary_nonconvex` |

## Scope, Modeling Notes, and Limitations

- **Mathematical clarifications and formalization notes**: Several statements in `arXiv:2410.14153v1` require
  hypotheses or index corrections to hold as stated (for instance, explicit inter-cycle
  independence `iIndepFun L P` and the `(l - 1)` cycle-cost exponent or `1 ≤ Ω` condition in
  Theorem 1 / Eq. (25) / Eq. (26); off-by-one convolution indices in Eq. (18) and Eq. (20);
  the true root-based linear boundary in Corollary 1(ii) instead of Eq. (24); and the two-step
  non-convexity counterexample for Corollary 1(iii)). All discrepancies are documented with
  verified Lean counterexamples and sharp amended theorems in `## Formalization Notes`.
- **Non-theorem empirical and numerical content**: The source paper also reports Monte Carlo
  simulations for IR-HARQ block error rates (Eq. (12)), numerical stability
  region plots (Fig. 3, Fig. 5), human-subject cart-pole trajectory estimation in Section IV-C
  (resulting in the four-decimal empirical parameters and Fig. 6 plots), and rounded display values
  `(0.3723, 0.6277)` for the exact quantized Markov stationary distribution `(4404/11828,
  7424/11828)` (`cartPoleHumanStationary_approx`). Those empirical measurements and plots lie outside
  deductive theorem proving, whereas all exact algebraic identities, convexity comparisons,
  estimated stochastic matrix properties, and stability checks on those models are proved.
- **Normal approximation and thresholded evaluation**: Following Eq. (6),
  `fblBlockErrorRate` models the finite-blocklength normal-approximation formula of Polyanskiy et
  al. (`InformationTheory.fblDecodingError`). In Section IV-C, `not_isLyapunovLike_cartPoleThresholdCost`
  establishes that the empirical thresholded function `cartPoleThresholdCost` (Eq. (34)) vanishes
  when `0 < |θ| < 0.05` and therefore is not `IsLyapunovLike`.

## Formalization Notes

The discrepancies below were identified while formalizing the compiled claims and proofs of
`arXiv:2410.14153v1` (`Human_Machine_Collaboration.tex`). Each item cites the exact location in
the preprint, summarizes the mathematical issue, and points to both a compiling counterexample and
the amended formulation in Lean 4.

### 1. Eq. (7) (Section III-A.1, lines 259–264)

- **Source statement**: Writes
  $p_M(t) = \mathbb{P}[\zeta_{SC}(t) = \zeta_{CA}(t) = 1] = 1 - (1 - \varepsilon(\gamma_{SC}(t)))(1 - \varepsilon(\gamma_{CA}(t)))$.
- **Issue**: Under independent packet events $\zeta_{SC}(t), \zeta_{CA}(t) \in \{0, 1\}$, the first
  expression $\mathbb{P}[\zeta_{SC}(t) = \zeta_{CA}(t) = 1]$ equals the closed-loop probability
  $(1 - \varepsilon(\gamma_{SC}(t)))(1 - \varepsilon(\gamma_{CA}(t)))$, whereas the open-loop
  probability used in the second line, Eq. (8), and Section III-B is
  $1 - (1 - \varepsilon(\gamma_{SC}(t)))(1 - \varepsilon(\gamma_{CA}(t)))$.
- **Counterexample & formalization**: `erratum_eq7_openMachineProb_ne_closed` in
  [Counterexamples.lean](Papers/arxiv_2410_14153/Counterexamples.lean); `openMachineProb` in [Defs.lean](Papers/arxiv_2410_14153/Defs.lean).

### 2. Convolution Indexing in Eqs. (18)–(20) (Section III-A.3, lines 350–390)

- **Source statement**:
  - Eq. (18) (lines 350–358, line 354) writes $w_{k,m} = \sum_{i=1}^k w_{i,m-1} w_{k-i+1}$
    for $m > 1$.
  - Eq. (19) (lines 365–376, line 367) writes $\mathbb{P}[\tau_H(t' + i) = k \mid M = m]$
    on the left-hand side instead of $\mathbb{P}[\sum_{i=1}^m \tau_H(t' + i) = k \mid M = m]$.
  - Eq. (20) (lines 382–390, line 386) writes $z_{l,m} = \sum_{k=1}^{l-m} w_{k,m} v_{l-m-k+1,m}$
    for $l > m$.
- **Issue**: Because SH transmission delays satisfy $\tau_{SH} \ge 1$ and human lags satisfy
  $\tau_H \ge 1$, exact discrete convolution for $\sum_{i=1}^m \tau_{SH}(t' + i) = k$ requires
  $w_{k-i}$ rather than $w_{k-i+1}$, and conditioning $L = \sum_{i=1}^m \tau_{SH}(t' + i) + \sum_{i=1}^m \tau_H(t' + i) + m$
  on $\sum_{i=1}^m \tau_{SH} = k$ requires $v_{l-m-k,m}$ rather than $v_{l-m-k+1,m}$. Both extra
  $+1$ shifts assign positive probability mass to unattainable values below the minimum support.
- **Counterexample and formalization**: `erratum_eq17_paperShDelayConv_invalid` and
  `erratum_eq19_paperClosedLoopIntervalCondProb_invalid` in [Counterexamples.lean](Papers/arxiv_2410_14153/Counterexamples.lean);
  corrected distributions `shDelayConv`, `lagSumProb`, `closedLoopIntervalCondProb`, and
  `hasSum_closedLoopIntervalProb_eq_one` in [ControlLoopDistributions.lean](Papers/arxiv_2410_14153/ControlLoopDistributions.lean).

### 3. Theorem 1 (Eq. (22)), Special Cases, and Appendix A

#### 3(a). Unjustified Inter-Cycle Independence Under Markovian Human Lag

- **Source statement**: Section II-B.2 (line 207) and Section III-A.2 (line 288) model human
  control lag $\{\tau_H(t')\}$ as a Markov chain with transition matrix $\mathbf{M}$, yet Theorem 1
  (lines 427–434), Eq. (25) (line 488), and Appendix A (lines 731–764) factor joint cycle
  expectations across cycles as $\mathbb{E}[\Omega^{nL}]$ and
  $\mathbb{E}[\Xi(n+1)] = \mathbb{E}[\Omega^L]\Lambda\,\mathbb{E}[\Xi(n)]$.
- **Issue**: When $\{\tau_H(t')\}$ is a non-i.i.d. stationary Markov chain (such as the Prolonged
  Response Model $\mathbf{M}_h$ in Section III-C, line 558), joint cycle expectations do not factor:
  $\mathbb{E}[\Omega^{L_0 + L_1}] \neq \mathbb{E}[\Omega^{L_0}]^2$, and both Theorem 1 (Eq. (22))
  and the error-free condition (Eq. (25)) can fail with diverging $\mathbb{E}[V(\mathbf{x}(27n))]$ even though
  every standing hypothesis (except inter-cycle independence) holds and $\mathbb{E}[\Omega^L]\Lambda < 1$.
- **Counterexample and formalization**: `erratum_eq38_markov_lag_nonmultiplicative` and
  `erratum_threm1_markov_unbounded` in [Counterexamples.lean](Papers/arxiv_2410_14153/Counterexamples.lean);
  `whmc_stochastic_stability` and `error_free_stochastic_stability` in
  [StabilityAnalysis.lean](Papers/arxiv_2410_14153/StabilityAnalysis.lean) assume explicit cycle independence `iIndepFun L P`.

#### 3(b). Missing `-1` in the Exponent of $\Omega^L$ When $\Omega < 1$, and Appendix A Geometric Sum Index

- **Source statement**: Theorem 1 (Eq. (22), line 431), Eq. (25) (line 488),
  and Eq. (26) (line 494) state $\mathbb{E}[\Omega^L]\Lambda < 1$ (respectively
  $\mathbb{E}[\alpha_M^L]\alpha_{HM} < 1$ and $\mathbb{E}[\alpha^L]\alpha_H < 1$). Appendix A (lines 720,
  724, 746) writes $\frac{1 - \Omega^{L-1}}{1 - \Omega}$ for $\sum_{l=0}^{L-1}\Omega^l$ and does not
  treat the $\Omega = 1$ case separately.
- **Issue**: Each cycle of length $L = k_{n+1} - k_n \ge 1$ contains $L - 1$ steps without a closed
  human loop and $1$ step at the boundary (matching Proposition 1 Appendix C, line 835, which writes
  $\alpha^{n(\hat{L}-1)}$). When $\Omega \ge 1$, $\Omega^{L-1} \le \Omega^L$ so Eq. (22) suffices.
  However, when $\Omega < 1$, $\Omega^L < \Omega^{L-1}$, and Eq. (22) can fail even for constant
  i.i.d. $L \equiv 3$. Additionally, $\sum_{l=0}^{L-1} \Omega^l$ equals $\frac{1 - \Omega^L}{1 - \Omega}$
  for $\Omega \neq 1$ and $L$ for $\Omega = 1$.
- **Counterexample and formalization**: `erratum_threm1_lt_one_exponent_shift` in
  [Counterexamples.lean](Papers/arxiv_2410_14153/Counterexamples.lean); `whmc_stochastic_stability` (general `L - 1`),
  `whmc_stochastic_stability_of_paper_condition` (literal Eq. (22) under `1 ≤ Ω`),
  `human_only_stochastic_stability`, and `human_only_stochastic_stability_of_one_le` in
  [StabilityAnalysis.lean](Papers/arxiv_2410_14153/StabilityAnalysis.lean).

### 4. Corollary 1(ii) (Eq. (24), lines 462–466) and Appendix B (lines 779–787)

- **Source statement**: Claims the stability boundary in $(\alpha_M, \alpha)$ is
  $\alpha_M = -\frac{\bar{p}_M}{1 - \bar{p}_M}\alpha + \frac{1}{(1 - \bar{p}_M)\bar{L}}\sum_{l=1}^{\bar{L}} (\bar{L}\Lambda\mathbb{P}[L=l])^{-l}$
  by decomposing $\sum_{l=1}^{\bar{L}} \Omega^l \mathbb{P}[L = l] = \sum_{l=1}^{\bar{L}} \frac{1}{\bar{L}\Lambda}$
  termwise in Appendix B (lines 780–786).
- **Issue**: First, the upper summation index of $\mathbb{E}[\Omega^L]$ runs over all $l \in \mathbb{N}$
  in the support of $L$ rather than $1, \dots, \bar{L}$ (and $\bar{L} = \mathbb{E}[L]$ need not even
  be an integer). Second, equating individual summands $\Omega^l \mathbb{P}[L = l] = \frac{1}{\bar{L}\Lambda}$
  is neither necessary nor consistent across $l$, and inverting $\Omega^l z_l = \frac{1}{\bar{L}\Lambda}$
  gives $(\bar{L}\Lambda z_l)^{-1/l}$ rather than $(\bar{L}\Lambda z_l)^{-l}$. The actual
  $(\alpha_M, \alpha)$-boundary $\mathbb{E}[\Omega^L]\Lambda = 1$ is nonetheless linear, defined by
  $\alpha_M(1 - \bar{p}_M) + \alpha\bar{p}_M = \Omega^*$ where $\Omega^* > 0$ is the unique positive
  root of $g(\Omega) = 1/\Lambda$.
- **Counterexample and formalization**: `erratum_coro1_eq23_false_boundary` in
  [Counterexamples.lean](Papers/arxiv_2410_14153/Counterexamples.lean); `exists_unique_omegaStar` and
  `stability_boundary_alphaM_linear` in [StabilityRegion.lean](Papers/arxiv_2410_14153/StabilityRegion.lean).

### 5. Corollary 1(iii) (lines 468–469) and Appendix B (lines 789–809)

- **Source statement**: Decomposes $\mathbb{E}[\Omega^L]\Lambda = 1$ into single-term equations
  $\Omega^l \mathbb{P}[L = l] = \frac{1}{\bar{L}\Lambda}$ (line 791), proves each single-term
  curve $\alpha(\alpha_H)$ has nonnegative second derivative (line 807), and concludes that the
  multi-term boundary is governed by a convex function (referred to in the text as a "concave
  stability boundary").
- **Issue**: Each single-term boundary (`oneLinearEq`, and similarly all four cross-pair
  single-term curves `crossPairBoundary`) is indeed strictly convex on its domain, making
  single-term stability regions non-convex (`not_convex_stableRegion_*`). However, summing
  single-term curves in Appendix B does not yield the true multi-term polynomial boundary
  $\Lambda(\Omega) = 1 / \mathbb{E}[\Omega^L]$ (or its inverse $\Omega(\Lambda)$), and the true
  multi-term boundary need not be globally convex—even for a two-point law
  $z = \frac{9}{10}\delta_3 + \frac{1}{10}\delta_{30}$ near $\Omega = 1$, Jensen's midpoint lies
  strictly below $\Lambda(1) = 1$ (strictly inside the stability region).
- **Counterexample & formalization**: `erratum_coro1_part3_boundary_nonconvex` in
  [Counterexamples.lean](Papers/arxiv_2410_14153/Counterexamples.lean); single-term convexity and non-convexity results
  `strictConvexOn_oneLinearEq`, `strictConvexOn_crossPairBoundary`, and
  `not_convex_stableRegion_*` in [StabilityRegion.lean](Papers/arxiv_2410_14153/StabilityRegion.lean).

### 6. Section IV-A.2 Cart-Pole Euler Velocity Prose (line 621)

- **Source statement**: Inline prose on line 621 states $\dot{\theta}(t+1) = (\dot{\theta}(t) + T_s \ddot{\theta}(t)) T_s$.
- **Issue**: This expression includes an extraneous trailing factor of $T_s$. Using Eq. (31)
  and Eq. (32), the resulting next angle fails $\theta(t+1) = \eta \theta(t)$, whereas the
  standard Euler update $\dot{\theta}(t+1) = \dot{\theta}(t) + T_s \ddot{\theta}(t)$ satisfies
  $\theta(t+1) = \eta \theta(t)$ identically.
- **Counterexample & formalization**: `cartPole_euler_prose_typo_ne` and
  `cartPole_euler_angle_decay` in [CartPoleExperiment.lean](Papers/arxiv_2410_14153/CartPoleExperiment.lean).

## Source & Attribution

- **Title**: *Wireless Human-Machine Collaboration in Industry 5.0*
- **Author(s)**: Gaoyang Pang, Wanchun Liu, Dusit Niyato, Daniel Quevedo, Branka Vucetic, Yonghui Li
- **Copyright**: Copyright © 2024 Gaoyang Pang, Wanchun Liu, Dusit Niyato, Daniel Quevedo, Branka Vucetic, Yonghui Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.14153 (`arXiv:2410.14153v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
