# Finite Sample Identification of Analytic Nonlinear Systems (`arXiv:2608.29908v1`)

Lean 4 formalization of Negin Musavi, Ziyao Guo, Geir E. Dullerud, and Yingying Li, *Finite Sample
Identification of Analytic Nonlinear Systems*, `arXiv:2608.29908v1`.

## Formalization Notes

- Proposition 3 (*LSE for General Linear Regression*, `proof_main.tex:203-222`) omits the Loewner
  dominance hypothesis $\Gamma_{\mathrm{sb}} \preceq \bar{\Gamma}$; see below for the formal
  counterexample (`prop_general_lse_counterexample`), adjusted formulation
  (`lse_spectralNorm_error_bound_of_bmsb_repaired`), and verification that all downstream theorems
  (including Theorem 2 and Corollary 1) hold unconditionally as stated.

### 1. Missing Gram Upper-Envelope Dominance Hypothesis in Proposition 3 (*LSE for General Linear Regression*, `proof_main.tex:203-222`)

### Statement in Source (`arXiv:2608.29908v1`)

In `proof_main.tex:203-222`, Proposition 3 (*LSE for General Linear Regression*) states that for
$y_t = \Theta_* x_t + w_t$ with conditionally $\kappa_w$-sub-Gaussian disturbances $w_t$, covariates
$\{x_t\}_{t \ge 1}$ satisfying the $(k, \Gamma_{\mathrm{sb}}, p)$-BMSB condition ($\Gamma_{\mathrm{sb}} \succ 0$),
and $\mathbb{P}\!\left(\sum_{t=1}^T x_t x_t^\intercal \not\preceq T\bar{\Gamma}\right) \le \delta$
for a finite matrix $\bar{\Gamma}$, whenever $\delta \in (0, 1/3)$ and
$$
  T \ge \frac{10 k}{p^2} \left(\log(1/\delta) + \log\det(\bar{\Gamma}\Gamma_{\mathrm{sb}}^{-1}) + 2 n_x \log\left(\frac{10}{p}\right)\right),
$$
with probability at least $1 - 3\delta$, any least-squares estimator $\hat{\Theta}_T$ satisfies
$$
  \|\hat{\Theta}_T - \Theta_*\|_2 \le \frac{90 \kappa_w}{p} \sqrt{\frac{n_y + \log(1/\delta) + \log\det(\bar{\Gamma}\Gamma_{\mathrm{sb}}^{-1}) + n_x \log(10/p)}{T \sigma_{\min}(\Gamma_{\mathrm{sb}})}}.
$$

### Mathematical Issue

The statement omits the Loewner dominance condition $\Gamma_{\mathrm{sb}} \preceq \bar{\Gamma}$
(equivalently $(\bar{\Gamma} - \Gamma_{\mathrm{sb}}) \succeq 0$), which is required in the
ellipsoid net-covering argument of Simchowitz et al. (2018) so that the lower-excitation ellipsoid
$\{v : v^\intercal \Gamma_{\mathrm{sb}} v \le 1\}$ contains the upper-envelope ellipsoid
$\{v : v^\intercal \bar{\Gamma} v \le 1\}$ and satisfies
$\log\det(\bar{\Gamma}\Gamma_{\mathrm{sb}}^{-1}) \ge 0$.

Without $\Gamma_{\mathrm{sb}} \preceq \bar{\Gamma}$, Proposition 3 does not hold as stated even when
$\bar{\Gamma} \succ 0$, $\det(\bar{\Gamma}\Gamma_{\mathrm{sb}}^{-1}) > 0$, and the radical
numerator is strictly positive.

### Formal Counterexample

- `Papers.arxiv_2608_29908.prop_general_lse_counterexample` (`Papers/arxiv-2608.29908/LeastSquaresRate.lean`,
  stated in 0-indexed `Finset.range 1` form matching the underlying `PaperLib` lemma, whereas the
  prose witness below uses the paper's 1-indexed notation $t = 1$)
- `ProbabilityTheory.exists_counterexample_lse_without_gram_dominance` (`PaperLib/Statistics/TimeSeries/MartingaleLeastSquares.lean`)

Taking $n_x = 1$, $n_y = 100$, $T = 1$, $k = 1$, $p = 1/10$, $\delta = 1/4$,
$\Gamma_{\mathrm{sb}} = (100)$, $\bar{\Gamma} = (10^{-30})$, and $x_1 = 10$ with probability $1/8$
(and $0$ with probability $7/8$), every stated hypothesis of Proposition 3 holds:
1. $\{x_t\}$ satisfies $(1, \Gamma_{\mathrm{sb}}, 1/10)$-BMSB because $\mathbb{P}(|v x_1| \ge 10|v|) = 1/8 \ge 1/10$ for all $|v| = 1$.
2. $\bar{\Gamma} \succ 0$ and $\mathbb{P}(x_1^2 > \bar{\Gamma}) = 1/8 \le \delta = 1/4$.
3. $\det(\bar{\Gamma}\Gamma_{\mathrm{sb}}^{-1}) = 10^{-32} > 0$, the radical numerator is $100 + \log 4 - 32\log 10 + \log 100 > 31.6 > 0$, and the horizon condition $1000(\log 4 - 32\log 10 + 2\log 100) < 0 \le 1$ is satisfied.

Yet on the event $\{x_1 = 0\}$ of probability $7/8$, the regressor vanishes and the minimum-norm
least-squares estimator is $\hat{\Theta}_1 = 0$. Choosing $\Theta_*$ with $\|\Theta_*\|_2$ larger
than the claimed upper bound causes the bound to fail with probability $7/8$, so it holds with
probability $1/8 < 1 - 3\delta = 1/4$.

### Adjusted formulation and Downstream Verification

- **Amended Proposition 3:**
  - `Papers.arxiv_2608_29908.lse_spectralNorm_error_bound_of_bmsb_repaired` (arbitrary horizon window `[t₀, t₀ + T)`)
  - `Papers.arxiv_2608_29908.lse_spectralNorm_error_bound_of_bmsb_one_indexed` (`1`-indexed horizon `1, ..., T`)
  - `ProbabilityTheory.lse_spectralNorm_error_bound_of_bmsb` (`PaperLib/Statistics/TimeSeries/MartingaleLeastSquares.lean`)

  Restoring the single Loewner dominance hypothesis $(\bar{\Gamma} - \Gamma_{\mathrm{sb}}) \succeq 0$
  makes Proposition 3 valid with the exact numerical constants ($90\kappa_w/p$, $10k/p^2$, $1 - 3\delta$)
  written in the paper.

- **Downstream Results (Unconditionally Valid):** All downstream results in `arXiv:2608.29908v1`
  hold without modification. In Theorem 2 (*Convergence Rate of LSE*, `Main_Results.tex:46-65`),
  $\Gamma_{\mathrm{sb}} = s_\phi^2 I_{n_\phi}$ and $\bar{\Gamma} = \phi_{\max}^2 I_{n_\phi}$.
  Lemma `Papers.arxiv_2608_29908.bmsb_scale_le_norm_bound` proves $s_\phi \le \phi_{\max}$
  directly from the $(1, s_\phi^2 I_{n_\phi}, p_\phi)$-BMSB condition and
  $\|\phi(x_t, u_t)\|_2 \le \phi_{\max}$, automatically discharging
  $(\bar{\Gamma} - \Gamma_{\mathrm{sb}}) \succeq 0$ in `Papers.arxiv_2608_29908.lpn_openLoop_lse_convergence`
  and `Papers.arxiv_2608_29908.lpn_closedLoop_bmsb_and_lse_convergence`.

## Source & Attribution

- **Title**: *Finite Sample Identification of Analytic Nonlinear Systems*
- **Author(s)**: Negin Musavi, Ziyao Guo, Geir E. Dullerud, Yingying Li
- **Copyright**: Copyright © 2026 Negin Musavi, Ziyao Guo, Geir E. Dullerud, Yingying Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.29908 (`arXiv:2608.29908v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

This package formalizes all definitions, assumptions, lemmas, propositions, theorems, corollaries,
system examples, and counterexamples in `arXiv:2608.29908v1`, built atop reusable library modules in
`PaperLib/`:

### Reusable `PaperLib/` Library Modules

- `PaperLib/MeasureTheory/Measure/SemiContinuous.lean`: Lebesgue semi-continuous measures
  (`MeasureTheory.Measure.IsSemiContinuous`), Lebesgue decomposition characterization
  ($\mu$ is semi-continuous iff its absolutely continuous part $\mu_{\mathrm{ac}}$ is nonzero),
  preservation under independent product measures, and Euclidean volume bridges.
- `PaperLib/Statistics/TimeSeries/MartingaleSmallBall.lean`: $(k, \Gamma_{\mathrm{sb}}, p)$-block
  martingale small-ball (BMSB) excitation (`ProbabilityTheory.IsBlockMartingaleSmallBall`),
  Paley–Zygmund fourth-moment small-ball inequality, ellipsoid net covering, and empirical Gram
  lower-tail concentration.
- `PaperLib/Statistics/TimeSeries/SelfNormalizedMartingale.lean`: Conditionally sub-Gaussian
  vector martingale difference sequences (`ProbabilityTheory.IsCondSubgaussianVec`) and Gaussian
  mixture self-normalized martingale concentration.
- `PaperLib/Statistics/TimeSeries/MartingaleLeastSquares.lean`: Matrix ordinary least-squares
  spectral-norm convergence bound under BMSB excitation (`ProbabilityTheory.lse_spectralNorm_error_bound_of_bmsb`)
  and counterexample showing necessity of the Loewner dominance condition
  $\Gamma_{\mathrm{sb}} \preceq \bar{\Gamma}$.
- `PaperLib/Statistics/TimeSeries/SetMembership.lean`: Set-membership estimation (SME)
  uncertainty set (`ProbabilityTheory.smeUncertaintySet`), Frobenius diameter
  (`ProbabilityTheory.smeDiameter`), coordinatewise boundary-visiting condition
  (`ProbabilityTheory.HasBoundaryVisiting`), and non-asymptotic SME diameter tail bound.
- `PaperLib/Statistics/TimeSeries/SetMembershipRates.lean`: Explicit $\tilde{O}(1/T)$ SME
  diameter convergence rates under linear boundary-visiting rates $q_w(\ell) = c_w \ell$,
  explicit constants $c_w$ for uniform and truncated-Gaussian distributions, and non-vacuity
  witnesses.

### Paper Modules (`Papers/arxiv-2608.29908/`)

- `Papers/arxiv-2608.29908.lean`: Root umbrella module re-exporting all submodules below.
- `Papers/arxiv-2608.29908/ProblemFormulation.lean`: Linearly parameterized nonlinear (LPN)
  systems (`LPNSystem`), ordinary least-squares characterization (`IsLPNLeastSquaresEstimator`) and
  Moore–Penrose minimum-norm estimator (`lpnMinNormLSE`), real-analytic features
  (`HasRealAnalyticFeatures`), Lebesgue semi-continuous noise distributions
  (`SatisfiesNoiseAssumptions`), local input-to-state stability (`IsLISS`, `SatisfiesOpenLoopLISS`),
  stabilizing real-analytic feedback policies (`IsStabilizingAnalyticPolicy`,
  `LPNSystem.toClosedLoop`), and trajectory filtration (`sysFiltration`).
- `Papers/arxiv-2608.29908/AnalyticBMSB.lean`: Compactness of reachable state-action trajectories
  (Lemma 1), uniform feature norm bound (Lemma 2), Paley–Zygmund conditional anti-concentration
  (Proposition 1), real-analytic closure and zero-set nullity (Proposition 2, Lemma 3),
  non-full-measure zero-set projection (Lemma 4), and open-loop $(1, s_\phi^2 I_{n_\phi}, p_\phi)$-BMSB
  excitation (Theorem 1).
- `Papers/arxiv-2608.29908/SystemExamples.lean`: Discrete-time pendulum system (Example 1),
  PD stabilizing feedback policy, canonical infinite-horizon uniform disturbance model
  (`uniformNoiseMeasure`), and joint non-vacuity witness for all standing open-loop and closed-loop
  assumptions.
- `Papers/arxiv-2608.29908/QuadrotorAndNeuralExamples.lean`: Discrete-time 13-state quadrotor
  dynamics (Example 2) and Gaussian Error Linear Unit (GELU) neural-network LPN system
  (Example 3), proving real-analyticity and exact step representations.
- `Papers/arxiv-2608.29908/LeastSquaresRate.lean`: Amended Proposition 3 (`lse_spectralNorm_error_bound_of_bmsb_repaired`,
  `lse_spectralNorm_error_bound_of_bmsb_one_indexed`) together with the counterexample without
  $\Gamma_{\mathrm{sb}} \preceq \bar{\Gamma}$ (`prop_general_lse_counterexample`; see [Formalization Notes](#formalization-notes)),
  Theorem 2 (`lpn_openLoop_lse_convergence`), and Corollary 1 (`lpn_closedLoop_bmsb_and_lse_convergence`).
- `Papers/arxiv-2608.29908/SetMembershipRate.lean`: SME uncertainty set (`lpnSMEUncertaintySet`),
  boundary-visiting condition (Assumption 5, `SatisfiesBoundaryVisiting`), Proposition 5
  (`sme_general_linear_regression_tail_bound`), Theorem 3 (`lpn_openLoop_sme_tail_bound`),
  Corollary 2 (`lpn_openLoop_sme_rate`), Corollary 3 (`lpn_closedLoop_sme_rate`), explicit linear
  boundary-visiting constants $c_w$ for uniform and truncated-Gaussian disturbances, and concrete
  pendulum SME rate instantiations.
- `Papers/arxiv-2608.29908/Counterexamples.lean`: Section 6.1 infinitely differentiable
  non-real-analytic bounded-noise counterexample (`nonAnalyticCounterexample_lse_unidentifiable`,
  `nonAnalyticCounterexample_sme_unidentifiable`) and Remark 1 high-dimensional Gaussian
  exponential-tail sample-complexity counterexample (`exists_universal_const_gaussianCounterexample_prob_le`).
- `Papers/arxiv-2608.29908/SemiContinuityCounterexamples.lean`: Section 6.2 shared real-analytic
  open-loop LISS system (`semiContCounterexampleSys`) and Counterexample 1 for non-semi-continuous
  process disturbances (`semiContDist_lse_unidentifiable`, `semiContDist_sme_unidentifiable`).
- `Papers/arxiv-2608.29908/SemiContInputCounterexample.lean`: Section 6.2 Counterexample 2 for
  non-semi-continuous control inputs (`semiContInput_lse_unidentifiable`,
  `semiContInput_sme_unidentifiable`).

## Statement Correspondence (`arXiv:2608.29908v1`)

| Source Label | Source Location | Lean Declaration (`Papers.arxiv_2608_29908.*`) |
| --- | --- | --- |
| Eq. `(1)` (LPN system) | `Problem_Formulation.tex:4-6` | `LPNSystem`, `LPNSystem.step`, `LPNSystem.openLoopTrajectory` |
| Eq. `(2)` (LSE) | `Problem_Formulation.tex:12-16` | `IsLPNLeastSquaresEstimator`, `lpnMinNormLSE` |
| Eq. `(3)` (i.i.d. input) | `Problem_Formulation.tex:20-21` | `LPNSystem.openLoopTrajectory`, `LPNSystem.openLoopStateAction` |
| Eq. `(4)` (perturbed policy) | `Problem_Formulation.tex:23-25` | `LPNSystem.closedLoopTrajectory`, `LPNSystem.closedLoopStateAction` |
| Definition 1 (Real analyticity) | `Problem_Formulation.tex:48-51` | `IsRealAnalyticMap` (`AnalyticOnNhd ℝ`), `HasRealAnalyticFeatures` |
| Assumption 1 (Real-analytic features) | `Problem_Formulation.tex:60-62` | `HasRealAnalyticFeatures sys.φ` |
| Example 1 (Pendulum) | `Problem_Formulation.tex:69-80` | `pendulumLPNSystem`, `hasRealAnalyticFeatures_pendulumFeatures`, `isStabilizingAnalyticPolicy_pendulumPDPolicy` |
| Example 2 (Quadrotor) | `Problem_Formulation.tex:82-98` | `quadrotorLPNSystem`, `hasRealAnalyticFeatures_quadrotorFeatures` |
| Example 3 (Neural network) | `Problem_Formulation.tex:101-111` | `gelu`, `analyticOnNhd_gelu`, `geluLPNSystem`, `hasRealAnalyticFeatures_geluLPNSystem` |
| Definition 2 (Semi-continuous distribution) | `Problem_Formulation.tex:124-126` | `MeasureTheory.Measure.IsSemiContinuous` |
| Assumption 2 (Bounded i.i.d. noises) | `Problem_Formulation.tex:135-143` | `SatisfiesNoiseAssumptions` |
| Definition 3 (Local input-to-state stability) | `Problem_Formulation.tex:161-173` | `ODE.IsClassK`, `ODE.IsClassKL`, `IsLocallyISS` |
| Assumption 3 (Open-loop LISS) | `Problem_Formulation.tex:178-181` | `SatisfiesOpenLoopLISS` |
| Definition 4 (BMSB condition) | `Main_Results.tex:9-15` | `ProbabilityTheory.IsBlockMartingaleSmallBall` |
| Theorem 1 (BMSB) | `Main_Results.tex:24-28` | `lpn_openLoop_bmsb`, `sysFiltration` |
| Theorem 2 (Convergence rate of LSE) | `Main_Results.tex:46-65` | `lpn_openLoop_lse_convergence`, `lpnMinNormLSE_openLoop_convergence` |
| Assumption 4 (Stabilizing control) | `Main_Results.tex:86-88` | `IsStabilizingAnalyticPolicy` |
| Corollary 1 (Randomly perturbed control policy) | `Main_Results.tex:97-98` | `lpn_closedLoop_bmsb_and_lse_convergence`, `lpnMinNormLSE_closedLoop_convergence` |
| Lemma 1 (Compact state-action set) | `proof_main.tex:14-16` | `exists_compact_stateAction_set`, `exists_openLoopStateAction_mem_compactStateActionSet` |
| Lemma 2 (Boundedness of features) | `proof_main.tex:40-42` | `exists_feature_norm_bound_on_compact`, `exists_ae_openLoop_feature_norm_bound` |
| Proposition 1 (Paley–Zygmund inequality) | `proof_main.tex:63-68` | `paleyZygmund_nonneg_gt` |
| Proposition 2 (Properties of real-analytic functions) | `proof_main.tex:112-120` | `analyticOnNhd_linear_comb`, `analyticOnNhd_comp`, `IsRealAnalyticMap.comp`, `volume_zeroSet_eq_zero_of_analyticOnNhd` |
| Lemma 3 (Properties of $h_{v,z}$) | `proof_main.tex:129-131` | `analyticOnNhd_hvz`, `volume_hvz_zeroSet_eq_zero`, `volume_nvzSet_eq_zero`, `hvz_analytic_and_volume_nvzSet_eq_zero` |
| Lemma 4 ($\mathbb{P}(\mathcal{N}_{v,z}) < 1$) | `proof_main.tex:146-149` | `prod_noise_nvzSet_lt_one`, `prod_noise_hvz_zeroSet_lt_one` |
| Proposition 3 (LSE for general linear regression) | `proof_main.tex:203-222` | `lse_spectralNorm_error_bound_of_bmsb_repaired`, `lse_spectralNorm_error_bound_of_bmsb_one_indexed`, `prop_general_lse_counterexample` |
| Eq. `(12)` (SME uncertainty set) | `SME.tex:5-7` | `lpnSMEUncertaintySet` |
| Assumption 5 (Boundary visiting condition) | `SME.tex:13-19` | `SatisfiesBoundaryVisiting` |
| Theorem 3 (Convergence rate of SME) | `SME.tex:28-40` | `lpn_openLoop_sme_tail_bound` |
| Point-estimator SME bound | `SME.tex:45` | `spectralNorm_sub_le_of_smeDiameter_le`, `lpn_openLoop_sme_pointEstimator_rate` |
| Corollary 2 (SME rate for linear boundary visiting) | `SME.tex:50-61` | `lpn_openLoop_sme_rate_exact`, `lpn_openLoop_sme_rate` |
| Corollary 3 (SME with randomly perturbed policies) | `SME.tex:70-75` | `lpn_closedLoop_sme_tail_bound`, `lpn_closedLoop_sme_rate`, `lpn_closedLoop_sme_pointEstimator_rate` |
| Section 6.1 Counterexample | `CounterExample.tex:14-28` | `nonAnalyticCounterexampleSys`, `nonAnalyticCounterexample_lse_unidentifiable`, `nonAnalyticCounterexample_sme_unidentifiable` |
| Remark 1 (Gaussian tail counterexample) | `CounterExample.tex:29-38` | `gaussianCounterexampleSys`, `exists_universal_const_gaussianCounterexample_prob_le` |
| Section 6.2 Counterexample 1 (non-SC $w_t$) | `CounterExample.tex:70-92` | `semiContDist_satisfies_all_except_semiContinuous_w`, `semiContDist_lse_unidentifiable`, `semiContDist_sme_unidentifiable` |
| Section 6.2 Counterexample 2 (non-SC $\eta_t$) | `CounterExample.tex:93-95` | `semiContInput_satisfies_all_except_semiContinuous_η`, `semiContInput_lse_unidentifiable`, `semiContInput_sme_unidentifiable` |
| Lemma 5 (Semi-continuity of joint noise) | `appendix_1.tex:28-30` | `isSemiContinuous_map_prod_of_indepFun` |
| Proposition 4 (Lebesgue decomposition) | `appendix_1.tex:33-37` | `existsUnique_lebesgueDecomposition_euclidean`, `isSemiContinuous_euclidean_iff_withDensity_ne_zero` |
| Proposition 5 (SME for general linear regression) | `appendix_2.tex:13-21` | `sme_general_linear_regression_tail_bound` |
| Uniform & truncated-Gaussian $c_w$ | `appendix_2.tex:40-43` | `satisfiesBoundaryVisiting_uniform_pi`, `satisfiesBoundaryVisiting_truncatedGaussian_pi` |

## Numerical Experiments & Figures

Section 7 (`Numerical_Examples.tex`), Appendix D (`appendix_6.tex`), and the plots in
`figures/` report empirical Monte Carlo simulation benchmarks and
numerical procedures (Monte Carlo estimation of BMSB constants and fixed-complexity polytopic fast
SME) rather than formal mathematical theorems.
