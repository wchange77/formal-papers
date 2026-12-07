# Simplified Kalman Filter for Online Rating: One-Fits-All Approach (`arXiv:2104.14012v1`)

Lean 4 formalization of the mathematical framework, Bayesian filtering approximations, outcome
models, and rating-algorithm comparisons of Szczecinski and Tihon (`arXiv:2104.14012v1`).

## Source & Attribution

- **Title**: *Simplified Kalman filter for online rating: one-fits-all approach*
- **Author(s)**: Leszek Szczecinski, Raphaëlle Tihon
- **Copyright**: Copyright © 2021 Leszek Szczecinski, Raphaëlle Tihon (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2104.14012 (`arXiv:2104.14012v1`); arXiv stat.ML (2021)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Mathematical coverage**: Formalizes the mathematical definitions, derivations, propositions,
  skills-outcome models, and analytical comparisons in Sections II–IV, the analytical evaluation
  metrics and frequency-calibration formulas in Section V, and Appendices A–B of
  `arXiv:2104.14012v1`. Monte Carlo simulation curves (Figures 1–4) and empirical sports league
  tabulations (NHL, EPL, and NFL seasons in Table I and Figure 5) in Section V are numerical
  benchmarks rather than deductive theorems; the underlying analytical definitions (stationary
  autoregressive variance, predictive binary Kullback–Leibler divergence, log-score, reference
  Shannon entropy, player-switch variance averaging, and home-field/draw moment-matching formulas)
  are formalized in `Defs.lean`, `SimplifiedFilters.lean`, `OutcomeModels.lean`, and
  `AlgorithmComparisons.lean`.

## Formalization Notes

All numbered propositions (`` and ``) and model derivations in
`arXiv:2104.14012v1` hold under standard regularity and non-degeneracy conditions. Four statement or
prose discrepancies in the compiled source (`main.arxiv.tex`) were
identified and addressed with standard-Lean-axioms counterexamples and sharp repairs:

1. **Increment noise scaling (`main.arxiv.tex:181` `\eqref{btheta.t.t1}` vs. `main.arxiv.tex:199` `\eqref{dumped.Markov}`, `arXiv:2104.14012v1`)**:
   Display `\eqref{btheta.t.t1}` writes $\boldsymbol{\theta}_t = \beta_t \boldsymbol{\theta}_{t-1} + \mathbf{u}_t \epsilon_t$ for standard normal $\mathbf{u}_t$, whereas the immediately following text identifies $\epsilon_t$ as the increment variance and `\eqref{dumped.Markov}` writes $\mathcal{N}(\boldsymbol{\theta}_t; \beta_t \boldsymbol{\theta}_{t-1}, \mathbf{I}\epsilon_t)$. Multiplying $\mathbf{u}_t$ by $\epsilon_t$ yields covariance $\epsilon_t^2 \mathbf{I} \neq \epsilon_t \mathbf{I}$ whenever $\epsilon_t \in (0, \infty) \setminus \{1\}$, proved in `Papers.arxiv_2104_14012.unscaled_skillIncrement_ne_skillTransitionMeasure` (`Fin 2`, $\epsilon_t = 1/4$) and `Papers.arxiv_2104_14012.unscaled_skillIncrement_ne_skillTransitionMeasure_of_ne_one` (general nonempty finite `ι`). `Papers.arxiv_2104_14012.skillIncrementStep` scales by $\sqrt{\epsilon_t}$, and `Papers.arxiv_2104_14012.map_skillIncrementStep_stdGaussian` proves exact agreement with `skillTransitionMeasure` for all $\epsilon_t \ge 0$.
2. **TrueSkill vs. `vSKF` posterior variance comparison (`main.arxiv.tex:649`, Section IV-A, `arXiv:2104.14012v1`)**:
   Section IV-A concludes from $\omega_t h_t \le \omega_t$ that $v_{t,m}$ always decreases faster in `vSKF` than in TrueSkill. Because TrueSkill evaluates $\tilde{h}_t$ at $\tilde{\sigma}_t = \sigma\sqrt{1 + \omega_t/\sigma^2}$ while `vSKF` evaluates $h_t$ at $\sigma$, a sufficiently large prior skill advantage for the winner reverses the inequality, proved on `Fin 2` in `Papers.arxiv_2104_14012.trueSkillVarUpdate_lt_vskfVarUpdate_counterexample`. The sharp repairs `Papers.arxiv_2104_14012.vskf_denom_var_lt_trueSkill` (at shared curvature $h$) and `Papers.arxiv_2104_14012.vskfVarUpdate_lt_trueSkillVarUpdate_of_skillDiff_zero` (at equal prior skills $\mathbf{x}_t^\top \boldsymbol{\mu}_{t-1} = 0$) hold unconditionally.
3. **Glicko vs. `vSKF` update step-size comparison (`main.arxiv.tex:682`, Section IV-B, `arXiv:2104.14012v1`)**:
   Section IV-B remarks that because $\overline{v}_{t,m} < \omega_t$, the update step size is always larger in Glicko than in `vSKF`. In the post-convergence limit $\tilde{\sigma}_{t,m} \approx \sigma$ (`main.arxiv.tex:680`), `Papers.arxiv_2104_14012.glicko_stepSize_gt_vskf_stepSize` proves strict denominator dominance at a common scale and curvature; however, retaining $\tilde{\sigma}_{t,m} > \sigma$ on an upset outcome ($y_t = 0$ with favored home player) can yield a strictly smaller mean update magnitude in Glicko than in `vSKF`, proved on `Fin 2` in `Papers.arxiv_2104_14012.glickoMeanUpdate_step_lt_vskf_counterexample`.
4. **Logistic–Gaussian variance-matching rescaling under `\propref{Prop:SKF.scale}` (`main.arxiv.tex:843`, Section V-A, `arXiv:2104.14012v1`)**:
   Section V-A writes that by `\propref{Prop:SKF.scale}`, keeping $s_{\mathrm{L}} = 1$ after matching second moments at $s_{\mathrm{L}} = \sqrt{a}$ multiplies $v_0$ and $\epsilon$ by $1/\sqrt{a} \approx 0.78$. By `\propref{Prop:SKF.scale}`, scaling $s_{\mathrm{L}} = \sqrt{a}$ down to $1$ scales $(v_0, \epsilon)$ by $1/s_{\mathrm{L}}^2 = 1/a \approx 0.62$, proved in `Papers.arxiv_2104_14012.prop_skf_scale_logisticGaussian_kfMean` and `Papers.arxiv_2104_14012.prop_skf_scale_logisticGaussian_kfCov`, whereas $1/a < 1/\sqrt{a}$ (`Papers.arxiv_2104_14012.logisticGaussianFactor_inv_lt_inv_sqrt`), leading to strictly distinct covariances and mean trajectories under $1/\sqrt{a}$ (`Papers.arxiv_2104_14012.kfCov_sqrt_logisticGaussian_ne`, `Papers.arxiv_2104_14012.kfMean_sqrt_logisticGaussian_ne`).

## Module Map

All declarations reside in `namespace Papers.arxiv_2104_14012` and are exported by
[`Papers/arxiv_2104_14012.lean`](Papers/arxiv_2104_14012/):

| Module | Contents |
| :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2104_14012/Defs.lean) | Section II scheduling vectors (`homeScheduleVec`, `awayScheduleVec`, `scheduleVec`), worked 10-player roster example, skill differences (`skillDiff`), outcome likelihoods, static log-likelihood concavity (`concaveOn_staticLogLikelihood`, `hasDerivAt_log_deriv_nonpos_iff`, `mul_le_sq_of_concaveOn_log`, `concaveOn_log_of_mul_le_sq`), and damped Markov Gaussian transition laws (`skillTransitionMeasure`, `map_skillIncrementStep_stdGaussian`, `stationary_stdGaussian_damped_conv`, `integral_stdGaussian_coord`, `integral_sq_stdGaussian_coord`). |
| [`FilterRecurrences.lean`](Papers/arxiv_2104_14012/FilterRecurrences.lean) | One-step updates and recursive trajectories for `KF` (`kfStep`, `kfStepReeval`, `kfMean`, `kfCov`), `vSKF` (`vskfStep`, `vskfMean`, `vskfVar`), `sSKF` (`sskfStep`, `sskfMean`, `sskfVar`), `fSKF` (`fskfStep`, `fskfMean`), and `SG` (`sgStep`, `sgStepGain`, `sgMean`). |
| [`KLProjection.lean`](Papers/arxiv_2104_14012/KLProjection.lean) | Section III-A and Appendix A (``): automatic covariance positive-definiteness for absolutely continuous laws (`posDef_covMatrix_of_absolutelyContinuous_volume`), cross-entropy/KL decompositions, and global optimality plus finite-KL uniqueness for full-matrix (`prop_dkl_matrix_le`, `prop_dkl_matrix_eq_iff`), diagonal (`prop_dkl_vector_le`, `prop_dkl_vector_eq_iff`), and isotropic (`prop_dkl_scalar_le`, `prop_dkl_scalar_eq_iff`) Gaussian projections on `EuclideanSpace ℝ ι`. |
| [`KalmanFilter.lean`](Papers/arxiv_2104_14012/KalmanFilter.lean) | Section III-B (``): Chapman–Kolmogorov Gaussian convolution (`map_smul_conv_multivariateGaussian`, `integral_skillTransitionPDFReal_mul_multivariateGaussianPDFReal`), posterior objective `kfObjectiveQ`, exact Fréchet gradient and Hessian (`hasFDerivAt_kfObjectiveQ`, `hasFDerivAt_kfObjectiveQGrad`), quadratic Taylor surrogate `kfQuadraticQ`, Sherman–Morrison covariance identity (`inv_add_vecMulVec_eq_kfCovUpdate`), unique quadratic maximizer (`isMaxOn_kfQuadraticQ_iff`), Newton mode identity (`kfLinearizedMode_eq_add_smul`), and recursive positive-definiteness (`posDef_kfCov`). |
| [`SimplifiedFilters.lean`](Papers/arxiv_2104_14012/SimplifiedFilters.lean) | Section III-C and Appendix B (``): exact reductions `KF → vSKF → sSKF → fSKF → SG`, inactive-player updates, player-switch variance averaging (`sskfSwitchVar_eq_avg`), strict variance positivity (`vskfVar_pos`, `sskfVar_pos`), and scale non-identifiability across all five algorithms (`prop_skf_scale_kfMean`, `prop_skf_scale_kfCov`, `prop_skf_scale_vskf`, `prop_skf_scale_sskf`, `prop_skf_scale_fskf`, `prop_skf_scale_sg`). |
| [`OutcomeModels.lean`](Papers/arxiv_2104_14012/OutcomeModels.lean) | Section IV outcome models and Section V calibration: Thurstone (`thurstoneL`, `thurstoneG`, `thurstoneH`, `0 < thurstoneW z < 1`, `strictConcaveOn_log_thurstoneL`), Bradley–Terry (`logistic10`, `bradleyTerryL`, `bradleyTerryG`, `bradleyTerryH`, `variance_logisticMeasure_eq_gaussianReal_iff`, `one_lt_logisticGaussianFactor`), and Davidson (`davidsonL`, `davidsonGrad`, `davidsonH`, `κ = 0` halved-scale recovery across all five filters and `κ = 2` SG equivalence), plus predictive KL, log-score, entropy, and frequency calibration (`bradleyTerryL_calibrated`, `davidsonL_calibrated`). |
| [`AlgorithmComparisons.lean`](Papers/arxiv_2104_14012/AlgorithmComparisons.lean) | Sections IV-A, IV-B, IV-C, and V-A: TrueSkill latent threshold representation (`trueSkill_latent_outcome_prob`) and `vSKF` variance comparison, Glicko variance positivity (`glickoVarUpdate_pos`), effective scale and `vSKF` reduction (`glickoMeanUpdate_eq_vskfMeanUpdate`, `glickoVarUpdate_eq_vskfVarUpdate`, `glicko_stepSize_gt_vskf_stepSize`, `glickoMeanUpdate_step_lt_vskf_counterexample`), logistic Elo equivalence (`sgStepGain_bradleyTerry_eq_eloLogisticStep`), non-equivalence of original Gaussian Elo with Thurstone `SG` (`not_exists_eloGaussianStep_eq_sgStepGain_thurstone`), and exact logistic–Gaussian `Prop:SKF.scale` rescaling (`prop_skf_scale_logisticGaussian_kfMean`, `kfMean_sqrt_logisticGaussian_ne`). |
