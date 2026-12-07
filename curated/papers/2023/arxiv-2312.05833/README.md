# Data-Driven Robust Covariance Control for Uncertain Linear Systems

- **Authors**: Joshua Pilipovsky, Panagiotis Tsiotras
- **Source**: `arXiv:2312.05833v1` (2023) — https://arxiv.org/abs/2312.05833
- **Root Module**: [`Papers/arxiv_2312_05833.lean`](Papers/arxiv_2312_05833/)
- **Namespace**: `Papers.arxiv_2312_05833`

## Overview and Mathematical Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of `arXiv:2312.05833v1` under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero external megatheorems.
Every compiled definition, problem formulation, lemma, theorem, proposition, corollary, and appendix
proof in the source is formalized on canonical `Mathlib`, `TauCeti`, and `PaperLib` carriers
(with the general Proposition 6.4.1 / Theorem 4 robust counterpart of uncertain LMIs promoted to
`PaperLib.Optimization.Conic.UncertainLMI`). Section 6 simulation figures (Figs. 1 and 3) are
empirical numerical plots outside formal proof scope, while all benchmark system parameters,
positivity/definiteness conditions, the reported strict terminal covariance containment
$\Sigma_N^{\mathrm{RDD-CS}} \prec \Sigma_f$, and joint intended-domain non-vacuity witnesses
(including noisy overdetermined data with $T = 4 > n + m$) are formally verified.

1. **Section 2 — Problem Formulation (`ProblemFormulation.lean`)**:
   Discrete-time stochastic linear dynamics $x_{k+1} = A x_k + B u_k + D w_k$ (`ltiNextState`,
   `ltiStateTraj`), affine state-feedback control policies $u_k = K_k (x_k - \mu_k) + v_k$
   (`feedbackControl`), exact Bochner-integral mean and covariance propagation (`meanNext`,
   `IsMeanTrajectory`, `IsMeanBoundary`, `noiseCov`, `covNext`, `IsCovTrajectory`, `IsCovBoundary`,
   `actualCovTraj`, `covNext_mono`, `actualCovTraj_le_of_step_le`,
   `integral_ltiNextState_feedbackControl`, `integral_vecMulVec_ltiNextState_feedbackControl`),
   decoupling of the finite-horizon expected quadratic cost into mean and covariance objectives
   (`stageQuadCost`, `expectedQuadCost`, `meanCost`, `covCost`, `covCost_mono_sig`,
   `integral_stageQuadCost_feedbackControl`, `expectedQuadCost_feedbackControl_eq_add`), and
   Problems 2–3 (`IsMeanSteeringFeasible`, `IsMeanSteeringOptimal`, `IsCovSteeringFeasible`,
   `IsCovSteeringOptimal`).
2. **Section 3 & Appendix A — Data-Driven Covariance and Mean
   Steering (`DataDrivenSteering.lean`)**:
   Block Hankel matrices and persistence of excitation (**Definitions 1–2**, `hankelMatrix`,
   `hankelMatrix₁`, `IsPersistentlyExciting`), full row rank condition (**Assumption 1**,
   `HasFullRowRankData`, `HasFullRowRankData.pinv_eq`, `HasFullRowRankData.fromRows_mul_pinv`),
   Subsection 3.1 data-driven feedback gain parameterization
   $[K_k; I_n] = [U_{0,T}; X_{0,T}] G_k$ (Eq. (12), `IsGainParameterized`,
   `HasFullRowRankData.isGainParameterized_pinv_mul`,
   `HasFullRowRankData.exists_isGainParameterized`), **Theorem 1 &
   Appendix A** relaxed data-driven covariance steering SDP via Schur-complement LMIs $C_k^{(1)}$
   and $C_k^{(2)}$ (`IsGainParameterized.covNext_eq_Gvars`,
   `IsGainParameterized.trace_control_cov_eq_Gvars`, `IsGainParameterized.covNext_eq_Svars`,
   `IsGainParameterized.trace_control_cov_eq_Svars`, `relaxedCovCost`, `ddcsLMI₁`, `ddcsLMI₂`,
   `ddcsEq₁`, `ddcsEq₂`, `posSemidef_ddcsLMI₁_iff`, `posSemidef_ddcsLMI₂_iff`,
   `IsRelaxedDDCSFeasible`, `IsRelaxedDDCSOptimal`, `relaxed_ddcs_of_covSteering`,
   `covCost_le_relaxedCovCost_of_feasible`, `IsRelaxedDDCSFeasible.actualCovTraj_le`,
   `IsRelaxedDDCSFeasible.actualCovTraj_terminal_le`,
   `IsRelaxedDDCSFeasible.actualCovCost_le_relaxedCovCost`, `convex_setOf_isRelaxedDDCSFeasible`,
   `convexOn_relaxedCovCost`), and Subsection 3.2 **Theorem 2** indirect
   data-driven mean steering (`meanDataMatrix`, `meanDataMatrixV`, `meanDataMatrixMu`,
   `HasFullRowRankData.meanNext_eq_data_pinv_mulVec`,
   `HasFullRowRankData.meanProblem_eqConstraint_iff`, `IsDataDrivenMeanFeasible`,
   `IsDataDrivenMeanOptimal`, `HasFullRowRankData.isDataDrivenMeanFeasible_iff`,
   `HasFullRowRankData.isDataDrivenMeanOptimal_iff`, `convex_setOf_isDataDrivenMeanFeasible`,
   `convexOn_meanCost`).
3. **Subsection 4.1 & Appendices B–C — Maximum Likelihood Noise Estimation
   (`MaximumLikelihood.lean`)**:
   Stacked data matrix $S = [U_{0,T}; X_{0,T}]$ (`stackedDataMatrix`), orthogonal projectors
   $S^\dagger S$ (`dataProj`) and $\Gamma = I_T - S^\dagger S$ (`consistencyProj`), model-free data
   consistency $(X_{1,T} - \Xi_{0,T})(I_T - S^\dagger S) = 0$ (Eq. (18),
   `IsDataConsistent`, `isDataConsistent_iff_exists_linear_model`),
   **Theorem 3 & Appendix B** Gaussian disturbance log-likelihood,
   difference-of-convex (DC) Schur-complement reformulation, convexity of the DC feasible set, and
   exact lossless global optimality equivalence (`gaussianNoisePDF`, `mleLogLikelihood`,
   `mleLogLikelihood_eq_of_posDef`, `mleNonconvexObj`, `mleDCObj`, `mleLMI`, `posSemidef_mleLMI_iff`,
   `convexOn_half_trace`, `convexOn_neg_half_mul_log_det`, `IsMLEFeasible`, `IsMLEOptimal`,
   `IsMLEDCFeasible`, `IsMLEDCProgramOptimal`, `convex_setOf_isMLEDCFeasible`,
   `isMLEOptimal_iff_isMLEDCProgramOptimal`, `IsMLEDCProgramOptimal.eq_quadOverLin_and_isMLEOptimal`,
   `mleNonconvexObj_le_mleDCObj_of_posSemidef_mleLMI`,
   `mleDCObj_eq_mleNonconvexObj_iff_of_posSemidef_mleLMI`, `trace_half_one_mul_sub_eq_zero_iff`),
   and **Corollary 1 & Appendix C** closed-form maximum likelihood
   noise realization $\Xi_{0,T}^\star = X_{1,T} \Gamma$ (`mleNoiseEst`,
   `isDataConsistent_mleNoiseEst`, `IsDataConsistent.trace_quadOverLin_eq_add`,
   `mleNonconvexObj_mleNoiseEst_le`, `mleNonconvexObj_eq_mleNoiseEst_iff`,
   `mleLogLikelihood_le_mleNoiseEst`, `mleLogLikelihood_eq_mleNoiseEst_iff`,
   `eq_mleNoiseEst_of_kkt_stationarity`).
4. **Subsection 4.2 & Appendices D–F — Error Covariance and
   High-Probability Ambiguity Sets (`UncertaintyQuantification.lean`)**:
   Vectorized MLE objective and constraint (Eq. (22), `vecMLEObj`,
   `vecMLEConstraint`), **Lemma 1 & Appendix D** constrained
   Fisher Information Matrix projection, error covariance $\Sigma_\Delta = S^\dagger S \otimes
   \Sigma_\xi$, and exact finite-sample Gaussian pushforward law (`mleErrorCov`,
   `pinv_consistencyProj_kronecker`, `constrainedFIM_proj_eq_mleErrorCov`,
   `constrainedFIM_proj_explicit_eq_mleErrorCov`, `vec_sub_mleNoiseEst_eq_kronecker_mulVec`,
   `dataProj_kronecker_cov_propagation`, `cfc_sqrt_kronecker_of_posSemidef`,
   `cfc_sqrt_dataProj_eq`, `map_mleError_gaussianErrorMeasure`,
   `map_sub_mleNoiseEst_gaussianErrorMeasure`), **Proposition 1 &
   Appendix E** chi-squared ellipsoidal, Frobenius-norm, and spectral-norm ambiguity sets for all
   $\delta > 0$ (`chiSqInvCdf`, `chiInvCdf`, `ambiguityRadius`, `ellipsoidalUncertaintySet`,
   `frobeniusUncertaintySet`, `spectralUncertaintySet`, `inv_cov_quadratic_bounds`,
   `prop_ambiguity_sets_inclusion`, `prop_ambiguity_sets_prob_ge`, `gaussianErrorMeasure`,
   `hasLaw_quadForm_gaussianErrorMeasure`, `gaussianErrorMeasure_spectralUncertaintySet_ge`), and
   **Corollary 2 & Appendix F** $\varepsilon$-regularized error
   covariance $\Sigma_\Delta^\varepsilon = (S^\dagger S + \varepsilon I_T) \otimes \Sigma_\xi$
   (`regularizedErrorCov`), exact eigenvalue spectrum (`minEigenvalue_inv_regularizedErrorCov`,
   `ambiguityRadius_regularizedErrorCov`), limit as $\varepsilon \to 0$
   (`tendsto_minEigenvalue_inv_regularizedErrorCov`, `tendsto_ambiguityRadius_regularizedErrorCov`),
   and unconditional singular-covariance probabilistic disturbance error bound
   $\|\Delta\Xi_{0,T}\| \le \|\Sigma_\xi^{1/2}\| \chi_{nT, 1-\delta}$ for all $\delta > 0$
   (`mleNoiseErrorBound`, `norm_mleError_le_mleNoiseErrorBound`,
   `gaussianErrorMeasure_mleErrorCov_frobeniusUncertaintySet_ge`,
   `gaussianErrorMeasure_mleErrorCov_spectralUncertaintySet_ge`).
5. **Section 5 — Robust Counterpart and Robust Data-Driven Covariance
   Steering (`RobustCounterpart.lean`)**:
   **Theorem 4** exact global uniform-multiplier robust counterpart
   equivalence for uncertain linear matrix inequalities $\mathcal{A}(y, \Pi) = \hat{\mathcal{A}}(y) +
   L(y)^\intercal \Pi R + R^\intercal \Pi^\intercal L(y) \succeq 0$ over
   $\mathcal{Z}(\rho) = \{\Pi \mid \|\Pi\| \le \rho\}$ via `PaperLib.Optimization.Conic.UncertainLMI`
   (`l2UncertaintySet`, `uncertainLinearLMI`, `robustCounterpartLMI`,
   `forall_posSemidef_uncertainLinearLMI_iff`,
   `posSemidef_uncertainLinearLMI_of_posSemidef_robustCounterpartLMI`,
   `posSemidef_robustCounterpartLMI_iff_of_pos`, `posSemidef_robustCounterpartLMI_iff_loewner_of_pos`,
   `forall_posSemidef_uncertainLinearLMI_iff_exists_robustCounterpartLMI`), Subsection 5.1
   covariance LMI decomposition and exact robust DD-CS
   equivalence (`nominalCovLMI`, `perturbationCovLMI`, `covPerturbL`, `covPerturbR`,
   `covPerturbR_ne_zero`, `ddcsLMI₂_eq_nominalCovLMI_add_perturbationCovLMI`,
   `perturbationCovLMI_eq_linear_factorization`, `robustDDCSLMI`,
   `forall_posSemidef_ddcsLMI₂_iff_exists_robustDDCSLMI`, `IsRobustDDCSFeasible`,
   `IsRobustDDCSOptimal`, `convex_setOf_isRobustDDCSFeasible`), and end-to-end deterministic,
   multi-step closed-loop covariance domination, and $(1-\delta)$-probability guarantees
   (`IsRobustDDCSFeasible.isRelaxedDDCSFeasible_of_mem_spectralUncertaintySet`,
   `IsRobustDDCSFeasible.covNext_le_and_covCost_le_of_mem_spectralUncertaintySet`,
   `IsRobustDDCSFeasible.actualCovTraj_le_and_covCost_le_of_mem_spectralUncertaintySet`,
   `IsRobustDDCSFeasible.isRelaxedDDCSFeasible_of_mem_ellipsoid`,
   `IsRobustDDCSFeasible.prob_isRelaxedDDCSFeasible_ge`,
   `IsRobustDDCSFeasible.prob_isRelaxedDDCSFeasible_mleErrorCov_ge`).
6. **Section 6 — Double Integrator Numerical Benchmark
   (`DoubleIntegrator.lean`)**:
   Discrete-time double integrator system matrices ($A$, $B$, $D$, $\mu_0$, $\Sigma_0 \succ 0$,
   $\mu_f$, $\Sigma_f \succ 0$, $\Delta A$, $\Delta B$, $\Delta D$), strict Loewner containment of
   the reported RDD-CS terminal covariance $\Sigma_N^{\mathrm{RDD-CS}} \prec \Sigma_f$
   (`posDef_doubleIntegratorSigf_sub_sigNRDDCS`, `doubleIntegratorSigNRDDCS_le_doubleIntegratorSigf`),
   and joint intended-domain non-vacuity witnesses on the double integrator system, including an
   overdetermined noisy data witness with $T = 4 > n + m$, $\Xi_0 \ne 0$, nonzero MLE estimate and
   estimation error, and nontrivial mean steering (`exists_doubleIntegrator_robustDDCS_witness`,
   `exists_doubleIntegrator_noisy_robustDDCS_witness`).

## Section-to-Module Mapping

| Paper Section / Theorem | Lean Module | Primary Declarations |
|:--- |:--- |:--- |
| Section 2: Eqs. (1)–(8), Problems 1–3 | [`ProblemFormulation.lean`](Papers/arxiv_2312_05833/ProblemFormulation.lean) | `ltiNextState`, `ltiStateTraj`, `stageQuadCost`, `expectedQuadCost`, `feedbackControl`, `meanNext`, `IsMeanTrajectory`, `IsMeanBoundary`, `noiseCov`, `covNext`, `covNext_mono`, `IsCovTrajectory`, `actualCovTraj`, `actualCovTraj_le_of_step_le`, `IsCovBoundary`, `meanCost`, `covCost`, `covCost_mono_sig`, `integral_ltiNextState_feedbackControl`, `integral_vecMulVec_ltiNextState_feedbackControl`, `integral_stageQuadCost_feedbackControl`, `expectedQuadCost_feedbackControl_eq_add`, `IsMeanSteeringFeasible`, `IsMeanSteeringOptimal`, `IsCovSteeringFeasible`, `IsCovSteeringOptimal` |
| Section 3 & Appendix A: Defs. 1–2, Assumption 1, Theorem 1, Theorem 2 | [`DataDrivenSteering.lean`](Papers/arxiv_2312_05833/DataDrivenSteering.lean) | `hankelMatrix`, `hankelMatrix₁`, `IsPersistentlyExciting`, `HasFullRowRankData`, `HasFullRowRankData.pinv_eq`, `HasFullRowRankData.fromRows_mul_pinv`, `IsGainParameterized`, `HasFullRowRankData.exists_isGainParameterized`, `relaxedCovCost`, `ddcsLMI₁`, `ddcsLMI₂`, `ddcsEq₁`, `ddcsEq₂`, `posSemidef_ddcsLMI₁_iff`, `posSemidef_ddcsLMI₂_iff`, `IsRelaxedDDCSFeasible`, `IsRelaxedDDCSOptimal`, `relaxed_ddcs_of_covSteering`, `covCost_le_relaxedCovCost_of_feasible`, `IsRelaxedDDCSFeasible.actualCovTraj_le`, `IsRelaxedDDCSFeasible.actualCovTraj_terminal_le`, `IsRelaxedDDCSFeasible.actualCovCost_le_relaxedCovCost`, `convex_setOf_isRelaxedDDCSFeasible`, `convexOn_relaxedCovCost`, `meanDataMatrix`, `meanDataMatrixV`, `meanDataMatrixMu`, `HasFullRowRankData.meanNext_eq_data_pinv_mulVec`, `IsDataDrivenMeanFeasible`, `IsDataDrivenMeanOptimal`, `HasFullRowRankData.isDataDrivenMeanFeasible_iff`, `HasFullRowRankData.isDataDrivenMeanOptimal_iff`, `convex_setOf_isDataDrivenMeanFeasible`, `convexOn_meanCost` |
| Section 4.1 & Appendices B–C: Eqs. (17)–(21), Theorem 3, Corollary 1 | [`MaximumLikelihood.lean`](Papers/arxiv_2312_05833/MaximumLikelihood.lean) | `stackedDataMatrix`, `dataProj`, `consistencyProj`, `IsDataConsistent`, `isDataConsistent_iff_exists_linear_model`, `gaussianNoisePDF`, `mleLogLikelihood`, `mleLogLikelihood_eq_of_posDef`, `mleNonconvexObj`, `mleDCObj`, `mleLMI`, `posSemidef_mleLMI_iff`, `convexOn_half_trace`, `convexOn_neg_half_mul_log_det`, `IsMLEFeasible`, `IsMLEOptimal`, `IsMLEDCFeasible`, `IsMLEDCProgramOptimal`, `convex_setOf_isMLEDCFeasible`, `isMLEOptimal_iff_isMLEDCProgramOptimal`, `IsMLEDCProgramOptimal.eq_quadOverLin_and_isMLEOptimal`, `trace_half_one_mul_sub_eq_zero_iff`, `mleNoiseEst`, `isDataConsistent_mleNoiseEst`, `IsDataConsistent.trace_quadOverLin_eq_add`, `mleNonconvexObj_mleNoiseEst_le`, `mleLogLikelihood_le_mleNoiseEst`, `mleLogLikelihood_eq_mleNoiseEst_iff`, `eq_mleNoiseEst_of_kkt_stationarity` |
| Section 4.2 & Appendices D–F: Lemma 1, Proposition 1, Corollary 2 | [`UncertaintyQuantification.lean`](Papers/arxiv_2312_05833/UncertaintyQuantification.lean) | `vec_dotProduct_one_kronecker_mulVec`, `vecMLEObj`, `vecMLEConstraint`, `mleErrorCov`, `pinv_consistencyProj_kronecker`, `constrainedFIM_proj_eq_mleErrorCov`, `vec_sub_mleNoiseEst_eq_kronecker_mulVec`, `dataProj_kronecker_cov_propagation`, `cfc_sqrt_kronecker_of_posSemidef`, `cfc_sqrt_dataProj_eq`, `map_mleError_gaussianErrorMeasure`, `map_sub_mleNoiseEst_gaussianErrorMeasure`, `chiSqInvCdf`, `chiInvCdf`, `frobeniusUncertaintySet`, `spectralUncertaintySet`, `ambiguityRadius`, `ellipsoidalUncertaintySet`, `inv_cov_quadratic_bounds`, `prop_ambiguity_sets_inclusion`, `prop_ambiguity_sets_prob_ge`, `gaussianErrorMeasure`, `hasLaw_quadForm_gaussianErrorMeasure`, `gaussianErrorMeasure_spectralUncertaintySet_ge`, `regularizedErrorCov`, `minEigenvalue_inv_regularizedErrorCov`, `mleNoiseErrorBound`, `ambiguityRadius_regularizedErrorCov`, `tendsto_minEigenvalue_inv_regularizedErrorCov`, `tendsto_ambiguityRadius_regularizedErrorCov`, `norm_mleError_le_mleNoiseErrorBound`, `gaussianErrorMeasure_mleErrorCov_frobeniusUncertaintySet_ge`, `gaussianErrorMeasure_mleErrorCov_spectralUncertaintySet_ge` |
| Section 5: Theorem 4 & Subsection 5.1 | [`RobustCounterpart.lean`](Papers/arxiv_2312_05833/RobustCounterpart.lean) | `l2UncertaintySet`, `uncertainLinearLMI`, `robustCounterpartLMI`, `forall_posSemidef_uncertainLinearLMI_iff`, `posSemidef_uncertainLinearLMI_of_posSemidef_robustCounterpartLMI`, `posSemidef_robustCounterpartLMI_iff_of_pos`, `posSemidef_robustCounterpartLMI_iff_loewner_of_pos`, `forall_posSemidef_uncertainLinearLMI_iff_exists_robustCounterpartLMI`, `nominalCovLMI`, `perturbationCovLMI`, `covPerturbL`, `covPerturbR`, `covPerturbR_ne_zero`, `ddcsLMI₂_eq_nominalCovLMI_add_perturbationCovLMI`, `perturbationCovLMI_eq_linear_factorization`, `robustDDCSLMI`, `posSemidef_ddcsLMI₂_of_posSemidef_robustDDCSLMI`, `forall_posSemidef_ddcsLMI₂_iff_exists_robustDDCSLMI`, `IsRobustDDCSFeasible`, `IsRobustDDCSOptimal`, `convex_setOf_isRobustDDCSFeasible`, `IsRobustDDCSFeasible.isRelaxedDDCSFeasible_of_mem_spectralUncertaintySet`, `IsRobustDDCSFeasible.covNext_le_and_covCost_le_of_mem_spectralUncertaintySet`, `IsRobustDDCSFeasible.actualCovTraj_le_and_covCost_le_of_mem_spectralUncertaintySet`, `IsRobustDDCSFeasible.isRelaxedDDCSFeasible_of_mem_ellipsoid`, `IsRobustDDCSFeasible.prob_isRelaxedDDCSFeasible_ge`, `IsRobustDDCSFeasible.prob_isRelaxedDDCSFeasible_mleErrorCov_ge` |
| Section 6: Double Integrator Benchmark | [`DoubleIntegrator.lean`](Papers/arxiv_2312_05833/DoubleIntegrator.lean) | `doubleIntegratorA`, `doubleIntegratorB`, `doubleIntegratorDeltaT`, `doubleIntegratorD`, `doubleIntegratorMu0`, `doubleIntegratorSig0`, `doubleIntegratorMuf`, `doubleIntegratorSigf`, `doubleIntegratorSigNRDDCS`, `doubleIntegratorDeltaA`, `doubleIntegratorDeltaB`, `doubleIntegratorDeltaD`, `posDef_doubleIntegratorSig0`, `posDef_doubleIntegratorSigf`, `posDef_noiseCov_doubleIntegratorD`, `posDef_doubleIntegratorSigNRDDCS`, `posDef_doubleIntegratorSigf_sub_sigNRDDCS`, `doubleIntegratorSigNRDDCS_le_doubleIntegratorSigf`, `exists_doubleIntegrator_robustDDCS_witness`, `exists_doubleIntegrator_noisy_robustDDCS_witness` |

## Formalization Notes

To make all implicit regularity conventions explicit in Lean 4, the formalization records the following refinements relative to the prose statements in `arXiv:2312.05833v1`:

- **Theorem 4 (`RobustCounterpart.lean`, `forall_posSemidef_uncertainLinearLMI_iff_exists_robustCounterpartLMI`)**:
  The bidirectional equivalence between the uncertain LMI
  $\hat{\mathcal{A}} + L^\intercal \Pi R + R^\intercal \Pi^\intercal L \succeq 0$ over
  $\|\Pi\| \le \rho$ and the existence of a scalar multiplier $\lambda$ satisfying the robust
  counterpart LMI includes the explicit hypotheses `A_hat.IsSymm`, `0 ≤ ρ`, `0 ≤ lam`, and the
  sharp nondegeneracy condition `ρ = 0 ∨ R ≠ 0`. Without `ρ = 0 ∨ R ≠ 0`, setting `R = 0`,
  `ρ = 1`, `A_hat = 0`, and `L ≠ 0` makes the uncertain LMI hold for all $\Pi$ while no scalar
  $\lambda$ makes the robust counterpart LMI positive semidefinite. In the Subsection 5.1 robust
  DD-CS application, `covPerturbR_ne_zero` discharges `R ≠ 0` unconditionally whenever the state
  index type is nonempty.
- **Theorem 2 (`DataDrivenSteering.lean`, `HasFullRowRankData.meanNext_eq_data_pinv_mulVec`, `HasFullRowRankData.isDataDrivenMeanFeasible_iff`, `HasFullRowRankData.isDataDrivenMeanOptimal_iff`)**:
  The formalization states Theorem 2 under the standing full-row-rank condition
  `HasFullRowRankData U₀ X₀` (Assumption 1, $\mathrm{rank}[U_{0,T}; X_{0,T}] = n + m$) rather than
  input-only persistence of excitation of order $n + 1$. As noted in Remark 4 of the paper, in the
  presence of unknown disturbances $\Xi_{0,T}$, input persistence of excitation alone does not
  guarantee full row rank of $[U_{0,T}; X_{0,T}]$, whereas `HasFullRowRankData U₀ X₀` is the exact
  algebraic condition required for the Moore–Penrose right-inverse representation.
- **Lemma 1 & Appendix D (`UncertaintyQuantification.lean`, `constrainedFIM_proj_eq_mleErrorCov`, `constrainedFIM_proj_explicit_eq_mleErrorCov`)**:
  Because the consistency-constraint Jacobian $J = \Gamma \otimes I_n$ uses the singular projector
  $\Gamma = I_T - S^\dagger S$, the matrix $J \mathcal{I}^{-1} J^\intercal = \Gamma \otimes
  \Sigma_\xi$ is singular whenever $S \ne 0$. The formalization accordingly uses the Moore–Penrose
  pseudoinverse `.pinv` in the constrained FIM projection identity and aligns Appendix D's
  Kronecker factor ordering with the vectorized convention $I_T \otimes \Sigma_\xi$; in addition,
  `map_sub_mleNoiseEst_gaussianErrorMeasure` directly establishes the exact finite-sample Gaussian
  pushforward law $\mathcal{N}(0, S^\dagger S \otimes \Sigma_\xi)$.
- **Proposition 1 & Corollary 2 (`UncertaintyQuantification.lean`, `prop_ambiguity_sets_prob_ge`, `gaussianErrorMeasure_spectralUncertaintySet_ge`, `tendsto_ambiguityRadius_regularizedErrorCov`)**:
  Proposition 1 is formalized for all risk levels `0 < δ` (under `S_Δ.PosDef`), generalizing the
  paper's `[0.5, 1)` interval typo so that small risk thresholds such as $\delta = 0.001$ in
  Section 6 are directly covered. In Corollary 2, the Appendix F $\varepsilon$-regularized limit
  theorems include the required nonzero-data hypothesis `stackedDataMatrix U₀ X₀ ≠ 0`, while the
  singular-covariance $(1-\delta)$-probability bounds
  (`gaussianErrorMeasure_mleErrorCov_frobeniusUncertaintySet_ge`,
  `gaussianErrorMeasure_mleErrorCov_spectralUncertaintySet_ge`) are proved directly for all
  `0 < δ`.

## Source & Attribution

- **Title**: *Data-Driven Robust Covariance Control for Uncertain Linear Systems*
- **Authors**: Joshua Pilipovsky, Panagiotis Tsiotras
- **Source**: arXiv preprint `arXiv:2312.05833v1` (submitted 2023-12-10) —
  https://arxiv.org/abs/2312.05833
- **Copyright**: Copyright © 2023 Joshua Pilipovsky, Panagiotis Tsiotras (retained under the
  license below).
- **License**: Creative Commons Attribution 4.0 International (**CC BY 4.0**) —
  https://creativecommons.org/licenses/by/4.0/ (full legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: The original work is licensed under CC BY 4.0 and is provided
  "as-is" without warranties or representations of any kind, as set forth in Section 5 of the
  CC BY 4.0 legal code (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Adaptation / Modification Notice**: The Lean 4 modules in `Papers/arxiv_2312_05833/` and
  `Papers/arxiv_2312_05833.lean`, together with this `README.md`, are
  an AI-generated formalization adapted from the source preprint `arXiv:2312.05833v1` by
  translating and formalizing its mathematical definitions, theorem statements, and proofs in
  Lean 4.
- **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies endorsement by,
  or affiliation with, the original authors or attribution parties.
