# DUST: A Framework for Data-Driven Density Steering (`arXiv:2408.02777v1`)

Lean 4 formalization of the mathematical definitions, formulations, theorems, lemmas,
propositions, corollaries, and appendices in Joshua Pilipovsky and Panagiotis Tsiotras,
*"DUST: A Framework for Data-Driven Density Steering"* (`arXiv:2408.02777v1`, compiled LaTeX
source `main_revision_v2.tex`), placed in
`namespace Papers.arxiv_2408_02777`.

## Source & Attribution

- **Title**: *DUST: A Framework for Data-Driven Density Steering*
- **Author(s)**: Joshua Pilipovsky, Panagiotis Tsiotras
- **Copyright**: Copyright © 2026 Joshua Pilipovsky, Panagiotis Tsiotras (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2408.02777 (`arXiv:2408.02777v1`); arXiv eess.SY (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Scope

- **Zero-`sorry` verification:** All declarations across `Papers/arxiv_2408_02777.lean` and all 16 leaf
  modules in `Papers/arxiv_2408_02777/` compile with zero `sorry`s strictly under standard Lean
  axioms (`propext`, `Classical.choice`, `Quot.sound`), with no external theorem axioms or open
  conjecture axioms.
- **Formalized mathematical content**: All compiled mathematical definitions, problems, theorems,
  lemmas, propositions, corollaries, and appendix proofs across Sections 2–9 and Appendices A–G of
  `main_revision_v2.tex` are formalized on canonical shared
  carriers (`Mathlib`, `TauCeti`, and `PaperLib`), including end-to-end deterministic and
  finite-sample DUST synthesis theorems (`dust_pipeline_deterministic_certificate`,
  `dust_pipeline_sample_probability`) and concrete non-degenerate two-dimensional witnesses.
- **Empirical benchmarks and narrative sections**: Section 1 (Introduction) and Section 10
  (Conclusion) are prose narrative without new mathematical claims. In Section 8
  (*Numerical Example*), the mathematical system parameters (`sec8A`–`sec8Xf`), Kalman and
  horizon-2 controllability, positive definiteness, theoretical lower bound
  `covTrajectory_ge_noiseCov` ($\Sigma_k \succeq \Sigma_\xi$), feasibility floor, 4-facet polytope
  representation, and MLE invariance of certainty-equivalence estimation (`mleNoiseEst_mul_pinv`)
  are formalized; the empirical Monte Carlo histograms, `PyTorch Lightning`/`ADAM` ReLU training
  runs, and MOSEK/MATLAB numerical plots and tables (Figures 2–10 and Tables 1–3; the ReLU
  network architecture and sample covariance themselves are formalized in `NoiseEstimation.lean`)
  are computational simulations rather than theorem statements. Figure 1 (`fig:schematic`) is an
  overview block diagram with no separate formal assumptions.

## Formalization Notes

Four minor statement discrepancies in `arXiv:2408.02777v1`
(`main_revision_v2.tex`) were identified and resolved with
explicit standard-Lean-axioms counterexamples and verified repairs in `namespace Papers.arxiv_2408_02777`:

1. **Row-vector index swap in `eq:PU_dynamics_2` (`main_revision_v2.tex`, lines 1542–1544, `arXiv:2408.02777v1`)**:
   - *Discrepancy*: After partitioning $\mathcal{S}^\dagger = [\mathcal{S}_1 \ \mathcal{S}_2]$ with
     $\tau_i \in \mathbb{R}^m$ denoting the $i$-th row of $\mathcal{S}_1$ and
     $\sigma_i \in \mathbb{R}^n$ denoting the $i$-th row of $\mathcal{S}_2$ (lines 1536–1537),
     `eq:PU_dynamics_2` (line 1543) reverses $\tau_i$ and $\sigma_i$, writing
     $\bigl(\hat{A} - \sum_{i=0}^{T-1} \xi_i^{(d)} \tau_i^\top\bigr) x_k +
     \bigl(\hat{B} - \sum_{i=0}^{T-1} \xi_i^{(d)} \sigma_i^\top\bigr) u_k + \xi_k$. This expression
     is dimensionally ill-typed whenever $m \ne n$ and unequal to the true system dynamics even
     when $m = n$.
   - *Counterexample & repair*: `Papers.arxiv_2408_02777.puDynamics2_swapped_erratum_counterexample`
     in [`ParametricUncertainty.lean`](Papers/arxiv_2408_02777/ParametricUncertainty.lean) constructs a controllable
     $2 \times 2$ LTI system with a persistently exciting dataset (`T = 4`, `D.Ξ0T ≠ 0`) where the
     swapped formula disagrees with `ltiNextState A B x u ξ`. Pairing $\sigma_i$ with $x_k$ and
     $\tau_i$ with $u_k$ recovers the exact dynamics (`Papers.arxiv_2408_02777.puDynamics2_repaired_eq`
     in [`ParametricUncertainty.lean`](Papers/arxiv_2408_02777/ParametricUncertainty.lean) and `puNextState_eq_puDynamics2`
     in [`ParametricUncertaintyStochastic.lean`](Papers/arxiv_2408_02777/ParametricUncertaintyStochastic.lean)), consistent
     with `eq:PU_cov_dynamics` (lines 1559–1564).

2. **Multi-step independence condition for `eq:PU_dynamics` and `eq:PU_cov_dynamics` (`main_revision_v2.tex`, lines 1530 and 1550–1572, `arXiv:2408.02777v1`)**:
   - *Discrepancy*: Equation `eq:PU_dynamics` (line 1530) reuses the same fixed offline disturbance
     realization $\Xi_{0,T}$ across every step $k = 0, \dots, N - 1$, while the derivation of
     `eq:PU_cov_dynamics` (lines 1550–1572) treats $(x_k, \Xi_{0,T}, \xi_k)$ as mutually
     independent at every step $k$. While this holds at $k = 0$ and one-step moments match at
     $k = 1$, evolving $x_1$ using $\Xi_{0,T}$ introduces statistical dependence between $x_1$ and
     $\Xi_{0,T}$, creating quadratic self-correlation in $\Xi_{0,T}$ at step $k = 2$ so that both
     the true mean and true covariance diverge from `meanTrajectory` and `puCovTrajectory`.
   - *Counterexample & repair*: `Papers.arxiv_2408_02777.puFixedNoise_correlation_erratum_counterexample`
     in [`ParametricUncertaintyErrata.lean`](Papers/arxiv_2408_02777/ParametricUncertaintyErrata.lean) exhibits a
     controllable scalar system $(A, B) = (0, 1)$ with persistently exciting dataset ($T = 2$),
     positive-definite initial covariance `P₀ = 1`, `x₀ ~ N(1, 1)`, and full joint independence
     over `(x₀, {ξ k}, {Ξ₀·i})` reusing a fixed Gaussian matrix $\Xi_k = \Xi_0$ alongside i.i.d.
     process shocks $\xi_k$: all standing initial and step-0 independence assumptions
     (`IsPUStepNoiseRealization` at $k = 0$) hold, yet at $k = 2$ the true mean is `1 ≠ 0`, the
     true covariance is `7 ≠ 4`, and the second moment around the certainty-equivalent mean `0` is
     `8 ≠ 4`. Under `IsPUStepNoiseRealization`, the single-step mean and covariance equations
     (`vecMean_puNextState`, `vecCov_puNextState`, `vecCov_puNextState_eq_puCovStep`) hold
     unconditionally, and for multiple steps the full state and feedback moment recursions
     (`vecMean_puStochasticStateTraj`, `vecCov_puStochasticStateTraj`,
     `vecMean_puStochasticFeedbackInput`, `vecCov_puStochasticFeedbackInput`,
     `vecCrossCov_puStochasticStateTraj_feedbackInput`) hold unconditionally in
     [`ParametricUncertaintyStochastic.lean`](Papers/arxiv_2408_02777/ParametricUncertaintyStochastic.lean) when fresh
     independent realizations $(\Xi^{(k)}, \xi_k)$ are resampled at each step
     (`IsPUTrajNoiseRealization`).

3. **Process-noise covariance factor typo (`main_revision_v2.tex`, line 1570, `arXiv:2408.02777v1`)**:
   - *Discrepancy*: Line 1570 writes $\mathbb{E}[\xi_k \xi_j^\top] = \delta_{kj} I_n$ in the
     explanatory prose after `eq:PU_cov_dynamics`, whereas the equations immediately above (lines
     1558–1564) and throughout Section 7 use general positive-semidefinite covariance $\Sigma_\xi$
     ($\mathbb{E}[\xi_k \xi_j^\top] = \delta_{kj} \Sigma_\xi$).
   - *Resolution*: Formalized throughout [`ParametricUncertainty.lean`](Papers/arxiv_2408_02777/ParametricUncertainty.lean)
     and [`ParametricUncertaintyStochastic.lean`](Papers/arxiv_2408_02777/ParametricUncertaintyStochastic.lean) with
     arbitrary positive-semidefinite `Pξ : Matrix (Fin n) (Fin n) ℝ`.

4. **Index shift in Appendix A `lem:always_PD_cov` condition `(ii)` (`main_revision_v2.tex`, line 2231, `arXiv:2408.02777v1`)**:
   - *Discrepancy*: Condition `(ii)` literally writes "$A_k$ is non-singular for all $k \in \llbracket N \rrbracket$"
     ($1 \le k \le N$), omitting $k = 0$ even though $A_0 = A + B K_0$ enters $\Sigma_1 = A_0 \Sigma_0 A_0^\top + \Sigma_\xi$.
   - *Counterexample & repair*: `Papers.arxiv_2408_02777.lem_always_PD_cov_literal_counterexample`
     in [`DirectCovarianceSteering.lean`](Papers/arxiv_2408_02777/DirectCovarianceSteering.lean) exhibits a `Fin 2`
     counterexample with `N = 1`, `P₀ = 1`, `Pξ = 0`, `K 0 = 0`, `K 1 = 1` where `A + B K_k` is
     invertible for `1 ≤ k ≤ 1` yet `Σ_1 = 0`. Requiring invertibility for `k < N` (`0 ≤ k ≤ N - 1`)
     makes `posDef_covTrajectory_of_isUnit_closedLoop` and `posDef_covTrajectory_of_conds` hold
     unconditionally.

## Module Map

| Module | Source Coverage | Key Declarations |
| :--- | :--- | :--- |
| [`Defs.lean`](Papers/arxiv_2408_02777/Defs.lean) | Sec 2, 3, 5.2 | `noiseCovariance`, `ltiNextState`, `affineControlLaw`, `IsHorizonControllable`, `meanTrajectory`, `covTrajectory`, `totalSeparatedCost`, `hankelMatrix`, `IsPersistentlyExciting`, `vecEllipsoidSet`, `frobeniusBall`, `spectralBall`, `mleUncertaintyRadius` |
| [`DatasetDefs.lean`](Papers/arxiv_2408_02777/DatasetDefs.lean) | Sec 3, 4 | `TrajectoryDataset`, `U0T`, `X0T`, `X1T`, `Ξ0T`, `Smat`, `IsRealizationOf`, `HasPEData`, `dataRowProj`, `dataNullProj`, `mleNoiseEst`, `mleCovEst`, `ceSystemEst`, `dataMeanMatrix`, `dataMeanFv`, `dataMeanFμ` |
| [`ProblemFormulation.lean`](Papers/arxiv_2408_02777/ProblemFormulation.lean) | Sec 2.1–2.2, 3.1 | `stochasticStateTraj`, `IsGaussianNoiseRealization`, `hasLaw_stochasticStateTraj`, `integral_stochasticTotalCost_eq_totalSeparatedCost`, `fromCols_eq_of_isRealizationOf_of_hasPEData`, `sysID_least_squares_frobenius`, `ddms_problem_equiv` |
| [`DirectCovarianceSteering.lean`](Papers/arxiv_2408_02777/DirectCovarianceSteering.lean) | Sec 3.2, App A | `IsGainDataParam`, `exists_isGainDataParam_of_hasPEData`, `IsRelaxedDDCSFeasible`, `posSemidef_covRelaxationLMI1_iff`, `posSemidef_covRelaxationLMI2_iff`, `induction_lemma`, `posDef_sum_mul_transpose_iff_rank_eq`, `posDef_covTrajectory_of_conds`, `lem_always_PD_cov_literal_counterexample`, `covTrajectory_le_of_isRelaxedDDCSFeasible` |
| [`NoiseEstimation.lean`](Papers/arxiv_2408_02777/NoiseEstimation.lean) | Sec 4.1–4.3, App B | `TrajectoryDataset.IsConsistentNoise`, `mle_kkt_stationarity`, `mleLogLikelihood_le_mleSolution`, `ReLUNetwork`, `sampleNoiseCov`, `indirect_ceSystemEst_frobenius_min`, `not_posDef_noiseCovariance_of_lt`, `exists_mleCovEst_posDef_fin_two_witness` |
| [`RobustFundamentalLemma.lean`](Papers/arxiv_2408_02777/RobustFundamentalLemma.lean) | Sec 5.1 | `IsAlphaPersistentlyExciting`, `robust_fundamental_lemma`, `spectralNorm_noiseEstError_le_rfl`, `integral_spectralNorm_matrixNormalMeasure_le`, `exists_fin_two_robust_fundamental_lemma_witness` |
| [`UncertaintyQuantificationBase.lean`](Papers/arxiv_2408_02777/UncertaintyQuantificationBase.lean) | Sec 5.2, App C–E | `mleVectorizedCost`, `constrainedMLEErrorCov`, `hasLaw_vec_mul_dataRowProj`, `minPosEigenvalue`, `tendsto_minEigenvalue_reg_inv_nhdsWithin_zero`, `uncertainty_set_general_frobeniusBall`, `mle_uncertainty_set_spectralBall` |
| [`UncertaintyQuantification.lean`](Papers/arxiv_2408_02777/UncertaintyQuantification.lean) | Sec 5.2, App F | `SingularNormalFactorization`, `exists_of_posSemidef`, `eq_withDensity_subspaceDensity`, `confidenceEllipsoid_measure_ge_of_hasLaw`, `regularizedGamma_lt_of_lt`, `quantile_chiSquaredMeasure_lt_of_lt`, `subspace_uncertainty_set_spectralBall`, `lem_random_matrix_independence`, `finite_sample_noiseEstError_spectralBall` |
| [`RobustMeanSteering.lean`](Papers/arxiv_2408_02777/RobustMeanSteering.lean) | Sec 6.1–6.2 | `estErrorA`, `estErrorB`, `modelErrorRadius`, `IsRDDMSFeasible`, `sls_compact_rollout_iff`, `system_response_characterization`, `system_response_uncertainty` |
| [`RobustMeanSteeringSLS.lean`](Papers/arxiv_2408_02777/RobustMeanSteeringSLS.lean) | Sec 6.2, App G | `one_sub_slsColTail_mul_slsRowTail_inv`, `sls_woodbury_expansion`, `rddmsNominalCost_eq_sls_cost`, `sls_hyperparameter_scaling_bounds`, `robust_control_sls_rddmsFeasible`, `exists_robust_control_sls_fin_two_witness` |
| [`RobustCovarianceSteering.lean`](Papers/arxiv_2408_02777/RobustCovarianceSteering.lean) | Sec 6.3 | `nominalCovLMI`, `perturbationCovLMI`, `robustCovPropLMI`, `posSemidef_add_perturbationCovLMI_iff`, `IsRobustDDCSFeasible`, `covTrajectory_le_of_isRobustDDCSFeasible`, `exists_robustDDCS_fin_two_witness` |
| [`ParametricUncertainty.lean`](Papers/arxiv_2408_02777/ParametricUncertainty.lean) | Sec 7 | `puS1`, `puS2`, `puTau`, `puSigma`, `puDynamics2_repaired_eq`, `puDynamics2_swapped_erratum_counterexample`, `puCovStep`, `puFeedbackCovStep`, `IsPUDDCSRelaxedFeasible`, `puCovTrajectory_le`, `puCost_certificate`, `exists_puDDCSRelaxedFeasible_fin_two_witness` |
| [`ParametricUncertaintyStochastic.lean`](Papers/arxiv_2408_02777/ParametricUncertaintyStochastic.lean) | Sec 7 | `vecMean_affineControlLaw`, `vecCov_affineControlLaw`, `vecCrossCov_affineControlLaw`, `puNextState`, `IsPUStepNoiseRealization`, `vecCov_puNextState`, `puStochasticStateTraj`, `IsPUTrajNoiseRealization`, `vecCov_puStochasticStateTraj`, `vecCov_puStochasticFeedbackInput`, `exists_puStochastic_fin_two_witness` |
| [`ParametricUncertaintyErrata.lean`](Papers/arxiv_2408_02777/ParametricUncertaintyErrata.lean) | Sec 7 | `puFixedNoise_correlation_erratum_counterexample` |
| [`ApplicationsAndChanceConstraints.lean`](Papers/arxiv_2408_02777/ApplicationsAndChanceConstraints.lean) | Sec 8–9, Synthesis | `mleNoiseEst_mul_pinv`, `sec8A`–`sec8Xf`, `covTrajectory_ge_noiseCov`, `gaussian_halfspace_chance_constraint_iff`, `gaussian_polytope_chance_constraint`, `dust_pipeline_deterministic_certificate`, `dust_pipeline_sample_probability`, `exists_dust_pipeline_fin_two_witness` |
| [`SampleProbabilityWitness.lean`](Papers/arxiv_2408_02777/SampleProbabilityWitness.lean) | Sec 5.2, 6, 9, App F | `exists_dust_pipeline_sample_probability_fin_two_witness` |
| [`../arxiv-2408.02777.lean`](Papers/arxiv_2408_02777/) | Root export | Public re-export of all 16 modules in `Papers.arxiv_2408_02777` |

## Verification

```bash
lake build
lake exe runLinter --no-build
lake exe module-system 'Papers.arxiv_2408_02777'
lake exe axioms --module 'Papers.arxiv_2408_02777'
```
