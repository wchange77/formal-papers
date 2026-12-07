# Fundamental Bounds and Efficient Estimation for Dead-Time-Constrained Event Detection, with Application to Single-Photon Lidar

Lean 4 formalization of **arXiv:2605.23210v1** by Frederic J. N. Jorgensen and Steven G. Johnson.

## Scope

- **Formalized version**: `arXiv:2605.23210v1` (compiled source `main.tex`).
- **Coverage**: Formalizes all mathematical definitions, propositions, lemmas, theorems, corollaries, and Appendix A–C proofs of the paper:
  - Section 2 & Appendix A: Dead-Time Event Detection (DED) processes (`def:DED`), likelihood factorization (`eq:factorization`), sufficiency of active phase counts (`prop:suff_active`), Rao–Blackwell risk reduction, the free-running count identity (`eq:Nr_from_Sr_freerunning`), and Markov-chain gating-frequency convergence for free-running and synchronous acquisition (`prop:gating_frequency_convergence_fr_syn`).
  - Section 3 & Appendix C: Local asymptotic normality (`ass:lan`, `lem:second_moment_identity`, `prop:lan`), regular estimators (`def:regular_estimator`), the Hájek convolution theorem (`thm:hajek_convolution`), Hájek risk lower bounds and attainment (`cor:hajek_lower_bound`), bowl-shaped losses (Section 3.2), and local asymptotic minimax lower bounds (`thm:local_asymptotic_minimax`).
  - Section 4 & Appendix C: Consistency, asymptotic normality, regularity, and efficiency of the DED maximum likelihood estimator (`thm:mle_efficient`) and the one-step estimator (`eq:one_step_formula`, `thm:onestep_efficient`), including eventual interior membership.
  - Section 5.1–5.4 & Appendix B: Single-photon lidar arrival-rate model, assumptions (`ass:lidar`), verification of `ass:lan`, explicit Fisher information rate matrix, asymptotic bounds and efficiency corollary (`cor:lidar_bounds_and_efficiency`), wrapped-Gaussian pulse regularity (`eq:wrapped_gaussian`), Jeffreys rate estimates (`eq:pr_est`), Fourier inversion pilot (`eq:lidar_fourier_estimator`) with Appendix B Fourier-series derivations (`eq:app:binned_fourier_coefficients`), robust matched-filter pilot (`eq:robust_range`), and a concrete non-degenerate `d = 3, K = 4, D = 1` joint witness satisfying both `IsDEDProcess` and `HasLidarAssumptions`.
- **Outside scope**: Section 5.5 reports empirical Monte Carlo simulations and numerical plots, which are experimental benchmarks rather than mathematical theorems and are not formalized.

## Module Overview

All declarations live inside `namespace Papers.arxiv_2605_23210` and are re-exported by `Papers/arxiv-2605.23210.lean`.

| Module | Paper Section(s) | Key Formalized Results |
|:--- |:--- |:--- |
| `Defs.lean` | §2, §3.1 | `IsDEDProcess`, `HasDEDLANAssumptions`, `phaseActiveCount`, `phaseDetectCount`, `phaseLogLik`, `fisherInfoRate`, `dedNormalizedScore`, `empGatingFreq`, `freeRunningGating`, `synchronousGating` |
| `LikelihoodSufficiency.lean` | §2.2, §2.3 | `ded_finiteHorizon_factorization`, `ded_log_finiteHorizon_eq_phaseLogLik`, `phaseCounts_sufficient`, `raoBlackwell_phaseCounts`, `freeRunning_phaseActiveCount_sub_eq_O1` |
| `GatingConvergence.lean` | §2.3, App. A | `isDEDProcess_freeRunningGating`, `isDEDProcess_synchronousGating`, `prop_gating_frequency_convergence_fr_syn` |
| `BinLikelihoodDeriv.lean` | §3.1, App. C | Single-bin score/Hessian identities, third-derivative Taylor bounds, and `second_moment_identity` (`lem:second_moment_identity`) |
| `ScoreCLT.lean` | §3.1, App. C | `tendstoInProb_empFisherAvg`, `tendstoInProb_empHessAvg`, `ded_score_tendstoInDistribution` |
| `AsymptoticLAN.lean` | §3.1, App. C | `prop_lan_expansion`, `prop_lan_contiguity`, `ded_hasLAN` |
| `LowerBounds.lean` | §3.2, §3.3 | `isRegularEstimator_iff_isLocallyRegularEstimator`, `ded_hajek_convolution`, `ded_hajek_lower_bound`, `ded_hajek_lower_bound_attainment`, `ded_local_asymptotic_minimax`, `ded_local_asymptotic_minimax_sq_trace` |
| `MLEEfficiency.lean` | §4.1, App. C | `IsDEDMLE`, `ded_mle_consistent`, `ded_mle_asymptotic_normal`, `ded_mle_regular`, `ded_mle_efficient`, `ded_mle_attains_hajek_lower_bound` |
| `OneStepEfficiency.lean` | §4.2, App. C | `oneStepEstimator`, `oneStepEstimator_mem_interior_eventually`, `ded_onestep_consistent`, `ded_onestep_asymptotic_normal`, `ded_onestep_regular`, `ded_onestep_efficient`, `ded_onestep_attains_hajek_lower_bound` |
| `LidarModel.lean` | §5.1–5.3 | `binnedPulse`, `lidarRate`, `lidarProb`, `lidarThetaBox`, `lidarGradVec`, `HasLidarAssumptions`, `lidar_fisherInfoRate_eq`, `lidar_hasDEDLANAssumptions` |
| `WrappedGaussianPulse.lean` | §5.4 | `wrappedGaussianPulse`, positivity, periodicity, `ContDiff ℝ 3`, and unit-integral normalization |
| `LidarPilots.lean` | §5.4, App. B | `jeffreysProbEst`, `jeffreysRateEst`, `fourierInversionPilot`, `binnedPulse_eq_tsum_binnedFourierCoeff`, `discrete_fourier_mode_lidarRate_eq`, `robustMatchedPilot`, `robustMatchedAmpFromDelay_minimizes_sq_error` |
| `LidarWitness.lean` | §5.3–5.4 | `cor_lidar_bounds_and_efficiency`, `wrappedGaussianPulse_satisfies_lidar_pulse`, `exists_lidar_ded_joint_witness` |

## Formalization Notes

All numbered propositions, theorems, corollaries, and lemmas in `arXiv:2605.23210v1` (along with Definitions 1–3, Assumptions 1–2, Appendix A–C derivations, and a concrete `d = 3, K = 4, D = 1` joint witness) are formalized directly under standard Lean axioms without material divergences. For totalization of local asymptotic statements, `safeLaw` clamps parameters outside `Θ` to `θ₀` (asymptotically vacuous since `θ₀ ∈ interior Θ`) and `oneStepEstimator` falls back to the pilot when the empirical Fisher information matrix is singular (an event of probability tending to `0`).

## Source & Attribution

- **Title**: *Fundamental Bounds and Efficient Estimation for Dead-Time-Constrained Event Detection, with Application to Single-Photon Lidar*
- **Author(s)**: Frederic J. N. Jorgensen, Steven G. Johnson
- **Copyright**: Copyright © 2026 Frederic J. N. Jorgensen, Steven G. Johnson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.23210 (`arXiv:2605.23210v1`); arXiv eess.SP (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
