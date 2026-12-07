# Optimal Intermittent Particle Filter (`arXiv:2204.06265v1`)

## Source & Attribution

- **Title**: *Optimal Intermittent Particle Filter*
- **Author(s)**: Antoine Aspeel, Amaury Gouverneur, Raphaël M. Jungers, Benoit Macq
- **Copyright**: Copyright © 2022 Antoine Aspeel, Amaury Gouverneur, Raphaël M. Jungers, Benoit Macq (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.06265 (`arXiv:2204.06265v1`); DOI: https://doi.org/10.1109/TSP.2022.3179877; IEEE Transactions on Signal Processing (2022)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This directory formalizes the mathematical formulations, dynamic-programming comparison theorem,
linear-Gaussian equivalence, strict-separation counterexample, numerical approximation schemes,
combinatorial optimization heuristics, and benchmark state-space models of `arXiv:2204.06265v1`
inside `namespace Papers.arxiv_2204_06265` under **standard Lean axioms** (`propext`,
`Classical.choice`, `Quot.sound`), with no external megatheorems or unproved conjecture
hypotheses.

Empirical simulation plots, histograms, and numerical summary tables in Sections 3.2–3.3 of the
paper report floating-point Monte Carlo experiments rather than mathematical theorems and are not
formalized; all underlying dynamical models, noise laws, regular measurement schedules, and
performance indicators from Section 3.1 are formalized in `Benchmarks.lean`.

## Section-to-Module Mapping

| Source section (`arXiv:2204.06265v1`) | Lean module | Main formalized content |
|:--- |:--- |:--- |
| Section 2.1, Eqs. (1)–(6), Remarks 1–2 | `Papers/arxiv_2204_06265/Defs.lean` | Nonlinear discrete-time state-space dynamics (`StateSpaceEvolution`, `stateSeq`, `measSeq`, `targetSeq`), admissible measurement schedules and continuations (`IsAdmissibleSchedule`, `continuationsList`), measurable list argmin (`listArgmin`), causal observation $\sigma$-algebras (`obsSigma`, `causalObsSigma`), intermittent MMSE estimator `filterEstimate`, conditional error variance `filterErrorVar`, and causality invariance (`filterEstimate_append_of_gt`, `filterErrorVar_append_of_gt`). |
| Section 2.2, Problems 1–3, Eqs. (7)–(11), Remark 3, Theorem 1 & Appendix | `Papers/arxiv_2204_06265/DynamicProgramming.lean` | Multistage stochastic program (`spCostToGo`, `spNextTime`), offline schedule optimization (`offlineScheduleCost`, `offlineOptimalSchedule`, `offlineOptimalValue`), recursive online optimization and policy cost-to-go (`onlineCostToGo`, `onlineNextTime`, `onlinePolicyCostToGo`), equality of online and offline programs at $j = 0$ (`onlineOptimalExt_nil`, `onlineCostToGo_nil`, `onlineNextTime_nil`), and backward-induction proof of $V_0(\emptyset; \emptyset) \le F_0(\emptyset; \emptyset) \le J_0(\emptyset; \emptyset)$ (`sp_le_online_le_offline`, `integral_sp_le_online_le_offline`, `stateSpace_sp_le_online_le_offline`). |
| Section 2.2, Remark 4 | `Papers/arxiv_2204_06265/LinearGaussian.lean` | Equality $V_0(\emptyset; \emptyset) = F_0(\emptyset; \emptyset) = J_0(\emptyset; \emptyset)$ under measurement-independent conditional error variances (`sp_online_offline_eq_of_const_filterErrorVar`), Hilbert-space projection proof of affine-linear conditional expectation and constant conditional error variance for jointly Gaussian vectors (`gaussian_condExp_affine_and_errorVar_const`), and full equivalence for linear-Gaussian state-space systems (`linearGaussian_sp_online_offline_eq`, `linearGaussian_sp_online_offline_eq_of_iIndepFun`). |
| Section 2.2, Example 1, and Eqs. (12)–(14) | `Papers/arxiv_2204_06265/Counterexample.lean` | Concrete $T = 2, N = 2$ switching system on `Bool × ℝ × ℝ` with fair Rademacher $x(0) \in \{-1, 1\}$ and independent $\mathcal{U}([-6, 6])$ process noises (`TauCeti.Probability.uniformMeasure (-6) 6`), proving $J_0(\emptyset; \emptyset) = F_0(\emptyset; \emptyset) = 1$ at schedule $[1, 2]$ while $V_0(\emptyset; \emptyset) = 0$ (`counterexample_strict_separation`). |
| Section 2.3.1 | `Papers/arxiv_2204_06265/ParticleFilter.lean` | Log-sum-exp stabilized weights `logDomainWeights` (on `ProbabilityTheory.normalizeWeights`), intermittent log-likelihood updates skipping unobserved steps (`intermittentLogWeightUpdate`), weighted target estimation `particleWeightedEstimate`, SIR resampling `resampleStep`, and ESS-triggered `intermittentParticleFilter`. |
| Section 2.3.2, Eq. (15) | `Papers/arxiv_2204_06265/MonteCarlo.lean` | Tower-property identities equating summed conditional error variances to expected squared trajectory errors (`condExp_sum_filterErrorVar_eq`, `integral_sum_filterErrorVar_eq`) and Sample Average Approximation estimators (`mcScheduleCostEstimator`, `mcOptimalValue`) with unbiasedness, $\sigma^2 / K$ variance scaling, downward optimization bias, and Chebyshev sample-complexity bounds. |
| Section 2.4 | `Papers/arxiv_2204_06265/Optimization.lean` | $\binom{T + 1}{N} = \frac{(T + 1)!}{(T + 1 - N)! N!}$ search-space cardinality (`exhaustiveSearchCount_eq_choose`, `exhaustiveSearchCount_factorial`) and admissibility/optimality properties for Random Trial (`randomTrialSelect`), Greedy Forward (`greedyForwardSearch`), Greedy Backward (`greedyBackwardSearch`), Simulated Annealing (`saRun`), and Genetic Algorithm (`gaRun`) with sigma scaling (`gaSigmaScaling`), stochastic universal sampling (`susIndices`), and count-preserving crossover (`countPreservingCrossover`). |
| Section 3.1, Eqs. (16)–(25) | `Papers/arxiv_2204_06265/Benchmarks.lean` | Interval clipping `clipReal`, 3D sinusoidal tumor motion model (`tumorModelEvolution`, state-bound invariance, frequency conservation, and concrete probability-space instantiation `tumorModel_sp_le_online_le_offline`), scalar nonlinear particle-filter benchmark (`benchmarkEvolution`, `benchmarkModel_sp_le_online_le_offline`), rounded regular schedule (`regularSchedule`, `isAdmissibleSchedule_regularSchedule`, `regularSchedule_tumorBenchmark`), trajectory `filteringMSE`, and base-$10$ `filteringGain`. |
