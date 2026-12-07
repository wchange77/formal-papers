# Multi-Model Ensemble Kalman Filter (`arXiv:2202.02272v1`)

Lean 4 formalization of the mathematical theory in Eviatar Bach and Michael Ghil, *A multi-model
ensemble Kalman filter for data assimilation and forecasting*, `arXiv:2202.02272v1`, compiled from
`mmda_arxiv_final.tex`.

## Source & Attribution

- **Title**: *A multi-model ensemble Kalman filter for data assimilation and forecasting*
- **Author(s)**: Eviatar Bach, Michael Ghil
- **Copyright**: Copyright © 2022 Eviatar Bach, Michael Ghil (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2202.02272 (`arXiv:2202.02272v1`); DOI: https://doi.org/10.1029/2022MS003123; Journal of Advances in Modeling Earth Systems, 15(1), 2023, e2022MS003123
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All declarations in `Papers/arxiv_2202_02272/` reside strictly inside
  `namespace Papers.arxiv_2202_02272` and verify with zero `sorry` under **standard Lean axioms**
  only (`propext`, `Classical.choice`, `Quot.sound`), with no custom axioms, external megatheorems,
  or unproved conjecture hypotheses.
- All analytical derivations, identities, optimality proofs, algorithms, and asymptotic results in
  Sections 1–3, Appendix A, and Appendix B of `mmda_arxiv_final.tex` are formalized, with three
  verified source discrepancies documented alongside compiling counterexamples and repaired theorems in
  [Formalization Notes](#formalization-notes):
  1. Missing transpose on the first $\mathbf{H}$ factor in Section 1.2.2, Eq. (10a) (`mmda_arxiv_final.tex:242`).
  2. Reversed factor order $\mathbf{G}_m^\dagger \mathbf{H}$ in Section 2.1.2, Eq. (15) (`mmda_arxiv_final.tex:315`).
  3. Overstated multivariate positive semidefiniteness of $\mathbf{A}_\ell \mathbf{G}_\ell$ in the
     post-proof remark to Appendix A, Theorem 1 (`mmda_arxiv_final.tex:1027`).
- Section 4 (`Numerical experiments`, `mmda_arxiv_final.tex:646–850`) consists of Julia/Python
  numerical twin experiments on the Lorenz 1996 system and empirical forecast-skill plots rather than
  deductive mathematical theorems, and Section 5 (`Concluding remarks`, `mmda_arxiv_final.tex:851–891`)
  is prose-only summary and future-work outlook with no formalizable theorem statements; both are
  outside the mathematical scope of this formalization.

## Module Map

- [`Papers/arxiv_2202_02272.lean`](Papers/arxiv_2202_02272/) — Root re-export module importing all
  nine leaves below.
- [`Papers/arxiv_2202_02272/Defs.lean`](Papers/arxiv_2202_02272/Defs.lean) — Core definitions and `@[simp]` evaluation API
  for variational multi-model objectives, direct and iterative MM-DA updates, linear error
  propagation, two-model synchronization operators, MVLUE linear fusion, repaired model observation
  operators (`modelObsOperator` via `Matrix.pinv`), and temporal exponential smoothing (`expSmooth`).
- [`Papers/arxiv_2202_02272/VariationalAndIterative.lean`](Papers/arxiv_2202_02272/VariationalAndIterative.lean) —
  Sections 1.2.1–1.2.2: variational completion-of-squares optimality and uniqueness, model-space and
  forecast error propagation (`vecMean_mmModelAnalysisError_eq_zero`,
  `vecCov_mmModelAnalysisError_eq_mmModelAnalysisCov`, `vecCov_twoStep_mmForecastError_eq_forecastCovProp`),
  direct-to-iterative equivalence (`mmIterativeForecast_eq_mmForecastOnly`,
  `mmIterativeAnalysis_eq_mmAnalysis`), sequential permutation invariance
  (`mmSequentialAssimilate_eq_of_perm`), single-model DA fold correspondence
  (`daAssimilateObs_daFoldModels_eq_mmIterativeAnalysis`), and Eq. (10a)
  missing-transpose counterexample (`exists_literal_obs_assim1_counterexample`).
- [`Papers/arxiv_2202_02272/ComputationAndSync.lean`](Papers/arxiv_2202_02272/ComputationAndSync.lean) — Sections 1.2.2,
  2.3, 2.4, 3.1, and 3.2: singular PSD gain system, multi-step PSD preservation, and
  order-independence (`kalmanPseudoGain_mul_innovCov`, `posSemidef_kalmanPseudoCov`,
  `kalmanPseudoCov_comm`, `mmSequentialAssimilate_snd_eq_of_perm`,
  `mmSequentialAssimilate_eq_of_perm_posSemidef`,
  `mmSequentialAssimilate_eq_of_perm_of_zero_variance`,
  `exists_mmSequentialAssimilate_perm_ne_of_inconsistent`, `posSemidef_mmIterativeForecast`,
  `posSemidef_mmIterativeAnalysis`), Sherman–Morrison–Woodbury equivalence
  (`kalmanPseudoGain_eq_woodbury_model_space`), diagonal covariance and weight structure
  (`mmAnalysisCov_diagonal`, `mmAnalysisCov_and_weights_diagonal_one`, `mvlueOptimalWeights_diagonal`),
  general and scalar infinite-observation-noise forecasting limits
  (`tendsto_mmAnalysisCov_of_inv_tendsto_zero`, `tendsto_mmAnalysisState_of_inv_tendsto_zero`,
  `tendsto_mmAnalysisCov_smul_obsCov_atTop`, `tendsto_mmAnalysisState_smul_obsCov_atTop`),
  unweighted multi-model mean (`mmForecastOnlyState_eq_unweighted_mean`), asymptotic non-vanishing
  weights under stability (`mmAnalysis_weight_eq_zero_iff`, `mmForecastOnly_weight_eq_zero_iff`,
  `tendsto_inv_pf_eq_zero_of_tendsto_mmAnalysis_weight`,
  `tendsto_inv_pf_eq_zero_of_tendsto_mmAnalysis_weight_of_loewner_upper`,
  `tendsto_inv_pf_eq_zero_of_tendsto_mmAnalysis_weight_of_cov_lower_bound`,
  `not_tendsto_mmAnalysis_weight_zero`, `not_tendsto_mmAnalysis_weight_zero_of_cov_lower_bound`,
  `tendsto_inv_pf_eq_zero_of_tendsto_mmForecastOnly_weight`,
  `not_tendsto_mmForecastOnly_weight_zero`, `exists_mmAnalysis_weight_tendsto_zero_of_unstable`,
  `exists_mmForecastOnly_weight_tendsto_zero_of_unstable`), and two-model synchronization
  equivariance (`mulVec_syncState_eq_syncState`, `syncState_eq_mmForecastOnlyState`).
- [`Papers/arxiv_2202_02272/LeftMultipliedEsrf.lean`](Papers/arxiv_2202_02272/LeftMultipliedEsrf.lean) — Section 2.5:
  normalized anomalies (`normalizedAnomalyMatrix`), Hadamard Schur-product covariance localization
  (`localizedEnsembleCov`), and Sakov–Bertino principal left-multiplied ESRF update (`leftEsrfTransform`,
  `leftEsrfStep`, exact posterior mean, normalized anomaly, and rank-deficient Kalman covariance
  preservation `ensembleCovarianceMatrix_leftEsrfStep_of_one`).
- [`Papers/arxiv_2202_02272/EnsembleFilterMethods.lean`](Papers/arxiv_2202_02272/EnsembleFilterMethods.lean) — Sections
  2.1.2, 2.2, 2.6, and 2.7: linear perturbation sharing (`perturbEnsemble`, `mapEnsemble`),
  stochastic Gaussian additive model-error inflation (`vecMean_add_gaussian_perturb`,
  `vecCov_add_gaussian_perturb`, `integral_ensembleMean_perturbEnsemble`,
  `integral_ensembleCovarianceMatrix_perturbEnsemble`,
  `integral_ensembleCovarianceMatrix_perturbEnsemble_gaussian`), MM-EnKF Methods 1 and 2
  (`mmEnkfMethod1*`, `mmEnkfMethod2*` with superensemble concatenation/splitting), and
  innovation-based multiplicative covariance inflation (`inflationEstimator`, expected numerator
  positivity and unbiasedness, zero-innovation negativity, smoothing threshold, and
  `inflateEnsemble (Real.sqrt lam)` moments).
- [`Papers/arxiv_2202_02272/LinearMinimumVariance.lean`](Papers/arxiv_2202_02272/LinearMinimumVariance.lean) — Appendix A,
  Theorem 1 (Part I): stochastic observation model (`mvlueObservation`), unbiasedness
  (`IsLinearUnbiasedWeights`), stochastic error decomposition and trace risk
  (`vecCov_mvlueError_eq`, `integral_sq_norm_mvlueError_eq`), directional derivative and
  Lagrange-multiplier stationarity (`hasDerivAt_mvlueLagrangian`), and block KKT matrix inversion
  (`inv_mvlueKKTMatrix`, `mvlueKKT_solution_iff`).
- [`Papers/arxiv_2202_02272/MinimumVarianceOptimality.lean`](Papers/arxiv_2202_02272/MinimumVarianceOptimality.lean) —
  Appendix A, Theorem 1 (Part II) and Section 2.3: Loewner and trace MVLUE optimality and strict
  uniqueness (`mvlueTraceObjective_eq_optimal_iff`), diagonal vector-weight specialization
  (`mvlueTraceObjective_diagonal_vectorWeights_le`), $L = M + 1$ specialization recovering the direct
  multi-model Kalman filter and its Loewner / $L^2$ optimality
  (`linearFusionEstimator_mvlueOptimalWeights_mmAugmented`,
  `posSemidef_vecCov_mmAnalysisError_sub_optimal`, `integral_sq_norm_mmAnalysisState_optimal_le`),
  plus the multivariate $\mathbf{A}_\ell \mathbf{G}_\ell$ counterexample
  (`exists_mvlue_weight_mul_not_posSemidef`) and similarity / precision-weighted / commutativity /
  scalar repairs.
- [`Papers/arxiv_2202_02272/ModelErrorEstimation.lean`](Papers/arxiv_2202_02272/ModelErrorEstimation.lean) — Section 2.1.2
  and Appendix B.1: repaired model observation operator (`modelObsOperator_mul_of_injective`,
  `innovationVec_modelObsOperator_of_injective`) and Eq. (15) counterexample
  (`exists_literal_model_obs_counterexample`), Desroziers innovation covariance identity
  (`desroziers_vecCov_eq`, `desroziers_second_moment_apply`), invertible-$\mathbf{H}$ model error
  estimator and unbiasedness for empirical outer products and ensemble covariances, exponential
  temporal smoothing (`expSmoothSeq`, PSD preservation, convergence, small-$\delta$ margin),
  quadratic lead-time initialization (`leadTimeInitCov`), and Frobenius-nearest spectral floor
  restoration (`spectralFloor`, `posSemidef_sub_smul_one_iff_eigenvalues`,
  `forall_eigenvalues_spectralFloor_ge`, `frobenius_norm_sub_spectralFloor_le_of_eigenvalues`,
  `frobenius_norm_sub_spectralFloor_eq_iff_eigenvalues`).
- [`Papers/arxiv_2202_02272/RankDeficientModelError.lean`](Papers/arxiv_2202_02272/RankDeficientModelError.lean) —
  Appendix B.2 and joint satisfiability: unconditional Moore–Penrose rank-deficient Frobenius
  least-squares minimization (`rankDeficientLsqEst`, `rankDeficientDesignMat_normal_eq`,
  `frobenius_norm_sub_rankDeficientLsqEst_le`, `existsUnique_rankDeficientLsqEst_min_norm`,
  `rankDeficientLsqEst_eq_inv_transpose_mul`, `exists_rankDeficientLsqEst_rankDeficient_min`), and
  a non-degenerate two-model Gaussian joint witness (`exists_joint_multimodel_desroziers_witness`).

## Upstream Building Blocks Reused

- `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse` — Rectangular matrix Moore–Penrose
  pseudoinverse (`Matrix.pinv`), unit and injective normal-equation characterizations, and
  pseudoinverse normal equations.
- `PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares` — Unconditional Euclidean
  least-squares optimality predicate (`Matrix.IsLeastSquaresSol`), Moore–Penrose optimality
  (`Matrix.isLeastSquaresSol_pinv`), Pythagorean residual decomposition, and minimum-norm
  uniqueness (`Matrix.existsUnique_isLeastSquaresSol_norm_eq`).
- `PaperLib.Probability.Filtering.KalmanRecursion` — Kalman innovation covariance, filter gain,
  measurement-update covariance, vector mean/covariance (`vecMean`, `vecCov`), uncorrelatedness
  (`IsVecUncorrelated`), and linear transformation identities.
- `PaperLib.Probability.Filtering.EnsembleFilter` — Ensemble mean, anomaly matrix, sample
  covariance matrix, and multiplicative ensemble inflation.
- `PaperLib.Analysis.Matrix.PosSemidefProjection` and
  `PaperLib.Analysis.Matrix.SpectralPseudoinverse` — Frobenius-nearest PSD projection, Hermitian
  pseudoinverse, and Schur-complement block PSD criterion.
- `TauCeti.Analysis.Matrix.CovariancePseudoInverse`, `TauCeti.Analysis.Matrix.Sqrt`,
  `TauCeti.Analysis.Matrix.FunctionalCalculus`, and `TauCeti.Topology.Instances.Matrix` —
  Covariance pseudoinverse, symmetric matrix square root via continuous functional calculus, and
  finite-dimensional matrix topology.
- `Mathlib` — Matrix positive (semi-)definiteness, Hadamard products, vectorization (`Matrix.vec`),
  Frobenius norm, directional calculus, and multivariate Gaussian laws (`multivariateGaussian`,
  `HasLaw`).

## Formalization Notes

This section documents mathematical discrepancies identified between the compiled LaTeX source
`mmda_arxiv_final.tex` (`arXiv:2202.02272v1`) and the formalized
statements in `Papers/arxiv_2202_02272/`. Each item records a compiling Lean 4 counterexample on
genuine carriers satisfying all standing assumptions of the paper, together with the verified repair
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Missing transpose in iterative observation-assimilation gain (Section 1.2.2, Eq. (10a))

- **Source location**: `mmda_arxiv_final.tex:242`, Eq. (10a) (`arXiv:2202.02272v1`, Section 1.2.2).
- **Discrepancy**: The compiled equation writes
  $$\mathbf{K} = \mathbf{P}_{1:M}^{\text{f}'}\mathbf{H}\left(\mathbf{H}\mathbf{P}_{1:M}^{\text{f}'}\mathbf{H}^T + \mathbf{R}\right)^\dagger,$$
  omitting the transpose on the first $\mathbf{H}$ factor (compare with the model-assimilation gain
  $\mathbf{K}_m = \mathbf{P}_{1:m-1}^{\text{f}'}\mathbf{G}_m^T(\mathbf{G}_m\mathbf{P}_{1:m-1}^{\text{f}'}\mathbf{G}_m^T + \mathbf{P}_m^\text{f})^\dagger$
  in Eq. (9a) at line 231). When the reference-model dimension $n_{m_r}$ differs from
  the observation dimension $p$, the matrix product $\mathbf{P}_{1:M}^{\text{f}'}\mathbf{H}$ is
  non-conformable; even when $n_{m_r} = p$, the literal product $\mathbf{P}\mathbf{H}(\mathbf{H}\mathbf{P}\mathbf{H}^T + \mathbf{R})^\dagger$
  breaks symmetry of the updated covariance $(\mathbf{I} - \mathbf{K}\mathbf{H})\mathbf{P}$ and
  disagrees with the direct multi-model analysis state and covariance (Eqs. (3)–(4)).
- **Counterexample (`VariationalAndIterative.lean`)**:
  `Papers.arxiv_2202_02272.exists_literal_obs_assim1_counterexample` exhibits a single-model
  system on `Fin 2` with `G () = 1`, positive-definite `Pf () = 1`, `R = 1`, and non-symmetric
  full-rank `H` where `K_lit := P * H * (H * P * Hᵀ + R).covariancePseudoInverse` yields a
  non-symmetric posterior matrix `(1 - K_lit * H) * P`, disagreeing with both
  `mmAnalysisState G Pf R H xf y` and `mmAnalysisCov G Pf R H`.
- **Verified repair**: `kalmanPseudoGain` (`Defs.lean`) uses $\mathbf{P}\mathbf{H}^\top(\mathbf{H}\mathbf{P}\mathbf{H}^\top + \mathbf{R})^\dagger$,
  satisfying the singular PSD gain system (`kalmanPseudoGain_mul_innovCov`, `ComputationAndSync.lean`),
  posterior PSD preservation (`posSemidef_kalmanPseudoCov`, `ComputationAndSync.lean`), and exact
  equivalence between iterative and direct multi-model analysis (`mmIterativeAnalysis_eq_mmAnalysis`,
  `VariationalAndIterative.lean`).

### 2. Reversed factor order in model observation operator (Section 2.1.2, Eq. (15))

- **Source location**: `mmda_arxiv_final.tex:315`, Eq. (15) (`arXiv:2202.02272v1`, Section 2.1.2).
- **Discrepancy**: For an injective mapping $\mathbf{G}_m : \mathbb{R}^{n_{m_r}} \to \mathbb{R}^{n_m}$
  and reference observation operator $\mathbf{H} : \mathbb{R}^{n_{m_r}} \to \mathbb{R}^p$, the text
  states that $\mathbf{H}_m : \mathbb{R}^{n_m} \to \mathbb{R}^p$ is given by
  $$\mathbf{H}_m = \mathbf{G}_m^\dagger \mathbf{H}.$$
  Because $\mathbf{G}_m^\dagger : \mathbb{R}^{n_m} \to \mathbb{R}^{n_{m_r}}$ and
  $\mathbf{H} : \mathbb{R}^{n_{m_r}} \to \mathbb{R}^p$, this product is non-conformable unless
  $n_m = p$ (and when $n_{m_r} \neq n_m$ it maps out of the wrong space). Even on square $2 \times 2$
  matrices ($n_{m_r} = n_m = p = 2$) with invertible $\mathbf{G}_m$, the literal order
  $\mathbf{G}_m^\dagger \mathbf{H}$ fails the consistency condition
  $\mathbf{H}_m \mathbf{G}_m = \mathbf{H}$ and distorts innovations
  $\mathbf{y} - \mathbf{H}_m \mathbf{G}_m \mathbf{x}$ whenever $\mathbf{G}_m$ and $\mathbf{H}$ do
  not commute.
- **Counterexample (`ModelErrorEstimation.lean`)**:
  `Papers.arxiv_2202_02272.exists_literal_model_obs_counterexample` constructs explicit $2 \times 2$
  matrices `G = Matrix.diagonal ![2, 1]` (injective and invertible) and shift matrix `H` on `Fin 2`
  satisfying `(G.pinv * H) * G ≠ H` and
  `innovationVec (G.pinv * H) y (G *ᵥ x) ≠ innovationVec H y x` (where `Matrix.pinv` is the
  Moore–Penrose pseudoinverse from `PaperLib.LinearAlgebra.Matrix.GeneralizedInverse`).
- **Verified repair**: `modelObsOperator G H` (`Defs.lean`) is defined as
  $\mathbf{H}\mathbf{G}^\dagger$ (`H * G.pinv`). In `ModelErrorEstimation.lean`,
  `modelObsOperator_one` confirms $\mathbf{H}_{m_r} = \mathbf{H}$ for $\mathbf{G} = \mathbf{I}$,
  and whenever `Function.Injective G.mulVec`, `modelObsOperator_mul_of_injective` proves
  `modelObsOperator G H * G = H` while `innovationVec_modelObsOperator_of_injective` proves exact
  innovation agreement `innovationVec (modelObsOperator G H) y (G *ᵥ x) = innovationVec H y x`.

### 3. Multivariate non-positivity of optimal fusion weights $\mathbf{A}_\ell \mathbf{G}_\ell$ (Appendix A post-proof remark)

- **Source location**: `mmda_arxiv_final.tex:1027`, remark
  immediately following the proof of Theorem 1 in Appendix A (`arXiv:2202.02272v1`).
- **Discrepancy**: After proving the optimal matrix weight formula in Appendix A, Theorem 1,
  $$\mathbf{A}_\ell = \left(\sum_{\ell'=1}^L \mathbf{G}_{\ell'}^T \mathbf{P}_{\ell'}^{-1} \mathbf{G}_{\ell'}\right)^{-1} \mathbf{G}_\ell^T \mathbf{P}_\ell^{-1},$$
  the remark states: *"Note that the $\mathbf{A}_\ell \mathbf{G}_\ell$ are positive semidefinite matrices."*
  This holds unconditionally in the scalar case ($n = 1$), where $\mathbf{A}_\ell \mathbf{G}_\ell \in [0, 1]$,
  and the multivariate products always sum to $\mathbf{I}$, but in dimension $n \ge 2$ the matrix
  products $\mathbf{A}_\ell \mathbf{G}_\ell = \mathbf{P}_{\mathrm{opt}} (\mathbf{G}_\ell^T \mathbf{P}_\ell^{-1} \mathbf{G}_\ell)$
  are products of two symmetric positive-semidefinite matrices that need not commute: consequently,
  $\mathbf{A}_\ell \mathbf{G}_\ell$ is generically neither symmetric nor positive semidefinite, and
  its quadratic form $\mathbf{v}^T (\mathbf{A}_\ell \mathbf{G}_\ell) \mathbf{v}$ can be strictly
  negative.
- **Counterexample (`MinimumVarianceOptimality.lean`)**:
  `Papers.arxiv_2202_02272.exists_mvlue_weight_mul_not_posSemidef` constructs a genuine 8-point
  probability space with zero-mean pairwise-uncorrelated observation errors realizing two
  $2 \times 2$ positive-definite covariances (`P 0 = diag(1, 1/100)` and `P 1` symmetric positive
  definite with off-diagonal `-3`) and `G = fun _ ↦ 1`, where `mvlueOptimalWeights G P 0 * G 0` is
  non-symmetric, not positive semidefinite, and satisfies
  `![3, 2] ⬝ᵥ ((mvlueOptimalWeights G P 0 * G 0) *ᵥ ![3, 2]) < 0`.
- **Verified repairs (`MinimumVarianceOptimality.lean`)**:
  - *Similarity symmetrization*: `sqrt_inv_mul_mvlueOptimalWeights_mul_sqrt_eq` and
    `posSemidef_symmetrized_mvlueWeight` prove that the conjugate matrices
    $\mathbf{P}_{\mathrm{opt}}^{-1/2} (\mathbf{A}_\ell \mathbf{G}_\ell) \mathbf{P}_{\mathrm{opt}}^{1/2} = \mathbf{P}_{\mathrm{opt}}^{1/2} (\mathbf{G}_\ell^T \mathbf{P}_\ell^{-1} \mathbf{G}_\ell) \mathbf{P}_{\mathrm{opt}}^{1/2}$
    are symmetric positive semidefinite for all $\ell$, satisfy
    $\sum_\ell \mathbf{S}_\ell = \mathbf{I}$, and obey $\mathbf{I} - \mathbf{S}_\ell \succeq 0$
    (`posSemidef_one_sub_symmetrized_mvlueWeight`).
  - *Precision-weighted positivity*: `posSemidef_mvluePrecision_mul_mvlueOptimalWeights_mul` proves
    that $\mathbf{P}_{\mathrm{opt}}^{-1}(\mathbf{A}_\ell \mathbf{G}_\ell) = \mathbf{G}_\ell^T \mathbf{P}_\ell^{-1} \mathbf{G}_\ell$
    is symmetric positive semidefinite (i.e. $\mathbf{A}_\ell \mathbf{G}_\ell$ is self-adjoint and
    nonnegative in the $\mathbf{P}_{\mathrm{opt}}^{-1}$-weighted inner product).
  - *Sharp iff characterization and scalar case*: `posSemidef_mvlueOptimalWeights_mul_iff_commute`
    shows that $(\mathbf{A}_\ell \mathbf{G}_\ell).\mathrm{PosSemidef}$ holds if and only if
    $\mathbf{P}_{\mathrm{opt}}$ commutes with $\mathbf{G}_\ell^T \mathbf{P}_\ell^{-1} \mathbf{G}_\ell$,
    while `posSemidef_mvlueOptimalWeights_mul_of_unique` recovers unconditional positive
    semidefiniteness in the scalar case (`[Unique ι]`).
