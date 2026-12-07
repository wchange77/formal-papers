# Dynamically Iterated Filters (`arXiv:2404.15359v1`)

Lean 4 formalization of *Dynamically Iterated Filters: A unified framework for improved iterated
filtering via smoothing* (`arXiv:2404.15359v1`).

## Formalization Notes

All entries below document mathematical discrepancies verified in the compiled LaTeX source of
Anton Kullberg, Martin A. Skoglund, Isaac Skog, and Gustaf Hendeby, *Dynamically Iterated Filters:
A unified framework for improved iterated filtering via smoothing* (`arXiv:2404.15359v1`,
2024-04-17). Each entry provides a compiling Lean counterexample on genuine domain objects
satisfying the paper's assumptions alongside the amended statement proved under standard Lean
axioms.

### 1. Appendix B: Transition Error Covariance Typo (`lossequivalence.tex`, line 21)

- **Source location**: `sections/lossequivalence.tex`, line 21 (`arXiv:2404.15359v1`).
- **Note**: The effective transition noise covariance is printed as
  $\tilde{\mathbf{Q}} \triangleq \mathbf{Q} + \boldsymbol{\Omega}_{\mathbf{h}}$ instead of
  $\mathbf{Q} + \boldsymbol{\Omega}_{\mathbf{f}}$, even though line 109 of `lossequivalence.tex`
  and Algorithm 1 (`sections/kalmansmoother.tex`, line 28) both use
  $\mathbf{Q} + \boldsymbol{\Omega}_{\mathbf{f}}$. Because $\boldsymbol{\Omega}_{\mathbf{h}}$
  belongs to the observation covariance space $\mathbb{R}^{n_y \times n_y}$ whereas $\mathbf{Q}$
  acts on the state space $\mathbb{R}^{n_x \times n_x}$, substituting $\boldsymbol{\Omega}_{\mathbf{h}}$
  is dimensionally mismatched in general and produces an incorrect smoothing gain whenever
  $\boldsymbol{\Omega}_{\mathbf{h}} \neq \boldsymbol{\Omega}_{\mathbf{f}}$.
- **Counterexample**: `Papers.arxiv_2404_15359.exists_lossequivalence_omega_mismatch` in
  `Papers/arxiv_2404_15359/LossEquivalence.lean` (exhibiting $1 \times 1$ positive-definite
  $\mathbf{Q} = \mathbf{P}_0 = 1$, $\mathbf{F} = 1$, and positive-semidefinite
  $\boldsymbol{\Omega}_{\mathbf{f}} = 1, \boldsymbol{\Omega}_{\mathbf{h}} = 2$ with distinct
  smoothing gains).
- **Formalization**: Define $\tilde{\mathbf{Q}} = \mathbf{Q} + \boldsymbol{\Omega}_{\mathbf{f}}$, proved
  in `Papers.arxiv_2404_15359.rtsSmoothingGain_eq_inv_jointPrecision_mul`.

### 2. Appendix B: Intermediate Inversion of Potentially Singular $\mathbf{F}^\top \tilde{\mathbf{Q}}^{-1} \mathbf{F}$ (`lossequivalence.tex`, lines 74–97)

- **Source location**: `sections/lossequivalence.tex`, lines 74–97 ( through
  , `arXiv:2404.15359v1`).
- **Note**: In simplifying the observation term $\mathbf{A} + \mathbf{D}$ from
  , the intermediate display factors out
  $\boldsymbol{\Lambda} \mathbf{F}^\top \tilde{\mathbf{Q}}^{-1} \mathbf{F}$ and writes
  $(\boldsymbol{\Lambda} \mathbf{F}^\top \tilde{\mathbf{Q}}^{-1} \mathbf{F})^{-1}$ and
  $(\mathbf{F}^\top \tilde{\mathbf{Q}}^{-1} \mathbf{F})^{-1}$. Whenever the transition Jacobian
  $\mathbf{F}$ is singular (as occurs, for example, for the Section V-A dynamics at $x = 0$),
  $\mathbf{F}^\top \tilde{\mathbf{Q}}^{-1} \mathbf{F}$ is non-invertible, so the intermediate step
  is undefined. Nevertheless, the final cancellation identity  holds
  unconditionally without any invertibility assumption on $\mathbf{F}$, by factoring
  $\boldsymbol{\Lambda} \boldsymbol{\Lambda}^{-1} \boldsymbol{\Gamma} = \boldsymbol{\Gamma}$.
- **Witness**: `Papers.arxiv_2404_15359.exists_appendixB_cancellation_singular_transition` in
  `Papers/arxiv_2404_15359/MatrixIdentities.lean` (constructing invertible $\boldsymbol{\Gamma},
  \boldsymbol{\Lambda}, \tilde{\mathbf{Q}}, \tilde{\mathbf{R}}$ satisfying
  $\boldsymbol{\Lambda}^{-1} = \boldsymbol{\Gamma}^{-1} + \mathbf{F}^\top \tilde{\mathbf{Q}}^{-1} \mathbf{F}$
  with non-invertible $\mathbf{F}^\top \tilde{\mathbf{Q}}^{-1} \mathbf{F}$).
- **Formalization**: Direct factorization without inverting $\mathbf{F}^\top \tilde{\mathbf{Q}}^{-1} \mathbf{F}$,
  proved unconditionally in `Papers.arxiv_2404_15359.appendixB_cancellation_unconditional`
  and `Papers.arxiv_2404_15359.combinedSteps_with_remainder`.

### 3. Algorithm 2: Inverted Backtracking Loop Condition (`damped_algorithm.tex`, line 14)

- **Source location**: `sections/damped_algorithm.tex`, Algorithm 2,
  line 14 (`arXiv:2404.15359v1`).
- **Note**: The line-search loop condition is printed as
  `while` $\mathcal{L}(\mathbf{x}^i + \alpha \mathbf{p}^i) \leq \mathcal{L}(\mathbf{x}^i)$
  `do` $\alpha \leftarrow \alpha / \eta$. Backtracking is intended to reduce $\alpha$ only when
  sufficient decrease fails (i.e., while $\mathcal{L}(\mathbf{x}^i + \alpha \mathbf{p}^i) >
  \mathcal{L}(\mathbf{x}^i)$); with $\leq$, every step size $\alpha_k = \eta^{-k}$ along a strict
  descent step triggers another iteration, so the loop fails to terminate.
- **Counterexample**: `Papers.arxiv_2404_15359.exists_damped_alg_while_leq_nonterminating` in
  `Papers/arxiv_2404_15359/DampedDIF.lean` (exhibiting a 1D linear-Gaussian model with
  $P_0 = Q = R = 1, x_0 = 0, y = 2$ where the Gauss–Newton step strictly decreases
  `twoStepJointLoss` for every $\alpha = \eta^{-k}$ with $\eta > 1$ and $k \in \mathbb{N}$).
- **Formalization**: Reverse the `while` test to `>` (`backtrackStep`), proved to terminate with strict
  loss decrease in `Papers.arxiv_2404_15359.backtrackStep_le`,
  `Papers.arxiv_2404_15359.dampedDIFInnerStep_loss_le`, and
  `Papers.arxiv_2404_15359.exists_backtrack_pow_armijo_twoStepLoss`.

### 4. Algorithm 2: Returning Frozen Covariances Instead of Updated Covariances (`damped_algorithm.tex`, line 25)

- **Source location**: `sections/damped_algorithm.tex`, Algorithm 2,
  lines 23–25 (`arXiv:2404.15359v1`).
- **Note**: Line 23 assigns $\bar{\mathbf{P}}_{k-1}, \bar{\mathbf{P}}_k \leftarrow
  \mathbf{P}^0_{k-1|k}, \mathbf{P}^0_{k|k}$, line 24 computes the updated covariances
  $\mathbf{P}^i_{k-1|k}, \mathbf{P}^i_{k|k}$ via Algorithm 1, and line 25 returns
  $\bar{\mathbf{x}}_{k-1}, \bar{\mathbf{P}}_{k-1}, \bar{\mathbf{x}}_k, \bar{\mathbf{P}}_k$,
  discarding the updated covariances $\mathbf{P}^i_{k-1|k}, \mathbf{P}^i_{k|k}$ just computed on
  line 24 (and preventing the outer damped DIPLF loop described in `damped.tex`, lines 41–48,
  from propagating updated covariances).
- **Counterexample**: `Papers.arxiv_2404_15359.exists_damped_alg_frozen_cov_ne_updated_cov` in
  `Papers/arxiv_2404_15359/DampedDIF.lean` (on the Section III-C 1D cubic transition model
  `cubicIllustrationF` with linear observation, showing both updated covariances differ strictly
  from the frozen initial covariances after one damped inner step).
- **Formalization**: Return `(xFin.1, covOut.2.1, xFin.2, covOut.2.2.2)` in
  `Papers.arxiv_2404_15359.dampedDIFInnerLoop` and `Papers.arxiv_2404_15359.dampedDIPLF`.

### 5. Section V-C: TDOA Indexing Degeneracy (`examples.tex`, line 175)

- **Source location**: `sections/examples.tex`, Section V-C, line 175
  (`arXiv:2404.15359v1`).
- **Note**: The 4-microphone TDOA observation is printed as
  $e_k^j = r_k^1 - r_k^j + \nu_k^j$ for $j = 1, \dots, 3$. For $j = 1$, $r_k^1 - r_k^1 = 0$, so
  the first measurement channel contains zero dependence on the target position and zero Jacobian
  sensitivity. Consistent with the four microphones and the correlated noise covariance
  $\mathbf{R} = \sigma_1^2 \mathbf{1}\mathbf{1}^\top + \mathrm{diag}(\sigma_2^2, \sigma_3^2, \sigma_4^2)$
  (line 182), the intended differences against the reference microphone $1$ are
  $e_k^j = r_k^1 - r_k^{j+1} + \nu_k^j$ for $j = 1, 2, 3$.
- **Counterexample**: `Papers.arxiv_2404_15359.exists_tdoa_j1_degenerate` in
  `Papers/arxiv_2404_15359/Examples.lean` (proving for every sensor configuration and every
  target position that channel 1 vanishes identically and has a zero Fréchet derivative row).
- **Formalization**: Shift the subtrahend index to $r_k^1 - r_k^{j+1}$ (`tdoaObsPos`, `tdoaStateObs`),
  formalized with exact Fréchet derivative (`hasFDerivAt_tdoaObsPos`), Gaussian noise pushforward
  law (`tdoaNoise_distrib_eq`), covariance positive definiteness (`posDef_tdoaCov`), and closed-form
  Woodbury inverse (`inv_tdoaCov_eq`).

## Source & Attribution

- **Title**: *Dynamically Iterated Filters: A unified framework for improved iterated filtering via
  smoothing* (compiled manuscript `ms.tex`; `SOURCE_LICENSE.txt` records the subtitle as *"... and
  smoothing"*)
- **Author(s)**: Anton Kullberg, Martin A. Skoglund, Isaac Skog, Gustaf Hendeby
- **Copyright**: Copyright © 2024 Anton Kullberg, Martin A. Skoglund, Isaac Skog, Gustaf Hendeby
  (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2404.15359 (`arXiv:2404.15359v1`, submitted 2024-04-17); arXiv
  math.OC (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md`
  files are an AI-generated mathematical formalization adapted from the source preprint. No
  endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, mathematical derivations, algorithm specifications, optimization equivalences,
convergence-step guarantees, example models, separation witnesses, and formalization notes
counterexamples are formalized inside `namespace Papers.arxiv_2404_15359` and verified under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms or open
conjecture hypotheses.

Section V of the preprint also reports empirical Monte Carlo and physical experiment RMSE plots
(Figures 3–5). Simulation experiments themselves are empirical benchmarks outside formal theorem
proving; the underlying mathematical models, global differentiability (including smooth extension
through $\omega = 0$ via `Real.sinc`), noise covariance positive definiteness and pushforward laws,
line-search descent guarantees, formal DIEKF–IEKF separation for the linear-observation target
tracking model, and the compiled TDOA formalization note are all formally proved under standard Lean
axioms.

## Module Overview & Source Correspondence

- Root export module: `Papers/arxiv_2404_15359.lean`

| Module | Paper Section(s) | Key Formalized Contents |
|:--- |:--- |:--- |
| `MatrixIdentities.lean` | Appendix A (`id:woodbury`, `id:kalmangain`), `alg:kalmansmoother` step 3, Appendix B (`lossequivalence.tex`) | Woodbury & Kalman gain identities (commutative-ring and `PosDef` forms), RTS smoothing gain/mean/covariance, two-step joint precision matrix, exact block inverse (`inv_jointTwoStepPrecision_eq_fromBlocks`), normal equations (`jointTwoStepPrecision_mulVec_smooth_filt`), and unconditional Appendix B matrix cancellation with singular-`F` witness. |
| `AnalyticalLinearization.lean` | Section II-B3 (`eq:analyticallinearization`) | Jacobian matrix `analyticalLinearizationMatrix` via `fderiv`, affine offset, first-order Taylor evaluation, `HasFDerivAt` bridge, and exactness on affine maps. |
| `StatisticalLinearization.lean` | Section II-B3 (`eq:statisticallinearization`) | Gaussian moments (`slMean`, `slCrossCov`, `slOutputCov`), statistical linearization parameters (`slMatrix`, `slOffset`, `slErrorCov`), zero-mean/uncorrelated residuals, `slErrorCov_eq_residual_cov`, positive semidefiniteness, weighted/unweighted MSE decompositions, unique MSE optimality, and affine exactness. |
| `StatisticalLinearizationKL.lean` | Section III-B (`dyniter.tex` lines 75–92) | Expected KL divergence optimality (`sl_kl_optimality`) of statistical linearization over all affine Gaussian approximations, plus concrete 2D nonlinear separation witness (`exists_nonlinear_sl_fin_two`). |
| `StateSpaceModel.lean` | Section II-A, II-B1–B2 (`eq:ssm`, `eq:transitiondensity`, `eq:observationdensity`, `eq:smoothingproblem`, `eq:statemarginaltimek`, `eq:chapman`) | Markov transition and observation kernels, Gaussian densities, unnormalized/normalized joint smoothing densities, marginal filtering posterior, and Chapman–Kolmogorov predictive measure. |
| `AffineKalmanSmoother.lean` | `alg:kalmansmoother` (`eq:timeupdate`, `eq:measupdate`, `eq:smoothstep`) | Affine Gaussian time-update pushforward law (`affine_timeUpdate_law`), regular conditional measurement-update distribution (`affine_measUpdate_condDistrib`), and two-step RTS joint posterior (`affine_twoStep_rts_condDistrib`). |
| `DynamicallyIteratedFilter.lean` | Section III (`eq:jointdecomposition`, `eq:fulloss`, `alg:dyniterfilter`, `alg:dif`, `alg:singlestepdif`, `fig:illustrativeexample`, line 154) | Augmented auxiliary kernel/joint measure, exact KL divergence decomposition (`klDiv_difAuxProductJoint_eq_add_lintegral`, `toReal_klDiv_difAuxProductJoint_eq`), noise concentration as `α → 0⁺`, decoupled surrogate KL optimality (`difAuxSurrogateLoss_sl_optimal`), `difSingleStep` conditional posterior equivalence, `difFilter`/`difFrozenCovFilter`/`standardIteratedFilter`, affine fixed points, and 1D cubic DIEKF vs. IEKF separation (`exists_cubic_diekf_ne_iekf`). |
| `LossEquivalence.lean` | Appendix B (`lossequivalence.tex`), Section IV-A (`prop:loss`, `eq:lossfunction`, `eq:lossfunction_omega`) | Joint-precision smoothing gain, remainder-tracked combined smoothing step (`combinedSteps_with_remainder`), affine exactness, Taylor small-`o` justification, `weightedNormSq`, `twoStepLoss`/`twoStepJointLoss`, `whitenedResidual` norm identity, and Appendix B `Qtilde` covariance formalization note witness. |
| `GaussNewtonDamped.lean` | Section IV-B (`eq:gnstep`, `damped.tex` lines 52–101) | Block residual Jacobian `whitenedResidualJacobian`, exact Fréchet derivative, normal-matrix identity `Jᵀ J = jointTwoStepPrecision`, gradient `hasFDerivAt_twoStepJointLoss`, equivalence `analytical_add_gnStep_eq_difSingleStep`, strict descent, strong Wolfe existence (`exists_armijo_twoStepLoss`), and finite geometric backtracking termination (`exists_backtrack_pow_armijo_twoStepLoss`). |
| `DampedDIF.lean` | Section IV & Algorithm 2 (`alg:dampeddif`, `damped.tex` lines 41–48) | Repaired backtracking `backtrackStep`, `dampedDIFInnerStep`, `dampedDIFInnerLoop`, doubly iterated `dampedDIPLF`, loss monotonicity, covariance `PosDef` preservation, affine fixed-point invariance, and Algorithm 2 formalization notes counterexamples. |
| `Examples.lean` | Section V (`examples.tex`) | V-A 1D nonlinear model (`artificialDyn`, `artificialObs`, derivatives, Armijo/Wolfe descent); V-B 5D coordinated-turn model (`ctMatrix`/`ctTransition` via `Real.sinc`, `Differentiable ℝ Real.sinc`, `differentiable_ctTransition`, `posDef_ctProcessNoiseCov`, IEKF stagnation, linear-observation DIEKF separation `exists_ct_diekf_ne_iekf`); V-C 4-microphone TDOA model (`tdoaObsPos`, derivative away from sensors, `tdoaCov` Gaussian pushforward, `posDef_tdoaCov`, Woodbury inverse, and `j = 1` formalization note witness). |
