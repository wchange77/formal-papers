# An Insightful Approach to Bearings-Only Tracking in Log-Polar Coordinates (`arXiv:2406.19599v1`)

Lean 4 formalization of the mathematical theory, exact post-manoeuvre moment derivations, manoeuvre
splitting kinematics, modified unscented Kalman filter (`CFE-UKF`), non-Gaussianity moment
monitoring metrics, and log-range variance initialisation analysis from `arXiv:2406.19599v1`.

## Formalization Notes

The notes below record four statement and typographical discrepancies observed while formalizing the
compiled LaTeX source `templateArxiv.tex` of Athena Helena
Xiourouppa, Dmitry Mikhin, Melissa Humphries, and John Maclean, *An insightful approach to
bearings-only tracking in log-polar coordinates* (`arXiv:2406.19599v1`, DOI
`10.1109/TAES.2025.3547317`). Each item below cites the compiled location in `arXiv:2406.19599v1`,
explains the discrepancy under the paper's standing assumption of a four-dimensional Gaussian prior
with positive-definite covariance matrix, and points to both the compiling counterexample and the
amended theorem proved under standard Lean axioms in `namespace Papers.arxiv_2406_19599`.

---

### 1. Conditional Gaussian Parameters in Proposition 2

- **Source location**: Section 3.1, Proposition 2 (`\label{prop:dist}`, item `(1)(ii)`
  `\label{mpc.n}` and item `(2)(ii)`, `templateArxiv.tex` lines 350–400) and Appendix A.1
  (`\label{app:vis_man}`, Subsection 1, `templateArxiv.tex` lines 1093–1160).
- **Note**:
  1. *Perturbation sign in LPC item `(2)(ii)`*: Under the forward instant-turn transition
     `\label{eq:MPCTransitionExpanded}` (`templateArxiv.tex` lines 318–326), the post-manoeuvre
     rates satisfy $\dot\beta^+ = \dot\beta - f_1(\beta, \rho)$ and
     $\dot\rho^+ = \dot\rho - f_2(\beta, \rho)$ (consistent with MPC item `(1)(ii)`, which writes
     $\mu_{\dot\beta} - c_1 \mu_s$ and $\mu_{\dot\rho} - c_2 \mu_s$). In LPC item `(2)(ii)`
     (`templateArxiv.tex` lines 389–395), however, the conditional mean vector is printed with plus
     signs as $(\mu_{\dot\beta} + f_1(\beta, \rho),\, \mu_{\dot\rho} + f_2(\beta, \rho))^\top$
     instead of $(\mu_{\dot\beta} - f_1(\beta, \rho),\, \mu_{\dot\rho} - f_2(\beta, \rho))^\top$.
  2. *Cross-covariance conditioning terms in items `(1)(ii)` and `(2)(ii)`*: Proposition 2 states
     for general Gaussian priors $\bm{x} \sim \mathcal{N}(\bm{\mu}, \Sigma)$ with invertible
     covariance $\Sigma$ (`templateArxiv.tex` line 341) that conditioning on $\beta$ in MPC yields
     conditional covariance $\mathbf{P}\Sigma_{-\beta}\mathbf{P}^\top$ with unconditioned sub-mean
     $(\mu_{\dot\beta} - c_1 \mu_s,\, \mu_{\dot\rho} - c_2 \mu_s,\, \mu_s)^\top$, and that
     conditioning on $(\beta, \rho)$ in LPC yields conditional covariance $\Sigma_{-\beta\rho}$
     with unconditioned prior rate means $(\mu_{\dot\beta}, \mu_{\dot\rho})^\top$ shifted by
     $-f_1, -f_2$, where $\Sigma_{-\beta}$ and $\Sigma_{-\beta\rho}$ are the principal submatrices
     obtained simply by deleting the conditioned rows and columns. In Appendix A.1
     (`templateArxiv.tex` lines 1106–1122), substituting fixed $\beta$ into the quadratic form
     replaces $\Sigma^{-1}$ by $\Sigma_{-\beta}^{-1}$, which holds when $\Sigma$ has zero
     cross-covariance between the conditioned coordinate(s) and the remaining coordinates (as in
     the diagonal priors of Appendix A.2, `templateArxiv.tex` line 1163), whereas for a general
     positive-definite prior covariance $\Sigma$ with nonzero off-diagonal cross-covariances,
     Gaussian conditioning shifts the conditional mean by $\Sigma_{12}\Sigma_{22}^{-1}(z - \mu_2)$
     and reduces the conditional covariance to the Schur complement
     $\Sigma_{11} - \Sigma_{12}\Sigma_{22}^{-1}\Sigma_{21}$.
- **Counterexamples in Lean** (`Papers/arxiv_2406_19599/ConditionalGaussian.lean`):
  - `condDistrib_postManoeuvre_lpc_printed_sign_ne`: on the diagonal positive-definite prior
    $\bm{\mu} = 0$, $\Sigma = I_4$ with $(\Delta v_x, \Delta v_y) = (1, 0)$, the regular
    conditional distribution of $(\dot\beta^+, \dot\rho^+)$ given $(\beta^+, \rho^+)$ does not
    almost-everywhere equal the kernel with $+f_1, +f_2$.
  - `condDistrib_postManoeuvre_mpc_subcov_ne_of_correlated` and
    `condDistrib_postManoeuvre_lpc_subcov_ne_of_correlated`: on $\bm{\mu} = 0$ with positive-definite
    prior covariance $\Sigma$ having $\Sigma_{01} = \Sigma_{10} = 1/2$ and unit diagonal entries,
    the post-manoeuvre regular conditional distributions in MPC and LPC do not almost-everywhere
    equal the unconditioned-submatrix formulas using $\Sigma_{-\beta}$ (`mpcSubCov`) and
    $\Sigma_{-\beta\rho}$ (`lpcSubCov`).
- **Amended statements in Lean** (`Papers/arxiv_2406_19599/ConditionalGaussian.lean`):
  - `condDistrib_postManoeuvre_map_mpc` and `condDistrib_postManoeuvre_map_lpc` (together with
    `condDistrib_postManoeuvre_mpc` and `condDistrib_postManoeuvre_lpc`) prove the exact
    Schur-complement conditional Gaussian kernels via `EuclideanSpace.gaussianCondMean` and
    `Matrix.gaussianCondCov`, with `-f₁` and `-f₂` in LPC.
  - `condDistrib_postManoeuvre_map_mpc_of_uncorrelated` and
    `condDistrib_postManoeuvre_map_lpc_of_uncorrelated` recover the principal-submatrix formulas
    when the cross-covariances between the conditioned coordinate(s) and remaining coordinates
    vanish.

---

### 2. Index Typo in Second Raw Moment Formula (Theorem 2)

- **Source location**: Section 3.2, Theorem 2 (`\label{thm:SecondMoment}`,
  Eq. `\label{eq:GeneralXiiXij}`, `templateArxiv.tex` lines 567–580, specifically line 574).
- **Note**: Expanding the product of
  $x_j^+ = x_j + a_j \frac{\sin\beta}{r} + b_j \frac{\cos\beta}{r}$ and
  $x_k^+ = x_k + a_k \frac{\sin\beta}{r} + b_k \frac{\cos\beta}{r}$ produces the cross term
  $b_j \mathbb{E}[x_k \frac{\cos\beta}{r}]$. On line 574 of `templateArxiv.tex`, the fifth term on
  the right-hand side of Eq. `\label{eq:GeneralXiiXij}` is printed with $x_j$ instead of $x_k$:
  $+ b_j \mathbb{E}[x_j \frac{\cos\beta}{r}]$. (When $k = j$, as in Corollary 2
  `\label{cor:SecondMomentEqualKJ}`, the two indices coincide and Eq. `\label{eq:GeneralXiiSquared}`
  is unaffected.)
- **Counterexample in Lean** (`Papers/arxiv_2406_19599/PostManoeuvreMoments.lean`):
  - `secondMoment_printed_eq_ne`: for $\bm{\mu} = (0, 1, 0, 0)^\top$, positive-definite covariance
    $\Sigma = I_4$, $(\Delta v_x, \Delta v_y) = (1, 0)$, and $(j, k) = (1, 0)$, the true post-turn
    second raw moment $\mathbb{E}[x_1^+ x_0^+]$ equals $0$, whereas the printed expression with
    $b_1 \mathbb{E}[x_1 \frac{\cos\beta}{r}]$ evaluates to $-1$.
- **Amended statements in Lean** (`Papers/arxiv_2406_19599/PostManoeuvreMoments.lean`):
  - `integral_lpcTurnMap_mul`, `postManoeuvreSecondMoment`, and `integral_lpcTurnMap_mul_eq` prove
    the exact identity with $+ b_j \mathbb{E}[x_k e^{-\rho} \cos\beta]$, from which
    `covMatrix_postManoeuvre_lpc` derives the exact post-manoeuvre covariance matrix
    `postManoeuvreCov`.

---

### 3. Multi-Index Selection Condition in Lemma 2

- **Source location**: Section 3.3, Lemma 2 (`\label{lem:NthPartialDerivative}`,
  Eq. `\label{eq:ExpectedStateExp}`, `templateArxiv.tex` lines 688–709, specifically lines
  690–703).
- **Note**: Lemma 2 conditions on $\sum_{k=0}^3 p_k + m = N$ with $p_j \ge 0$, $m \ge 0$,
  and states on line 702 that an index $k$ is selected such that $p_k > 1$, asserting that this is
  always possible for $N \ge 1$. Two issues arise for $N \ge 1$:
  1. When $\sum_{k=0}^3 p_k \ge 1$ but every coordinate satisfies $p_k \in \{0, 1\}$ (for instance
     $N = 1$, $m = 0$, $p = (1, 0, 0, 0)$), no index $k$ satisfies $p_k > 1$, even though the text's
     convention on lines 705–708 explicitly notes that $p_k = 1$ eliminates the $(p_k - 1)\sigma_{kk}$
     term in Eq. `\label{eq:ExpectedStateExp:2}`.
  2. Because $N = \sum_{k=0}^3 p_k + m$ includes the range-exponent parameter $m$, one can have
     $N \ge 1$ with $p = (0, 0, 0, 0)$ and $m \ge 1$; in that case $\prod_{k=0}^3 x_k^{p_k} = 1$,
     no index satisfies $p_k \ge 1$, and the recurrence right-hand side is not equal to
     $\mathbb{E}[e^{\bm{h}^\top \bm{x}}]$ (which is instead given directly by Corollary 1 /
     Proposition 3 without differentiating with respect to $h_k$).
- **Counterexample in Lean** (`Papers/arxiv_2406_19599/GaussianPartialDeriv.lean`):
  - `nthPartialDerivative_printed_ne`: on $\bm{\mu} = 0$ and positive-definite covariance
    $\Sigma = I_4$, exhibits both (i) $p_1 = (1, 0, 0, 0)$, $m_1 = 0$ ($\sum p_1 + m_1 = 1$, where
    no $k$ satisfies $p_{1,k} > 1$) and (ii) $p_0 = (0, 0, 0, 0)$, $m_0 = 1$ ($\sum p_0 + m_0 = 1$)
    at $\bm{h} = (0, 0, 0, -1)$, where the left-hand side of Eq. `\label{eq:ExpectedStateExp}`
    equals $e^{1/2} \ne 0$ while the recurrence right-hand side for $k = 0$ evaluates to $0$.
- **Amended statements in Lean** (`Papers/arxiv_2406_19599/GaussianPartialDeriv.lean`):
  - `multiPartialDeriv_ggmgf_rec` and `integral_cexp_mul_prod_pow_rec` prove the recurrence under
    the sharp hypothesis $1 \le p_k$ (which holds for some $k$ if and only if the multi-index $p$
    is nonzero, while the $p = 0$ base case is evaluated directly by `generalisedGaussianMGF` and
    `integral_exp_mul_cexp_multivariateGaussian`).

---

### 4. Third Raw Bearing-Rate Moment Display in Appendix B

- **Source location**: Appendix B (`\label{app:ExampleMoment}`,
  Eq. `\label{eq:ThirdRawBearingRate}`, `templateArxiv.tex` lines 1193–1254).
- **Note**: Appendix B presents the third raw moment of the post-manoeuvre bearing rate in
  LPC ($\mathbb{E}[(x_1^+)^3]$, where $x_1^+ = x_1 + \Delta v_1 e^{-\rho}\sin\beta - \Delta v_0
  e^{-\rho}\cos\beta$). Two discrepancies appear in Eq. `\label{eq:ThirdRawBearingRate}`:
  1. On line 1208 (noted on lines 1197–1198 as manually typeset on the left-hand side), the
     left-hand side is written as the pre-manoeuvre moment $\mathbb{E}[x_1^3]$ rather than the
     post-manoeuvre moment $\mathbb{E}[(x_1^+)^3]$.
  2. On lines 1239–1252, the coefficients of $-3\,\Delta v_0$ and $+3\,\Delta v_1$ (corresponding
     to $E_{(0,2,0,0),1,1}^{(c)} = \mathbb{E}[x_1^2 e^{-\rho}\cos\beta]$ and
     $E_{(0,2,0,0),1,1}^{(s)} = \mathbb{E}[x_1^2 e^{-\rho}\sin\beta]$) are printed as
     $\sigma_{11} C_{1,1} + ((\mu_1 - \sigma_{31}) C_{1,1} - \sigma_{10} S_{1,1})(\mu_1 + \sigma_{10} + \sigma_{31})$
     and
     $\sigma_{11} S_{1,1} + (\sigma_{10} C_{1,1} + (\mu_1 - \sigma_{31}) S_{1,1})(\mu_1 - \sigma_{10} + \sigma_{31})$,
     where $C_{1,1} = \mathbb{E}[e^{-\rho}\cos\beta]$ and $S_{1,1} = \mathbb{E}[e^{-\rho}\sin\beta]$.
     By Proposition 3 and Lemma 2 at $\bm{h} = (i, 0, 0, -1)$, the complex shift in Coordinate 1 is
     $\mu_1 + (\Sigma \bm{h})_1 = (\mu_1 - \sigma_{31}) + i\sigma_{10}$, whose square has real and
     imaginary parts $(\mu_1 - \sigma_{31})^2 - \sigma_{10}^2$ and $2(\mu_1 - \sigma_{31})\sigma_{10}$,
     giving the exact moments
     $E_{(0,2,0,0),1,1}^{(c)} = ((\mu_1 - \sigma_{31})^2 - \sigma_{10}^2 + \sigma_{11}) C_{1,1} - 2(\mu_1 - \sigma_{31})\sigma_{10} S_{1,1}$
     and
     $E_{(0,2,0,0),1,1}^{(s)} = ((\mu_1 - \sigma_{31})^2 - \sigma_{10}^2 + \sigma_{11}) S_{1,1} + 2(\mu_1 - \sigma_{31})\sigma_{10} C_{1,1}$.
     The printed expressions differ from the exact moments whenever $\sigma_{10} \ne 0$ or
     $\sigma_{31} \ne 0$.
- **Counterexample in Lean** (`Papers/arxiv_2406_19599/ThirdBearingRate.lean`):
  - `thirdRawBearingRate_printed_ne`: on $\bm{\mu} = 0$, positive-definite covariance $\Sigma$ with
    $\Sigma_{01} = \Sigma_{10} = 1/2$ and unit diagonal entries, and
    $(\Delta v_0, \Delta v_1) = (1, 0)$, the true post-manoeuvre third moment
    $\mathbb{E}[(x_1^+)^3]$ equals $-\frac{3}{4} e^4 - \frac{5}{2}$, whereas the printed right-hand
    side (`thirdRawBearingRatePrinted`) evaluates to $-\frac{3}{4} e^4 - \frac{13}{4}$ and the
    printed left-hand side $\mathbb{E}[x_1^3]$ equals $0$.
- **Amended statements in Lean** (`Papers/arxiv_2406_19599/ThirdBearingRate.lean`):
  - `integral_lpcTurnMap_one_pow_three` proves $\mathbb{E}[(x_1^+)^3] = \text{thirdRawBearingRateExact}$,
    and `thirdRawBearingRatePrinted_eq_exact_of_uncorrelated` shows that the printed right-hand
    side agrees with the exact formula when $\sigma_{10} = 0$ and $\sigma_{31} = 0$.

## Source & Attribution

- **Title**: *An insightful approach to bearings-only tracking in log-polar coordinates*
- **Author(s)**: Athena Helena Xiourouppa, Dmitry Mikhin, Melissa Humphries, John Maclean
- **Copyright**: Copyright © 2024 Athena Helena Xiourouppa, Dmitry Mikhin, Melissa Humphries, John Maclean (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.19599 (`arXiv:2406.19599v1`); DOI: https://doi.org/10.1109/TAES.2025.3547317; arXiv physics.data-an (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Namespace**: All declarations reside in `namespace Papers.arxiv_2406_19599`.
- **Formalized mathematical content**: All definitions, coordinate transformations, differential
  systems, propositions, lemmas, theorems, corollaries, Appendix A.1 density/conditioning proofs,
  Appendix B third-moment formula, Section 4.1 three-step manoeuvre splitting and `CFE-UKF`
  algorithmic recursion, Section 4.2 third- and fourth-central-moment Gaussianity metrics, and
  Section 4.3 log-normal range variance initialisation analysis from
  `templateArxiv.tex` (`arXiv:2406.19599v1`).
- **Simulation and external-software boundary**: Numerical Monte Carlo sample scatter plots
  (Figures 1–2 and Table 1 in Appendix A.2), simulated tracking trajectory and error curves
  (Figures 4–6 in Section 4), and the external Python/SageMath code generator (`seaweed`) cited in
  Section 3.3 and Appendix B are empirical or software artifacts rather than mathematical claims;
  all analytical equations underlying them (including Eq. `(33)` in Appendix B) are formalized in
  Lean.

## Canonical Shared Carriers

The formalization builds directly on upstream `Mathlib`, `TauCeti`, and `PaperLib` carriers:

- **Euclidean state and planar spaces**: `EuclideanSpace ℝ (Fin 4)` for MPC `(β, β̇, ρ̇, s)` and
  LPC `(β, β̇, ρ̇, ρ)` target states, and `EuclideanSpace ℝ (Fin 2)` for planar positions,
  velocities, and accelerated displacements (`Mathlib.Analysis.InnerProductSpace.PiL2`).
- **Covariance matrices and spectral square roots**: `Matrix (Fin 4) (Fin 4) ℝ`, `Matrix.PosDef`,
  `Matrix.PosSemidef`, and `CFC.sqrt` (`Mathlib.LinearAlgebra.Matrix.PosDef`).
- **Multivariate Gaussian laws, densities, moments, and conditioning**:
  `ProbabilityTheory.multivariateGaussian` (`Mathlib.Probability.Distributions.Gaussian.Multivariate`),
  `TauCeti.Probability.multivariateGaussianPDF` / `multivariateGaussianPDFReal`
  (`TauCeti.Probability.Distributions.Gaussian.Density`),
  `EuclideanSpace.gaussianCondMean`, `Matrix.gaussianCondCov`, and
  `TauCeti.Probability.condDistrib_multivariateGaussian`
  (`TauCeti.Probability.Distributions.Gaussian.Conditional.Basic`),
  `TauCeti.covMatrix` (`TauCeti.Probability.Moments.Covariance`), log-normal pushforward laws and
  moments (`TauCeti.Probability.logNormalMeasure`,
  `TauCeti.Probability.Distributions.LogNormal.Basic`), and Isserlis / fourth central Gaussian
  moment identities (`TauCeti.Probability.Distributions.Gaussian.MixedMoments`).
- **Tensor Frobenius norm, unscented filter, and linear Kalman update**: `Matrix.frobeniusNorm`
  (`PaperLib.LinearAlgebra.TensorProduct.OuterProduct`),
  `ProbabilityTheory.kalmanInnovCov`, `ProbabilityTheory.kalmanFilterGain`,
  `ProbabilityTheory.kalmanMeasUpdateCov` (`PaperLib.Probability.Filtering.KalmanRecursion`),
  and `Matrix.IsLeftSqrt`, `ProbabilityTheory.SigmaPointIdx`, `ProbabilityTheory.ukfWeight`,
  `ProbabilityTheory.ukfSigmaPoint`, `ProbabilityTheory.weightedVecMean`,
  `ProbabilityTheory.weightedSampleCov`, `ProbabilityTheory.ukfForecastPts`,
  `ProbabilityTheory.ukfObsPts`, `ProbabilityTheory.ukfPredCov`,
  `ProbabilityTheory.ukfAnalysisState`, `ProbabilityTheory.ukfAnalysisCov`, together with the
  single-pass and redrawn affine Kalman bridges (`PaperLib.Probability.MarkovProcess.UnscentedFilter`).

## Module Map

Umbrella module: `Papers/arxiv_2406_19599.lean`.

| Module | Source sections & labels | Highlights |
|:--- |:--- |:--- |
| `Kinematics.lean` | Section 2 (`\label{sec:Prelims}`, Eqs. `(1)`–`(7)`) | Bearing orthonormal frame (`bearingUnit`, `bearingOrtho`), Cartesian relative kinematics (`cartesian_kinematic_mpcManoeuvreStep`), MPC/LPC bijections (`mpcToLpc`, `lpcToMpc`), straight-line LPC ODE (`lpcStraightODE`, `hasDerivAt_lpcStraightStep`), range non-observability (Eq. `(1)`), `s = exp(-ρ)` substitution (Eq. `(7)`), general manoeuvring transitions, and instant turn specializations (`mpcManoeuvreStep_instant`, `lpcManoeuvreStep_instant`). |
| `PostManoeuvreLaw.lean` | Section 3.1 (`\label{sec:NotGaussian}`, Prop. 1 `\label{prop:prelim_dist}`, Prop. 2(1)(i)/(2)(i) `\label{prop:dist}`) & Appendix A.1 | Instant turn diffeomorphisms (`lpcTurnMap`, `mpcTurnMap`, `turnCoeffA`, `turnCoeffB`), observation-marginal invariance, negative-`s` reflection symmetry, unit inverse Jacobian determinants (`det_lpcTurnInvJacobian`, `det_mpcTurnInvJacobian`), Lebesgue measure preservation, post-manoeuvre densities (`postManoeuvre_gaussian_lpc`, `postManoeuvre_gaussian_mpc`), and non-Gaussianity (`not_isGaussian_postManoeuvre_lpc`, `not_isGaussian_postManoeuvre_mpc`). |
| `ConditionalGaussian.lean` | Section 3.1 Prop. 2(1)(ii)/(2)(ii) & Appendix A.1 | Regular conditional Gaussian laws of `(β̇⁺, ρ̇⁺, s⁺)` given `β⁺` in MPC and `(β̇⁺, ρ̇⁺)` given `(β⁺, ρ⁺)` in LPC (`condDistrib_postManoeuvre_map_mpc`, `condDistrib_postManoeuvre_map_lpc`), uncorrelated specializations, and positive-definite counterexamples. |
| `GaussianMGF.lean` | Section 3.2 Prop. 3, Cor. 1, Section 3.3 Lemma 1 | Complex-argument multivariate Gaussian MGF (`generalisedGaussianMGF`), trigonometric-exponential expectations in LPC, and differentiation under the integral sign. |
| `GaussianPartialDeriv.lean` | Section 3.3 Lemma 2 (`\label{lem:NthPartialDerivative}`, Eqs. `\label{eq:ExpectedStateExp}`) | Multivariate coordinate partial derivatives (`coordDeriv`, `multiPartialDeriv`) of `ggmgf`, tilted polynomial-exponential moment recursion (`integral_cexp_mul_prod_pow_rec` under `1 ≤ p k`), and positive-definite counterexample (`nthPartialDerivative_printed_ne`). |
| `PostManoeuvreMoments.lean` | Section 3.2 (`\label{sec:MeanCovariance}`, Eq. `\label{eq:GeneralPosterior}`, Thm. 1 `\label{thm:PMMean}`, Thm. 2 `\label{thm:SecondMoment}`, Cor. 2 `\label{cor:SecondMomentEqualKJ}`) | Unified post-manoeuvre coordinate formula, exact post-manoeuvre mean (`postManoeuvreMean`, `integral_id_postManoeuvre_lpc`, Cartesian and polar coordinate forms), repaired second raw moments (`integral_lpcTurnMap_mul`, `postManoeuvreSecondMoment`), exact post-manoeuvre covariance (`postManoeuvreCov`, `covMatrix_postManoeuvre_lpc`, `posSemidef_postManoeuvreCov`), and diagonal second moments. |
| `HigherMoments.lean` | Section 3.3 Prop. 4 | Elementary moments `expectedSinMoment` and `expectedCosMoment`, constructive trigonometric power-reduction coefficients, general `N`-th raw moment expansion (`integral_lpcTurnMap_prod_pow_eq_product`, `integral_lpcTurnMap_prod_pow_eq_sum`), and closed-form low-order evaluations. |
| `ThirdBearingRate.lean` | Appendix B (`\label{app:ExampleMoment}`, Eq. `\label{eq:ThirdRawBearingRate}`) | Exact third raw bearing-rate moment (`integral_lpcTurnMap_one_pow_three`, `thirdRawBearingRateExact`), positive-definite counterexample (`thirdRawBearingRate_printed_ne`), and coincidence with the printed RHS on uncorrelated priors. |
| `ModifiedUKF.lean` | Section 4.1 (`\label{sec:ModifiedUKF}`, Fig. 3 `\label{fig:ThreeStepManoeuvre}`, Thm. 3 `\label{thm:SplitManoeuvre}`, Alg. 1 `\label{alg:ModifiedUKF}`) | Three-step manoeuvre splitting (`splitManoeuvreDeltaT3`, `splitManoeuvreSteps`), two-step start/end boundary specializations (`mpcManoeuvreStep_split_turn_at_start`/`_end`, `lpcManoeuvreStep_split_turn_at_start`/`_end`), least-squares projection optimality, exact closed-form turn update (`cfeTurnUpdate`, `posDef_postManoeuvreCov`), and parametric `CFE-UKF` loop (`cfeUkfStep_turn_at_start`/`_end`, `cfeUkfRun_posSemidef`, `cfeUkfRun_posDef`). |
| `ConcreteCfeUkf.lean` | Section 4.1 Alg. 1 | Concrete `9`-point Julier–Uhlmann UT (`lpcSigmaPoints`, `utWeight`, `lpcUtTimeUpdate`) and bearing Kalman update (`bearingObsMatrix`, `lpcBearingMeasUpdate`), bridged to `PaperLib.Probability.MarkovProcess.UnscentedFilter` (`lpcUtTimeUpdate_eq_ukfPred`, `lpcBearingMeasUpdate_eq_ukfAnalysis`, `lpcBearingMeasUpdate_redrawn_affine`), two-step start/end boundary specializations (`cfeUkfConcreteStep_turn_at_start`/`_end`), and covariance positivity (`cfeUkfConcreteRun_posSemidef`, `cfeUkfConcreteRun_posDef`). |
| `MomentMonitoring.lean` | Sections 4.2 & 4.3 (`\label{sec:MomentMonitoring}`, Eqs. `\label{eq:M3}`–`\label{eq:M4}`) | Third- and fourth-central-moment Frobenius-norm metrics (`gaussianityMetricM3`, `gaussianityMetricM4`), vanishing on Gaussian laws, closed-form post-manoeuvre evaluations, positive-definite witnesses (`gaussianityMetricM3_postManoeuvre_pos`, `gaussianityMetricM4_postManoeuvre_pos`), initial LPC prior (`initialMean`, `initialCovariance`), log-normal range pushforward law, exact range mean and variance `(r₀ * δr) ^ 2 * (1 + δr ^ 2)` (`variance_exp_initialPrior`), exact relative range variance `δr ^ 2` (`relVariance_exp_initialPrior`), and small-`δr` variance ratio limits (`tendsto_variance_exp_initialPrior_ratio`, `tendsto_initialRangeVar_ratio`). |
