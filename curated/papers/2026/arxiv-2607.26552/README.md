# Formalization of `arXiv:2607.26552v1` (`Bayesian Inference of Discretization Error Means in ODEs via Ensemble Kalman Filtering`)

## Formalization Notes

The notes below record mathematical statement discrepancies and modeling clarifications identified while formalizing Shoji Toyota and Yuto Miyatake, *Bayesian Inference of Discretization Error Means in ODEs via Ensemble Kalman Filtering* (`arXiv:2607.26552v1`, `2026-07-29`).

### 1. Missing Norm in Condition (II) of Theorem 3.1 (and Appendix C Denominator Typo)

- **Source location**: Section 3.3, Theorem 3.1 (compared with Appendix C, Proof of Theorem 3.1).
- **Note**: The printed statement of Theorem 3.1 states Condition (II) without a norm as

  $$L(t_{i,j}) \le C_L h^{a+1},$$

  whereas the proof in Appendix C invokes the norm bound

  $$\|L(t_{i,j})\| \le C_L h^{a+1}.$$

  (Appendix C also prints the geometric-sum denominator as $L$ instead of $C_M$ in one intermediate display before reverting to $C_M$.)

  Under the literal un-normed Condition (II) (interpreted directly on $\mathbb{R}$ when $d_{\mathcal{X}} = 1$, or componentwise on $\mathbb{R}^{d_{\mathcal{X}}}$ when $d_{\mathcal{X}} \ge 2$), negative local error vectors of constant macroscopic magnitude satisfy $L(t_{i,j}) \le 0 < C_L h^{a+1}$ while accumulating linearly across substeps $k = \Delta t / h$. Consequently, $\mu_{t_i}$ can grow as $\Theta(h^{-1})$ rather than $\mathcal{O}_p(h^{\min(a,b)})$ as $h \to 0$, even when every standing assumption of the paper (continuous ODE vector field $f$, exact flow $\phi_h$, Markov recursion Eq. (15), constants $C_M, C_L, C_\mu > 0$, exponents $a, b \ge 1$, and Conditions (I), literal un-normed (II), (III), and (IV)) holds.

- **Lean counterexamples (`Papers/arxiv_2607_26552/ErrataCounterexamples.lean`)**: Both counterexamples satisfy the ODE flow, Markov prior, and Conditions (I), literal un-normed (II), (III), and (IV) on genuine carriers (`ℝ` and `EuclideanSpace ℝ (Fin 2)`) with continuous zero vector field $f(x) = 0$, exact flow $\phi_h(x) = x$, step sizes $h_k = 1/k$, deterministic identity transition $M = I$, initial mean $\mu_0 = 0$, and $C_M = C_L = C_\mu = a = b = 1$:
  - **1D (`d_X = 1`)**: `Papers.arxiv_2607_26552.exists_counterexample_1D_unnormed_conditionII`, taking solver $\psi_h(x) = x + 1$ so $L(t_{0,m}) = -1 \le h_k^2$, yielding $\mu_{t_1} = -k$ and giving a counterexample to uniform tightness of $(h_k^{-\min(a,b)}) \mu_{t_1}$.
  - **2D (`d_X = 2`)**: `Papers.arxiv_2607_26552.exists_counterexample_2D_unnormed_conditionII`, taking solver $\psi_h(x) = x + e_0$ so $(L(t_{0,m}))_c \le h_k^2$ for every coordinate $c \in \{0, 1\}$, yielding $\|\mu_{t_1}\| = k$ and giving a counterexample to uniform tightness of $(h_k^{-\min(a,b)}) \mu_{t_1}$.

- **Amended formalization (`Papers/arxiv_2607_26552/MarkovPrior.lean`)**: Restoring the intended norm hypothesis `‖L k m‖ ≤ C_L * h k ^ (a + 1)` (and the denominator `C_M`) recovers the Appendix C expectation bound (`Papers.arxiv_2607_26552.norm_markovPriorState_expectation_le`, `Papers.arxiv_2607_26552.norm_markovPriorMatrixState_expectation_le`) and the uniform convergence-in-probability statement $\mu_{t_i} = \mathcal{O}_p(h^{\min(a,b)})$ (`Papers.arxiv_2607_26552.tendsto_sup_prob_markovPriorState`, `Papers.arxiv_2607_26552.tendsto_sup_prob_markovPriorMatrixState`, `Papers.arxiv_2607_26552.isTightFamily_markovPriorState`, and `Papers.arxiv_2607_26552.isTightFamily_markovPriorMatrixState`), instantiated on a concrete Euler pendulum benchmark in `Papers.arxiv_2607_26552.exists_pendulum_markovPrior_convergence_witness` (`Papers/arxiv_2607_26552/Experiments.lean`).

### 2. Explicit Standing Assumptions in Theorem 2.1

- **Source location**: Section 2.3.2, Theorem 2.1, and Appendix A (Proof of Theorem 2.1).
- **Note**: Theorem 2.1 implicitly relies on the standing covariance assumptions $\Sigma \succeq 0$, $\Sigma_{i+1\mid i} \succeq 0$, and $\Gamma \succ 0$, mutual independence between the prior ensemble $\{\hat{\mu}_{i+1\mid i}^n\}$ and the observation perturbations $\{\hat{w}_{i+1}^n\}$ (as specified in the EnKF correction step), and $N_e \ge 2$ for the Bessel-corrected denominator $(N_e - 1)^{-1}$ (which holds eventually as $N_e \to \infty$). All of these standing assumptions are stated explicitly in `Papers/arxiv_2607_26552/EnKF.lean`.

### 3. Shared Perturbation Notation in Fixed-Lag Smoothing

- **Source location**: Section 2.3.3, Eq. (13), Algorithm 1, and Appendix B.
- **Note**: Appendix B derives the simplified fixed-lag smoothing update (Eq. (13)) from the augmented EnKF correction step, where a single observation perturbation $\hat{w}_{i+1}^n$ is shared across all lag components of ensemble member $n$, whereas Eq. (13) writes $\hat{w}_{j\mid i}^n$ (and Algorithm 1 draws $\hat{w}_j^n$ per lag $j$). Pointwise equality between the $j$-th block of the augmented EnKF update and Eq. (13) holds when $\hat{w}_{j\mid i}^n = \hat{w}_{i+1}^n$, as formalized in `Papers.arxiv_2607_26552.augEnKFUpdate_eq_simplifiedSmoothingUpdate` (`Papers/arxiv_2607_26552/Smoothing.lean`).

## Source & Attribution

- **Title**: *Bayesian Inference of Discretization Error Means in ODEs via Ensemble Kalman Filtering*
- **Authors**: Shoji Toyota (Department of Advanced Information Technology, Kyushu University, Japan) and Yuto Miyatake (D3 Center, The University of Osaka, Japan)
- **Source**: [https://arxiv.org/abs/2607.26552v1](https://arxiv.org/abs/2607.26552v1) (`arXiv:2607.26552v1`, submitted `2026-07-29`, updated `2026-07-30`; *Proceedings of the 2nd International Conference on Probabilistic Numerics (ProbNum) 2026, Lappeenranta, Finland, PMLR Volume 341*; no DOI supplied in source metadata)
- **Copyright Notice**: `Copyright 2026 with the author(s)` (retained under the Creative Commons Attribution 4.0 International license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`), canonical URL [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/), legal code [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: The original work and this formalization are provided as-is without warranties of any kind (see Section 5 of the CC BY 4.0 legal code at [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules in `Papers/arxiv_2607_26552/` (`Papers/arxiv_2607_26552.lean`) together with `README.md` are an AI-generated formalization adapted from the source preprint, translating and formalizing its mathematical definitions, models, and proofs in Lean 4 (with Condition (II) of Theorem 3.1 repaired with an explicit norm, as documented in `## Formalization Notes`). No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This Lean 4 formalization covers the mathematical content of Toyota and Miyatake (`arXiv:2607.26552v1`), proved strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and no additional axioms. All paper declarations reside in `namespace Papers.arxiv_2607_26552`:

- **In scope (formalized in full)**: Appendix A (Woodbury matrix identity, Lemma A.1, and linear-Gaussian Bayesian conditioning, Lemma A.2), Sections 2.1–2.3 (the discretization-error state-space model, observation likelihoods, Markov prior joint density, and Bayesian posterior factorization), Section 2.3.2 & Appendix A (Ensemble Kalman Filter update operators, finite-ensemble algebraic identities, weak law of large numbers, and convergence in probability of the EnKF sample mean and covariance to the Gaussian Bayesian posterior, Theorem 2.1), Section 2.3.3 & Appendix B (augmented state-space fixed-lag smoothing equivalence), Section 3 & Appendix C (local/global ODE discretization error propagation, Markov prior recursion, repaired convergence-in-probability rate Theorem 3.1, Gaussian condition verification, plus 1D/2D counterexamples to the un-normed literal Condition (II)), and Sections 4.1–4.2 & Appendix E (Pendulum, FitzHugh–Nagumo, and Lorenz–96 ODEs, observation matrices, explicit Euler/Runge steps, and concrete intended-domain joint-satisfiability witnesses; Appendix D consists solely of narrative related-work prose).
- **Outside scope**: Empirical Monte Carlo/EnKF/particle-filter numerical simulations, hyperparameter marginal log-likelihood grid searches (Tables 1–2), the EnKF vs. particle-filter estimation-error comparison table (Table 3), and generated trajectory plots (Figures 2–6).

## Module Structure

All declarations below are defined inside `namespace Papers.arxiv_2607_26552`.

| Paper Section / Results | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Root umbrella | [`Papers/arxiv_2607_26552.lean`](Papers/arxiv_2607_26552/) | Re-exports all seven paper submodules |
| Appendix A (Lemma A.1, Lemma A.2) | [`WoodburyBayes.lean`](Papers/arxiv_2607_26552/WoodburyBayes.lean) | `woodbury_inv_eq`, `gaussianBayesGain`, `gaussianBayesCov`, `gaussianBayesMean`, `gaussianBayes_quadratic_completion`, `multivariateGaussianPDFReal_bayes_factorization`, `condDistrib_linearGaussianObs_ae_eq` |
| Sections 2.1–2.3 (Eqs. (1)–(9)) | [`Model.lean`](Papers/arxiv_2607_26552/Model.lean) | `IsExactODESolution`, `IsFullRowRank`, `discretizationObsCov`, `discretizationLikelihoodPDF`, `hasPDF_discretizationObs`, `jointObsLikelihoodProd`, `markovPriorJointDensity`, `unnormPosteriorJointDensity`, `hasLaw_cond_discretizationErrorMean_of_gaussianPrior`, `exists_nondegenerate_discretizationObsModel` |
| Section 2.3.2 & Appendix A (Eqs. (10)–(12), Theorem 2.1) | [`EnKF.lean`](Papers/arxiv_2607_26552/EnKF.lean) | `enkfInnovCov`, `enkfGain`, `enkfAnalysisMember`, `enkfAnalysisMean`, `enkfAnalysisCov`, `enkfAnalysisMean_eq`, `enkfAnalysisCov_eq`, `tendsto_prob_enkfAnalysisMean_and_enkfAnalysisCov`, `tendstoInMeasure_enkfAnalysisMean_and_enkfAnalysisCov`, `enkfAnalysisMean_and_enkfAnalysisCov_limit_eq_condDistrib` |
| Section 2.3.3 & Appendix B (Eq. (13)) | [`Smoothing.lean`](Papers/arxiv_2607_26552/Smoothing.lean) | `augStateFlatten`, `augBlock`, `augShiftState`, `augObsMatrix`, `ensembleCrossCov`, `smoothingInnovCov`, `smoothingGain`, `augEnKFUpdate`, `simplifiedSmoothingUpdate`, `augEnKFUpdate_eq_simplifiedSmoothingUpdate`, `exists_nondegenerate_fixedLagSmoothing` |
| Section 3 & Appendix C (Eqs. (14)–(16), Theorem 3.1) | [`MarkovPrior.lean`](Papers/arxiv_2607_26552/MarkovPrior.lean) | `localError`, `globalError`, `globalError_succ_eq_integral_fderiv`, `norm_flowOfLipschitz_sub_taylor1_le`, `markovPriorState`, `markovPriorMatrixState`, `norm_markovPriorState_expectation_le`, `tendsto_sup_prob_markovPriorState`, `tendsto_sup_prob_markovPriorMatrixState`, `isTightFamily_markovPriorState`, `expectation_norm_one_sub_scalarGaussian_le` |
| Theorem 3.1 Condition (II) counterexamples | [`ErrataCounterexamples.lean`](Papers/arxiv_2607_26552/ErrataCounterexamples.lean) | `exists_counterexample_1D_unnormed_conditionII`, `exists_counterexample_2D_unnormed_conditionII` |
| Sections 4.1–4.2 & Appendix E | [`Experiments.lean`](Papers/arxiv_2607_26552/Experiments.lean) | `eulerTrajectory`, `runge2Step`, `pendulumField`, `lipschitzWith_pendulumField`, `pendulumObsMatrix`, `fitzhughNagumoField`, `lorenz96Field`, `exists_pendulum_enkf_consistency_witness`, `exists_pendulum_markovPrior_convergence_witness` |
