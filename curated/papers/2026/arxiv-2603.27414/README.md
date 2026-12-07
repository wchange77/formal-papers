# Formalization of *Multiple-Prediction-Powered Inference* (`arXiv:2603.27414v1`)

## Source & Attribution

- **Title**: *Multiple-Prediction-Powered Inference*
- **Author(s)**: Charlie Cowen-Breen, Alekh Agarwal, Stephen Bates, William W. Cohen, Jacob
  Eisenstein, Amir Globerson, Adam Fisch
- **Copyright**: Copyright © 2026 Charlie Cowen-Breen, Alekh Agarwal, Stephen Bates, William W.
  Cohen, Jacob Eisenstein, Amir Globerson, Adam Fisch (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.27414 (`arXiv:2603.27414v1`); arXiv math.ST
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0)
  (https://creativecommons.org/licenses/by/4.0/, legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY
  4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an
  AI-generated mathematical formalization adapted from the source preprint. No endorsement by or
  affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers all mathematical definitions, constructions, lemmas, propositions,
theorems, corollaries, and algorithmic equivalences in the compiled LaTeX source of
`arXiv:2603.27414v1` (`iclr2026_conference.tex` and its active `\input` sections). Six repairable
discrepancies in the source preprint are documented under `## Formalization Notes` below, each
accompanied by a verified counterexample theorem and a sharp repaired statement used to prove all
downstream results.

All declarations in `Papers/arxiv_2603_27414/` live strictly inside
`namespace Papers.arxiv_2603_27414` and are exported via `Papers/arxiv_2603_27414.lean`.

Experimental evaluations on Chatbot Arena, ProcessBench, and Biography Factuality
(`iclr2026_conference.tex`, `sections/appendix/additional_experiments.tex`,
`sections/appendix/experimental_details.tex`) and `cvxpy`/CVXOPT solver runs are empirical rather
than formal mathematical claims; the underlying optimization formulations, estimator definitions,
asymptotic Wald confidence intervals, and theoretical coverage-decay explanation are formalized.

## Module Map

### Paper Modules (`Papers/arxiv_2603_27414/`)

- `CoordSupport.lean`: coordinate-supported positive-definite matrices, column-space range
  characterization, and block-coordinate Moore–Penrose pseudoinverse reduction.
- `SchurAndSDP.lean`: Schur complement definiteness and operator-norm contraction, inverse
  block-slice equalities and diagonal-block lower bounds, counterexample to the global inverse
  Schur-complement bound, and SDP epigraph block equivalence.
- `SingularPerturbation.lean`: quantitative inverse quadratic-form perturbation bounds for
  $(M + \Xi)^{-1}$.
- `Defs.lean`: sample spaces, multi-budget constraints, covariance distribution class $\mathcal{P}_\Sigma$, linear MultiPPI
  and baseline estimators (classical, scalar/vector PPI++), unbiasedness equivalence, variance/MSE
  identities, and closed-form optimal weights.
- `ContinuousObjective.lean`: continuous allocation relaxation, compactified objectives, optimal
  allocation correspondences, and scaling homogeneity.
- `ContinuousContinuity.lean`: joint continuity of the compactified continuous objective.
- `ContinuousProblem.lean`: attainment and large-budget rounding optimality,
  Berge upper hemicontinuity, and convergence of scaled discrete
  minimizers.
- `BayesMinimax.lean`: decision-theoretic minimax and Bayes risk bridges, unbounded MSE branch when
  support coverage fails, and Gaussian conjugate posterior density factorization.
- `MinimaxOptimality.lean`: fixed-allocation Gaussian Bayes lower bound and
  minimax optimality of MultiPPI for multi-constraint and single-constraint budgets.
- `DualProblem.lean`: plain PPI specialization, primal variational
  reformulation, strong SOCP duality,
  single-budget KKT recovery, multi-budget SDP equivalence, and dual-constraint discrepancy
  counterexample.
- `LimitingRegimes.lean`: large-unlabeled limiting regime allocation convergence, min-vs-max ratio counterexample, and exact bias, monotonicity, and
  limit analysis for plug-in PPI++ coverage decay.
- `WeightDirection.lean`: sample-stream evaluation, scale-invariant optimal weight directions,
  error decomposition, and local stability on active subsets.
- `WeightStability.lean`: uniform coordinate bounds on scale-invariant optimal weights across both
  active and inactive subsets.
- `BlockCLT.lean`: Anscombe stopped-sum perturbation in probability, partial-sum tightness, and
  independent-block multivariate-to-scalar central limit theorem.
- `AsymptoticNormality.lean`: asymptotic normality under dependent covariance and allocation
  estimation for multi-budget and single-budget scalings.
- `VarianceConsistency.lean`: consistency in probability of the plug-in optimal variance, chosen
  allocation variance, and empirical sample variance estimators.
- `WaldConfidenceInterval.lean`: studentized central limit theorems and asymptotic $(1 - \alpha)$
  coverage of Wald confidence intervals.
- `FiniteSampleBounds.lean`: classical baseline variance comparison, deterministic excess-risk
  stability, Borel-measurable
  `MultiAllocate` selection, bounded and sub-Gaussian
  finite-sample bounds, and discrepancy counterexamples.
- `GershgorinAndLedoitWolf.lean`: congruence-rescaled Gershgorin bounds and dimension-free
  excess-risk vanishing under exponential correlation decay, finite-sample
  Ledoit–Wolf shrinkage excess-risk and Frobenius bounds, discrepancy
  counterexamples, and a non-degenerate joint $k = 3, m = 2$ domain witness
  (`exists_nondegenerate_k3_m2_joint_witness`).

### Reusable Foundation Modules (`PaperLib/`)

- `PaperLib/Statistics/HighDimensional/EmpiricalCovarianceConcentration.lean`: non-asymptotic
  operator-norm concentration and moment bounds for centered empirical covariance matrices under
  sub-Gaussian and bounded observations.
- `PaperLib/Statistics/Multivariate/LedoitWolf.lean`: Ledoit–Wolf linear shrinkage covariance
  estimator, sample-moment error bounds, and Frobenius MSE decomposition.

## Key Theorem Correspondence

| Paper Label | Source Location | Main Lean Declaration(s) (`Papers.arxiv_2603_27414.*`) |
| --- | --- | --- |
| `\label{def:budget}`, `\label{eqn:linear}` | `draft_charlie_method.tex:3–18` | `SatisfiesBudget`, `budgetMinimaxMSE`, `optimalVariance`, `optWeights` |
| `\label{thm:minimax}`, `\label{lemma:1}` | `draft_charlie_method.tex:61–69`, `proofs.tex:10–28` | `singleBudgetMinimaxMSE_eq_optimalVariance`, `budgetMinimaxMSE_eq_optimalVariance`, `allocMinimaxMSE_eq_of_coversSupport` |
| `\label{thm:asymptotic_revised}`, `\label{thm:asymptotic2}` | `draft_charlie_method.tex:135–141`, `proofs.tex:92–97` | `tendstoInDistribution_multiPPI_singleBudget`, `tendstoInDistribution_multiPPI_nat_sub_targetParam`, `tendsto_waldCI_coverage_optimalVariance`, `tendsto_waldCI_coverage_sampleRisk` |
| `\label{thm:stab}`, `\label{thm:finite-sample-v2-1}` | `draft_charlie_method.tex:149–155`, `additional_theory.tex:28–33` | `multiPPIRisk_sub_le_of_opNorm_le`, `multiPPIRisk_sub_le_classicalBaseline_of_opNorm_le`, `mse_multiPPIFun_sub_le_of_opNorm_le` |
| `\label{cor:bounded}`, `\label{cor:subg}` | `additional_theory.tex:35–52` | `probReal_multiPPIRisk_sub_le_of_mem_Icc_zero_one`, `setIntegral_multiPPIRisk_sub_le_of_mem_Icc_zero_one`, `setIntegral_multiPPIRisk_sub_le_of_isSubgaussianVec` |
| `\label{cor:gersch}`, `\label{thm:ledoit}` | `additional_theory.tex:56–72` | `cor_gersch_subgaussian_corr_decay`, `cor_gersch_bounded_corr_decay`, `tendsto_setIntegral_multiPPIRisk_sub_of_mem_Icc_zero_one`, `setIntegral_ledoitWolf_excessRisk_le`, `mse_setIntegral_ledoitWolf_excessRisk_le` |
| `\label{thm:limiting}`, `\label{sec:coverage-decay}` | `additional_theory.tex:252–260, 341` | `tendsto_limiting_regime_opt_alloc`, `tendsto_limiting_regime_opt_alloc_nat` |
| `\label{sec:rounding}`, `\label{lemma:discrete-convergence}` | `additional_theory.tex:268–336`, `proofs.tex:469–475` | `tendsto_mul_optimalVariance_eq_contOptimalVariance`, `continuousOn_contObjEReal`, `upperHemicontinuous_contMinSet`, `tendstoInMeasure_discreteMinSet_div` |
| `\label{lemma:l1}`–`\label{lemma:l4}`, `\label{lemma:schur}` | `proofs.tex:480–615` | `range_mulVec_sum_coordSupportedPosDef`, `eventually_range_sum_subset_of_tendsto`, `quadForm_hermitianPseudoInverse_eq_submatrix_inv`, `singular_perturbation_quadForm_bounds_of_le_eigenvalues₀_last`, `l2_opNorm_schurComplement₁₁_le` |
| `\label{prop:og-primal}`, `\label{prop:primal-dual}` | `dual.tex:23–28` | `singleBudgetOptVal_eq_primalNormOptVal_sq_div`, `primalNormOptVal_eq_dualOptVal`, `kkt_primal_recovery`, `sdpBlock_posSemidef_iff` |

## Formalization Notes

Six repairable discrepancies in `arXiv:2603.27414v1` were identified during formalization. Each
entry below is backed by a verified counterexample theorem in `Papers/arxiv_2603_27414/` (proved
under standard Lean axioms) together with the sharp repaired statement used to prove all downstream
results.

1. **Inverse Schur-complement quadratic-form inequality (`\label{lemma:schur}`, `sections/appendix/proofs.tex:595–615`, `arXiv:2603.27414v1`)**:
   The second displayed inequality of Lemma `\label{lemma:schur}` states that for a symmetric
   positive-definite block matrix $N = \begin{pmatrix} A & B \\ B^\top & D \end{pmatrix}$ and Schur
   complement $S$, $x^\top S^{-1} x \le \begin{pmatrix} x \\ y \end{pmatrix}^\top N^{-1}
   \begin{pmatrix} x \\ y \end{pmatrix}$ for all $x, y$. Because $(N^{-1})_{11} = S^{-1}$, the
   quadratic form at $(x, 0)$ equals $x^\top S^{-1} x$ rather than minimizing over $y$; choosing
   nonzero $y$ can make $\begin{pmatrix} x \\ y \end{pmatrix}^\top N^{-1}
   \begin{pmatrix} x \\ y \end{pmatrix}$ strictly smaller than $x^\top S^{-1} x$.
   - *Counterexample*: `Papers.arxiv_2603_27414.exists_schurComplement_inv_quadForm_counterexample`
     in `Papers/arxiv_2603_27414/SchurAndSDP.lean` ($A = [[2]]$, $B = [[1]]$, $D = [[2]]$ on
     `Unit ⊕ Unit`).
   - *Sharp repair*: Exact slice equalities $(x, 0)^\top N^{-1} (x, 0) = x^\top (A - B D^{-1}
     B^\top)^{-1} x$ and $(0, y)^\top N^{-1} (0, y) = y^\top (D - B^\top A^{-1} B)^{-1} y$
     (`quadForm_fromBlocks_inv_inl_eq`, `quadForm_fromBlocks_inv_inr_eq`) together with the global
     diagonal-block lower bounds $x^\top A^{-1} x \le (x, y)^\top N^{-1} (x, y)$ and
     $y^\top D^{-1} y \le (x, y)^\top N^{-1} (x, y)$, which supply everything needed downstream in
     `SingularPerturbation.lean` and `ContinuousContinuity.lean`.

2. **Dual SOCP constraint form (`\label{eqn:dual}`; `sections/appendix/dual.tex:19`, `sections/appendix/algorithm.tex:11`, `sections/appendix/computational.tex:22`, `arXiv:2603.27414v1`)**:
   The dual SOCP of $\min_{A\underline{\lambda} = a} \sum_I \sqrt{c_I} \|\lambda_I\|_{\Sigma_I}$ is
   printed with constraint $y_I^\top \Sigma_I y_I \le c_I$ in `dual.tex:19` and
   $y_I^\top \Sigma_I y_I \le c_I^{-1}$ in `algorithm.tex:11` and `computational.tex:22`. Because
   the dual norm of $\|\lambda_I\|_{\Sigma_I} = (\lambda_I^\top \Sigma_I \lambda_I)^{1/2}$ is
   $\|y_I\|_{\Sigma_I^{-1}} = (y_I^\top \Sigma_I^{-1} y_I)^{1/2}$, the Fenchel conjugate constraint
   is $y_I^\top \Sigma_I^{-1} y_I \le c_I$.
   - *Counterexample*: `Papers.arxiv_2603_27414.exists_dual_constraint_erratum_counterexample` in
     `Papers/arxiv_2603_27414/DualProblem.lean` ($k = 1$, $\Sigma = [[9]]$, $c = 4$, $a = 1$,
     $B = 1$: the true primal and dual optimum is $U = 6$ with $V = 36$, whereas the two printed
     constraints yield $2/3$ and $1/6$).
   - *Sharp repair*: Strong duality (`primalNormOptVal_eq_dualOptVal`) and KKT primal recovery
     (`kkt_primal_recovery`) are proved for the exact dual constraint
     $y_I^\top \Sigma_I^{-1} y_I \le c_I$.

3. **Min vs. max correlation-to-cost ratio in the limiting regime (`\label{thm:limiting}`, `sections/appendix/additional_theory.tex:250, 253`, `arXiv:2603.27414v1`)**:
   The statement of Theorem `\label{thm:limiting}` and preceding prose say that $I^*$ uniquely
   *minimizes* $\alpha_I = \rho_I / c_I$ over $I \in \mathcal{I}_{\text{models}}$, whereas the
   proof (`sections/appendix/proofs.tex:273–365`) maximizes $\rho_I / c_I$ to minimize the variance
   $\sigma_1^2 / m - \sum_I \rho_I n_I / m^2 + O(m^{-3})$.
   - *Counterexample*: `Papers.arxiv_2603_27414.exists_limiting_regime_min_vs_max_counterexample`
     in `Papers/arxiv_2603_27414/LimitingRegimes.lean` ($k = 3$ with $\alpha_{\{1\}} = 0 < 1/4 =
     \alpha_{\{2\}}$: the unique optimal allocation places all budget on $\{2\}$ and $0$ on $\{1\}$
     for every $m > 0$).
   - *Sharp repair*: Theorem `\label{thm:limiting}` is proved under the hypothesis that $I^*$
     uniquely *maximizes* $\alpha_I = \rho_I / c_I$ (`tendsto_limiting_regime_opt_alloc`,
     `tendsto_limiting_regime_opt_alloc_nat`).

4. **Classical baseline budget allocation: `max` vs. `min` (`\label{app:finite-sample-bounds}`, `sections/appendix/additional_theory.tex:9`, `arXiv:2603.27414v1`)**:
   For $m$ simultaneous budget constraints, the classical baseline sample count is written
   $n^0_{I^0} = \max_{1 \le \ell \le m} \lfloor B^{(\ell)} / c_{I^0}^{(\ell)} \rfloor$, which
   violates all stricter budget constraints when $m \ge 2$.
   - *Counterexample*:
     `Papers.arxiv_2603_27414.exists_classical_baseline_max_vs_min_counterexample` in
     `Papers/arxiv_2603_27414/FiniteSampleBounds.lean` ($m = 2$, $B = (10, 1)$, $c = (1, 1)$ gives
     $n_{\max} = 10$, violating $10 \le 1$).
   - *Sharp repair*: Using $n^0_{I^0} = \min_{1 \le \ell \le m} \lfloor B^{(\ell)} /
     c_{I^0}^{(\ell)} \rfloor$ (`classicalBaselineAlloc`) satisfies all budget constraints and
     yields `optimalVariance_le_classicalBaselineVar`.

5. **Finite-sample excess-risk bounds (`\label{cor:bounded}`, `sections/appendix/additional_theory.tex:42, 50, 57`, `arXiv:2603.27414v1`)**:
   - *(a) Unconditional expectation on singular $\widehat{\Sigma}_N$*: Corollaries
     `\label{cor:bounded}` (line 42) and `\label{cor:subg}` (line 50) integrate excess risk
     unconditionally over all realizations of $\widehat{\Sigma}_N$, including the
     positive-probability event where $\widehat{\Sigma}_N$ is singular or
     $\|\widehat{\Sigma}_N - \Sigma\|_{\mathrm{op}} > \gamma_{\min}/2$ (for instance at $N = 1$,
     where $\widehat{\Sigma}_1 = 0$ identically, `MultiAllocate(0)` admits feasible unbiased
     minimizers with arbitrarily large true excess risk). Counterexample:
     `Papers.arxiv_2603_27414.exists_unconditional_expectation_erratum_counterexample` in
     `Papers/arxiv_2603_27414/FiniteSampleBounds.lean`.
   - *(b) Missing $\gamma_{\min}^{-1}$ factor in Corollary `\label{cor:subg}`*: Line 50 prints
     $c' K^2 (\sqrt{k/N} + k/N)\sigma_{\text{classical}}^2$ without the eigenvalue normalization
     $\gamma_{\min}^{-1}$ (dimensionally inconsistent under $X \mapsto \sigma X$, where $K^2$ and
     $\gamma_{\min}$ scale as $\sigma^2$ while excess risk and $\sigma_{\text{classical}}^2$ scale
     as $\sigma^2$). Counterexample:
     `Papers.arxiv_2603_27414.exists_subgaussian_scale_erratum_counterexample` in
     `Papers/arxiv_2603_27414/FiniteSampleBounds.lean`.
   - *(c) Missing absolute value and two-sided factor of 2 in Corollary `\label{cor:gersch}`*: Line
     57 assumes the signed inequality $\mathrm{Corr}(X_t, X_s) \le (1-\rho)\rho^{|t-s|}$ for
     arbitrary $0 < \rho < 1$, and `proofs.tex:210` omits the factor of $2$ in the two-sided
     off-diagonal geometric sum $\sum_{s \ne t} (1-\rho)\rho^{|t-s|} \le 2\rho$. Without absolute
     values, correlation $-1$ yields a singular covariance matrix; even with
     $|\mathrm{Corr}(X_t, X_s)| \le (1-\rho)\rho^{|t-s|}$, any $\rho \in (1/2, 1)$ allows a
     singular covariance matrix with $\gamma_{\min} = 0$. Counterexamples:
     `Papers.arxiv_2603_27414.exists_gershgorin_abs_erratum_counterexample` ($X = (B, 1 - B)$ for
     $B \sim \mathrm{Bernoulli}(1/2)$) and
     `Papers.arxiv_2603_27414.exists_gershgorin_rho_gt_half_erratum_counterexample` ($k = 12$,
     $\rho = 3/4 \in (1/2, 1)$, centered Gaussian $P = \mathcal{N}(0, C)$ with $\mathrm{Var}(X_t)
     = 1 > 1/2$ and $|\mathrm{Corr}(X_t, X_s)| \le (1-\rho)\rho^{|t-s|}$ yet $\lambda_{\min}(C) =
     0$) in `Papers/arxiv_2603_27414/GershgorinAndLedoitWolf.lean`.
   - *(d) Logarithmic $\log(2k+2)$ factor in bounded $[0, 1]^k$ expectation bounds (`\label{cor:bounded}` line 42 and bounded reading of `\label{cor:gersch}`, `sections/appendix/proofs.tex:200, 210`)*:
     In `\label{cor:bounded}`, line 38 states the high-probability bound with
     $\sqrt{k\log k / N} + k\log k / N$, whereas line 42 drops $\log k$ ("and so ...
     $\sqrt{k/N} + k/N$"). Because `proofs.tex:200` applies `\label{thm:finite-sample-v2-1}`
     together with Wainwright Corollary 6.20, integrating the Matrix Bernstein / Rudelson
     operator-norm tail bound for general (potentially correlated) $[0, 1]^k$ vectors retains a
     logarithmic factor $\log(2k+2)$ in $\mathbb{E}\|\widehat{\Sigma}_N - \Sigma\|_{\mathrm{op}}$.
     Without assuming coordinate independence (which would force diagonal $\Sigma$ and trivialize
     correlation-decay hypotheses), the bounded-$[0, 1]^k$ good-event expectation theorem
     `setIntegral_multiPPIRisk_sub_le_of_mem_Icc_zero_one` in `FiniteSampleBounds.lean` carries
     $\sqrt{k\log(2k+2)/N} + k\log(2k+2)/N$, and the bounded-$[0, 1]^k$ reading of
     `\label{cor:gersch}` in `GershgorinAndLedoitWolf.lean`
     (`tendsto_setIntegral_multiPPIRisk_sub_of_mem_Icc_zero_one` and
     `cor_gersch_bounded_corr_decay`) accordingly strengthens $k / N \to 0$ to
     $k\log(2k+2)/N \to 0$. Under a dimension-free sub-Gaussian proxy $K^2$,
     `setIntegral_multiPPIRisk_sub_le_of_isSubgaussianVec`,
     `tendsto_setIntegral_multiPPIRisk_sub_of_isSubgaussianVec`, and
     `cor_gersch_subgaussian_corr_decay` eliminate $\log k$ and preserve
     the exact $k / N \to 0$ asymptotic condition.
   - *Sharp repairs*: High-probability concentration bounds (`probReal_multiPPIRisk_sub_le_of_mem_Icc_zero_one`,
     `probReal_multiPPIRisk_sub_le_of_isSubgaussianVec`) and good-event expectation bounds on
     $\{\|\widehat{\Sigma}_N - \Sigma\|_{\mathrm{op}} \le \gamma_{\min}/2\}$ are proved in
     `FiniteSampleBounds.lean` (`setIntegral_multiPPIRisk_sub_le_of_mem_Icc_zero_one` with
     `Real.log (2 * k + 2)`, and `setIntegral_multiPPIRisk_sub_le_of_isSubgaussianVec` with exact
     $\gamma_{\min}^{-1}$ normalization); Corollary `\label{cor:gersch}` is proved under
     $|\mathrm{Corr}(X_t, X_s)| \le (1-\rho)\rho^{|t-s|}$ with $0 \le \rho < 1/2$ in
     `GershgorinAndLedoitWolf.lean` for both sub-Gaussian vectors with $k / N \to 0$
     (`cor_gersch_subgaussian_corr_decay`) and bounded $[0, 1]^k$ vectors with
     $k\log(2k+2)/N \to 0$ (`cor_gersch_bounded_corr_decay`,
     `tendsto_setIntegral_multiPPIRisk_sub_of_mem_Icc_zero_one`).

6. **Ledoit–Wolf bound: unconditional expectation on singular $\widehat{\Sigma}_N^{\mathrm{LW}}$ and $\gamma_{\max}$ vs. $\gamma_{\max}^4$ (`\label{thm:ledoit}`, `sections/appendix/additional_theory.tex:65–72` vs. `sections/appendix/proofs.tex:265`, `arXiv:2603.27414v1`)**:
   First, Theorem `\label{thm:ledoit}` states an unconditional expectation bound over all
   realizations of the Ledoit–Wolf estimator $\widehat{\Sigma}_N^{\mathrm{LW}}$. When
   $\widehat{\Sigma}_N^{\mathrm{LW}}$ is singular (for instance at $N = 1$, where
   $\widehat{\Sigma}_1^{\mathrm{LW}} = 0$ identically), `MultiAllocate(0)` admits feasible unbiased
   minimizers with arbitrarily large true excess risk even when $\Sigma \succ 0$ is non-isotropic
   and $X$ is sub-Gaussian. Second, line 69 prints $\gamma_{\max} k^3 / a^2$ under the square root
   (where $a^2 = \frac{1}{k}\|\Sigma - \frac{\mathrm{tr}\Sigma}{k} I\|_F^2$ scales as $\sigma^4$),
   which is dimensionally inconsistent with the $\gamma_{\max}^4 / a^2$ scaling derived in
   `proofs.tex:265`.
   - *Counterexamples*:
     `Papers.arxiv_2603_27414.exists_ledoit_unconditional_expectation_erratum_counterexample`
     ($N = 1$, $k = 2$, independent scaled Rademacher $X_0 = (2 R_0, R_1)$ with $\Sigma =
     \mathrm{diag}(4, 1) \succ 0$, $a^2(\Sigma) = 9/4 > 0$, sub-Gaussian proxy $K^2 = 4$) and
     `Papers.arxiv_2603_27414.exists_ledoit_gamma_max_exponent_erratum` in
     `Papers/arxiv_2603_27414/GershgorinAndLedoitWolf.lean`.
   - *Sharp repair*: Dimensionally consistent Ledoit–Wolf Frobenius and excess-risk bounds on the
     stability event $\{\|\widehat{\Sigma}_N^{\mathrm{LW}} - \Sigma\|_{\mathrm{op}} \le
     \gamma_{\min}/2\}$ (together with the Frobenius tail bound on its complement) are proved in
     `GershgorinAndLedoitWolf.lean` (`setIntegral_ledoitWolf_excessRisk_le`,
     `mse_setIntegral_ledoitWolf_excessRisk_le`,
     `ledoitWolf_frobenius_goodEvent_and_compl_prob_le`).
