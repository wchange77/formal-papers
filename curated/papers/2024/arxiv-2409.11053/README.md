# Functional Adaptive Huber Linear Regression (`arXiv:2409.11053`)

Lean 4 formalization of Ling Peng, Xiaohui Liu, and Heng Lian, *"Functional Adaptive Huber Linear Regression"* (`arXiv:2409.11053`), proving all definitions, intermediate concentration lemmas, main convergence-in-probability and exponential-tail theorems, optimal scaling rates, and RKHS extensions under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Functional Adaptive Huber Linear Regression*
- **Author(s)**: Ling Peng, Xiaohui Liu, Heng Lian
- **Copyright**: Copyright © 2026 Ling Peng, Xiaohui Liu, Heng Lian (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2409.11053 (`arXiv:2409.11053`); DOI: https://doi.org/10.1137/24m171125x; SIAM Journal on Mathematics of Data Science (Rank #162)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

* **Non-vacuity**: Joint finite-sample satisfiability of all hypotheses and conclusions of Theorem 1 Part 1 and Part 2 on the infinite-dimensional space $\ell^2(\mathbb{N}, \mathbb{R})$ is verified in `flr_witness_mainflr_part1_and_part2_joint_nonvacuous` (`JointWitness.lean`), and joint RKHS satisfiability on the first-order Taylor–Sobolev space $W_2^1[0, 1]$ is verified in `thm_rkhs_taylorSobolev1_witness` (`RKHS.lean`).
* **Prose-only sections**: Section 4 (, `manuscript.tex:590-593`) is a narrative summary of the results proved in Sections 2 and 3 and contains no additional mathematical claims; no figures or simulation tables appear in the source TeX.

## Formalization Notes

During formalization of `manuscript.tex` (`arXiv:2409.11053`), the following local discrepancies were identified, verified via mechanized counterexamples on genuine infinite-dimensional carriers, and sharply repaired (with all downstream proofs completed):

1. **Literal uncentered quadratic MGF bound in Assumption (E) (`manuscript.tex:186`, `arXiv:2409.11053`)**:
   - `manuscript.tex:186` states Assumption (E) as $\mathbb{E}[e^{t \xi_j^2 / s_j}] \le e^{C t^2}$ for all $t \in \mathbb{R}$. Since $\mathbb{E}[\xi_j^2] = s_j > 0$, Jensen's inequality yields $\mathbb{E}[e^{t \xi_j^2 / s_j}] \ge e^t > e^{C t^2}$ for small $t > 0$ (and all $t > 0$ when $C \le 0$).
   - **Mechanized counterexamples**: `Papers.arxiv_2409_11053.IsFLRLiteralAssumpE`, `Papers.arxiv_2409_11053.not_isFLRLiteralAssumpE_of_hasVariance_one`, and `Papers.arxiv_2409_11053.erratum_literalAssumpE_counterexample` on $H = \ell^2(\mathbb{N}, \mathbb{R})$ (`Errata.lean`).
   - **Formalized repair**: `Papers.arxiv_2409_11053.IsFLRAssumpE` (`Assumptions.lean`) formalizes uniform coordinate sub-Gaussianity (`HasSubgaussianMGF` of $\xi_j / \sqrt{s_j}$ with variance proxy $K$), satisfied by every centered Gaussian predictor (`isFLRAssumpE_of_hasGaussianLaw`) and yielding sub-gamma concentration for centered quadratic forms $\sum_j (\xi_j^2 - s_j)$.

2. **Missing $\kappa \le 1$ saturation in the Huber second-moment bounds (, `manuscript.tex:545` and , `manuscript.tex:493, 506–509`, `arXiv:2409.11053`)**:
   - Lemma  asserts under Assumption (D) ($\kappa > 0$) that $\mathbb{E}[(H_\gamma'(\varepsilon_i))^2 \mid X_i] \le 2 v_\kappa \gamma^{1-\kappa}$, and  correspondingly uses $\gamma^{1-\kappa} \mathcal{N}(\lambda)$. While valid for $\kappa \le 1$, this fails for $\kappa > 1$ as $\gamma \to \infty$ since $H_\gamma'(\varepsilon_i)^2 \to \varepsilon_i^2$ while $\gamma^{1-\kappa} \to 0$.
   - **Mechanized counterexamples**: `Papers.arxiv_2409_11053.erratum_lemMoment_gt_one_counterexample` and `Papers.arxiv_2409_11053.erratum_lemEp_gt_one_counterexample` (`Errata.lean`) take $\varepsilon_0 \sim \mathrm{Rad}$ ($\kappa = 2 > 1$, $v_2 = 1$) and $X_0 \sim \mathcal{N}(0, \Gamma)$ on $\ell^2(\mathbb{N}, \mathbb{R})$, proving $\mathbb{E}[(H_\gamma'(\varepsilon_0))^2 \mid X_0] = 1 > 2\gamma^{-1}$ for $\gamma > 2$ and $\mathbb{E}[\|(\Gamma + \lambda I)^{-1/2}\eta_0 X_0\|^2] = \mathcal{N}(\lambda) > C \gamma^{-1} \mathcal{N}(\lambda)$ at $\gamma = \max(2, 2\max(C, 1))$.
   - **Formalized repair**: `lem_moment_sq_of_le_one` (`NoiseConc.lean`) proves $2 v_\kappa \gamma^{1-\kappa}$ for $\kappa \le 1$; for general $\kappa > 0$, `IsFLRAssumpD.saturate` (`Assumptions.lean`) transfers Assumption (D) to $\check{\kappa} = \min(\kappa, 1)$ with $v_{\check{\kappa}} = v_\kappa^{(1+\check{\kappa})/(1+\kappa)}$ (`flrCheckKappa`, `flrMomentBound`), matching the saturated rate $\omega_n$ of Theorem 1 (`manuscript.tex:198`).

3. **Boundary $(r, \kappa) = (0, 1)$ in Remark  (`manuscript.tex:210`, `arXiv:2409.11053`)**:
   - `manuscript.tex:210` states that choosing $\lambda_n \asymp n^{-2\kappa / ((2r+1)(1+\kappa) + 2\beta\kappa)}$ and $\gamma_n \asymp n^{(2r+1)/((2r+1)(1+\kappa) + 2\beta\kappa)}$ automatically satisfies all hypotheses of Theorem 1 for $\kappa \in (0, 1]$ and $r \in [0, 1/2]$. At $(r, \kappa) = (0, 1)$, $\lambda_n = c_\lambda n^{-1/(\beta+1)}$ gives $C_C \lambda_n^{-\beta-1} / n = C_C c_\lambda^{-\beta-1} > 0$ rather than $o(1)$ (`flrOpt_boundary_r0_k1_effDim_const`, `BoundaryRates.lean`), so neither $\mathcal{N}(\lambda_n)/(n\lambda_n) = o(1)$ nor $\mathcal{N}(\lambda_n)/(n\lambda_n)\log^2(n/\delta) = o(1)$ holds for arbitrary $c_\lambda > 0$.
   - **Formalized repair**: For the interior range $r > 0 \lor \kappa < 1$, `flrOpt_assumpC_part1_conditions`, `flrOpt_assumpC_part2_conditions`, `thm_mainflr_part1_optimal_rate`, and `thm_mainflr_part2_optimal_rate` (`RateChoices.lean`) prove all assumptions and optimal rates unconditionally. At $(r, \kappa) = (0, 1)$, `thm_mainflr_part1_boundary_r0_k1` (`BoundaryRates.lean`) proves Part 1 whenever $c_\lambda$ meets the finite-sample coercivity threshold `(C_C / flrMainPart1Eps ...) ^ ((β + 1)⁻¹)`, and `thm_mainflr_part2_boundary_r0_k1_log` proves Part 2 via the logarithmic inflation $\lambda_n = c_\lambda n^{-1/(\beta+1)} \log(n/\delta)^{2/(\beta+1)}$ with exponential-tail rate $n^{-1/(2+2\beta)} \log(n/\delta)^{1 + 1/(\beta+1)}$.

4. **Inline algebraic and display conventions (`manuscript.tex:250, 308, 323, 585`, `arXiv:2409.11053`)**:
   - Differentiating $\lambda \|f\|^2$ at `manuscript.tex:308` yields $2\lambda \hat{f}$ (`flrHuberEstimator_normal_eq`) rather than $\lambda \hat{f}$; the exact factor $2\lambda$ is tracked throughout `EmpiricalCoercivity.lean`, `Step2Coercivity.lean`, `MainTheoremPart1.lean`, and `MainTheoremPart2.lean`.
   - `manuscript.tex:250` and `manuscript.tex:323` print the opposite sign on $-\langle \nabla H_\gamma(f_0), f - f_0 \rangle$; the exact identities appear in `flr_step1_contraction` and `flr_step3_upper` (`EmpiricalCoercivity.lean`).
   - `manuscript.tex:585` prints $\|f - f_0\|_{\mathcal{H}}^2$ in place of $\|\hat{f} - f_0\|_{\mathcal{H}}^2$; the exact identity for arbitrary $f \in \mathcal{H}$ and $\hat{f}$ is formalized in `rkhs_error_norm_sq_eq` (`RKHS.lean`).

## Module Architecture

Root export: [`Papers/arxiv_2409_11053.lean`](Papers/arxiv_2409_11053/) (all paper declarations live in `namespace Papers.arxiv_2409_11053`).

| Module | Contents & Role |
| --- | --- |
| [`Defs.lean`](Papers/arxiv_2409_11053/Defs.lean) | Saturated exponents `flrCheckKappa`, `flrCheckR`, effective moment constant `flrMomentBound`, rate `flrRate`, sample/Rademacher covariances `flrSampleCov`, `flrRademacherCov`, adaptive Huber estimator `flrHuberEstimator`, unified norm equivalence `norm_cfcSqrt_add_smul_equiv` |
| [`Assumptions.lean`](Papers/arxiv_2409_11053/Assumptions.lean) | Population covariance bridges, kernel identifiability decomposition (`rmk_pd_ker_decompose`), sample predicate `IsFLRSample`, Assumptions (A)–(E) (`IsFLRAssumpA`–`IsFLRAssumpE`), spectral characterizations, saturation transfer (`IsFLRAssumpD.saturate`), Gaussian verification |
| [`Errata.lean`](Papers/arxiv_2409_11053/Errata.lean) | Infinite-dimensional $\ell^2(\mathbb{N}, \mathbb{R})$ Gaussian+Rademacher model (`flrWitnessMeasure`, `flrWitness_standing_assumptions`) and mechanized counterexamples (`erratum_literalAssumpE_counterexample`, `erratum_lemMoment_gt_one_counterexample`, `erratum_lemEp_gt_one_counterexample`) |
| [`CovarianceConc.lean`](Papers/arxiv_2409_11053/CovarianceConc.lean) | Lemma : weighted Hilbert–Schmidt MSE and exponential tail bounds for $\Gamma - \Gamma_n$ and its Rademacher symmetrization $\Gamma_{n,\sigma}$ |
| [`NoiseConc.lean`](Papers/arxiv_2409_11053/NoiseConc.lean) | Lemma  (Huber score conditional bias and second moment) and Lemma  /  (MSE, $\delta$-free Yurinsky concentration, and exponential tail bounds) |
| [`EmpiricalCoercivity.lean`](Papers/arxiv_2409_11053/EmpiricalCoercivity.lean) | Contraction localization (`flrContractPt`, Step 1 `flr_step1_contraction`), Assumption (B) saturation and Step 3 residual/bias bounds (`flr_step3_upper`), doubly-truncated quadratic lower function `flrSymmTrunc`, population coercivity |
| [`EmpiricalProcess.lean`](Papers/arxiv_2409_11053/EmpiricalProcess.lean) | Spectral threshold helpers (`flr_half_lt_effectiveDimension_of_lt_opNorm`, `flr_coercivity_small_cfcSqrt`), truncated test class `flrEmpProcTest`, countable dense covering, Step 2 symmetrization & Markov bound (`flr_step2_emp_proc_markov`) |
| [`Step2Coercivity.lean`](Papers/arxiv_2409_11053/Step2Coercivity.lean) | Massart exponential tail bound (`flr_step2_emp_proc_massart`) and combined Step 1 + Step 2 empirical coercivity (`flr_step2_empirical_coercivity`) |
| [`MainTheoremPart1.lean`](Papers/arxiv_2409_11053/MainTheoremPart1.lean) | Theorem 1 Part 1: explicit finite-sample (`thm_mainflr_part1_finite`, `thm_mainflr_part1_pred_l2_finite`), asymptotic $O_p(\omega_n)$ (`thm_mainflr_part1`, `thm_mainflr_part1_pred_l2`), and Assumption (C) (`thm_mainflr_part1_assumpC_finite`) convergence in probability |
| [`MainTheoremPart2.lean`](Papers/arxiv_2409_11053/MainTheoremPart2.lean) | Theorem 1 Part 2: finite-sample and asymptotic exponential tail bounds (`thm_mainflr_part2_finite`, `thm_mainflr_part2`, `thm_mainflr_part2_pred_l2`, `thm_mainflr_part2_log_inv_delta`, `thm_mainflr_part2_assumpC_finite`) |
| [`RateChoices.lean`](Papers/arxiv_2409_11053/RateChoices.lean) | Remark  polynomial eigenvalue decay criteria (`rmk_ass_B_of_poly_decay`, `rmk_ass_C_of_poly_decay`) and Remark  interior optimal scaling rates (`thm_mainflr_part1_optimal_rate`, `thm_mainflr_part2_optimal_rate`) |
| [`BoundaryRates.lean`](Papers/arxiv_2409_11053/BoundaryRates.lean) | Remark  boundary `(r, κ) = (0, 1)` effective-dimension plateau (`flrOpt_boundary_r0_k1_effDim_const`), explicit $c_\lambda$ Part 1 rate (`thm_mainflr_part1_boundary_r0_k1`), and log-inflated Part 2 rate (`thm_mainflr_part2_boundary_r0_k1_log`) |
| [`JointWitness.lean`](Papers/arxiv_2409_11053/JointWitness.lean) | Joint finite-sample non-vacuity witness on $\ell^2(\mathbb{N}, \mathbb{R})$ (`flr_witness_mainflr_part1_and_part2_joint_nonvacuous`) |
| [`RKHS.lean`](Papers/arxiv_2409_11053/RKHS.lean) | Section 3: Wahba variational equivalence, transformed covariance $\Gamma_K$, unified error identity (`rkhs_error_norm_sq_eq`), Part 1 & Part 2 RKHS rates, and $W_2^1[0, 1]$ witness (`thm_rkhs_taylorSobolev1_witness`) |

### Reusable `PaperLib` Modules

Paper-independent spectral, concentration, Huber-loss, and RKHS infrastructure was developed in four `PaperLib/` leaf modules:

* `PaperLib/Analysis/InnerProductSpace/TraceClassSpectral.lean`: fractional operator powers `posRpow`, effective dimension $\mathcal{N}(\lambda)$, spectral estimates, and trace-class diagonalization.
* `PaperLib/Statistics/Robust/HuberLoss.lean`: Huber loss `ProbabilityTheory.AdaptiveHuber.huberLoss`, derivative `ProbabilityTheory.AdaptiveHuber.huberDeriv`, conditional bias/second-moment inequalities, empirical minimizer existence, measurability, and normal equations.
* `PaperLib/Probability/Concentration/YurinskyBernstein.lean`: Hilbert-space Yurinsky–Bernstein moment conditions and exponential deviation bounds.
* `PaperLib/Analysis/ReproducingKernel/IntegralOperator.lean`: Hilbert–Schmidt kernel integral operator `RKHS.ContinuousKernel.integralOpUnitIcc`, canonical $L^2[0,1] \simeq \mathcal{H}$ square-root isometry `RKHS.ContinuousKernel.l2UnitIccEquivRKHS`, and Taylor–Sobolev $W_2^1[0, 1]$ realization.

## Source Correspondence

| Paper Reference (`manuscript.tex`) | Description | Formalized Declarations (`Papers.arxiv_2409_11053.*`) |
| --- | --- | --- |
|  (L128–164, L196) | Model, Tikhonov Huber estimator, $\Gamma_n$, norm equivalence | `flrHuberEstimator`, `flrSampleCov`, `norm_cfcSqrt_add_smul_equiv`, `IsFLRSample` |
|  (L166–168) | Kernel identifiability decomposition | `rmk_pd_ker_decompose` |
| Assumptions (A)–(E) (L174–187) | Moment, source, capacity, noise, and coordinate sub-Gaussianity | `IsFLRAssumpA`, `IsFLRAssumpB`, `IsFLRAssumpC`, `IsFLRAssumpD`, `IsFLRAssumpE` (see Formalization Notes for (E)) |
|  (L189–196) | Trace formula, spectral criteria, Gaussian verification | `operatorTrace_centeredCovarianceOperator_map_eq_tsum`, `isFLRAssumpB_iff_tsum_div_rpow`, `isFLRAssumpC_one`, `rmk_ass_B_of_poly_decay`, `rmk_ass_C_of_poly_decay`, `isFLRAssumpA_of_hasGaussianLaw`, `isFLRAssumpE_of_hasGaussianLaw` |
|  / ,  (L390–489) | Weighted HS MSE and exponential tails for $\Gamma - \Gamma_n$, $\Gamma_{n,\sigma}$ | `prp_ttn_mse`, `prp_ttn_mse_rademacher`, `prp_ttn_exp`, `prp_ttn_exp_rademacher` |
|  (L542–568) | Huber score conditional bias & variance | `lem_moment_bias`, `lem_moment_bias_saturated`, `lem_moment_sq_of_le_one`, `lem_moment_sq` (see Formalization Notes) |
|  /  (L490–509) | Noise MSE, Yurinsky bound, and exponential tail | `lem_ep_mse`, `lem_ep_yurinsky`, `lem_ep_exp`, `lem_ep_exp_exists` (see Formalization Notes) |
|  Part 1 (L197–202, L216–380) | Contraction, Steps 1–4, convergence in probability at rate $\omega_n$ | `flr_step1_contraction`, `flr_step2_emp_proc_markov`, `flr_step3_upper`, `thm_mainflr_part1_finite`, `thm_mainflr_part1`, `thm_mainflr_part1_pred_l2`, `thm_mainflr_part1_assumpC_finite` |
|  Part 2 (L203–206, L381–386) | Massart step, exponential tail convergence | `flr_step2_emp_proc_massart`, `flr_step2_empirical_coercivity`, `thm_mainflr_part2_finite`, `thm_mainflr_part2`, `thm_mainflr_part2_pred_l2`, `thm_mainflr_part2_log_inv_delta`, `thm_mainflr_part2_assumpC_finite` |
|  (L210–213) | Optimal scaling rates (interior & $(0, 1)$ boundary) | `flrRate_assumpC_optimal_eq`, `flrOpt_assumpC_part1_conditions`, `flrOpt_assumpC_part2_conditions`, `thm_mainflr_part1_optimal_rate`, `thm_mainflr_part2_optimal_rate`, `flrOpt_boundary_r0_k1_effDim_const`, `thm_mainflr_part1_boundary_r0_k1`, `thm_mainflr_part2_boundary_r0_k1_log` |
|  /  (L570–588) | RKHS equivalence, transformed rates, $W_2^1[0, 1]$ witness | `flrRKHSHuberEstimator_eq_equiv_flrHuberEstimator`, `centeredCovarianceOperator_rkhsTransformed_eq`, `rkhs_error_norm_sq_eq`, `thm_rkhs_part1`, `thm_rkhs_part2`, `thm_rkhs_part2_gaussian`, `thm_rkhs_taylorSobolev1_witness` |
