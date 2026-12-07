# Adaptive Metropolis Algorithm Using Variational Bayesian Adaptive Kalman Filter

Lean 4 formalization of:

> Isambi S. Mbalawata, Simo Särkkä, Matti Vihola, and Heikki Haario,
> *Adaptive Metropolis Algorithm Using Variational Bayesian Adaptive Kalman Filter*,
> `arXiv:1308.5875v2` (`Revised_VBAM_corrected.tex`).

## Source & Attribution

- **Title**: *Adaptive Metropolis Algorithm Using Variational Bayesian Adaptive Kalman Filter*
- **Author(s)**: Isambi S. Mbalawata, Simo Särkkä, Matti Vihola, Heikki Haario
- **Copyright**: Copyright © 2013 Isambi S. Mbalawata, Simo Särkkä, Matti Vihola, Heikki Haario (retained under CC BY 3.0).
- **Source**: https://arxiv.org/abs/1308.5875v2 (`arXiv:1308.5875v2`, staged source `Revised_VBAM_corrected.tex`); arXiv math.ST
- **Source Paper License**: Creative Commons Attribution 3.0 Unported (CC BY 3.0) (https://creativecommons.org/licenses/by/3.0/, legal code: https://creativecommons.org/licenses/by/3.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Sections 5–6 of CC BY 3.0; see https://creativecommons.org/licenses/by/3.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Module Structure

All paper-specific declarations live inside `namespace Papers.arxiv_1308_5875` and are re-exported by `Papers/arxiv_1308_5875.lean`. General paper-independent filtering and adaptive MCMC foundations are formalized in `PaperLib`:

### Paper Modules (`Papers/arxiv_1308_5875/`)

| Module | Contents |
| --- | --- |
| `Defs.lean` | Algorithms 1–2 (`vbakfInnerStepLiteral`, `vbakfInnerStepRepaired`, `vbakfInnerIterate`, `vbakfOuterStep`, `vbakfRun`, `vbamScaleUpdate`, `IsFeasibleCov`, `vbamFilterCovStep`, `vbamKernel`), radial Student-$t$ step weight (`studentTRWStepPDF`, evaluating the 1D Student-$t$ density on `‖y - x‖`, normalizing to a Markov kernel in `d = 1`), information and controllability matrices and UCO/UCC predicates (Definitions 2–5), and the Section 5 random-walk covariance (`rwmProcessCov`). |
| `VBAKBoundedness.lean` | Source-indexing and degrees-of-freedom checks, outer VBAM fixed-point reduction to Kalman filtering (`IsVBAMFixedPointUpdate`, `IsVBAMFixedPointSequence`, `isVBAMFixedPointSequence_eq_filtered`), Lemma 6 (`lem_boundedness`, `lem_boundedness_of_all_feasible`, `lem_boundedness_frob_bounds`), Section 5 random-walk UCO/UCC verification (`rwm_isUCO`, `rwm_isUCC`), and unconditional witness (`lem_boundedness_nonvacuous_witness`). |
| `VBAKFreeEnergy.lean` | Boundary degeneracy counterexamples to literal Theorem 7 (`thm_vbak_literal_degeneracy_counterexample`, `thm_vbak_literal_degeneracy_counterexample_posDef`), uniform a priori Loewner and norm bounds (`vbakfInnerIterate_posDef_and_bounds`), and variational free-energy descent identities (`vbakfFreeEnergy`, `vbakfFreeEnergy_antitone_iterate_full`). |
| `VBAKFreeEnergyGrad.lean` | Quadratic-to-Bregman log-determinant lower bound (`logDetDiv_ge_frobenius_sq`), real-analyticity (`analyticAt_vbakfFreeEnergy`), exact Fréchet derivative along inner iterates (`hasFDerivAt_vbakfFreeEnergy_step`), and full quadratic descent (`vbakf_full_descent`). |
| `VBAKConvergence.lean` | Gradient bound, compactness of the Loewner box, real-analytic Kurdyka–Łojasiewicz finite-length summability, Theorem 7 repaired (`thm_vbak_repaired`), and unconditional witness (`thm_vbak_repaired_nonvacuous_witness`). |
| `KernelAndSLLN.lean` | Frobenius norm API, Lemma 8 (`lem_sigmadifference`), harmonic weight summability (`summable_inv_mul_vbakfWeight`), Robbins–Monro scale increment bounds (`abs_vbamScaleUpdate_sub_le`), Lemma 9 (`lem_kernel_diff_tvDist`, `lem_kernel_diff_integral`, `lem_kernel_diff_nonvacuous_witness`), adaptive SLLN via diminishing increments (`th_slln_of_diminishing`), and 1D Student-$t$ proposal reversibility and invariance (`studentTRWMHKernel`, `isReversible_studentTRWMHKernel`, `invariant_studentTRWMHKernel_finOne`). |
| `VBAMSLLN.lean` | Almost-sure support invariance (`ae_stay_in_support_of_hstep`), Theorem 1 end-to-end Strong Law of Large Numbers (`th_slln`), Section 5 random-walk specialization (`th_slln_rwm`), and unconditional 2D non-vacuity witness (`th_slln_nonvacuous_witness`). |

### Supporting Library Modules (`PaperLib/`)

- `PaperLib.Probability.Filtering.KalmanBoundedness`: discrete-time Kalman filter covariance recursion, information and controllability Gramians, UCO/UCC, and uniform covariance bounds (Jazwinski Lemmas 7.1–7.2).
- `PaperLib.Probability.Filtering.KalmanStateStability`: closed-loop Kalman transition exponential stability and uniform state-estimate boundedness (Jazwinski Theorem 7.4), plus a sharpness counterexample without uniform matrix bounds.
- `PaperLib.Probability.MonteCarlo.CovGaussianRWMH`: covariance-parametrized Gaussian random-walk Metropolis–Hastings kernel, reversibility, Doeblin minorization on compactly supported targets, and total-variation Lipschitz stability in Frobenius norm (Vihola 2011 Prop. 26(i) and Thm. 7).
- `PaperLib.Probability.MonteCarlo.AdaptiveStrongLaw`: Poisson-equation martingale-difference Strong Law of Large Numbers for uniformly Doeblin-minorized adaptive Markov chains (Fort–Moulines–Priouret 2011 Cor. 2.8).

### Statement Mapping (`Revised_VBAM_corrected.tex`)

| Paper Item | Source Location | Lean Declaration(s) |
| --- | --- | --- |
| Algorithm 1 (VB-AKF, Eq. (22)) | `Revised_VBAM_corrected.tex:610-662` | `vbakfInnerStepLiteral`, `vbakfInnerStepRepaired`, `vbakfInnerIterate`, `vbakfOuterStep`, `vbakfRun` |
| Algorithm 2 (VBAM, Eq. (7)) | `Revised_VBAM_corrected.tex:718-759` | `vbamScaleUpdate`, `IsFeasibleCov`, `vbamFilterCovStep`, `vbamKernel`, `vbamParamKernel` |
| Theorem 1 (`th:slln`) | `Revised_VBAM_corrected.tex:771-788` | `th_slln`, `th_slln_rwm`, `th_slln_nonvacuous_witness` |
| Definition 2 (Information matrix) | `Revised_VBAM_corrected.tex:802-812` | `vbamInfoMatrix` (`ProbabilityTheory.kalmanInfoMatrix`) |
| Definition 3 (Controllability matrix) | `Revised_VBAM_corrected.tex:815-823` | `vbamControlMatrix` (`ProbabilityTheory.kalmanControlMatrix`) |
| Definition 4 (`def:uco`, UCO) | `Revised_VBAM_corrected.tex:833-841` | `IsVBAMUniformlyCompletelyObservable` |
| Definition 5 (`def:ucc`, UCC) | `Revised_VBAM_corrected.tex:844-852` | `IsVBAMUniformlyCompletelyControllable` |
| Lemma 6 (`lem:boundedness`) | `Revised_VBAM_corrected.tex:862-871` | `lem_boundedness`, `lem_boundedness_of_all_feasible`, `lem_boundedness_frob_bounds`, `lem_boundedness_nonvacuous_witness` |
| Theorem 7 (`thm:vbak`) | `Revised_VBAM_corrected.tex:892-896` | `thm_vbak_repaired`, `thm_vbak_repaired_nonvacuous_witness`, `thm_vbak_literal_degeneracy_counterexample_posDef` |
| Lemma 8 (`lem:sigmadifference`) | `Revised_VBAM_corrected.tex:934-944` | `lem_sigmadifference`, `vbakfInnerStepRepaired_sigma_sub` |
| Lemma 9 (`lem:kernel-diff`) | `Revised_VBAM_corrected.tex:990-1008` | `lem_kernel_diff_tvDist`, `lem_kernel_diff_integral`, `lem_kernel_diff_nonvacuous_witness` |
| Remark 10 (Student-$t$ proposal, 1D helper) | `Revised_VBAM_corrected.tex:1068-1076` | `studentTRWStepPDF`, `studentTRWMHKernel`, `isReversible_studentTRWMHKernel`, `invariant_studentTRWMHKernel_finOne` |
| Section 5 Eq. (27) (`eq:RWM`) | `Revised_VBAM_corrected.tex:1123-1132` | `rwmProcessCov`, `rwm_isUCO`, `rwm_isUCC`, `th_slln_rwm` |

For Remark 10 (`Revised_VBAM_corrected.tex:1068-1076`), `studentTRWStepPDF` evaluates the 1D Student-$t$ density on `‖y - x‖`, so it normalizes to a Markov kernel only in dimension `d = 1` (as proved in `invariant_studentTRWMHKernel_finOne`); the remark's multivariate Student-$t$ SLLN and unbounded-scaling extensions are outside the formalized theorem scope. Section 5 (`Revised_VBAM_corrected.tex:1081-1408`) otherwise consists of MATLAB empirical simulations and benchmark plots (Gaussian, banana, chemical reaction, and Monod models) with no additional mathematical theorem statements beyond the random-walk model UCO/UCC observation.

## Formalization Notes

1. **Degrees-of-freedom factor in Eq. (22) (`Revised_VBAM_corrected.tex:647`, `arXiv:1308.5875v2`)**: Eq. (22) writes the prior covariance weight as $(\nu_{k-1} - d - 1)/(\nu_k - d - 1)$ instead of $(\nu_k^- - d - 1)/(\nu_k - d - 1)$ corresponding to $\mathbf{V}_k^- = (\nu_k^- - d - 1)\boldsymbol{\Sigma}_k^-$. When $\rho = 1$ (as required by VBAM), $\nu_k^- = \nu_{k-1}$ and the two expressions coincide (`Papers.arxiv_1308_5875.vbakfInnerStepLiteral_eq_repaired_when_rho_one`); when $\rho < 1$, they differ (`Papers.arxiv_1308_5875.vbakfInnerStepLiteral_ne_repaired_of_rho_lt_one`). Similarly, line 658 assigns $\boldsymbol{\Sigma}_k = \boldsymbol{\Sigma}_k^{(N)}$ after looping $j = 1, \dots, N$ to compute $\boldsymbol{\Sigma}_k^{(j+1)}$; the formalization parameterizes `vbakfOuterStep` by both the inner step rule and iteration count $N$.
2. **State-transition product indexing in Definitions 2–3 (`Revised_VBAM_corrected.tex:811,822`, `arXiv:1308.5875v2`)**: The displayed transition products $\Phi(k, M) = \mathbf{A}_{k-1}^{-1}\cdots\mathbf{A}_{M-1}^{-1}$ and $\Phi(M, k) = \mathbf{A}_{M-1}\cdots\mathbf{A}_{k-1}$ include an extra $\mathbf{A}_{k-1}^{-1}$ (resp. $\mathbf{A}_{k-1}$) factor at $k = M$, so $\Phi(1, 1) \ne \mathbf{I}$ whenever $\mathbf{A}_0 \ne \mathbf{I}$ (`Papers.arxiv_1308_5875.paperTransitionLiteral_self_ne_one`). The formalization uses the standard Jazwinski transition product `ProbabilityTheory.kalmanTransition` satisfying $\Phi(M, M) = \mathbf{I}$.
3. **Boundary degrees-of-freedom condition in Theorem 7 (`Revised_VBAM_corrected.tex:892-896`, `arXiv:1308.5875v2`)**: The literal hypothesis $\nu_k - d - 1 > 0$ permits $\nu_k^- = d + 1$ (e.g., $\rho = 1$ and $\nu_{k-1} = d + 1$), in which case the prior covariance weight vanishes and $\boldsymbol{\Sigma}_k^{(j)} \to 0$, violating a strictly positive lower bound even on a strictly positive-definite UCO/UCC state-space model (`Papers.arxiv_1308_5875.thm_vbak_literal_degeneracy_counterexample` and `Papers.arxiv_1308_5875.thm_vbak_literal_degeneracy_counterexample_posDef`). Tightening the condition to $\nu_k^- > d + 1$ (equivalently $\nu_{k-1} > d + 1$ when $\rho = 1$, matching the recommended initialization $\nu_0 = d + 2$ in Algorithm 2) yields full-sequence convergence to a strictly positive-definite fixed point (`Papers.arxiv_1308_5875.thm_vbak_repaired`).
4. **Uniform model-matrix bounds in Lemma 6 (`Revised_VBAM_corrected.tex:862-871`, `arXiv:1308.5875v2`)**: Jazwinski's Theorem 7.4 requires uniform bounds on the state-space matrices $\mathbf{A}_k$, $\mathbf{A}_k^{-1}$, $\mathbf{Q}_k$, and $\mathbf{H}_k$ in addition to UCO/UCC; without uniform matrix bounds, the filtered state sequence can be unbounded even under UCO, UCC, and bounded measurements (`ProbabilityTheory.exists_unbounded_filteredState_without_matrix_bounds` in `PaperLib.Probability.Filtering.KalmanStateStability`). In `lem_boundedness` and `th_slln`, these uniform entry bounds are stated explicitly and are discharged automatically for the Section 5 random-walk model (`th_slln_rwm`).
