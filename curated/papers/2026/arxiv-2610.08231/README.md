# OSFP4: Joint Optimization of Diagonal Smoothing and Block Scales for NVFP4 Quantization (`arXiv:2610.08231v2`)

Lean 4 formalization of the mathematical results, loss derivations, continuous optimization surrogates, and quantization algorithms in `arXiv:2610.08231v2`.

## Formalization Notes

- **Paper**: Neriah Ben David, Ori Meir, and Or Ordentlich, *"OSFP4: Joint Optimization of Diagonal Smoothing and Block Scales for NVFP4 Quantization"*, `arXiv:2610.08231v2`.

### 1. Conditioning Direction in the Gaussian Prediction-Variance Interpretation of `U_ℓ(r)²`

- **Source location**: Section 2.2 (following Eq. (23)) and Appendix B (`OSFP4_Rev_main.tex`) of `arXiv:2610.08231v2`.
- **Source statement**: For an upper-triangular matrix $U \in \mathbb{R}^{n \times n}$ satisfying $\Sigma_X = U^\top U$ (Section 2.2, preceding Eq. (20), and Appendix B), the prose states that $U_\ell^2(r) = U(t, t)^2$ (where $t = 16(\ell - 1) + r$) equals the variance of the optimal linear prediction error of coordinate $X(t)$ of a random (or centered Gaussian) vector $X$ with covariance $\Sigma_X$ from the later coordinates $X(t + 1 : n)$, citing this to justify $U_\ell^2(r) \le \sigma_{X_\ell}^2(r)$.
- **Mathematical note**: When $U$ is upper triangular and $\Sigma_X = U^\top U$, the factor $U^\top$ is lower triangular. Writing $X = U^\top Z$ with $Z \sim \mathcal{N}(0, I_n)$ yields $X(t) = U(t, t) Z(t) + \sum_{s < t} U(s, t) Z(s)$, so $U(t, t)^2$ is the minimum mean-squared prediction error of $X(t)$ from the *preceding* coordinates $\{X(s) : s < t\}$, rather than from the later coordinates $\{X(s) : t < s\}$ (the latter corresponds to an upper-triangular reverse Cholesky factorization $\Sigma_X = R R^\top$). This index-direction swap in the prose explanation does not affect the inequality $U_\ell^2(r) \le \sigma_{X_\ell}^2(r)$ or any downstream algorithm or loss bound in the paper, because $\Sigma_X(t, t) = \sum_{s=1}^n U(s, t)^2 \ge U(t, t)^2$ holds algebraically for every factorization $U^\top U = \Sigma_X$.
- **Lean counterexample and amended statements** (`Papers/arxiv_2610_08231/MatrixLoss.lean`):
  - **Counterexample to future-coordinate conditioning**: `Papers.arxiv_2610_08231.choleskyCounterexample_refutes_future_conditioning` constructs a 16-dimensional (`L = 1`, `n = 16`, `k = 16`) calibration activation matrix `choleskyCounterexampleCalib` with positive-definite $\Sigma_X$, an upper-triangular positive-diagonal factor `choleskyCounterexampleU` satisfying $U^\top U = \Sigma_X$, and a centered Gaussian vector $X_G \sim \mathcal{N}(0, \Sigma_X)$ for which predicting coordinate $t = 0$ from $\{s : 0 < s\}$ achieves mean-squared error $1/2 < 1 = U(0, 0)^2$.
  - **Sharp repaired conditioning characterization**: `Papers.arxiv_2610_08231.sq_diag_le_linear_pred_mse_from_lt`, `Papers.arxiv_2610_08231.sq_diag_le_measurable_pred_mse_from_lt`, and `Papers.arxiv_2610_08231.exists_linear_pred_mse_from_lt_eq_sq_diag` prove that $U(t, t)^2$ lower-bounds the $L^2$ prediction error of $X_G(t)$ over all measurable predictors of $\{X_G(s) : s < t\}$ and is attained by a linear predictor whenever $U(s, s) \ne 0$ for all $s < t$.
  - **Unconditional diagonal and loss inequalities**: `Papers.arxiv_2610_08231.choleskyBlockDiag_sq_le`, `Papers.arxiv_2610_08231.lossWSICBlock_le_lossWRTNBlock`, `Papers.arxiv_2610_08231.lossWSIC_le_lossWRTN`, and `Papers.arxiv_2610_08231.lossWSIC_XRTN_le_lossWRTN_XRTN` establish $U_\ell(r)^2 \le \sigma_{X_\ell}^2(r)$ and $L^{\mathrm{SIC}} \le L^{\mathrm{RTN}}$ directly from $U^\top U = \Sigma_X$.

## Source & Attribution

- **Title**: *OSFP4: Joint Optimization of Diagonal Smoothing and Block Scales for NVFP4 Quantization*
- **Author(s)**: Neriah Ben David, Ori Meir, Or Ordentlich
- **Copyright**: Copyright © 2026 Neriah Ben David, Ori Meir, Or Ordentlich (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2610.08231 (`arXiv:2610.08231v2`); arXiv cs.AI (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All declarations reside in `namespace Papers.arxiv_2610_08231` and are proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, zero external megatheorems, and zero open-conjecture hypotheses.

The formalization covers all mathematical definitions, lemmas, propositions, loss derivations, optimization formulations, and quantization algorithms in Sections 2–3 and Appendices A–D of `arXiv:2610.08231v2`:
- Smoothed multiplicatively dithered FP4 E2M1 quantization error $\phi(x)$, tie-breaking invariance, logarithmic integral identity (Proposition 1), continuity at $0$, deterministic scale derandomization and plateau optimality on $\mathcal{I}_{\mathrm{FP4}} = [7/4, 7]$ (Lemma 1), and exact closed form $\phi_{\min} = 1 - \frac{24}{35 \ln 2} \approx 0.010723$.
- Block-16 diagonally smoothed matrix-product error decomposition, probabilistic RTN Frobenius-norm expectations under independent zero-mean unit-variance noise, trace and Cholesky least-squares SIC reformulations, positive-definite damped Cholesky existence ($\Sigma_X + \lambda I_n$), unconditional domination $L^{\mathrm{SIC}} \le L^{\mathrm{RTN}}$, and Gaussian prediction-variance conditioning theorems.
- Block-decoupling optimality across all four OSFP4 setups (`W-RTN`, `W-SIC`, `W-RTN/X-RTN`, `W-SIC/X-RTN`), Appendix C normalized objectives $\mathcal{J}_{W_\ell}$ and $\mathcal{J}_{X_\ell}$, log-scale lookup-table chain rule, 80-step Adam updates via `Optimization.adamFeedback` (`PaperLib.Optimization.FirstOrder.Adam`), geometric-mean gauge canonicalization, global FP32 activation multiplier recovery, candidate E4M3 search window $\mathcal{C}_{\mathrm{scale}}^+(\gamma)$ coverage, deterministic RTN E4M3 scale selection, the `NVFP4 SIC` procedure (Appendix B) with high-resolution SIC expectation, and the `NVFP4 SIC with Optimized E4M3` procedure (Appendix D) with intra-block causal cancellation.

Empirical large language model accuracy, WikiText-2 perplexity, inference latency/throughput, and ablation benchmarks in Section 4 and Appendices E–I are experimental evaluations outside theorem scope.

## Module Structure

| Module | Contents |
|:--- |:--- |
| `Papers/arxiv_2610_08231.lean` | Top-level umbrella module re-exporting all paper modules. |
| `Papers/arxiv_2610_08231/Defs.lean` | FP4 E2M1, OCP FP8 E4M3, and $E\infty M1$ constellations; nearest-neighbor and dithered quantizers; $\phi$, $\phi_{\min}$, $\mathcal{I}_{\mathrm{FP4}}$; block-16 matrix partitioning, diagonal smoothing, and RTN/SIC loss functions. |
| `Papers/arxiv_2610_08231/SmoothedFP4.lean` | Decision boundaries, tie-breaking invariance, `IsUniform` expectation bridges, Proposition 1 (Appendix A), continuity of $\phi$, Lemma 1 (Section 2.1, Appendix A), plateau sharpness, and closed form $\phi_{\min} = 1 - 24/(35\ln 2)$. |
| `Papers/arxiv_2610_08231/MatrixLoss.lean` | Exact smoothed MatMul error identities, probabilistic RTN Frobenius expectations, SIC trace/Cholesky identities, damped Cholesky existence, $L^{\mathrm{SIC}} \le L^{\mathrm{RTN}}$, and Gaussian MMSE conditioning analysis. |
| `Papers/arxiv_2610_08231/Algorithms.lean` | Block-decoupling optimality, Appendix C normalized objectives, lookup-table derivatives, Adam trajectory, gauge canonicalization, global FP32 activation scale, E4M3 window coverage, RTN scale selection, Appendix B `NVFP4 SIC`, Appendix D `NVFP4 SIC with Optimized E4M3`, and joint non-vacuous pipeline instantiation. |

## Key Formalized Results

| Source item (`OSFP4_Rev_main.tex`) | Lean declaration(s) (`Papers.arxiv_2610_08231.*`) |
|:--- |:--- |
| Proposition 1 (Appendix A, Eq. (28)) | `phi_two_rpow_eq_intervalIntegral` |
| Continuity of $\phi$ at $0$ (Section 2.1, Eq. (2)) | `continuous_phi`, `phi_eq_one_of_abs_lt_quarter` |
| Lemma 1, Part 1 (Section 2.1, Eq. (8); Section 3) | `exists_beta_deterministic_fp4_mse_le`, `exists_gamma_weighted_fp4_mse_le` |
| Lemma 1, Part 2 (Section 2.1; Appendix A) | `phi_even`, `phiMin_eq_expectation`, `phiMin_le_phi`, `phi_eq_phiMin_of_mem_fp4PlateauInterval`, `isLeast_range_phi`, `phi_eq_phiMin_iff`, `phiMin_eq_closed_form`, `abs_phiMin_sub_approx_lt` |
| Smoothed MatMul error (Section 2.2, Eq. (13); Appendix B) | `matmul_quant_error_eq`, `matmul_quant_error_eq_sum_blocks`, `matmul_quant_error_w4a16`, `frobenius_norm_matmul_quant_error_sub_le` |
| RTN Frobenius expectations (Section 2.2, Eqs. (16), (18); Appendix B) | `integral_frobenius_sq_rtnRandWeightBlock`, `integral_frobenius_sq_rtnRandWeight`, `integral_frobenius_sq_rtnRandActBlock`, `integral_frobenius_sq_rtnRandAct`, `integral_frobenius_sq_firstOrder_rtn` |
| SIC Cholesky reformulation & damping (Section 2.2, Eq. (21); Appendix C) | `trace_mul_act_transpose_eq`, `cholesky_target_eq`, `frobenius_norm_sq_eq_cholesky_norm_sq`, `cholesky_error_norm_sq_eq_target_sub`, `posDef_dampedSigmaX_osfp4`, `exists_upperTriangular_cholesky` |
| SIC vs. RTN domination (Section 2.2, Eq. (23); Appendix B) | `choleskyBlockDiag_sq_le`, `lossWSICBlock_le_lossWRTNBlock`, `lossWSIC_le_lossWRTN`, `lossWSIC_XRTN_le_lossWRTN_XRTN` |
| Block-decoupling optimality (Section 2.2, Eqs. (24)–(27)) | `isMinOn_lossWRTN_iff`, `isMinOn_lossWSIC_iff`, `isMinOn_lossWRTN_XRTN_iff`, `isMinOn_lossWSIC_XRTN_iff` |
| Continuous scale optimization, Adam & gauge normalization (Appendix C) | `normObjWeightBlock_eq_lossWRTNBlock_div`, `normObjWeightBlock_eq_lossWSICBlock_div`, `normObjActBlock_eq_lossXRTNBlock_div`, `hasDerivAt_lerpCell_weight_logA`, `hasDerivAt_lerpCell_weight_logB`, `hasDerivAt_lerpCell_act_logA`, `hasDerivAt_lerpCell_act_logC`, `osfp4AdamRun_invariants_and_step`, `canonicalizeGroupScales_spec`, `activationCalibMax_eq_channel_max`, `activationGlobalMult_spec` |
| E4M3 search window & RTN scale selection (Section 3; Appendix D) | `Icc_two_mul_subset_search_interval`, `cScalePlus_nonempty`, `selectGammaFinalRTN_spec` |
| `NVFP4 SIC` algorithm & high-resolution SIC loss (Appendix B) | `nvfp4SIC`, `nvfp4SIC_residual_eq`, `nvfp4SIC_causal_decomp`, `highRes_sic_expected_loss_eq` |
| `NVFP4 SIC with Optimized E4M3` & intra-block causal cancellation (Appendix D) | `nvfp4SICWithE4M3Opt`, `nvfp4SICWithE4M3Opt_spec`, `nvfp4SICWithE4M3Opt_yApprox_eq`, `osfp4_joint_pipeline_nonvacuous` |
