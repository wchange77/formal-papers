# Formalization of `arXiv:2607.09683v1`

Lean 4 formalization of the mathematical theory and statistical inference framework in
*Ablation, Statistical Inference, and Validation for KV-Cache Compression* (`arXiv:2607.09683v1`).

## Formalization Notes

All items below refer to the compiled LaTeX source
`kvcache_compression_benchmark.tex` (`arXiv:2607.09683v1`, *Ablation,
Statistical Inference, and Validation for KV-Cache Compression* by Paolo D'Alberto, Ashish
Siarasao / LaTeX: Ashish Sirasao, Elliott Delaye, and Rajeev Patwari). Each discrepancy is backed by
compiling Lean 4 counterexamples and amended statements in `Papers.arxiv_2607_09683`, proved in
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

### 1. Range of the 2D Error Metric $d_2$

- **Source location**: Section 2 (Background, Eq. (2), lines 228–234 of `arXiv:2607.09683v1`).
- **Source statement**: After defining
  $$d_2 = \sqrt{(1 - \mathrm{cosine}(T, \hat{T}))^2 + \mathrm{NF}^2}, \qquad \mathrm{NF} = \frac{\mathrm{relMSE}_T}{1 + \mathrm{relMSE}_T},$$
  line 234 states: `"$d_2 \in [0, \sqrt{2}]$; lower is better."`
- **Note**: For nonzero matrices $T, \hat{T}$, Cauchy–Schwarz restricts $\mathrm{cosine}(T, \hat{T})$ to $[-1, 1]$ rather than $[0, 1]$, so $1 - \mathrm{cosine}(T, \hat{T})$ lies in $[0, 2]$ while $\mathrm{NF} \in [0, 1)$. Whenever $\mathrm{cosine}(T, \hat{T}) < 0$ (which occurs for anti-correlated outputs; indeed Section 7, line 537 and Figure 4 report $d_2 = 1.62 > \sqrt{2}$), $d_2$ can exceed $\sqrt{2}$ and approach $\sqrt{2^2 + 1^2} = \sqrt{5}$.
- **Lean counterexamples** (`Papers/arxiv_2607_09683/AttentionAndMetrics.lean`):
  - `d2Metric_neg_self` and `sqrt_two_lt_d2Metric_neg_self`: for any nonzero matrix $T$, $d_2(T, -T) = 2\sqrt{29}/5 \approx 2.154 > \sqrt{2}$.
  - `tendsto_d2Metric_neg_smul`: for any nonzero $T$, $d_2(T, -c T) \to \sqrt{5}$ as $c \to \infty$, establishing $[0, \sqrt{5})$ as the sharp range.
  - `exists_attention_d2Metric_gt_sqrt_two` and `exists_attention_d2Metric_gt_sqrt_two_of_K`: explicit nonzero $2 \times 2$ scaled dot-product attention matrices $(Q, K, V, \hat{V})$ and key-only perturbed $(Q, K, \hat{K}, V)$ satisfying $\sqrt{2} < d_2(T, \hat{T})$.
- **Amended statements** (`Papers/arxiv_2607_09683/AttentionAndMetrics.lean`):
  - `d2Metric_lt_sqrt_two_of_cosineSim_nonneg`: under $\mathrm{cosine}(T, \hat{T}) \ge 0$, $d_2(T, \hat{T}) < \sqrt{2}$.
  - `d2Metric_lt_sqrt_five` and `d2Metric_le_sqrt_five`: unconditionally, $0 \le d_2(T, \hat{T}) < \sqrt{5}$.

---

### 2. Printed Asymmetric SQ-QJL Score Estimator Formula

- **Source location**: Section 2 (Background, lines 218–222 of `arXiv:2607.09683v1`), cross-referenced with Section 3.2 (line 313).
- **Source statement**: Lines 219–222 write:
  $$\mathrm{score}(q, k) = \langle q_Z, z_k \rangle + \frac{\sqrt{\pi/2}}{m}\|e_z\|\, q_Z^\top S\, \mathrm{sign}(z_k - \hat{z}_k)^\top S,$$
  where $S \in \{-1, +1\}^{m \times d_{\mathrm{eff}}}$ and $q_Z = \mathbf{U}_K^\top q$.
- **Discrepancies**:
  1. **Unquantized leading term**: Using the exact projected key $z_k$ rather than the quantized key $\hat{z}_k$ in the leading inner product shifts the expectation of the score estimator to $2\langle q_Z, z_k\rangle - \langle q_Z, \hat{z}_k\rangle$ whenever the QJL residual correction is unbiased for $\langle q_Z, z_k - \hat{z}_k\rangle$.
  2. **Matrix dimensions and placement of $\mathrm{sign}$**: With $q_Z \in \mathbb{R}^{d_{\mathrm{eff}}}$ and $S \in \mathbb{R}^{m \times d_{\mathrm{eff}}}$, the product $q_Z^\top S$ requires $m = d_{\mathrm{eff}}$, which is incompatible with the paper's benchmark setting $m = 64$, $d_{\mathrm{eff}} = 8$ (Section 3.2, line 313). Moreover, applying $\mathrm{sign}$ to $z_k - \hat{z}_k$ before multiplying by $S$ produces the biased bilinear expression $(q_Z^\top S) \cdot (\mathrm{sign}(z_k - \hat{z}_k)^\top S)$ instead of projecting the residual first as $\mathrm{sign}(S(z_k - \hat{z}_k))$.
  3. **Gaussian vs. finite-dimensional Rademacher scaling**: With finite-dimensional Rademacher matrices $S \in \{-1, +1\}^{m \times d}$ and normalization factor $\sqrt{\pi/2}$, exact unbiasedness does not hold on general vectors (e.g., on coordinate basis vectors in $\mathbb{R}^2$, where $\mathbb{E}[\mathrm{qjlSingleEst}] = \sqrt{\pi/2} \neq 1$), whereas i.i.d. standard Gaussian projection rows $S_r \sim \mathcal{N}(0, I)$ achieve exact unbiasedness in every dimension.
- **Lean counterexamples** (`Papers/arxiv_2607_09683/TurboQuantAndQJL.lean`):
  - `sqQjlScorePrinted_biased`: proves $\mathbb{E}[\mathrm{sqQjlScorePrinted}] = 2\langle q_Z, z_k\rangle - \langle q_Z, \hat{z}_k\rangle$ for all $d_{\mathrm{eff}}$ and exhibits a concrete $d_{\mathrm{eff}} = 2$ vector tuple where this expectation differs from $\langle q_Z, z_k\rangle$.
  - `sqQjlScorePrinted_shape_ne`: records the $m \neq d_{\mathrm{eff}}$ dimension mismatch ($64 \neq 8$).
  - `sqQjlScorePrintedLiteral_biased`: on $d_{\mathrm{eff}} = 2$, shows that applying $\mathrm{sign}$ before $S$ yields expectation $\sqrt{\pi} \neq 1 = \langle q_Z, z_k\rangle$ under i.i.d. standard Gaussian rows even when the leading term uses $\hat{z}_k$.
  - `rademacher_qjlSingleEst_biased_fin_two`: shows that product Rademacher rows on $\mathbb{R}^2$ give single-projection QJL expectation $\sqrt{\pi/2} \neq 1$ on $q = e = (1, 0)$.
- **Repaired estimator and theorems** (`Papers/arxiv_2607_09683/TurboQuantAndQJL.lean`):
  - `sqQjlScore`: replaces the leading term with $\langle q_Z, \hat{z}_k\rangle$ and uses $(S q_Z) \cdot \mathrm{sign}(S e_z)$ for $S \in \mathbb{R}^{m \times d_{\mathrm{eff}}}$.
  - `integral_sqQjlScore` and `variance_sqQjlScore`: prove exact unbiasedness $\mathbb{E}[\mathrm{sqQjlScore}] = \langle q_Z, z_k\rangle$ and exact variance $\bigl(\frac{\pi}{2}\|q_Z\|^2\|z_k - \hat{z}_k\|^2 - \langle q_Z, z_k - \hat{z}_k\rangle^2\bigr)/m$ under i.i.d. standard Gaussian projection rows (`1 ≤ m`).

---

### 3. Convexity Phrasing for Softmax in Jensen Amplification

- **Source location**: Section 5 (Results II: Statistical Validation, paragraph "Jensen's inequality", line 435 of `arXiv:2607.09683v1`).
- **Source statement**: Line 435 states: `"The softmax is convex in its argument: $\mathbb{E}[\exp(s + \varepsilon)] = \exp(s) \cdot \exp(\sigma^2/2)$."`
- **Note**: The identity $\mathbb{E}[\exp(s + \varepsilon)] = \exp(s) \cdot \exp(\sigma^2/2)$ reflects the strict convexity of the unnormalized exponential function $\exp(\cdot)$ on $\mathbb{R}$ (and convexity of the log-normalizer $\mathrm{logSumExp}$ on $\mathbb{R}^S$). For $S \ge 2$, the normalized softmax coordinate map $z \mapsto \exp(z_0) / \sum_j \exp(z_j)$ is neither convex nor concave on $\mathbb{R}^S$: along the slice $x \mapsto \mathrm{softmax}(x, 0)_0 = (1 + e^{-x})^{-1}$, it is strictly concave on $[0, \infty)$ and strictly convex on $(-\infty, 0]$.
- **Lean counterexamples** (`Papers/arxiv_2607_09683/JensenSoftmax.lean`):
  - `strictConcaveOn_softmax_fin2_Ici` and `strictConvexOn_softmax_fin2_Iic`: establish opposite curvatures on $[0, \infty)$ and $(-\infty, 0]$.
  - `not_convexOn_softmax_univ` (via `softmax_midpoint_zero_four` on `![0, 0]` and `![4, 0]`) and `not_concaveOn_softmax_univ` (via `softmax_midpoint_neg_four_zero` on `![-4, 0]` and `![0, 0]`): prove normalized softmax on `Fin 2 → ℝ` is neither convex nor concave.
- **Amended statements** (`Papers/arxiv_2607_09683/JensenSoftmax.lean`):
  - `strictConvexOn_exp_univ` and `convexOn_logSumExp_univ`.
  - `integral_exp_add_gaussianReal`, `exp_lt_integral_exp_add_gaussianReal`, `exp_le_integral_exp_add_of_zero_mean`, and `exp_lt_integral_exp_add_of_nonconst`: formalizing Jensen amplification through the exponential numerator $\exp(s + \varepsilon)$.

---

### 4. Boundary Tie-Breaking in Proposition 1 at $\sigma_{\max}^2 / \sigma_{\min}^2 = 4$

- **Source location**: Section 6 (Results III: Water-Filling, Proposition 1, lines 461–468, and Figure 3 caption, lines 489–491 of `arXiv:2607.09683v1`).
- **Source statement**: Proposition 1 states that `"Integer greedy water-filling returns uniform allocation $b_k = b$ for all $k \in \{1, \ldots, d_{\mathrm{eff}}\}$ whenever $\sigma_{\max}^2 / \sigma_{\min}^2 \le 4$"` (and Figure 3 caption repeats the non-strict condition $\sigma_{\max}^2 / \sigma_{\min}^2 \le 4$).
- **Note**: At the exact boundary $\sigma_{\max}^2 / \sigma_{\min}^2 = 4$, a coordinate with variance $\sigma_{\min}^2$ at $b_k$ bits and a coordinate with variance $\sigma_{\max}^2 = 4 \sigma_{\min}^2$ at $b_k + 1$ bits yield identical marginal distortion reductions:
  $$\frac{3}{4}\sigma_{\min}^2 4^{-b_k} = \frac{3}{4}\sigma_{\max}^2 4^{-(b_k + 1)}.$$
  Thus, while the uniform allocation $b_k = b$ is indeed a global minimizer (`prop_wf_uniform_of_le`) and is returned by greedy allocators that break ties toward fewer bits (`greedyWaterFillMinBits`), a standard greedy allocator that breaks ties by smallest coordinate index (`greedyWaterFillFirstIdx`) can return a non-uniform global minimizer at ratio $4$. Under the strict inequality $\sigma_{\max}^2 / \sigma_{\min}^2 < 4$, every greedy trace is uniquely uniform (`prop_wf_uniform_of_strict`).
- **Lean counterexample** (`Papers/arxiv_2607_09683/WaterFilling.lean`):
  - `prop_wf_boundary_tieBreak_counterexample`: with $d_{\mathrm{eff}} = 2$, $\sigma^2 = (4, 1)$ (ratio $4$), $b_{\mathrm{tail}} = 2$, and $b = 3$ (budget $B = 6$), `greedyWaterFillFirstIdx` returns `(4, 2) ≠ (3, 3)` (both attaining optimal distortion $5/64$), whereas `greedyWaterFillMinBits` returns `(3, 3)`.
- **Amended statements** (`Papers/arxiv_2607_09683/WaterFilling.lean`):
  - `prop_wf_uniform_of_strict_ratio` and `prop_wf_uniform_of_strict`: for $\sigma_{\max}^2 / \sigma_{\min}^2 < 4$, every greedy trace returns `fun _ ↦ b` and `fun _ ↦ b` is the unique global minimizer.
  - `prop_wf_uniform_of_le_ratio` and `prop_wf_uniform_of_le`: for $\sigma_{\max}^2 / \sigma_{\min}^2 \le 4$, `fun _ ↦ b` is a global minimizer and is returned by `greedyWaterFillMinBits`.
  - `prop_wf_nonuniform_of_gt_ratio` and `prop_wf_nonuniform_of_gt`: for $\sigma_{\max}^2 / \sigma_{\min}^2 > 4$ and $b_{\mathrm{tail}} < b$, `fun _ ↦ b` is neither a global minimizer nor reachable by any greedy trace.

---

### 5. Upper Cap $d_{\mathrm{eff}} \le d_{\mathrm{eff}}^{\max}$ vs. Participation-Ratio Underestimation

- **Source location**: Section 7 (Results IV: Eigenvalue Sensitivity in SQ Calibration, lines 569–572 of `arXiv:2607.09683v1`).
- **Source statement**: Lines 569–572 state: `"Additionally, the known rank of each synthetic regime is passed as a hard cap $d_{\mathrm{eff}} \leq d_{\mathrm{eff}}^{\max}$, correcting cases where the participation ratio underestimates the true rank (e.g.\ lowrank\_steep with exponentially decaying eigenvalues gives $\mathrm{PR}=3$ instead of the true rank $4$)."`
- **Note**: Imposing an upper cap $\min(\mathrm{PR}, d_{\mathrm{eff}}^{\max})$ prevents overestimation above $d_{\mathrm{eff}}^{\max}$ (for instance, keeping $d_{\mathrm{eff}} \le 8$ when a spurious tail eigenvalue inflates $\mathrm{PR}$ to $9$), but cannot raise an underestimate: whenever $\mathrm{PR} < d_{\mathrm{eff}}^{\max}$, $\min(\mathrm{PR}, d_{\mathrm{eff}}^{\max}) = \mathrm{PR} < d_{\mathrm{eff}}^{\max}$. Correcting an underestimate such as $\mathrm{PR} = \mathrm{round}(45/17) = 3 < 4$ on `lowrank_steep` requires either replacing $\mathrm{PR}$ with $d_{\mathrm{eff}}^{\max}$ or using a lower-bounded / spectral-gap criterion (such as `spectralGapDim`, which retains all $4$ dimensions on `lowrank_steep`).
- **Lean counterexamples** (`Papers/arxiv_2607_09683/SpectralCalibration.lean`):
  - `min_lt_of_lt`: for all `pr dMax : ℕ` with `pr < dMax`, `min pr dMax = pr < dMax`.
  - `empCov_lowrankSteepCal` and `lowrankSteep_hardCap_preserves_underestimate`: exhibits the rank-$4$ calibration matrix `lowrankSteepCal` realizing `lowrankSteepSpectrum = ![1, 1/2, 1/4, 1/8]`, verifies `participationRatioMat (empCov lowrankSteepCal) = 45 / 17` and `effectiveDim (empCov lowrankSteepCal) = 3`, and proves `min (effectiveDim (empCov lowrankSteepCal)).toNat 4 = 3 < 4`.
- **Amended criterion** (`Papers/arxiv_2607_09683/SpectralCalibration.lean`):
  - `spectralGapDim_lowrankSteep`: proves `spectralGapDim lowrankSteepSpectrum 10 4 = 4` (retaining the full rank $4$ when the spectral-gap criterion $\lambda_{k-1}/\lambda_k > 10$ is applied with upper cap $4$ without intersecting against $\mathrm{PR}$).

---

### 6. Modeling Clarifications (`snr_err` Coordinate and WHT Beta Marginals)

- **6D Error-Space `snr_err` formula** (Section 2, lines 244–250; Section 8.1, lines 753–794 of `arXiv:2607.09683v1`): The paper introduces the six error-space coordinates $\mathrm{snr\_err}_K, \mathrm{dir\_err}_K, \mathrm{snr\_err}_V, \mathrm{dir\_err}_V, \mathrm{snr\_err}_T, \mathrm{dir\_err}_T$ and plots numerical values in $[0, 1)$ (with $0$ at the Shannon/Lloyd-Max origin) without printing an explicit algebraic formula for $\mathrm{snr\_err}$. In [`AttentionAndMetrics.lean`](Papers/arxiv_2607_09683/AttentionAndMetrics.lean), `snrErr snr snrRef := 1 - snr / snrRef` models the linear-scale relative SNR drop (`snrErr_self`, `snrErr_nonneg`, `snrErr_le_one`).
- **WHT Beta marginals** (Section 2, lines 177–180 of `arXiv:2607.09683v1`): The paper states that $y = \mathrm{WHT}(k \odot s)/\sqrt{d}$ is *"approximately $\mathrm{Beta}((d-1)/2,(d-1)/2)$ distributed for any $k$ on the unit sphere."* In [`TurboQuantAndQJL.lean`](Papers/arxiv_2607_09683/TurboQuantAndQJL.lean), `hasLaw_tqRotate_uniformSphereMeasure`, `hasLaw_tqRotate_coord_uniformSphereMeasure`, and `variance_centered_beta_sphere` prove exact centered $\mathrm{Beta}((2^j - 1)/2, (2^j - 1)/2)$ coordinate marginals (mean $0$, variance $1/2^j$) when pushing forward `uniformSphereMeasure` under `tqRotate j s`, while `integral_tqRotate_rademacher` and `integral_sq_tqRotate_rademacher_of_norm_eq_one` prove that for any fixed unit vector $k$, random Rademacher signs $s \in \{-1, +1\}^{2^j}$ induce a finitely supported law with the matching mean $0$ and second moment $1/2^j$.

## Source & Attribution

- **Title**: *Ablation, Statistical Inference, and Validation for KV-Cache Compression*
- **Author(s)**: Paolo D'Alberto, Ashish Siarasao, Elliott Delaye, Rajeev Patwari *(note: the compiled LaTeX title block in `kvcache_compression_benchmark.tex`, line 56, spells the second author's surname "Ashish Sirasao", while `arxiv_metadata.json` and `SOURCE_LICENSE.txt` record "Ashish Siarasao")*
- **Copyright**: Copyright © 2026 Paolo D'Alberto, Ashish Siarasao, Elliott Delaye, Rajeev Patwari (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.09683 (`arXiv:2607.09683v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

- **Axioms**: Every formalized definition, theorem, lemma, and counterexample in `Papers.arxiv_2607_09683` is proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no imported external axiom pillars or open-conjecture assumptions.
- **Formalized mathematics vs. empirical benchmark tables**: The paper combines deductive mathematical analysis (attention operators, error geometry, storage accounting, Walsh–Hadamard rotation and Beta marginals, Lloyd-Max monotone descent, Gaussian QJL unbiasedness and $1/m$ variance decay, Jensen amplification vs. V-path linearity, water-filling optimality thresholds, participation ratio and spectral-gap calibration, heavy-tailed Student-$t(\nu = 3)$ moment divergence, subspace projection bounds, Kolmogorov–Smirnov statistics, empirical 6D energy distance, attention KL divergence, and top-$k$ recall) with empirical benchmark sweeps executed on AMD MI100 GPUs (HIP/C++, `mt19937`) and Python (PCG64) over 200 random trials across $d \in \{64, 128, 256\}$, $S \in \{64, \dots, 4096\}$, and $b \in \{2, \dots, 7\}$ (Figures 1–8 and Tables 1–5). The deductive mathematical results, structural regime properties, and counterexamples are completely formalized; the empirical hardware timing/accuracy measurements and experimental $p$-values are outside deductive formalization.

## Module Overview & Source Correspondence

| Module | Compiled Source (`kvcache_compression_benchmark.tex`, `arXiv:2607.09683v1`) | Key Formalized Declarations |
|:--- |:--- |:--- |
| [`AttentionAndMetrics.lean`](Papers/arxiv_2607_09683/AttentionAndMetrics.lean) | Section 2 (Eqs. (1)–(2), lines 170–248), Section 3.2 (lines 315–326), Section 8.1–8.2 (Table 5, lines 803–867) | `kvAttention`, `kvAttentionMatrix`, `kvAttention_add_V`, `kvAttention_mem_convexHull`, `relMSE`, `cosineSim`, `perTokenCosine`, `normFactor`, `d2Metric`, `d2Metric_lt_sqrt_two_of_cosineSim_nonneg`, `d2Metric_lt_sqrt_five`, `d2Metric_neg_self`, `tendsto_d2Metric_neg_smul`, `exists_attention_d2Metric_gt_sqrt_two`, `exists_attention_d2Metric_gt_sqrt_two_of_K`, `relMSEK`, `relMSEV`, `snrErr`, `dirErr`, `errorPoint6D`, `tqBitsPerCache`, `sqBitsPerCache`, `storageByteDiff`, `sq_relative_saving_at_three`, `sq3_tq2_byte_gaps`, `replacement_byte_diffs_at_64` |
| [`TurboQuantAndQJL.lean`](Papers/arxiv_2607_09683/TurboQuantAndQJL.lean) | Section 2 (lines 177–189, 218–222), Section 4 (Results I: TQ Ablation, lines 358–375), Section 5 (Results II: Statistical Validation, lines 436–450) | `IsSignVec`, `signFlip`, `wht`, `wht_wht`, `tqRotate`, `tqUnrotate`, `tqRotateIsometry`, `hasLaw_tqRotate_uniformSphereMeasure`, `hasLaw_tqRotate_coord_uniformSphereMeasure`, `variance_centered_beta_sphere`, `integral_tqRotate_rademacher`, `integral_sq_tqRotate_rademacher_of_norm_eq_one`, `scalarLloydQuantize`, `scalarLloydStep`, `scalarLloyd_mse_step_le`, `scalarLloyd_mse_iterate_antitone`, `tqQjlCorrection`, `sqQjlScore`, `qjlSingleEst`, `qjlAvgEst`, `integral_qjlSingleEst`, `variance_qjlSingleEst`, `integral_qjlAvgEst`, `variance_qjlAvgEst_le`, `integral_sqQjlScore`, `variance_sqQjlScore`, `sqQjlScorePrinted_biased`, `sqQjlScorePrinted_shape_ne`, `sqQjlScorePrintedLiteral_biased`, `rademacher_qjlSingleEst_biased_fin_two` |
| [`JensenSoftmax.lean`](Papers/arxiv_2607_09683/JensenSoftmax.lean) | Section 2 (lines 188–192), Section 4 (lines 367–374), Section 5 (Results II: Statistical Validation, lines 435–450) | `strictConvexOn_exp_univ`, `convexOn_logSumExp_univ`, `softmax_fin2_slice_eq_inv`, `strictConcaveOn_softmax_fin2_Ici`, `strictConvexOn_softmax_fin2_Iic`, `not_convexOn_softmax_univ`, `not_concaveOn_softmax_univ`, `integral_exp_add_gaussianReal`, `integral_exp_add_of_hasLaw_gaussianReal`, `exp_lt_integral_exp_add_gaussianReal`, `integral_exp_add_lt_of_inv_proj_lt`, `exp_le_integral_exp_add_of_zero_mean`, `exp_lt_integral_exp_add_of_nonconst`, `integral_exp_add_lt_of_residual_norm_lt`, `integral_vPath_eq_sum`, `integral_vPath_softmax_eq_sum` |
| [`WaterFilling.lean`](Papers/arxiv_2607_09683/WaterFilling.lean) | Section 2 (lines 216–218), Section 6 (Results III: Water-Filling, Proposition 1, lines 461–495) | `bitAllocDistortion`, `bitAllocDistortion_eq_zpow`, `IsFeasibleBitAlloc`, `marginalGain`, `IsGreedyWaterFillStep`, `IsGreedyWaterFillTrace`, `greedyWaterFillMinBits`, `greedyWaterFillFirstIdx`, `prop_wf_uniform_of_strict_ratio`, `prop_wf_uniform_of_strict`, `prop_wf_uniform_of_le_ratio`, `prop_wf_uniform_of_le`, `prop_wf_nonuniform_of_gt_ratio`, `prop_wf_nonuniform_of_gt`, `prop_wf_boundary_tieBreak_counterexample`, `lowrank_steep_waterfill_activates` |
| [`SpectralCalibration.lean`](Papers/arxiv_2607_09683/SpectralCalibration.lean) | Section 2 (lines 209–216), Section 3.1 (Table 1), Section 7 (Results IV: Eigenvalue Sensitivity, lines 502–579), Section 8 & Section 8.1 (Table 4, lines 622–798) | `empCov`, `isHermitian_empCov`, `posSemidef_empCov`, `rank_empCov_le_min`, `eigenvalues₀_empCov_nonneg`, `participationRatio`, `participationRatioMat`, `effectiveDim`, `participationRatioMat_eq_participationRatio_eigenvalues`, `one_le_participationRatio`, `participationRatio_le_card_support`, `isotropic_effectiveDim_and_empCov_self_limit`, `lowrankSteepSpectrum`, `lowrankSteepCal`, `participationRatio_lowrankSteepSpectrum`, `lowrankSteep_hardCap_preserves_underestimate`, `hasSpectralGap`, `spectralGapDim`, `spectralGapDim_eq_signalRank_of_gap`, `calibration_spurious_eig_witness`, `calibration_spurious_eig_128_witness`, `fattail_mean_zero`, `fattail_variance_eq_three`, `fattail_not_integrable_cube_fourth`, `fattail_not_integrable_exp_mul`, `subspace_proj_pythagoras`, `subspace_proj_irreversible`, `subspace_orth_pythagoras`, `exists_better_cache_worse_output` |
| [`ValidationStatistics.lean`](Papers/arxiv_2607_09683/ValidationStatistics.lean) | Section 2 (lines 244–255), Section 5 (Results II: Statistical Validation, Table 2, lines 388–421), Section 8.1 (Figures 6–7) | `twoSampleKS`, `twoSampleKS_nonneg`, `twoSampleKS_le_one`, `twoSampleKS_eq_zero_iff`, `twoSampleKS_comp_strictMono`, `errorSpaceEnergyDistSq`, `errorSpaceEnergyDistSq_nonneg`, `errorSpaceEnergyDistSq_eq_zero_iff`, `errorSpaceEnergyDistSq_isometry`, `errorSpaceEnergyDistSq_perm`, `attentionRowMeasure`, `attentionRowKL`, `klDiv_attentionRowMeasure_eq_ofReal`, `klDiv_attentionRowMeasure_ne_top`, `attentionRowKL_nonneg`, `attentionRowKL_eq_zero_iff`, `meanAttentionKL`, `topKSet`, `topKSet_card`, `topKRecall`, `topKRecall_nonneg`, `topKRecall_le_one`, `topKRecall_eq_one_of_strictMono`, `tqRotate_preserves_attention`, `kvCache_end_to_end_pipeline_witness` |

## Verification

To build and verify the complete formalization locally:

```bash
lake build
lake exe runLinter --no-build \
  Papers.arxiv_2607_09683.AttentionAndMetrics \
  Papers.arxiv_2607_09683.TurboQuantAndQJL \
  Papers.arxiv_2607_09683.JensenSoftmax \
  Papers.arxiv_2607_09683.WaterFilling \
  Papers.arxiv_2607_09683.SpectralCalibration \
  Papers.arxiv_2607_09683.ValidationStatistics
lake exe module-system \
  Papers.arxiv_2607_09683.AttentionAndMetrics \
  Papers.arxiv_2607_09683.TurboQuantAndQJL \
  Papers.arxiv_2607_09683.JensenSoftmax \
  Papers.arxiv_2607_09683.WaterFilling \
  Papers.arxiv_2607_09683.SpectralCalibration \
  Papers.arxiv_2607_09683.ValidationStatistics
lake exe axioms --module Papers.arxiv_2607_09683.ValidationStatistics
```
