# LampAttention: Look-Ahead Mixed-Precision FlashAttention for Dedicated Accelerators

## Formalization Notes

The notes below record three mathematical discrepancies identified while formalizing Stanislav Budzinskiy, Marian Gloser, Tolunay Yilmaz, Ying Hong Tham, Yuanyi Lin, Wenyi Fang, Fan Wu, and Philipp Petersen, *LampAttention: Look-Ahead Mixed-Precision FlashAttention for Dedicated Accelerators* (`arXiv:2609.39361v1`), together with explicit Lean 4 counterexamples and amended statements.

---

### 1. Higham Amplification Factor in Floating-Point $\ell_1$-Normalization (Subsection 2.1, Equation `(1)`)

- **Source location**: Subsection 2.1, Equation `(1)` (`\label{eq:first_term_bound}`, lines 180–183 of `main.tex` in `arXiv:2609.39361v1`).
- **Note**: For $\mathbf{z} \in \mathbb{R}_+^{n+m}$, the paper states the normalization error bound
  $$|\mathsf{fl}(\eta(\mathbf{z})) - \eta(\mathbf{z})| \le \gamma_{\eta, m+1} \eta(\mathbf{z}) + (1 + \gamma_{\eta, m+1}) |\eta(\mathsf{fl}(\mathbf{z})) - \eta(\mathbf{z})|, \qquad \gamma_{\eta, m+1} = \frac{(m+1) u_\eta}{1 - (m+1) u_\eta},$$
  citing standard Higham rounding bounds for evaluating $\eta(\mathbf{z}) = \mathbf{z} / \|\mathbf{z}\|_1$ on $\mathbb{R}^{n+m}$.
  - For a **general** left-to-right floating-point summation of all $n + m$ positive coordinates of $\mathsf{fl}(\mathbf{z})$, the Higham factor is $\gamma_{\eta, n+m} = \frac{(n+m)u_\eta}{1 - (n+m)u_\eta}$ rather than $\gamma_{\eta, m+1}$. When $n \ge 2$ and $u_\eta$ is non-infinitesimal, repeated absorption during the $n + m - 1$ additions of $\|\mathsf{fl}(\mathbf{z})\|_1$ can exceed the $\gamma_{\eta, m+1}$ bound even when $\mathsf{fl}(\mathbf{z}) = \mathbf{z}$.
  - The smaller factor $\gamma_{\eta, m+1}$ **does** hold when the denominator exploits the already-computed historical normalizer $\hat{\alpha} = \sum_{i=1}^n (\hat{\alpha} s_i)$ and sums only the $m + 1$ terms $\hat{\alpha} + \sum_{j=1}^m \hat{e}_j$.
- **Lean counterexample**: In [`NormalizationError.lean`](Papers/arxiv_2609_39361/NormalizationError.lean), `erratum_first_term_bound_counterexample` constructs an explicit IEEE-754 precision $p = 4$ ($u_\eta = 2^{-4} = 1/16$) instance with $n = 6$, $m = 1$, $\mathbf{x} = (0, -5\ln 2, \dots, -5\ln 2) \in \mathbb{R}^6$, and $\mathbf{y} = (-5\ln 2) \in \mathbb{R}^1$, so $\mathbf{z} = (1, 2^{-5}, \dots, 2^{-5}) \in \mathbb{R}^7$ consists of exact binary floats ($\mathsf{fl}(\mathbf{z}) = \mathbf{z}$). Left-to-right IEEE-754 round-to-nearest-even summation absorbs every $2^{-5}$ into $1$, producing $\mathsf{fl}(\|\mathbf{z}\|_1) = 1$, $\mathsf{fl}(\eta(\mathbf{z}))_0 = 1$, error $|1 - 16/19| = 3/19$, and right-hand side $\gamma_{2}(2^{-4}) \cdot (16/19) = 16/133 < 3/19$.
- **Amended formal statements**:
  - `fp_l1Norm_error_bound_repaired` in [`NormalizationError.lean`](Papers/arxiv_2609_39361/NormalizationError.lean) proves the general $(n+m)$-term bound with $\gamma_{n+m}(u_\eta)$.
  - `fp_onlineNorm_error_bound` in [`NormalizationError.lean`](Papers/arxiv_2609_39361/NormalizationError.lean) proves that accumulating the online denominator $\hat{\alpha} + \sum_{j=1}^m \hat{e}_j$ of length $m + 1$ recovers the exact $\gamma_{m+1}(u_\eta)$ bound in Equation `(1)`.

---

### 2. Sign of Off-Diagonal Entries in the Jacobian Row Sum (Appendix A)

- **Source location**: Appendix A, Proof of Proposition 1 (`\label{appendix:proof}`, lines 598–607 of `main.tex` in `arXiv:2609.39361v1`).
- **Note**: For $\mathbf{z} \in \mathbb{R}_+^{n+m}$, $\boldsymbol{\eta} = \eta(\mathbf{z})$, and $\mathbf{h} \in \{0, 1\}^{n+m}$, Appendix A writes $\mathbf{A} = \mathbf{J}_\eta(\mathbf{z})\,\mathrm{diag}(\mathbf{z})\,\mathrm{diag}(\mathbf{h}) = (\mathbf{I} - \boldsymbol{\eta}\mathbf{1}^\top)\,\mathrm{diag}(\boldsymbol{\eta})\,\mathrm{diag}(\mathbf{h})$ and then writes:
  $$|\mathbf{e}_l^\top \mathbf{A}|\,\hat{\mathbf{w}} \le \mathbf{e}_l^\top \mathbf{A}\,\mathbf{1}\,\|\hat{\mathbf{w}}\|_\infty = \Big[ \eta_l \sum_{i \neq l} \eta_i h_i + (1 - \eta_l)\eta_l h_l \Big] \|\hat{\mathbf{w}}\|_\infty.$$
  Because $\eta_l, \eta_i > 0$ and $h_i \in \{0, 1\}$, the off-diagonal entries $A_{l, i} = -\eta_l \eta_i h_i$ ($i \neq l$) are **nonpositive**, not nonnegative. Consequently, $\mathbf{e}_l^\top \mathbf{A}\,\mathbf{1} = (1 - \eta_l)\eta_l h_l - \eta_l \sum_{i \neq l} \eta_i h_i$, so both the un-abs'd inequality $|\mathbf{e}_l^\top \mathbf{A}|\,\hat{\mathbf{w}} \le \mathbf{e}_l^\top \mathbf{A}\,\mathbf{1}\,\|\hat{\mathbf{w}}\|_\infty$ and the un-abs'd identity for $\mathbf{e}_l^\top \mathbf{A}\,\mathbf{1}$ fail in general. Proposition 1 itself remains true because the entrywise absolute row sum $|\mathbf{e}_l^\top \mathbf{A}|\,\mathbf{1} = \sum_{i=1}^{n+m} |A_{l, i}|$ equals $\eta_l \sum_{i \neq l} \eta_i h_i + (1 - \eta_l)\eta_l h_l$.
- **Lean counterexample**: In [`ErrorPropagation.lean`](Papers/arxiv_2609_39361/ErrorPropagation.lean), `erratum_appendix_row_sum_counterexample` exhibits $n = 1$, $m = 1$, $\mathbf{z} = (1, 1)$, $\mathbf{h} = (0, 1)$, $\hat{\mathbf{w}} = (0, 1)$, and $l = 0$, where $\mathbf{e}_0^\top \mathbf{A}\,\mathbf{1} = -1/4 < 1/4 = |\mathbf{e}_0^\top \mathbf{A}|\,\hat{\mathbf{w}}$.
- **Amended formal statements**:
  - `appendix_row_abs_sum_eq` in [`ErrorPropagation.lean`](Papers/arxiv_2609_39361/ErrorPropagation.lean) proves the exact entrywise absolute row-sum identity $\sum_i |A_{l, i}| = \eta_l \big(\mathbf{h}^\top \boldsymbol{\eta} + h_l (1 - 2\eta_l)\big)$.
  - `proposition_error_propagation`, `mixed_precision_l1_error_repaired`, and `mixed_precision_l1_error_online` in [`ErrorPropagation.lean`](Papers/arxiv_2609_39361/ErrorPropagation.lean) prove Proposition 1 and the resulting total $\ell_1$ error propagation bounds cleanly.

---

### 3. Branch Restriction in the Look-Ahead Knapsack Equivalence (Subsection 2.4, Equations `(5)`–`(6)`)

- **Source location**: Subsection 2.4, Equations `(5)` and `(6)` (`\label{eq:lamp}` and `\label{eq:lamp_final}`, lines 265–283 of `main.tex` in `arXiv:2609.39361v1`).
- **Note**: Substituting the two-branch definition of $\mathbf{h}$ from Equation `(4)` (`\label{eq:h_via_g}`) into Equation `(5)` sets $\mathbf{h} = \mathbf{1}_{n+m}$ whenever $\mu \le \fl{y_c} + |\mu|\delta$ and $g_c = 1$ (leaving the safety margin unguarded while selecting $c$ in low precision). Consequently, Equation `(5)` and Equation `(6)` (which requires $g_c = 0$ whenever $\mu \le \fl{y_c} + |\mu|\delta$) are **not** unconditionally equivalent when the all-ones sensitivity budget $\mathbf{1}_{n+m}^\trans \diag{\mathbf{1}_{n+m} - \eta(\mathbf{z})}\eta(\mathbf{z}) = \sum_{k=1}^{n+m} (1 - \eta(\mathbf{z})_k)\eta(\mathbf{z})_k$ already does not exceed $\tau$ (for example, whenever $\tau \ge \tfrac{1}{4}$ and $n = m = 1$, since $(1-t)t + t(1-t) \le \tfrac{1}{2}$ on $[0, 1]$, or at $\tau = \tfrac{1}{2}$ for any probability distribution with $\sum_k (1 - \eta_k)\eta_k \le \tfrac{1}{2}$). Equivalence holds under either of two sharp conditions:
  1. Explicitly enforcing the stage-one recomputation rule ($\mu \le \fl{y_c} + |\mu|\delta \implies g_c = 0$, restricting $\mathbf{h}$ to the first branch of Equation `(4)` as stated on lines 277 and 288); or
  2. Requiring the threshold condition $\tau < \sum_{k=1}^{n+m} (1 - \eta(\mathbf{z})_k)\eta(\mathbf{z})_k$ so that $\mathbf{h} = \mathbf{1}_{n+m}$ is infeasible in Equation `(5)`.
- **Lean counterexample**: In [`LookAheadKnapsack.lean`](Papers/arxiv_2609_39361/LookAheadKnapsack.lean), `erratum_lamp_unrestricted_equivalence_counterexample` constructs an explicit probability vector $\eta(\mathbf{z}) = \varphi([\ln 99, 0]) = (99/100, 1/100)$ ($n = 1$, $m = 1$) with $\tau = 1/2 \in [0, 1)$, $\mu = 0$, $\fl{y_c} = 1$, $\delta = 0$, and $g = (1)$, showing that `IsLampFeasible` holds ($\sum_k (1 - \eta_k)\eta_k = 99/5000 \le 1/2$) while `IsLampFinalFeasible` fails because $\mu \le \fl{y_c} + |\mu|\delta$ forces $g_0 = 0$.
- **Amended formal statements**:
  - `isLampFinalFeasible_iff_isLampFeasible_and_branch` in [`LookAheadKnapsack.lean`](Papers/arxiv_2609_39361/LookAheadKnapsack.lean) proves the exact equivalence between Equation `(6)` (`IsLampFinalFeasible`) and Equation `(5)` (`IsLampFeasible`) conjoined with the first-branch restriction ($\mu \le \fl{y_c} + |\mu|\delta \implies g_c = 0$).
  - `isLampFeasible_iff_isLampFinalFeasible` in [`LookAheadKnapsack.lean`](Papers/arxiv_2609_39361/LookAheadKnapsack.lean) proves the equivalence under the sharp threshold assumption $\tau < \sum_{k=1}^{n+m} (1 - \eta(\mathbf{z})_k)\eta(\mathbf{z})_k$.

## Source & Attribution

- **Title**: *LampAttention: Look-Ahead Mixed-Precision FlashAttention for Dedicated Accelerators*
- **Author(s)**: Stanislav Budzinskiy, Marian Gloser, Tolunay Yilmaz, Ying Hong Tham, Yuanyi Lin, Wenyi Fang, Fan Wu, Philipp Petersen
- **Copyright**: Copyright © 2026 Stanislav Budzinskiy, Marian Gloser, Tolunay Yilmaz, Ying Hong Tham, Yuanyi Lin, Wenyi Fang, Fan Wu, Philipp Petersen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.39361 (`arXiv:2609.39361v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview and Formalization Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical theory, algorithms, and hardware co-design guarantees in Budzinskiy et al., *LampAttention: Look-Ahead Mixed-Precision FlashAttention for Dedicated Accelerators* (`arXiv:2609.39361v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Included in formal scope**:
  - **Section 2 (Online Softmax & Error Analysis)**: exact one-pass online softmax recurrence, Fréchet Jacobian and non-asymptotic perturbation bounds on $(0, \infty)^n$, floating-point $\ell_1$-normalization and online-denominator rounding error analysis (Subsection 2.1), input logit and running-maximum rounding bounds (Subsection 2.2), precision-routing mask factorization and Proposition 1 / total $\ell_1$ error propagation bounds (Subsection 2.3 and Appendix A), and look-ahead precision distribution via unit-profit 0-1 knapsack reduction and greedy optimality (Subsection 2.4).
  - **Section 3 (Look-Ahead Mixed-Precision FlashAttention & Co-Design)**: sub-block threat scores, sequential safety-margin scan, multidimensional block-LAMP knapsack optimization (Subsection 3.1), the two-stage *LampAttention* kernel (Algorithm 1, Subsection 3.2), and hardware-algorithm co-design guarantees including QK-Norm pre-softmax logit bounds for overflow-free FP8 `e4m3` accumulation ($\mathrm{maxGain} \le 6.29$ at $d = 128$), unsigned `ue5m3` dynamic range with bias $31$, and compact register layout capacity (Subsection 3.3).
  - **Section 4.2 (Structural Division of Labor at $\tau = 1$)**: proof that at threshold $\tau = 1$, omitting all stage-two recomputations is feasible and uniquely optimal for the block-LAMP problem and eliminates stage-two recomputations in Algorithm 1.
- **Excluded from formal scope**:
  - Empirical Triton kernel simulation benchmarks (Qwen3 and Gemma 3 perplexity and downstream accuracy tables and Pareto plots in Section 4.1–4.2 and Appendices B–E).
- **Formalization Notes & Formalization notes**:
  - Three statement discrepancies identified during formalization (the Higham factor $\gamma_{n+m}(u_\eta)$ vs. $\gamma_{m+1}(u_\eta)$ for general vs. online denominator summation in Subsection 2.1, the intermediate row-sum sign in Appendix A, and the branch-restriction / threshold condition linking Equations `(5)` and `(6)` in Subsection 2.4) are documented with explicit Lean counterexamples and amended theorems in `## Formalization Notes`.

---

## Section-to-Module Mapping

| Paper Section / Topic | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Core states, $\ell_1$-normalization, softmax, $\gamma_k(u)$, tiling, RMSNorm | [`Defs.lean`](Papers/arxiv_2609_39361/Defs.lean) | `OnlineSoftmaxState`, `OnlineAttentionState`, `WarpAttentionState`, `MixedPrecisionOps`, `StageOneState`, `l1Normalize`, `softmaxVec`, `gammaFactor`, `exactLogitTile`, `keyTileSubIndex`, `queryTileIndex`, `rmsNorm` |
| Section 2: One-pass online softmax & Fréchet perturbation | [`OnlineSoftmax.lean`](Papers/arxiv_2609_39361/OnlineSoftmax.lean) | `OnlineSoftmaxState.ofLogits`, `OnlineSoftmaxState.update`, `OnlineSoftmaxState.update_ofLogits`, `onlineSoftmaxUpdate`, `onlineSoftmaxUpdate_eq_softmaxVec`, `l1NormalizeJacobian`, `hasFDerivAt_l1Normalize`, `l1Normalize_sub_eq_of_pos`, `abs_l1Normalize_sub_le_first_order_add_sq`, `isBigO_l1Normalize_sub` |
| Subsection 2.1: Floating-point $\ell_1$-normalization & online denominator | [`NormalizationError.lean`](Papers/arxiv_2609_39361/NormalizationError.lean) | `one_add_pow_sub_one_le_gammaFactor`, `one_sub_one_sub_pow_le_gammaFactor`, `abs_flL1Normalize_sub_le`, `abs_flOnlineNormalize_sub_le`, `fp_l1Norm_error_bound_repaired`, `fp_onlineNorm_error_bound`, `erratum_first_term_bound_counterexample` |
| Subsection 2.2: Floating-point input & running-maximum rounding | [`InputRounding.lean`](Papers/arxiv_2609_39361/InputRounding.lean) | `alphaScaledRelBound`, `newExpRelBound`, `abs_fl_alpha_mul_s_sub_le`, `abs_fl_newExp_sub_le`, `eta_fl_perturbation_bound`, `eta_fl_perturbation_isBigO`, `abs_fl_muHat_sub_le`, `abs_fl_sup'_muHat_sub_le` |
| Subsection 2.3 & Appendix A: Proposition 1 & $\ell_1$ error propagation | [`ErrorPropagation.lean`](Papers/arxiv_2609_39361/ErrorPropagation.lean) | `propErrorMask`, `wHat_eq_diag_mask_mul`, `wHat_from_precisions_eq_diag_mask_mul`, `appendix_matrix_entry_eq`, `appendix_row_abs_sum_eq`, `erratum_appendix_row_sum_counterexample`, `proposition_error_propagation`, `mixed_precision_l1_error_repaired`, `mixed_precision_l1_error_online`, `sensitivity_quadratic_le_all_ones` |
| Subsection 2.4 (combinatorial): Unit-profit 0-1 knapsack greedy optimality | [`UnitKnapsack.lean`](Papers/arxiv_2609_39361/UnitKnapsack.lean) | `IsUnitZeroOneKnapsackFeasible`, `greedyUnitZeroOneKnapsack`, `greedyUnitZeroOneKnapsack_feasible`, `card_filter_le_greedyUnitZeroOneKnapsack`, `sum_le_greedyUnitZeroOneKnapsack` |
| Subsections 2.4 & 3.1: Look-ahead LAMP reduction & stage-1 threat scan | [`LookAheadKnapsack.lean`](Papers/arxiv_2609_39361/LookAheadKnapsack.lean) | `lampMaskFromBinary`, `IsLampFeasible`, `IsLampFinalFeasible`, `safety_margin_guarantees_exact_max`, `isLampFinalFeasible_iff_isLampFeasible_and_branch`, `erratum_lamp_unrestricted_equivalence_counterexample`, `isLampFeasible_iff_isLampFinalFeasible`, `greedyLampSelector`, `greedyLampSelector_feasible`, `greedyLampSelector_optimal`, `blockThreat`, `blockSafetyMarginHolds`, `stageOneScan`, `stageOneScan_mono`, `stageOneScan_mem_iff`, `stageOneScan_dominates_nonRecomputed` |
| Sections 3.1–3.2 & 4.2: Tiled attention equivalence & block-LAMP optimization | [`TiledAttention.lean`](Papers/arxiv_2609_39361/TiledAttention.lean) | `OnlineAttentionState.ofTile`, `tiledAttentionStep`, `tiledAttentionRun`, `tiledAttentionEval`, `tiledAttentionEval_eq_scaledDotProductAttention`, `blockLampXi`, `blockLampXi_le_sq`, `IsBlockLampFeasible`, `isBlockLampFeasible_mono_tau`, `blockLampSelect`, `blockLampSelect_tau_one`, `blockLamp_tau_one_unique_optimal`, `exactMixedPrecisionOps` |
| Sections 3.2 & 4.2: Algorithm 1 (`LampAttention`) & exact equivalence | [`LampAttentionAlg.lean`](Papers/arxiv_2609_39361/LampAttentionAlg.lean) | `colMaxIdx`, `threatScore`, `safetyMarginHoldsFor`, `stageOneSubblockStep`, `lampAttentionSortedOrder`, `lampAttentionStageOne`, `lampAttentionStageOne_sorted_decreasing`, `lampAttentionKeyTileStep`, `lampAttentionWarpLoop`, `lampAttentionEval`, `lampAttentionEval_exact_eq_scaledDotProductAttention`, `lampAttention_tau_one_omits_stage_two` |
| Subsection 3.3: Hardware-algorithm co-design & intended-domain witness | [`HardwareCoDesign.lean`](Papers/arxiv_2609_39361/HardwareCoDesign.lean) | `norm_toLp_rmsNorm_le`, `abs_attentionScore_rmsNorm_le`, `qkNorm_preSoftmax_logit_bound`, `qkNorm_d128_formula`, `qkNorm_d128_e4m3_overflow_free`, `qkNorm_d128_attentionScore_lt_448`, `fp8_e4m3_max_eq`, `fp8_ue5m3_shifted_max_eq`, `ue5m3AdaptedExpValue`, `compact_register_layout_capacity`, `intendedDomain_lampAttention_witness` |
| Public umbrella export | [`../arxiv-2609.39361.lean`](Papers/arxiv_2609_39361/) | Re-exports all 10 submodules in `Papers.arxiv_2609_39361` |
