# Directed Information $\gamma$-covering: An Information-Theoretic Framework for Context Engineering

Lean 4 formalization of the mathematical definitions, algorithms, and theoretical results in Hai Huang, *"Directed Information $\gamma$-covering: An Information-Theoretic Framework for Context Engineering"* (`arXiv:2510.00079v1`).

## Scope

All declarations in `Papers.arxiv_2510_00079` are formalized with zero `sorry`s, covering all theoretical results in Sections 3.1–3.5, Section 5.1, and Appendices A.1–A.6 of `arXiv:2510.00079v1`. Empirical HotpotQA benchmark tables (Sections 4, 5.2, and 6) are experimental evaluations and are outside the scope of mathematical formalization. Several minor mathematical discrepancies in the compiled preprint—together with concrete counterexamples and amended statements, plus the bias-constant comparison between Theorem 3.2 and Appendix A.2—are documented in `## Formalization Notes`.

## Module Map

- [Papers/arxiv_2510_00079.lean](Papers/arxiv_2510_00079/) — Umbrella module re-exporting all nine formalization files.
- [DirectedInformation.lean](Papers/arxiv_2510_00079/DirectedInformation.lean) — Section 3.1 and Appendix A.1:
  - Definition 3.1 (`pmiPointwise`, `taskPMI`, `taskPMI_eq_sum_pmiPointwise`);
  - Definition 3.2 (`directedInfo`, `strictDirectedInfo`, `massey_causal_decomposition`, `condEntropy_le_shannonEntropy_sub_directedInfo`);
  - Lemma 3.1 (`taskPMI_coupling_bounds`), Corollary 3.1.1 (`taskPMI_le_add_of_directedInfo_ge`), and Corollary 3.1.2 (`sub_le_taskPMI_of_directedInfo_ge`, `sub_le_taskPMI_of_reverse_directedInfo_ge`, `exists_counterexample_promote_swapped_indices`).
- [EmpiricalPredictiveness.lean](Papers/arxiv_2510_00079/EmpiricalPredictiveness.lean) — Section 3.2 and Appendix A.2:
  - Definition 3.3 (`tokenwiseNLL`, `condTokenwiseNLL`, `perTokenLogRatio`, `empiricalPredictiveness`, `empiricalPredictiveness_eq_avg_perTokenLogRatio`);
  - Massey's per-token log-ratio expectation identity (`integral_refPerTokenLogRatio_eq_condMutualInfo`, `avg_integral_refPerTokenLogRatio_eq_directedInfo_rate`);
  - Gibbs' inequality expected-bias bounds (`kl_sum_mem_Icc_zero_eps`, `integral_perTokenLogRatio_sub_condMutualInfo_abs_le`, `avg_integral_perTokenLogRatio_sub_directedInfo_rate_le`).
- [EstimatorConsistency.lean](Papers/arxiv_2510_00079/EstimatorConsistency.lean) — Section 3.2 and Appendix A.2:
  - Azuma–Hoeffding concentration (`twoSided_azumaHoeffding_subgaussian`, `sampleComplexity_azumaHoeffding_subgaussian`);
  - Theorem 3.2 (`estimator_consistency_tail`, `estimator_consistency_high_prob`) and Appendix A.2's support-guarded $P$-a.e. $2\varepsilon$ / $\delta_{\mathrm{trunc}}$ bounds (`perTokenLogRatio_sub_le_two_mul`, `avg_perTokenLogRatio_sub_le_two_mul`, `avg_perTokenLogRatio_sub_le_two_mul_add_trunc`, `estimator_consistency_tail_two_eps`, `estimator_consistency_high_prob_two_eps`).
- [ConsistencyWitness.lean](Papers/arxiv_2510_00079/ConsistencyWitness.lean) — Section 3.2 intended-domain witness:
  - Non-vacuous $T_1 = T_2 = 2$ witness (`exists_nontrivial_estimator_consistency_high_prob`) for Theorem 3.2 with strictly intermediate causal filtration $\bot < \mathcal{F}_0 < \top$ and `HasCondSubgaussianMGF`.
- [ConsistencyCounterexample.lean](Papers/arxiv_2510_00079/ConsistencyCounterexample.lean) — Section 3.2 bare-(A1)+(A2) counterexample:
  - Counterexample for all $T \ge 2$ (`exists_counterexample_consistency_bare_A1_A2`) demonstrating that bare (A1)+(A2) without conditional-mean constancy fails $O_{\mathbb{P}}(1/\sqrt{T})$ concentration.
- [SafePruning.lean](Papers/arxiv_2510_00079/SafePruning.lean) — Section 3.2 and Appendix A.3:
  - Theorem 3.3 (`safe_pruning_pointwise`, `safe_pruning_high_prob`, `empirical_pruning_rule_high_prob`);
  - Non-vacuity witnesses (`exists_nontrivial_consistency_and_safe_pruning`, `exists_nontrivial_safe_pruning_high_prob`, `exists_nontrivial_empirical_pruning_rule_high_prob`).
- [GreedyApproximation.lean](Papers/arxiv_2510_00079/GreedyApproximation.lean) — Section 3.3:
  - Algorithm 1 iterative selection (`greedySelectMax`, `greedyMaxSeq`, `greedySetCoverStop`);
  - Theorem 3.4 (`greedyMaxSeq_approx_one_sub_exp_inv`, `cardSetCoverFn_greedyMaxSeq_approx_one_sub_exp_inv`, `greedySetCoverStop_card_le_harmonic`, `greedySetCoverStop_card_le_one_add_log`, `greedySetCoverStop_eq_empty_of_biUnion_eq_empty`, `greedySetCoverStop_card_eq_zero_of_biUnion_eq_empty`, `exists_nontrivial_greedySetCover_approx`);
  - Proposition 3.1 (`staticTopK_ge_div_card`, `exists_staticTopK_tight_ratio`, `exists_staticTopK_strict_gap_lt`).
- [SoundnessDiversity.lean](Papers/arxiv_2510_00079/SoundnessDiversity.lean) — Sections 3.3–3.5 and Appendices A.4–A.5:
  - Definitions 3.4–3.5 and Algorithm 1 (`GammaCovers`, `gammaCovSet`, `gammaCoverObjective`, `greedyBudgetedGammaCover`, `greedyUnconstrainedGammaCover`, `greedyUnconstrainedGammaCover_eq_empty_of_isEmpty`, `exists_gammaCovers_asymmetric`);
  - Theorem 3.5 (`soundness_gammaRepresentatives_ideal`, `soundness_gammaRepresentatives_high_prob`, `soundness_gammaRepresentatives_uniform_slack`, `soundness_empirical_gammaRepresentatives_high_prob`, `exists_counterexample_condMutualInfo_le_taskPMI`);
  - Proposition 3.2 (`diversity_margin_directedInfo_pair`, `diversity_margin_directedInfo_offDiag`, `diversity_margin_condEntropy_add_strictDirectedInfo`, `diversity_margin_condEntropy_single_token`, `exists_counterexample_diversity_condEntropy_swappedBits`).
- [DiffusionReranking.lean](Papers/arxiv_2510_00079/DiffusionReranking.lean) — Section 5.1 and Appendix A.6:
  - Algorithm 2 (`normalizeColumns`, `dampedPropagation`, `dampedPropagationIter`, `digRRerankScore`);
  - Theorem A.1 (`thm:algo`) and Appendix A.6 convergence proposition (`digREdgeTokenCost_bound`, `digRPropCost_sparse_bound`, `contractingWith_dampedPropagationLInf`, `existsUnique_fixedPoint_dampedPropagation`, `dampedPropagation_lInf_rate`, `dampedPropagation_l1_rate_via_lInf`, `dampedPropagation_lInf_le_eps`, `dampedPropagation_l1_le_eps`, `exists_counterexample_colStochastic_transpose_l1_expansion`, `exists_counterexample_dampedPropagation_l1_rate`).
- `## Formalization Notes` — Detailed mathematical notes, counterexamples, and repaired formalizations for `arXiv:2510.00079v1`.

## Formalization Notes

The notes below record mathematical discrepancies identified in the compiled LaTeX source of Hai Huang, *"Directed Information $\gamma$-covering: An Information-Theoretic Framework for Context Engineering"* (`arXiv:2510.00079v1`, `main.tex`), together with the concrete counterexamples and amended statements formalized in `Papers/arxiv_2510_00079/`.

---

### 1. Corollary 3.1.2 (`cor:promote`, `main.tex` lines 150–156): Directed-Information Index Orientation

- **Compiled text**: Corollary 3.1.2 states that if $\mathrm{PMI}^\star(q; C_j) \ge \tau$ and $\mathrm{DI}_{j \to i} \ge H^\star(C_i) - \gamma$, then $\mathrm{PMI}^\star(q; C_i) \ge \tau - \gamma$.
- **Note**: By Lemma 3.1 (`thm:coupling`),
  $$\mathrm{PMI}^\star(q; C_j) \le \mathrm{PMI}^\star(q; C_i) + H^\star(C_j \mid C_i) \le \mathrm{PMI}^\star(q; C_i) + H^\star(C_j) - \mathrm{DI}_{i \to j}.$$
  Lower-bounding $\mathrm{PMI}^\star(q; C_i)$ in terms of $\mathrm{PMI}^\star(q; C_j) \ge \tau$ therefore requires $\mathrm{DI}_{i \to j} \ge H^\star(C_j) - \gamma$ (i.e., $C_i$ $\gamma$-covers $C_j$, matching the narrative immediately following Corollary 3.1.2 on `main.tex` lines 158–159: *"if $C_j$ is in the context, replacing it with $C_i$ should yield comparable, if not superior, performance"*), rather than $\mathrm{DI}_{j \to i} \ge H^\star(C_i) - \gamma$.
- **Counterexample (`Papers.arxiv_2510_00079.exists_counterexample_promote_swapped_indices` in `Papers/arxiv_2510_00079/DirectedInformation.lean`)**: On the uniform probability space over `Bool`, let $C_i$ be the constant two-token sequence $(\mathrm{false}, \mathrm{false})$, $C_j(\omega) = (\omega, \mathrm{false})$, $Q(\omega) = \omega$, $\tau = \log 2$, and $\gamma = 0$. Then $\mathrm{PMI}^\star(Q; C_j) = \log 2 \ge \tau$ and $\mathrm{DI}_{j \to i} = 0 = H^\star(C_i) - \gamma$, whereas $\mathrm{PMI}^\star(Q; C_i) = 0 < \log 2 = \tau - \gamma$.
- **Amended formalization**: `sub_le_taskPMI_of_directedInfo_ge` (`Papers/arxiv_2510_00079/DirectedInformation.lean`) establishes $\mathrm{PMI}^\star(q; C_i) \ge \tau - \gamma$ under $\mathrm{PMI}^\star(q; C_j) \ge \tau$ and $\mathrm{DI}_{i \to j} \ge H^\star(C_j) - \gamma$, and `sub_le_taskPMI_of_reverse_directedInfo_ge` establishes the symmetric conclusion $\mathrm{PMI}^\star(q; C_j) \ge \tau - \gamma$ when $\mathrm{PMI}^\star(q; C_i) \ge \tau$ and $\mathrm{DI}_{j \to i} \ge H^\star(C_i) - \gamma$.

---

### 2. Theorem 3.2 (`thm:consistency`, `main.tex` lines 176–185 vs. Appendix A.2 lines 511–513, 546–578, 584): Bias Constant $\epsilon$ vs. $2\epsilon$ and Martingale Conditional-Mean Condition

- **Compiled text**: Lines 176–185 state Theorem 3.2 (`thm:consistency`) under (A1) $\sup_z |\log p_\theta(z) - \log p^\star(z)| \le \varepsilon$ and (A2) sub-Gaussian per-token losses with deterministic approximation bias $\varepsilon$:
  $$\left|\hat{w}_{i \to j} - \frac{1}{T_j}\sum_{t=1}^{T_j} I^\star(C_i^{\le t}; y_{j,t} \mid y_{j,<t})\right| \le \varepsilon + O_{\mathbb{P}}\!\left(\frac{1}{\sqrt{T_j}}\right),$$
  whereas Appendix A.2 (`main.tex` lines 546–557 and line 584) applies the pointwise triangle inequality $|s_t^\theta - s_t^\star| \le 2\varepsilon$ without using normalization of $p_\theta$, deriving $2\varepsilon + O_{\mathbb{P}}(1/\sqrt{T_j})$ (and line 512 writes the conditioned notation $\mathbb{E}_{p^\star}[s_t^\star \mid y_{<t}]$ in place of the unconditional expectation $\mathbb{E}_{p^\star}[s_t^\star]$ for $I^\star(C_i^{\le t}; y_{j,t} \mid y_{j,<t})$, then applies Azuma–Hoeffding at lines 560–578 to $\xi_t = s_t^\star - \mathbb{E}_{p^\star}[s_t^\star \mid y_{<t}]$).
- **Note (1) — Approximation bias $\varepsilon$ vs. $2\varepsilon$**: Whenever $p_\theta$ defines genuine normalized conditional probability distributions ($p_\theta(y \mid \cdot) \ge 0$ and $\sum_y p_\theta(y \mid \cdot) = 1$) satisfying support-guarded Assumption (A1), Gibbs' inequality places each KL divergence in $[0, \varepsilon]$, so the expected bias $\mathbb{E}_{p^\star}[s_t^\theta] - I^\star(C_i^{\le t}; y_{j,t} \mid y_{j,<t})$ lies in $[-\varepsilon, \varepsilon]$.
- **Note (2) — Conditional-mean constancy ($\mathbb{E}_{p^\star}[s_t \mid \mathcal{F}_{t-1}] = \mathbb{E}_{p^\star}[s_t]$) for $T_j \ge 2$**: When $T_j \ge 2$, the Azuma–Hoeffding concentration step around the unconditional mean $\frac{1}{T_j}\mathrm{DI}_{i \to j} = \frac{1}{T_j}\sum_{t=1}^{T_j} \mathbb{E}_{p^\star}[s_t^\star]$ requires the centered increments $\xi_t = s_t^\theta - \mathbb{E}_{p^\star}[s_t^\theta]$ (or $s_t^\star - \mathbb{E}_{p^\star}[s_t^\star]$) to form a conditionally sub-Gaussian martingale-difference sequence with respect to $\mathcal{F}_{t-1}$, which enforces conditional-mean constancy $\mathbb{E}_{p^\star}[s_t^\theta \mid \mathcal{F}_{t-1}] = \mathbb{E}_{p^\star}[s_t^\theta]$ a.s. (captured explicitly via `HasCondSubgaussianMGF` in `estimator_consistency_tail` and `estimator_consistency_high_prob`). Bare (A1) and (A2) alone—without conditional-mean constancy across prefixes—do not imply $O_{\mathbb{P}}(1/\sqrt{T_j})$ concentration around $\frac{1}{T_j}\mathrm{DI}_{i \to j}$.
- **Counterexample (`Papers.arxiv_2510_00079.exists_counterexample_consistency_bare_A1_A2` in `Papers/arxiv_2510_00079/ConsistencyCounterexample.lean`)**: For every $T \ge 2$, let $Y_0 \sim \mathrm{Bern}(1/2)$ select whether the i.i.d. pairs $(X_t, Y_t)_{1 \le t \le T-1}$ are correlated ($\mathrm{DI}$ rate $\frac{1}{4}\log(27/16)$) or independent ($\mathrm{DI}$ rate $0$), with exact full-support normalized model $p_\theta = p^\star$ ($\varepsilon = 0$ under (A1)) and bounded per-token log-ratios in $[-3, 3]$ (satisfying both unconditional `HasSubgaussianMGF` and conditional `HasCondSubgaussianMGF` with $\sigma^2 = 9$ for the true martingale differences $s_t^\star - \mathbb{E}[s_t^\star \mid \mathcal{F}_{t-1}]$). Then $\frac{1}{T}\mathrm{DI}_{1 \to 2} \ge \frac{1}{16}\log(27/16) > 0$, yet $\hat{w}_{1 \to 2} = 0$ on $\{Y_0 = \mathrm{false}\}$ (probability $1/2$), so $|\hat{w}_{1 \to 2} - \frac{1}{T}\mathrm{DI}_{1 \to 2}| \ge \frac{1}{16}\log(27/16)$ with probability at least $1/2$ for all $T \ge 2$.
- **Formalization (`EmpiricalPredictiveness.lean`, `EstimatorConsistency.lean`, `ConsistencyWitness.lean`, `ConsistencyCounterexample.lean`)**:
  - `integral_refPerTokenLogRatio_eq_condMutualInfo` and `avg_integral_refPerTokenLogRatio_eq_directedInfo_rate` (`EmpiricalPredictiveness.lean`) prove Massey's expectation identity using the unconditional expectation $\mathbb{E}_{p^\star}[s_t^\star]$.
  - `kl_sum_mem_Icc_zero_eps`, `integral_perTokenLogRatio_sub_condMutualInfo_abs_le`, and `avg_integral_perTokenLogRatio_sub_directedInfo_rate_le` (`EmpiricalPredictiveness.lean`) establish the exact $\varepsilon$ expected-bias bound via Gibbs' inequality, yielding Theorem 3.2's $\varepsilon + \sigma\sqrt{2\log(2/\delta)/T_j}$ bounds `estimator_consistency_tail` and `estimator_consistency_high_prob` (`EstimatorConsistency.lean`) under the explicit `HasCondSubgaussianMGF` martingale-difference hypothesis, with non-vacuous $T_1 = T_2 = 2$ witness `exists_nontrivial_estimator_consistency_high_prob` (`ConsistencyWitness.lean`, $\bot < \mathcal{F}_0 < \top$).
  - `perTokenLogRatio_sub_le_two_mul`, `avg_perTokenLogRatio_sub_le_two_mul`, `avg_perTokenLogRatio_sub_le_two_mul_add_trunc`, `estimator_consistency_tail_two_eps`, and `estimator_consistency_high_prob_two_eps` (`EstimatorConsistency.lean`) formalize Appendix A.2's support-guarded $P$-a.e. $2\varepsilon$ and finite-window $\delta_{\mathrm{trunc}}$ bounds under the same martingale-difference hypothesis.

---

### 3. Appendix A.4 (`sec:proof-soundness`, `main.tex` line 621): Intermediate Conditional Mutual Information Inequality

- **Compiled text**: In the proof of Theorem 3.5 (`thm:soundness`), line 621 writes $I(q; C_{j_t} \mid S \cup \{j_{<t}\}) \le \mathrm{PMI}(q; C_{j_t})$.
- **Note**: Conditioning on additional variables can strictly increase mutual information when synergistic dependence is present, so $I^\star(q; C_2 \mid C_1) \le \mathrm{PMI}^\star(q; C_2)$ does not hold in general. The theorem statement itself (Theorem 3.5) remains completely valid via the upper chain-rule bound $I^\star(q; C_{j_t} \mid S \cup \{j_{<t}\}) \le H^\star(C_{j_t} \mid S \cup \{j_{<t}\}) \le H^\star(C_{j_t} \mid S)$.
- **Counterexample (`Papers.arxiv_2510_00079.exists_counterexample_condMutualInfo_le_taskPMI` in `Papers/arxiv_2510_00079/SoundnessDiversity.lean`)**: On the uniform distribution over `Bool × Bool`, let $C_1(b_1, b_2) = b_1$, $C_2(b_1, b_2) = b_2$, and $Q(b_1, b_2) = b_1 \oplus b_2$. Then $\mathrm{PMI}^\star(Q; C_2) = 0 < \log 2 = I^\star(Q; C_2 \mid C_1)$.
- **Amended formalization**: `soundness_gammaRepresentatives_ideal`, `soundness_gammaRepresentatives_high_prob`, and `soundness_empirical_gammaRepresentatives_high_prob` (`Papers/arxiv_2510_00079/SoundnessDiversity.lean`) prove Theorem 3.5 directly from conditional-entropy subadditivity (`condEntropy_chunkSubfamily_le_sum`) and monotonicity under conditioning (`condEntropy_le_chunkSubfamily_of_mem`).

---

### 4. Proposition 3.2 (`prop:diversity`, `main.tex` line 301 and Appendix A.5 line 627): Conditional-Entropy Diversity Margin

- **Compiled text**: Proposition 3.2 states both $\min_{i \neq j \in S} \min\{H(C_i \mid C_j), H(C_j \mid C_i)\} > \gamma$ (`main.tex` line 301) and $\min_{i \neq j \in S} \{H(C_i) - \mathrm{DI}_{j \to i},\; H(C_j) - \mathrm{DI}_{i \to j}\} > \gamma$ (`main.tex` line 305), justifying the former in Appendix A.5 via $H(C_j \mid C_i) = H(C_j) - I(C_i; C_j) \le H(C_j) - \mathrm{DI}_{i \to j}$.
- **Note**: By Massey's causal conservation law $I(C_i; C_j) = \mathrm{DI}_{i \to j} + \mathrm{DI}^{\mathrm{strict}}_{j \to i}$ (Massey 1990), one has $H(C_j) - \mathrm{DI}_{i \to j} = H(C_j \mid C_i) + \mathrm{DI}^{\mathrm{strict}}_{j \to i}$. When strictly causal feedback $\mathrm{DI}^{\mathrm{strict}}_{j \to i}$ is positive, $H(C_j) - \mathrm{DI}_{i \to j}$ can exceed $\gamma$ even when $H(C_j \mid C_i) = 0$.
- **Counterexample (`Papers.arxiv_2510_00079.exists_counterexample_diversity_condEntropy_swappedBits` in `Papers/arxiv_2510_00079/SoundnessDiversity.lean`)**: On the uniform distribution over `Bool × Bool`, let $C_0(b_0, b_1) = (b_0, b_1)$ and $C_1(b_0, b_1) = (b_1, b_0)$ with $\gamma = \frac{1}{2}\log 2 > 0$. Then $S = \{0, 1\}$ is pairwise $\gamma$-uncovered (and is selected by Algorithm 1), with $H^\star(C_0) - \mathrm{DI}_{1 \to 0} = H^\star(C_1) - \mathrm{DI}_{0 \to 1} = \log 2 > \gamma$, while $H^\star(C_0 \mid C_1) = H^\star(C_1 \mid C_0) = 0 < \gamma$.
- **Amended formalization**: `diversity_margin_directedInfo_pair` (`Papers/arxiv_2510_00079/SoundnessDiversity.lean`) proves the directed-information residual margin on `main.tex` line 305 unconditionally; `diversity_margin_condEntropy_add_strictDirectedInfo` proves $H^\star(C_j \mid C_i) + \mathrm{DI}^{\mathrm{strict}}_{j \to i} > \gamma$; and `diversity_margin_condEntropy_of_strictDirectedInfo_eq_zero` / `diversity_margin_condEntropy_single_token` recover the conditional-entropy margin when strictly causal feedback vanishes (including all single-token chunks $T = 1$).

---

### 5. Appendix A.6 (`sec:proof-algorithm`, `main.tex` lines 654–677): $\ell^1$ vs. $\ell^\infty$ Contraction of Damped Propagation

- **Compiled text**: Appendix A.6 states that for a column-stochastic matrix $P \in \mathbb{R}^{M \times M}$ and damping $\alpha \in (0, 1)$, $P^\top$ is nonexpansive in $\|\cdot\|_1$ and $F(r) = \alpha r^{(0)} + (1-\alpha) P^\top r$ is an $\ell^1$ contraction with contraction factor $(1-\alpha)$ satisfying $\|r^{(t)} - r^\star\|_1 \le (1-\alpha)^t \|r^{(0)} - r^\star\|_1$.
- **Note**: When $P$ is column-stochastic, $P^\top$ is row-stochastic rather than column-stochastic; row-stochastic matrices are nonexpansive in $\|\cdot\|_\infty$ rather than $\|\cdot\|_1$.
- **Counterexamples (`Papers/arxiv_2510_00079/DiffusionReranking.lean`)**:
  - `exists_counterexample_colStochastic_transpose_l1_expansion`: for $P = \begin{pmatrix} 1 & 1 \\ 0 & 0 \end{pmatrix}$ and $v = (1, 0)$, $\|P^\top v\|_1 = 2 > 1 = \|v\|_1$, and with $\alpha = 1/4$ the map $F$ expands $\ell^1$ distance from $1$ to $3/2$.
  - `exists_counterexample_dampedPropagation_l1_rate`: for the $4 \times 4$ column-stochastic matrix with first row $(0, 1, 1, 1)$, second row $(1, 0, 0, 0)$, and zero third and fourth rows, $r^{(0)} = (0, 1, 0, 0)$, and $\alpha = 1/4$, the fixed point $r^\star = (3/7, 4/7, 9/28, 9/28)$ satisfies $(1-\alpha)\|r^{(0)} - r^\star\|_1 = 9/8 < 9/7 = \|r^{(1)} - r^\star\|_1$.
- **Amended formalization**: `contractingWith_dampedPropagationLInf`, `dampedPropagation_lInf_rate`, and `dampedPropagation_l1_rate_via_lInf` (`Papers/arxiv_2510_00079/DiffusionReranking.lean`) establish exact $(1-\alpha)^t$ geometric convergence in $\|\cdot\|_\infty$ and $M(1-\alpha)^t$ geometric convergence in $\|\cdot\|_1$ (so both norms reach tolerance $\varepsilon$ in $O(\log(1/\varepsilon))$ steps), while `contractingWith_dampedPropagationL1_of_rowStochastic` and `contractingWith_dampedMulVecL1_of_colStochastic` prove the exact $(1-\alpha)$ $\ell^1$ contraction when $P$ is row-stochastic or when $P$ acts without transposition.

## Source & Attribution

- **Title**: *Directed Information $\gamma$-covering: An Information-Theoretic Framework for Context Engineering*
- **Author(s)**: Hai Huang
- **Copyright**: Copyright © 2025 Hai Huang (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2510.00079 (`arXiv:2510.00079v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
