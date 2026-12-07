# Polar Coded Diversity on Block Fading Channels via Polar Spectrum

Formalization in Lean 4 of Kai Niu and Yan Li, *"Polar Coded Diversity on Block Fading Channels via Polar Spectrum"*, corresponding to `TSP_Block_Fading_Polar_Spectrum.tex` (`arXiv:2003.13320v1`).

## Formalization Notes

The notes below record the mathematical discrepancies observed in the compiled source `TSP_Block_Fading_Polar_Spectrum.tex` (`arXiv:2003.13320v1`, Kai Niu and Yan Li, *"Polar Coded Diversity on Block Fading Channels via Polar Spectrum"*) under its standing hypotheses, together with the compiling counterexamples and amended statements proved in `Papers.arxiv_2003_13320` under standard Lean axioms. All theorem, definition, lemma, metric, and equation numbers follow the compiled LaTeX counters of `TSP_Block_Fading_Polar_Spectrum.tex`.

### 1. Eq. (11): Conditional PEP Written as a Product of Marginal $Q$-Functions (Section III.B, line 213)

- **Compiled source statement**: In the proof of Theorem 1, the second equality of Eq. (11) writes
  $$P(\mathbf{c}^{(0)} \to \mathbf{c}^{(1)} \mid \bm{\alpha}) = \prod_{l=1}^{L} Q\!\left[\sqrt{\frac{\alpha_l^2}{2N_0}\|\mathbf{s}_l^{(0)} - \mathbf{s}_l^{(1)}\|^2}\right].$$
- **Note**: Because the decision region $\mathcal{H} = \{\mathbf{n} : \sum_{l=1}^L \mathbf{n}_l \alpha_l (\mathbf{s}_l^{(0)} - \mathbf{s}_l^{(1)})^T < -\frac{1}{2}\sum_{l=1}^L \|\alpha_l(\mathbf{s}_l^{(0)} - \mathbf{s}_l^{(1)})\|^2\}$ compares a single Gaussian linear combination against one threshold, the exact conditional PEP is a single $Q$-function of the combined Euclidean norm rather than a product of $L$ per-block $Q$-functions. For any block with $d_l = 0$, the corresponding factor is $Q(0) = 1/2$, while in general $Q(\sqrt{x+y}) \neq Q(\sqrt{x}) Q(\sqrt{y})$.
- **Formalized identity and counterexample (`BlockFadingChannel.lean`)**:
  - Exact identity (`condPEP_eq_gaussianQ`): $P(\mathbf{c}^{(0)} \to \mathbf{c}^{(1)} \mid \bm{\alpha}) = Q\bigl(\sqrt{2 (E_s/N_0) \sum_{l=1}^L \alpha_l^2 d_l}\bigr)$ whenever $\sum_{l=1}^L \alpha_l^2 d_l > 0$.
  - Concrete $L = 2, M = 1, N = 2$ counterexample (`condPEP_ne_prod_gaussianQ_counterexample`): for $E_s = 1$, $N_0 = 1$, $\bm{\alpha} = (1, 1)$, $\mathbf{c}^{(0)} = (0, 0)$, and $\mathbf{c}^{(1)} = (1, 0)$, the conditional PEP equals $Q(\sqrt{2}) \neq Q(\sqrt{2}) Q(0)$.
  - Note: Applying the Chernoff inequality $Q(\sqrt{2z}) \le e^{-z}$ directly to `condPEP_eq_gaussianQ` yields `condPEP_le_prod_exp`, so the third line of Eq. (11) (line 214) and Theorem 1 (`avgPEP_le_prod_inv`, Eq. (10)) hold as stated.

### 2. Definition 2: Positive Lower Bound on Block Hamming Weights (Section III.B, line 236)

- **Compiled source statement**: Definition 2 defines the split polar spectrum over weight vectors $(d_1, \dots, d_L)$ with $d_l \in \llbracket 1, M \rrbracket$ for all $l \in \llbracket 1, L \rrbracket$.
- **Note**: Nonzero codewords in the polar subcode $\mathbb{D}_N^{(i)}$ can vanish identically on one or more fading blocks ($d_l = 0$), as noted later in Section IV.B (line 412) and tabulated in Table I (line 488, e.g., $A_{16}^{(1)}(1, 0) = 8$).
- **Witness and formal convention (`SplitMacWilliamsAndEnum.lean`, `BlockDesignAndPDW.lean`)**:
  - Concrete Table I witness (`polarSplitWeight_sixteen_first_one_zero`): $A_{16}^{(1)}(1, 0) = 8 \neq 0$, and `not_hasFullBlockDiversity_sixteen_zero` confirms that channel $i = 1$ ($N=16, L=2$) violates full block diversity.
  - `splitPolarSpectrum` enumerates all $(d_1, \dots, d_L)$ with $0 \le d_l \le M$.

### 3. Theorem 2: Low-SNR Approximation Dropping the Lower Tail Integral $I_1$ (Section IV.A, lines 300–333)

- **Compiled source statement**: Theorem 2 (Eq. (19)) writes
  $$P(W_N^{(i)}) \lesssim \sum_{\sum_{l=1}^L d_l = d_{\min}^{(i)}}^N A_N^{(i)}(\mathbf{d}) \prod_{l=1}^L \frac{e^{-(d_l E_s/N_0 + 1)}}{1 + d_l E_s/N_0 - V_N^{(i)}(\mathbf{d})},$$
  justifying the omission of $I_1 = \int_0^\gamma \frac{1}{\gamma} e^{V_N^{(i)}(\mathbf{d}) - \gamma_l(d_l + 1/\gamma)}\,d\gamma_l$ in Eq. (21) (line 323) by arguing that $I_1 \approx 0$ when $\gamma \approx 0$.
- **Note**: Making the change of variables $u = \gamma_l/\gamma$ gives $I_1(\gamma) = e^V \frac{1 - e^{-(\gamma d + 1)}}{\gamma d + 1}$, which converges to $e^V (1 - e^{-1}) > 0$ rather than $0$ as $\gamma \to 0^+$. As a result, the right-hand side of Theorem 2 is not a valid general upper bound on $P(W_N^{(i)})$ at low SNR.
- **Exact analysis and counterexample (`BlockDesignAndPDW.lean`)**:
  - Positive low-SNR limit (`tendsto_blockTail_I1`): $I_1(\gamma) \to e^V (1 - e^{-1}) > 0$ as $\gamma \to 0^+$.
  - Concrete counterexample (`theorem3_counterexample`): for $N = 2, L = 2, M = 1, i = 2, E_s = 1, N_0 = 100$ ($\gamma = 0.01$), `theorem3ApproxBound` is strictly less than $1/4$, while `polarizedChannelErrorProb` strictly exceeds $1/4$.
  - Unconditional parts retained: the Eq. (20) integral identity (`polarizedChannelErrorProb_le_integral_eq20`), exact Eq. (21) interval split `I₁ + I₂` (`integral_blockTail_eq_add`), closed forms (`integral_blockTail_I1`, `integral_blockTail_I2`), Eq. (22) upper-tail bound (`integral_blockTail_I2_le`), and log-sum-exp sandwich for Metric 1 / Eq. (24) (`log_minWeight_theorem3Approx_sandwich`, `two_mul_blockPdwScore_le_blockLogUpperMetric`, instantiated at $N = 16$ in `two_mul_blockPdwScore_le_blockLogUpperMetric_sixteen_eight`).

### 4. Lemma 4: Boundary Ranges for Split-Weight Complementation Symmetries (Section IV.B, lines 414–416)

- **Compiled source statement**: Lemma 4 states without explicit index restrictions that both $S_N^{(i)}(j, k)$ and $A_N^{(i)}(j, k)$ satisfy swap symmetry $(j, k) \leftrightarrow (k, j)$, simultaneous block complementation $(j, k) \leftrightarrow (N/2 - j, N/2 - k)$, and single-block complementation $k \leftrightarrow N/2 - k$ and $j \leftrightarrow N/2 - j$.
- **Note**: While swap symmetry holds for all $1 \le i \le N$, the all-ones vector $(\mathbf{1}_{N/2}, \mathbf{1}_{N/2})$ lies in $\mathbb{C}_N^{(i)}$ for $1 \le i \le N$ (since $\mathbb{C}_N^{(N)}$ is the repetition code) and the half-ones vector $(\mathbf{1}_{N/2}, \mathbf{0}_{N/2})$ lies in $\mathbb{C}_N^{(i)}$ for $1 \le i \le N/2$ (as its source vector is supported at $i = N/2$). Because $\mathbb{D}_N^{(i)} = \mathbb{C}_N^{(i)} \setminus \mathbb{C}_N^{(i+1)}$ is invariant under translation by a vector $\mathbf{v}$ when $\mathbf{v} \in \mathbb{C}_N^{(i+1)}$, the complementation symmetries hold strictly on the sharp ranges:
  - Simultaneous complementation $(j, k) \leftrightarrow (N/2 - j, N/2 - k)$ holds on $S_N^{(i)}$ for $1 \le i \le N$ (`subcodeSplitWeight_compl_both`), and on $A_N^{(i)}$ for $1 \le i \le N - 1$, failing at $i = N$ where $(\mathbf{1}_{N/2}, \mathbf{1}_{N/2})$ generates $\mathbb{C}_N^{(N)}$ and maps $\mathbb{D}_N^{(N)} = \{(\mathbf{1}_{N/2}, \mathbf{1}_{N/2})\}$ to $\{\mathbf{0}\}$.
  - Single-block complementation holds on $S_N^{(i)}$ for $1 \le i \le N/2$, failing for $i > N/2$ where every codeword of $\mathbb{C}_N^{(i)}$ has identical left and right halves, and holds on $A_N^{(i)}$ for $1 \le i \le N/2 - 1$, failing at $i = N/2$ (where $(\mathbf{1}_{N/2}, \mathbf{0}_{N/2}) \in \mathbb{D}_N^{(N/2)}$ maps to $\{\mathbf{0}\}$) and for $i \ge N/2 + 1$.
- **Sharp theorems and boundary counterexamples (`SplitMacWilliamsAndEnum.lean`)**:
  - Swap symmetry (`subcodeSplitWeight_swap`, `polarSplitWeight_swap`) holds for all indices.
  - Simultaneous complementation holds on `subcodeSplitWeight` for $1 \le i \le N$ (`subcodeSplitWeight_compl_both`) and on `polarSplitWeight` for $1 \le i \le N - 1$ (`polarSplitWeight_compl_both`), failing at $i = N$ (`polarSplitWeight_compl_both_counterexample`: $A_{16}^{(16)}(8, 8) = 1 \neq 0 = A_{16}^{(16)}(0, 0)$).
  - Single-block complementation holds on `subcodeSplitWeight` for $1 \le i \le N/2$ (`subcodeSplitWeight_compl_right`, `_left`), failing at $i = N/2 + 1$ (`subcodeSplitWeight_compl_right_counterexample`: $S_{16}^{(9)}(0, 0) = 1 \neq 0 = S_{16}^{(9)}(0, 8)$).
  - Single-block complementation holds on `polarSplitWeight` for $1 \le i \le N/2 - 1$ (`polarSplitWeight_compl_right`, `_left`), failing at $i = N/2$ (`polarSplitWeight_compl_right_mid_counterexample`: $A_{16}^{(8)}(8, 0) = 1 \neq 0 = A_{16}^{(8)}(8, 8)$) and at $i = N/2 + 1$ (`polarSplitWeight_compl_right_upper_counterexample`: $A_{16}^{(9)}(1, 1) = 8 \neq 0 = A_{16}^{(9)}(1, 7)$).

### 5. Theorem 4 / Eq. (28): Outer Summation Upper Limit on Active Fading Blocks $F$ (Section V.A, line 539)

- **Compiled source statement**: Theorem 4 (Eq. (28)) sums over the number of nonzero-weight blocks $F = L - f_0$ with outer range $\sum_{F = \lceil d/M \rceil}^{d}$.
- **Note**: Whenever $d > L$, an index $F \in (L, d]$ would force $f_0 = L - F < 0$, which cannot occur for any weight pattern of nonnegative counts summing to $L$.
- **Sharp range and witness (`RandomMapping.lean`)**:
  - Exact bound (`sub_zero_le_min_of_isValidWeightPattern`): every valid weight pattern satisfies $F = L - f_0 \le \min(d, L)$.
  - Corrected Theorem 4 nested sum (`randomMappingPolarizedErrorProb_le_constrained`): sums over $F \in [\lceil d/M \rceil, \min(d, L)]$.
  - Concrete $n = 2, L = 2, M = 2, d = 3$ witness (`eq34_upper_bound_exceeds_L_example`): $A_4^{(1)}(3) > 0$ and $3 \in [\lceil 3/2 \rceil, 3]$, while $F = 3 > L = 2$ admits no valid weight pattern.

### 6. Theorem 5 and Eq. (38): Pattern-Factor Exponent, Inequality Reversal When $C < 1$, and Omission of $I_1$ (Section VI, lines 599–629)

- **Compiled source statements**:
  1. Theorem 5 (line 604) defines $C_N^{(i)}(f_v) = [A_N^{(i)}(d) B(L, \mathbf{f}, d)]^{1/(w f_v)} \binom{M}{v}$ with $w = \min(d, M)$.
  2. Eq. (38) (lines 625–628) replaces $\ln C_N^{(i)}(f_v)$ by $\ln C_N^{(i)}(f_v) \cdot (\gamma_{v,t}/\gamma)$ using $\gamma_{v,t}/\gamma \ge 1$ on $(\gamma, \infty)$.
  3. Line 622 omits the lower-tail integral $I_1$ in Eq. (37) on $[0, \gamma]$ as $\gamma \approx 0$.
- **Discrepancies and repairs (`RandomPDW.lean`)**:
  1. **Active-weight exponent**: If $f_v = 0$ for some $v \in \llbracket 1, w \rrbracket$, dividing by $w$ rather than the active positive-weight count $|\{v \in \llbracket 1, w \rrbracket : f_v > 0\}|$ undercounts the product $\prod_{v=1}^w C_N^{(i)}(f_v)^{f_v}$ (`theorem8_paper_factor_erratum` at $N=4, L=2, M=2, i=2, d=2, \mathbf{f}=(1,0,1)$, where the literal product equals $\sqrt{4/3} \neq 4/3$). Replacing $w$ by `activeWeightCount f` (`randomPatternFactor`) restores the exact product decomposition (`prod_randomPatternFactor_pow_eq`) and Eq. (36) (`prod_integral_exp_log_randomPatternFactor`, `randomMappingPolarizedErrorProb_le_integral_eq44`).
  2. **Sign condition in Eq. (38)**: Multiplying $\ln C_N^{(i)}(f_v)$ by $\gamma_{v,t}/\gamma \ge 1$ is an upper bound when $C_N^{(i)}(f_v) \ge 1$ (`integral_randomPatternTail_I2_le`), but reverses strictly whenever $0 < C_N^{(i)}(f_v) < 1$ (`integral_randomPatternTail_I2_gt_of_lt_one`). `eq46_factor_lt_one_example` verifies at $N = 4, L = 2, M = 2, i = 3, d = 2, \mathbf{f} = (1, 0, 1)$ that $A_4^{(3)}(2) = 2$ and both the corrected factor ($2/3 < 1$) and literal paper factor ($\sqrt{2/3} < 1$) lie strictly below $1$.
  3. **Omission of $I_1$**: As in Theorem 2, dropping $I_1$ makes both `theorem8PaperApproxBound` and `theorem8ApproxBound` strictly smaller than `randomMappingPolarizedErrorProb` at $N = 2, L = 2, M = 1, i = 2, E_s = 1, N_0 = 100$ (`theorem8_counterexample`). The subsequent logarithmic PDW formulation (`randomPdwScore`, Metric 2 / Eq. (40)) is formally connected to the minimum-weight Theorem 5 sum via `log_minWeight_theorem8Approx_sandwich_of_fullDiversity` and `two_mul_randomPdwScore_le_randomLogUpperMetric`, instantiated at $N = 16, L = 4, M = 4$ in `two_mul_randomPdwScore_le_randomLogUpperMetric_sixteen_four_fifteen`.

## Source & Attribution

- **Title**: *Polar Coded Diversity on Block Fading Channels via Polar Spectrum*
- **Author(s)**: Kai Niu, Yan Li
- **Copyright**: Copyright © 2020 Kai Niu, Yan Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2003.13320 (`arXiv:2003.13320v1`); DOI: https://doi.org/10.1109/TSP.2021.3094652; arXiv cs.IT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

All Lean declarations are placed inside `namespace Papers.arxiv_2003_13320` and verified strictly **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), using canonical upstream carriers (`TauCeti.LinearCode`, `Submodule.euclideanDual`, `Set.weightDistribution`, `Set.splitWeightDistribution`, `TauCeti.splitMacWilliams_identity`, `Matrix.kroneckerPower`, `ProbabilityTheory.rayleighMeasure`, `ProbabilityTheory.expMeasure`, `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.gaussianQ`, and `Finset.log_sum_exp_eq_add_log_sum_exp_sub`).

Scope notes:
- **Mathematical coverage**: Every mathematical definition, lemma, proposition, theorem, corollary, enumeration algorithm, analytic metric, and numerical table/example across Sections II–VI, Section VII.A ($L = 1$ equivalence), and Section IV.B Table I / Section VII.B $N = 16$ witnesses is formalized and proved without `sorry`.
- **Source discrepancies**: Six mathematical statements/derivations in `arXiv:2003.13320v1` fail as written under the paper's standing hypotheses and are documented with compiling counterexamples and adjusted formulations in `## Formalization Notes`. In particular, the low-SNR approximation bounds in Theorem 2 (`theorem3ApproxBound`) and Theorem 5 (`theorem8PaperApproxBound`, `theorem8ApproxBound`) drop the strictly positive lower-tail integral $I_1$ and therefore do not hold as general upper bounds (`theorem3_counterexample`, `theorem8_counterexample`); their logarithmic PDW metrics (Metric 1 `blockPdwScore`, Metric 2 `randomPdwScore`) are verified via exact log-sum-exp sandwiches and monotonicity inequalities with concrete $N = 16$ joint positivity witnesses.
- **Numerical simulations**: Section VII Monte Carlo BLER simulation curves and capacity-outage plots (Figs. 2–5) are empirical simulation plots outside the scope of formal mathematical proof; the analytical claims in Section VII (equivalence of block-mapping and random-mapping PDW at $L = 1$, plus concrete finite-length witnesses) are formally proved.

## Module Structure

| Module | Paper Coverage | Key Declarations |
|:--- |:--- |:--- |
| `Papers/arxiv_2003_13320/PolarCodes.lean` | Sections II (Eq. (1), Def. 1), III.B (Def. 2), IV.B duality | `arikanKernel`, `polarMatrix`, `polarSubcode`, `euclideanDual_polarSubcode`, `polarCosetSubcode`, `polarSpectrum`, `polarSubcodeMinWeight`, `splitPolarSpectrum` |
| `Papers/arxiv_2003_13320/BlockFadingChannel.lean` | Sections III.A–B, Eqs. (5)–(13), Thm. 1 | `bpskSymbol`, `blockMapper`, `awgnNoiseMeasure`, `unitRayleighMeasure`, `rayleighBlockMeasure`, `condPEP_eq_gaussianQ`, `condPEP_le_prod_exp`, `avgPEP_le_prod_inv` |
| `Papers/arxiv_2003_13320/PolarizedChannelBounds.lean` | Sections II.C (Eq. (4)), III.B (Cor. 1 / Eq. (14)) | `polarizedLikelihood`, `polarizedChannelErrorProb`, `polarizedChannelErrorProb_le_splitPolarSpectrum`, `maxLogPolarizedErrorProb_le_sum` |
| `Papers/arxiv_2003_13320/ScDecodingBounds.lean` | Sections II.B, III.B (Cor. 2 / Eq. (15)) | `polarCode`, `finrank_polarCode`, `scDecode`, `scDecode_ne_zero_imp_exists_polarizedBitError`, `scBlockErrorProb_le_sum_splitPolarSpectrum` |
| `Papers/arxiv_2003_13320/SplitMacWilliamsAndEnum.lean` | Section IV.B (Thm. 3 / Eq. (27), Lemmas 2–4, Alg. 1, Example 2, Table I) | `subcodeSplitWeight`, `polarSplitWeight`, `theorem5_splitMacWilliams_polarSubcode`, `subcodeSplitWeight_eq_polarSplitWeight_add_succ`, `polarSplitWeight_eq_ite_polarSpectrum`, `subcodeSplitWeight_swap`, `algo1PolarSplitWeight_eq`, `table1_polarSplitWeight_lower`, `table1_polarSplitWeight_upper` |
| `Papers/arxiv_2003_13320/BlockDesignAndPDW.lean` | Sections III.C (Eqs. (16)–(18), Lemma 1), IV.A (Thm. 2 / Eqs. (19)–(22), Metric 1 / Eq. (24), Example 1) | `productDistance`, `realProductDistance_eq_div_pow_iff`, `HasFullBlockDiversity`, `polarizedChannelErrorProb_le_diversity_order`, `polarizedChannelErrorProb_le_integral_eq20`, `tendsto_blockTail_I1`, `theorem3_counterexample`, `blockPdwScore`, `log_minWeight_theorem3Approx_sandwich`, `two_mul_blockPdwScore_le_blockLogUpperMetric_sixteen_eight` |
| `Papers/arxiv_2003_13320/RandomMapping.lean` | Section V (Thm. 4, Cor. 3, Eqs. (28)–(34)) | `IsValidWeightPattern`, `validWeightPatterns`, `fadingPatternBinom`, `fadingPatternProb`, `prob_perm_blockWeightPattern_eq`, `randomMappingPolarizedErrorProb_le`, `randomMappingPolarizedErrorProb_le_constrained`, `randomMappingScBlockErrorProb_le`, `avgPEP_pattern_bound_le_highSNR`, `prod_pattern_eq_div_pow_iff` |
| `Papers/arxiv_2003_13320/RandomPDW.lean` | Sections VI (Thm. 5, Eqs. (35)–(39), Metric 2 / Eq. (40)), VII.A–B | `activeWeightCount`, `randomPatternFactor`, `prod_randomPatternFactor_pow_eq`, `randomMappingPolarizedErrorProb_le_integral_eq44`, `theorem8_counterexample`, `randomPdwScore`, `log_minWeight_theorem8Approx_sandwich_of_fullDiversity`, `randomPdwScore_one_eq_blockPdwScore_one`, `two_mul_randomPdwScore_le_randomLogUpperMetric_sixteen_four_fifteen` |
