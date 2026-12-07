# Nonuniform Quantized Decoder for Polar Codes with Minimum Distortion Quantizer (`arXiv:2011.07202v1`)

Lean 4 formalization of Zhiwei Cao, Hongfei Zhu, Yuping Zhao, and Dou Li, *Nonuniform Quantized Decoder for Polar Codes with Minimum Distortion Quantizer* (`arXiv:2011.07202v1`), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

All references below are to the compiled LaTeX source `CL.tex` (`arXiv:2011.07202v1`). Compiling Lean 4 counterexamples on genuine carriers and sharp amended theorems are formalized in [`Errata.lean`](Papers/arxiv_2011_07202/Errata.lean).

### 1. Eq. (17) and Algorithm 1 Boundary Index (`CL.tex`, lines 205, 236, 248–249)

- **Source statement**: Eq. (16) (`CL.tex`, line 199) defines the partial distortion of the $k$-th quantizer cell $\{a_{k-1}+1, \dots, a_k\}$ as
  $$c(a_{k-1}+1 \to a_k) = \sum_{l=a_{k-1}+1}^{a_k} (l - t_k^*)^2 p(l),$$
  and Algorithm 1 (lines 239–244) precomputes $c(u \to v) = \sum_{l=u}^v (l - t^*)^2 p(l)$. However, Eq. (17) (`CL.tex`, line 205) and Algorithm 1 (lines 248–249) write
  $$S_k(a) = \min_{a'} \{S_{k-1}(a') + c(a' \to a)\}$$
  instead of $c(a'+1 \to a)$. In addition, Algorithm 1 `\Ensure` (line 236) prints $a^*_K = K$ instead of $a^*_K = M$ (line 253 correctly sets $a^*_K = M$).
- **Note**: Using $c(a' \to a)$ overlaps the clusters $\{a_{k-2}+1, \dots, a'\}$ and $\{a', \dots, a\}$ at index $a'$, double-counting symbol $a'$ (whereas Fig. 2 `Trellis.pdf` transitions from $S_1(2)$ to $S_2(4)$ across the disjoint cluster $\{3, 4\}$). On the 3-symbol distribution $l = (-1, 0, 1)$ with uniform weights $p = (1/3, 1/3, 1/3)$ and $K = 2$, the overlapping Bellman transition yields $1/3$ instead of the optimal 2-level distortion $1/6$.
- **Lean verification**: `buggyBellmanStep`, `repairedBellmanStep`, `erratum_eq17_counterexample`, `erratum_eq17_repaired_two_stage`, `erratum_alg1_ensure_counterexample` in [`Errata.lean`](Papers/arxiv_2011_07202/Errata.lean), and `bellman_optimality_eq` / `theorem1_dpDesignQuantizer_optimal` in [`DynamicProgram.lean`](Papers/arxiv_2011_07202/DynamicProgram.lean).

### 2. Eq. (5) Successive Cancellation Hard-Decision Sign (`CL.tex`, lines 84–87)

- **Source statement**: Eq. (2) (`CL.tex`, line 73) defines the message-bit LLR as $\alpha_{n, i} = \ln \frac{P(\bm{y}, \hat{u}_1^{i-1} \mid u_i = 0)}{P(\bm{y}, \hat{u}_1^{i-1} \mid u_i = 1)}$, so $\alpha > 0$ favors $u_i = 0$ and $\alpha < 0$ favors $u_i = 1$ (matching Eq. (6), line 97, where the preferred bit is $\frac{1}{2}(1 - \mathrm{sgn}(\alpha_i^l))$). However, Eq. (5) (`CL.tex`, lines 84–87) writes
  $$\hat{u}_i = \begin{cases} 0, & \text{if } \alpha < 0 \text{ or } i \in \mathcal{A}^c \\ 1, & \text{otherwise.} \end{cases}$$
- **Note**: On information positions $i \notin \mathcal{A}^c$, the inequality $\alpha < 0$ is inverted: positive LLRs ($\alpha > 0$, where $u_i = 0$ is strictly more likely than $u_i = 1$) are decoded to $\hat{u}_i = 1$. At BPSK-AWGN parameters $\sigma = 1$ and $y = 1$, $\mathrm{LLR}(y) = 2 > 0$, yet Eq. (5) outputs $1$ instead of $0$.
- **Lean verification**: `buggySCHardDecision`, `erratum_eq5_counterexample`, and `erratum_eq5_repaired_awgn` in [`Errata.lean`](Papers/arxiv_2011_07202/Errata.lean), and `scHardDecision` in [`PolarCodes.lean`](Papers/arxiv_2011_07202/PolarCodes.lean).

### 3. Eq. (7) BPSK-AWGN Channel LLR Formula (`CL.tex`, line 107)

- **Source statement**: Under BPSK modulation ($u = 0 \mapsto +1$, $u = 1 \mapsto -1$) over an AWGN channel with noise variance $\sigma^2$, Eq. (7) (`CL.tex`, line 107) writes
  $$m = \mathrm{LLR}(y) = \ln \frac{p(y \mid u=0)}{p(y \mid u=1)} = \sigma^2 y,$$
  whereas line 110 states the correct conditional Gaussian distributions $\mathcal{N}(\pm 2/\sigma^2, 4/\sigma^2)$.
- **Note**: The exact log-density ratio is $\frac{2}{\sigma^2} y$, not $\sigma^2 y$; the two expressions agree only when $y = 0$ or $\sigma^4 = 2$ (for example, at $\sigma = 1$ and $y = 1$, $\sigma^2 y = 1 \neq 2 = \ln(p(1 \mid s = +1)/p(1 \mid s = -1))$).
- **Lean verification**: `buggyAWGNLLR`, `erratum_eq7_counterexample`, and `erratum_eq7_repaired` in [`Errata.lean`](Papers/arxiv_2011_07202/Errata.lean), and `log_awgnDensity_ratio` in [`ChannelDensity.lean`](Papers/arxiv_2011_07202/ChannelDensity.lean).

### 4. Eq. (3) Min-Sum Check-Node Stage Subscript (`CL.tex`, line 77)

- **Source statement**: Eq. (3) (`CL.tex`, line 77) prints
  $$\alpha_{i, j} = \mathrm{sign}(\alpha_{i-1, j}) \cdot \mathrm{sign}(\alpha_{i, j + N/2^i}) \cdot \min\{|\alpha_{i-1, j}|, |\alpha_{i-1, j + N/2^i}|\}.$$
- **Note**: The second $\mathrm{sign}$ factor writes stage subscript $i$ instead of $i - 1$ (matching the stage-$(i-1)$ input $\alpha_{i-1, j + N/2^i}$ in the $\min$ factor and in Eq. (4)).
- **Lean verification**: `buggyPolarFWithStageOutput`, `erratum_eq3_subscript_counterexample`, and `erratum_eq3_repaired` in [`Errata.lean`](Papers/arxiv_2011_07202/Errata.lean), and `polarF` in [`PolarCodes.lean`](Papers/arxiv_2011_07202/PolarCodes.lean).

## Source & Attribution

- **Title**: *Nonuniform Quantized Decoder for Polar Codes with Minimum Distortion Quantizer*
- **Author(s)**: Zhiwei Cao, Hongfei Zhu, Yuping Zhao, Dou Li
- **Copyright**: Copyright © 2020 Zhiwei Cao, Hongfei Zhu, Yuping Zhao, Dou Li (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.07202 (`arXiv:2011.07202v1`); arXiv cs.IT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, propositions, lemmas, algorithms, and theorems in Sections II–IV of `CL.tex` (`arXiv:2011.07202v1`), proved under standard Lean axioms:

- **Section II (Preliminaries)**: Arikan's $2 \times 2$ polarization kernel $F_2$, recursive Kronecker generator matrices $G_N = F_2^{\otimes n}$, involutivity $G_N^2 = I$, polar encoding $x_1^N = u_1^N G_N$ (Eq. (1)) and linear code dimension on `TauCeti.LinearCode`, exact message-bit log-likelihood ratios (Eq. (2)), $n = 1$ LLR polarization identities, min-sum $f$ and $g$ functions (Eqs. (3)–(4)), recursive successive cancellation (SC) decoding (Eq. (5)), and successive cancellation list (SCL) path metrics and list pruning (Eq. (6)).
- **Section III (System Model)**: Binary phase-shift keying (BPSK) modulation, additive white Gaussian noise (AWGN) transition densities, exact channel LLR $(2/\sigma^2)y$ (Eq. (7)), Gaussian pushforward laws $\mathcal{N}(\pm 2/\sigma^2, 4/\sigma^2)$ and unconditioned bimodal Gaussian mixture measure, high-resolution uniform pre-quantization, and concatenated $K$-level LLR quantizers.
- **Section IV-A (Quantized Density Evolution)**: Unquantized and quantized check-node and variable-node density evolution on `PMF ℝ` (Eqs. (8)–(11)), equiprobable partial-sum bits, unquantized support growth lower bounds, and $K$-level support compression upper bounds.
- **Section IV-B1 – IV-B2 (Optimal Centroids and Contiguous Partitions)**: Discrete squared-error distortion (Eqs. (12)–(13)), calculus stationarity and weighted Pythagorean optimality of cell centroids (Eq. (14)), duplicate-symbol merging, and a constructive proof of **Lemma 1** (Eq. (15)) showing that strictly ordered source representatives admit an optimal deterministic $K$-level quantizer with contiguous cells.
- **Section IV-B3 – IV-B4 (Dynamic Programming Quantizer Design)**: Interval partial distortion (Eq. (16)), Bellman optimality recursion (Eq. (17)), computable dynamic programming algorithm (**Algorithm 1**: precomputation, forward table, and backtracing), global optimality over all deterministic $K$-level quantizers (**Theorem 1**), and a concrete $M = 5, K = 3$ trellis witness matching Fig. 2.
- **Section IV-C (Quantized Decoding)**: Unsigned-integer lookup-table (LUT) quantized SC and SCL decoders fetching stored leaf reconstruction values, proved equivalent to real-valued quantized SC/SCL decoding.

Section V of `CL.tex` reports Monte Carlo block-error-rate (BLER) simulation curves for $\mathcal{P}(256, 128)$ and $\mathcal{P}(512, 128)$ and contains no formal mathematical statements.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2011_07202` and are re-exported by [`Papers/arxiv_2011_07202.lean`](Papers/arxiv_2011_07202/):

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [`PolarCodes.lean`](Papers/arxiv_2011_07202/PolarCodes.lean) | Section II (Eqs. (1)–(6)) | `polarKernel`, `polarGeneratorMatrix`, `polarEncode`, `zeroFrozenPolarCode`, `bmcMessageLLR`, `polarF`, `polarG`, `scHardDecision`, `quantizedSCDecode`, `scDecode`, `sclPathMetric`, `sclPruneIndices` |
| [`ChannelDensity.lean`](Papers/arxiv_2011_07202/ChannelDensity.lean) | Sections III & IV-A (Eqs. (7)–(11)) | `bpskSymbol`, `awgnDensity`, `awgnLLR`, `log_awgnDensity_ratio`, `map_awgnLLR_awgnOutputMeasure`, `awgnLLRMixture`, `uniformGridMap`, `concatQuantizer`, `deStepF`, `deStepG`, `qdeStepF`, `qdeStepG`, `card_le_unquantizedSupportF`, `max_card_le_unquantizedSupportG`, `ncard_support_qdeStepF_le`, `ncard_support_qdeStepG_le` |
| [`QuantizerPartition.lean`](Papers/arxiv_2011_07202/QuantizerPartition.lean) | Sections IV-B1 – IV-B2 (Eqs. (12)–(15), Lemma 1) | `cellDistortion`, `quantizerDistortion`, `optReconstruction`, `deriv_cellDistortion_eq_zero_iff`, `cellDistortion_eq_centroid_add`, `exists_merged_quantizerDistortion_le`, `IsContiguousBoundaries`, `contiguousDistortion`, `lemma1_exists_contiguous_optimal_quantizer` |
| [`DynamicProgram.lean`](Papers/arxiv_2011_07202/DynamicProgram.lean) | Sections IV-B3 – IV-C (Eqs. (16)–(17), Algorithm 1, Theorem 1) | `partialDistortion`, `minPrefixDistortion`, `bellman_optimality_eq`, `dpPartialCost`, `dpTableValue`, `dpBackptr`, `dpBacktraceBoundaries`, `theorem1_dpDesignQuantizer_optimal`, `IntegerLUTDecoder`, `lutSCDecode_eq_quantizedSCDecode`, `lutSCLPathMetric_eq_sclPathMetric` |
| [`Errata.lean`](Papers/arxiv_2011_07202/Errata.lean) | Formalization notes (`CL.tex`, `arXiv:2011.07202v1`) | `erratum_eq17_counterexample`, `erratum_eq17_repaired_two_stage`, `erratum_alg1_ensure_counterexample`, `erratum_eq5_counterexample`, `erratum_eq5_repaired_awgn`, `erratum_eq7_counterexample`, `erratum_eq7_repaired`, `erratum_eq3_subscript_counterexample`, `erratum_eq3_repaired` |
