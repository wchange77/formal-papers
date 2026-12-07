# Formalization of `arXiv:2012.13378v1`

Lean 4 formalization of:
Seyyed Ali Hashemi, Marco Mondelli, Arman Fazeli, Alexander Vardy, John Cioffi, and Andrea Goldsmith,
*"Parallelism versus Latency in Simplified Successive-Cancellation Decoding of Polar Codes"*,
[`arXiv:2012.13378v1`](https://arxiv.org/abs/2012.13378).

## Source & Attribution

- **Title**: *Parallelism versus Latency in Simplified Successive-Cancellation Decoding of Polar Codes*
- **Author(s)**: Seyyed Ali Hashemi, Marco Mondelli, Arman Fazeli, Alexander Vardy, John Cioffi, Andrea Goldsmith
- **Copyright**: Copyright © 2020 Seyyed Ali Hashemi, Marco Mondelli, Arman Fazeli, Alexander Vardy, John Cioffi, Andrea Goldsmith (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2012.13378 (`arXiv:2012.13378v1`); arXiv cs.IT (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Verification Scope

- All declarations are strictly isolated inside `namespace Papers.arxiv_2012_13378`.
- **Arbitrary measurable output alphabet scope**: Channels are formalized over arbitrary measurable output spaces `[MeasurableSpace Y]` via `ProbabilityTheory.Kernel Bool Y` and `[IsMarkovKernel W]` using `hellingerAffinity`, `mutualInfo`, and Radon–Nikodym densities (`bhattacharyyaParam`, `symmetricCapacity`, `channelInfoCapacity`). Exact bridges to `InformationTheory.DiscreteChannel Bool Y` via `discreteChannelToKernel` cover finite-alphabet channels (including the ML error union bound `sum_pairwiseMLBound_polarInfoSet_le`, $\mathrm{BEC}(\varepsilon)$, and $\mathrm{BSC}(\varepsilon)$), alongside continuous-alphabet $\mathrm{BAWGNC}(v)$ on `ℝ` via `ProbabilityTheory.gaussianReal`.
- **Empirical simulation scope**: Section IV (`sec:numerical`) and Figures 6–8 (`BEC.tex`, `BAWGN.tex`, `BSC.tex`, `BEC-P-log.tex`, `BEC-P-logLatP.tex`) present finite-length Monte Carlo / construction simulation curves ($4 \le \log_2 N \le 27$) rather than mathematical theorems, and are outside the scope of the formalization.
- **Discrepancies in source**: Two notation/index discrepancies in Section II-B of `main.tex` are documented with formal counterexamples and verified repairs in [Formalization Notes](#formalization-notes).

## Canonical Shared Foundations Used

- `PaperLib.InformationTheory.KullbackLeibler.MutualInformation`: `InformationTheory.mutualInfo`, `klDiv`, `klFun`.
- `PaperLib.InformationTheory.Renyi.Hellinger`: `InformationTheory.hellingerAffinity`, `ehellingerAffinity`.
- `PaperLib.InformationTheory.KullbackLeibler.Gaussian`: `ProbabilityTheory.gaussianPDFReal`, `rnDeriv_gaussianReal`, `gaussianReal_map_neg`, `gaussianReal_absolutelyContinuous`.
- `PaperLib.InformationTheory.ChannelCapacity.Defs`: `InformationTheory.DiscreteChannel`, `channelMutualInfo`, `infoCapacity`, `binarySymmetricChannel`, `channelOutputPMF`.
- `PaperLib.InformationTheory.ChannelCoding.Basic`: `InformationTheory.discreteChannelToKernel`, `bhattacharyyaCoeff`, `pairwiseMLBound`, `pairwiseMLBound_le_bhattacharyyaCoeff`.
- `PaperLib.InformationTheory.Entropy.Shannon`: `PMF.uniformFintype`.
- `PaperLib.InformationTheory.Coding.CoveringRate`: `Real.qaryEntropyBase`.
- `PaperLib.InformationTheory.Coding.EntropyTail`: `TauCeti.hammingBallVolume`, `TauCeti.hammingBallVolume_floor_le_rpow_qaryEntropyBase`.
- `TauCeti.InformationTheory.KullbackLeibler.ChainRule`: `TauCeti.klDiv_compProd_right`.
- `TauCeti.MeasureTheory.MeasurableSpace.Option`: `Option.instMeasurableSpace`, `Option.measurableEmbedding_some`, `Option.measurableSet_none`, `Option.measurable_iff`.
- `TauCeti.Probability.ProbabilityMassFunction.Finite`.

## Module Map

Root import: `Papers/arxiv_2012_13378.lean`.

1. [`ChannelPolarization.lean`](Papers/arxiv_2012_13378/ChannelPolarization.lean) — BMS channels (`IsBMSChannel`), Bhattacharyya parameter (`bhattacharyyaParam`), symmetric capacity (`symmetricCapacity`), Shannon capacity (`channelInfoCapacity`), output-isomorphism invariance, and $I(W) = C(W)$ for BMS kernels.
2. [`ReliabilityBounds.lean`](Papers/arxiv_2012_13378/ReliabilityBounds.lean) — Capacity ceiling $I(W) \le 1$, reliability-to-capacity bounds ($1 - I(W) \le \frac{2}{\log 2} Z(W)$, $I(W) \le \frac{2}{\log 2}(1 - Z(W))$, $I(W) \le 1 - \frac{Z(W)^2}{2\log 2}$), and positivity/strictness criteria.
3. [`SingleStepPolarization.lean`](Papers/arxiv_2012_13378/SingleStepPolarization.lean) — One-step polarized Markov kernels $W^0$ (`polarChannelMinus`) and $W^1$ (`polarChannelPlus`) (Eq. (3)), BMS preservation, and exact symmetric-capacity conservation $I(W^0) + I(W^1) = 2 I(W)$.
4. [`ArikanBounds.lean`](Papers/arxiv_2012_13378/ArikanBounds.lean) — Arıkan Bhattacharyya relations $Z(W^1) = Z(W)^2$ and $Z(W)\sqrt{2 - Z(W)^2} \le Z(W^0) \le 2 Z(W) - Z(W)^2$ over arbitrary measurable output spaces (Eqs. (4)–(5)).
5. [`ChannelExamples.lean`](Papers/arxiv_2012_13378/ChannelExamples.lean) — Exact discrete-to-kernel bridges (`discreteChannelToKernel`) and closed-form BMS/capacity/Bhattacharyya theorems for $\mathrm{BEC}(\varepsilon)$ (`binaryErasureChannel`), $\mathrm{BSC}(\varepsilon)$ (`binarySymmetricChannel`), and continuous $\mathrm{BAWGNC}(v)$ (`binaryAWGNC`).
6. [`SyntheticChannels.lean`](Papers/arxiv_2012_13378/SyntheticChannels.lean) — $n$-step synthetic polarized channels (`PolarOutput`, `polarSyntheticChannel`), $n$-step capacity conservation, prefix composition (`appendBits`, `polarBhattacharyya_appendBits`), doubling bounds, and uniform Bhattacharyya probability law (`polarBhattacharyyaProb`).
7. [`PolarConstruction.lean`](Papers/arxiv_2012_13378/PolarConstruction.lean) — Definition 1 (`polarInfoSet`, `polarFrozenSet`, `polarCodeRate`), Kronecker butterfly encoding (`polarButterfly`, `scBitStages_eq_polarButterfly`, `polarCodebook`), discrete ML union bound (`sum_pairwiseMLBound_polarInfoSet_le`), Lemma 2 (`exists_nat_polarCodeRate_eq_one_and_eq_zero`), and Definition 2 (`IsScalingExponentUpperBound`, $\mu > 2$, compactness lower bound, concrete witness `isScalingExponentUpperBound_ninety`).
8. [`DecodingSchedule.lean`](Papers/arxiv_2012_13378/DecodingSchedule.lean) — Section II-B LLR and bit-estimate updates (`scCheckLLR`, `scBitLLR`, `scStageLLRStep`, `scStageBitStep`, `scBitStages`, `scHardDecision`), edge decoding weights (`decodingEdgeWeight`), SC latency (`scLatency`, `lerouxSCLatency`, Eq. (13), $N=8$ Fig. 1(b)/4 benchmarks), and formal Section II-B discrepancy checks.
9. [`PrunedTree.lean`](Papers/arxiv_2012_13378/PrunedTree.lean) — Section II-C & III SSC pruning (`IsRateZeroNode`, `IsRateOneNode`, `IsUnprunedSSCNode`, `unprunedNodesAtDepth`), tree/segment latencies (`sscTreeLatency`, `sscSegmentLatency`), two-stage prefix pruning bounds, layer-weight sums (Eqs. (25), (27), (29)), and $N=8, R=1/2$ Fig. 5 benchmarks.
10. [`EntropyProcess.lean`](Papers/arxiv_2012_13378/EntropyProcess.lean) — Binary entropy $h_2$ (`binEntropyBaseTwo`), inverse binary entropy $h_2^{(-1)}$ (`binEntropyInv`), polarization exponent factor (`unpolarizedExpFactor`) with Eq. (24) limit $1/2$, two-stage parameter selection (Eqs. (21)–(22)), Appendix A inequalities, and the HAU process (`hauWeight`, `hauProcess`).
11. [`HauProcess.lean`](Papers/arxiv_2012_13378/HauProcess.lean) — $1/2$-moment bound for `hauWeight`, HAU Lemma 22 (`hau_lemma22_bound`, Eq. (40)), binomial entropy tail estimates (Eq. (42)), and combined conditional polarization tail bounds (Eqs. (43), (46), (48)–(49)).
12. [`LinearPolarizationBound.lean`](Papers/arxiv_2012_13378/LinearPolarizationBound.lean) — HAU process domination for $Z_n$ and $2(1-Z_n)$ and the linear-exponent unpolarized-channel bound $O(2^{-k/\mu})$ (`exists_card_unpolarized_linearExp_le`, `exists_polarBhattacharyyaProb_linearExp_le`, Eqs. (32), (39) / Mondelli et al. 2020 Lemma 1).
13. [`UnpolarizedChannels.lean`](Papers/arxiv_2012_13378/UnpolarizedChannels.lean) — Refined double-exponential unpolarized-channel bound uniformly across $\gamma \in (1/(1+\mu), 1)$ (Lemma 1: `exists_card_unpolarized_doubleExp_le`, `exists_polarBhattacharyyaProb_unpolarized_le`, `IsBMSChannel.exists_polarBhattacharyyaProb_unpolarized_le`) and quantitative rate convergence $I(W) - R_n = O(2^{-n/\mu})$ (`tendsto_polarCodeRate_symmetricCapacity`).
14. [`PruningAsymptotics.lean`](Papers/arxiv_2012_13378/PruningAsymptotics.lean) — Split depth $d = \lceil\log_2(2^n/P)\rceil$ (`splitDepth`) and uniform real-analytic / iterated-logarithmic threshold lemmas for Case A ($N^{1/(2\mu)} \le P \le N^{99/100}$), Case B ($N^{99/100} \le P$), and Case C ($1 \le P \le N^{1/(2\mu)}$).
15. [`FullyParallelBound.lean`](Papers/arxiv_2012_13378/FullyParallelBound.lean) — Rate-0 butterfly rule (`polarButterfly_subtree_eq_false_of_isRateZeroNode`), `polarInfoSet`-to-`unprunedNodesAtDepth` bridge (`exists_nat_unprunedNodesAtDepth_polarBhattacharyya_mem_Icc`), uniform subtree pruning bound (`exists_subtree_sscTreeLatency_le`), and fully-parallel $O(N^{1-1/\mu})$ SSC latency (`exists_fullyParallel_sscTreeLatency_le`, Theorem 1 of Mondelli et al. 2020).
16. [`MainTheorem.lean`](Papers/arxiv_2012_13378/MainTheorem.lean) — **Theorem 1** (`sscTreeLatency_polarInfoSet_le`, `IsBMSChannel.sscTreeLatency_polarInfoSet_le`, `sscTreeLatency_polarInfoSet_ninety_le`), fully-serial latency $(2 + \varepsilon) N \log_2 \log_2 N$ (`sscTreeLatency_polarInfoSet_fullySerial_le`), semi-parallel $\tilde{O}(N^{1-1/\mu})$ sufficiency at $P = \lceil N^{1/\mu}\rceil$ (`sscTreeLatency_polarInfoSet_semiParallel_opt_le`), threshold optimality (`semiParallel_lower_exponent_dominates`), and concrete non-vacuity witnesses on $\mathrm{BEC}(1/2)$ (`nonvacuity_bec_half_ssc_theorem1`), $\mathrm{BSC}(1/8)$ (`nonvacuity_bsc_eighth_ssc_theorem1`), and continuous $\mathrm{BAWGNC}(1)$ (`nonvacuity_bawgnc_one_ssc_theorem1`).

## Key Results & Source Correspondence

| Paper Item (`main.tex`) | Lean Declaration(s) | Notes |
| :--- | :--- | :--- |
| Sec. II-A Eqs. (3)–(7) | `bhattacharyyaParam`, `polarChannelMinus`, `polarChannelPlus`, `polarSyntheticChannel`, `sum_symmetricCapacity_polarSyntheticChannel` | Arbitrary `[MeasurableSpace Y]` Markov kernels, BMS preservation, exact capacity conservation, BEC/BSC/BAWGNC examples |
| Def. 1 | `polarInfoSet`, `polarFrozenSet`, `polarCodeRate`, `polarCodebook`, `scBitStages_eq_polarButterfly`, `sum_pairwiseMLBound_polarInfoSet_le` | Butterfly-SC equivalence and finite-alphabet ML error union bound $\le p_e$ |
| Def. 2 | `IsScalingExponentUpperBound`, `IsScalingExponentUpperBound.two_lt`, `isScalingExponentUpperBound_ninety` | $\mu > 2$ proved; explicitly inhabited at $\mu = 90$ |
| Sec. II-B Eqs. (10)–(13), Fig. 1(b), Fig. 4 | `scStageLLRStep`, `scStageBitStep`, `scHardDecision`, `decodingEdgeWeight`, `scBitStages_three_eq_pcEnc8`, `scLatency_two_pow_eq_lerouxSCLatency` | See [Formalization Notes](#formalization-notes) for Eq. (11) stride & prose level |
| Sec. II-C Eqs. (14)–(15), Fig. 5 | `polarButterfly_subtree_eq_false_of_isRateZeroNode`, `sscNodeBit`, `IsUnprunedSSCNode`, `sscTreeLatency_fig5_{four,two,one}` | Rate-0 butterfly rule and $N=8$ tree benchmarks proved |
| Lemma 1 | `exists_polarBhattacharyyaProb_unpolarized_le`, `IsBMSChannel.exists_polarBhattacharyyaProb_unpolarized_le` | Proved unconditionally from Appendix A & HAU moment bound |
| Lemma 2 | `exists_nat_polarCodeRate_eq_one_and_eq_zero`, `IsBMSChannel.exists_nat_polarCodeRate_eq_one_and_eq_zero` | Holds for all binary-input Markov kernels |
| Theorem 1 | `sscTreeLatency_polarInfoSet_le`, `IsBMSChannel.sscTreeLatency_polarInfoSet_le`, `sscTreeLatency_polarInfoSet_ninety_le` | Universal constant $c > 0$ depending only on $\mu$; holds for arbitrary measurable `Y` |
| Sec. III Eq. (17) / $P=1$ | `sscTreeLatency_polarInfoSet_fullySerial_le` | $(2 + \varepsilon) N \log_2 \log_2 N$ for all large $n$ |
| Sec. III $P \sim N^{1/\mu}$ | `sscTreeLatency_polarInfoSet_semiParallel_opt_le`, `semiParallel_lower_exponent_dominates` | Sufficiency of $P = \lceil N^{1/\mu}\rceil$ and optimality of $1/\mu$ |
| Non-vacuity checks | `nonvacuity_bec_half_ssc_theorem1`, `nonvacuity_bsc_eighth_ssc_theorem1`, `nonvacuity_bawgnc_one_ssc_theorem1` | Joint satisfaction of all hypotheses on $\mathrm{BEC}(1/2)$, $\mathrm{BSC}(1/8)$, and $\mathrm{BAWGNC}(1)$ |

## Formalization Notes

This note records mathematical statement discrepancies identified in the compiled LaTeX source (`main.tex`, `arXiv:2012.13378v1`) during Lean 4 formalization, together with compiling counterexamples and repaired formal definitions in [`DecodingSchedule.lean`](Papers/arxiv_2012_13378/DecodingSchedule.lean).

### 1. Bit-Estimate Recursion Stride Typo in Equation (11)

- **Source location**: `main.tex`, lines 202–208, Equation (11) (`\eqref{eq:beta}`), Section II-B.
- **Discrepancy**: For level $s \in \{1, \dots, n\}$ and bit index $0 \le i < N = 2^n$, Equation (11) computes the stage-$s$ bit estimate $\beta_s^i$ from stage $s - 1$ as
  $$\beta_s^i = \begin{cases} \beta_{s-1}^i \oplus \beta_{s-1}^{i + 2^s} & \text{if } \lfloor i / 2^s \rfloor \bmod 2 = 0, \\ \beta_{s-1}^i & \text{if } \lfloor i / 2^s \rfloor \bmod 2 = 1. \end{cases}$$
  Here the stride $2^s$ is shifted up by one stage relative to the $N = 8$ factor-graph diagram in Figure 1(b) (`figures/pc-enc8.tex`, ): at stage $s = 1$, Figure 1(b) XORs adjacent pairs with stride $2^0 = 1$ ($\beta_1^0 = \beta_0^0 \oplus \beta_0^1$), and at the root stage $s = n$, the stride $2^{s-1} = 2^{n-1}$ reaches at most index $i + 2^{n-1} < 2^n$, whereas stride $2^n$ reads index $i + 2^n \ge N$ out of bounds.
- **Compiling counterexamples** (`Papers/arxiv_2012_13378/DecodingSchedule.lean`):
  - `Papers.arxiv_2012_13378.literalEqBetaStep_stageOne_ne_pcEnc8`: evaluates the literal formula `literalEqBetaStep 1 β₀ 0` on $\beta_0(i) = \mathbf{1}_{i=1}$ (for $N = 8$) and proves it differs from the Figure 1(b) output $\beta_0^0 \oplus \beta_0^1$.
  - `Papers.arxiv_2012_13378.literalEqBetaStep_stageThree_outOfBounds`: constructs two stage-2 bit sequences $\beta_{2,a}, \beta_{2,b} : \mathbb{N} \to \mathrm{Bool}$ that agree identically on all valid $N = 8$ indices $\{0, \dots, 7\}$, yet yield distinct outputs under `literalEqBetaStep 3 · 0` because of the out-of-bounds read at index $0 + 2^3 = 8$.
- **Formalization repair**: Defining the stage update `scStageBitStep` with stride $2^s$ as mapping stage $s$ to stage $s + 1$ (equivalently computing stage $s'$ from $s' - 1$ with stride $2^{s' - 1}$) matches Figure 1(b) (`scBitStages_three_eq_pcEnc8`) and the Kronecker butterfly transform `polarButterfly`.

### 2. LLR Level-Index Typo in Section II-B Prose

- **Source location**: `main.tex`, line 236, Section II-B.
- **Discrepancy**: The explanatory prose at line 236 states that when $\bmod(i / 2^s, 2) = 0$, the calculation of $\alpha_s^i$ at level $s$ depends only on LLR values received from a node at level $s - 1$. In Equation (10) (`\eqref{eq:alpha}`, lines 194–200), Figure 1(a) (`figures/pc-dec8.tex`), and Figure 2 (`figures/sc-dec.tex`), LLR propagation in the SC decoding tree moves downward from level $s + 1$ to level $s$ ($\alpha_{s+1}^i$ and $\alpha_{s+1}^{i \pm 2^s}$ feed $\alpha_s^i$), while bit estimates $\beta_s^i$ propagate upward. At leaf level $s = 0$, level $s - 1 = -1$ does not exist.
- **Compiling discrepancy witness** (`Papers/arxiv_2012_13378/DecodingSchedule.lean`):
  - `Papers.arxiv_2012_13378.scStageLLRStep_proseLevelPred_discrepancy`: verifies that at $s = 0$ the index $(0 : \mathbb{Z}) - 1 < 0$ falls outside $\{0, \dots, n\}$, and at $s = 1, i = 0$ on uniform positive parent LLRs $\alpha_2 \equiv 2$ (`scStageLLRStep 1`) yields a strictly positive value whereas zero level-0 inputs give `0`.
- **Formalization repair**: `scStageLLRStep` faithfully implements Equation (10) (`\eqref{eq:alpha}`) using LLRs from level $s + 1$.
