# `L² · M = C²`: Large Language Models Are Covert Channels (`arXiv:2405.15652`)

Lean 4 (`v4.36.0`) formalization of the mathematical definitions, algorithms, asymptotics,
covert-channel security bounds, and statistical anomaly-detection theory from Simen Gaure,
Stefanos Koffas, Stjepan Picek, and Sondre Rønjom, *$\mathbf{L^2\cdot M = C^2}$ Large Language
Models are Covert Channels* (`arXiv:2405.15652`). All theorems are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`.

## Source & Attribution

- **Title**: *$$\mathbf{L^2\cdot M = C^2}$$ Large Language Models are Covert Channels*
- **Author(s)**: Simen Gaure, Stefanos Koffas, Stjepan Picek, Sondre Rønjom
- **Copyright**: Copyright © 2024 Simen Gaure, Stefanos Koffas, Stjepan Picek, Sondre Rønjom (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.15652 (`arXiv:2405.15652`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers every mathematical definition, algorithm, identity, asymptotic limit,
security bound, and statistical test stated in the compiled paper
(`main.tex`), reusing canonical upstream probability, entropy,
statistical-distance, concentration, KL-divergence, and Gaussian-CDF libraries from `Mathlib`,
`TauCeti`, `Cslib`, and `CslibFrontier`. Empirical Llama-2-7B text-generation experiments,
saved token-distribution logs, and plotted curves in Sections 2 and 5 (Figures 1 and 2) are
empirical evaluations rather than formal mathematical claims and are outside formal proof scope,
whereas all mathematical formulas and theoretical bounds underlying those experiments (including
the Gaussian null `p`-value uniformity tested by the QQ-plots, Goldreich's $O(\varepsilon^{-2})$
sample complexity, and the $\delta < N^{-1/2}$ multi-token safe-rate threshold) are proved in
full.

### Module Structure

- `Papers/arxiv_2405_15652.lean`: top-level re-export module (`Papers.arxiv_2405_15652`).
- `Papers/arxiv_2405_15652/Defs.lean`: temperature-scaled softmax (`softmaxPMF`), top-$p$
  (nucleus) truncation (`topPCutoff`, `topPPMF`), token self-information and Shannon entropy
  (`tokenSurprisal`, `tokenEntropy`, `tokenEntropy_eq_zero_iff`), binary entropy in bits
  (`binaryEntropyBits`), and split entropy (`splitEntropyDelta`, `splitEntropy`).
- `Papers/arxiv_2405_15652/SplitEntropy.lean`: twice-iterated L'Hôpital limit
  `lim_{δ → 0} (1 - h(δ)) / δ² = 1 / (2 log 2)`, global quadratic bounds on `1 - h(δ)` and
  Cachin's KL divergence `-(1/2) log₂ (1 - δ²)`, exact single-split statistical distance
  `|1/2 - ∑ P₀|`, and exact single-split forward/reverse KL identities and bounds.
- `Papers/arxiv_2405_15652/BinarySplitting.lean`: Algorithm 1 (`encodeLeaf`, `encodeBitsPMF`),
  Algorithm 2 (`decodeBits`), exact round-trip decoding (`decodeBits_encodeBits`), uniform-bit
  marginal law (`stegoPMF`), expected bit rate (`expectedEncodedBits`), Shannon entropy rate
  bounds, and multi-step recursive KL-divergence and statistical-distance security bounds.
- `Papers/arxiv_2405_15652/GreedyPartition.lean`: Section 3.2 almost-greedy $2^k$-window
  partitioning algorithm (`sortedDescList`, `greedyWindowStart`, `bestWindowSubset`,
  `greedyWindowPartition`), subset-sum optimality and split-entropy maximality over the window,
  unconditional partitioner validity, zero-entropy singleton obstruction, adaptive window size
  `adaptiveWindowSize`, and end-to-end round-trip decoding.
- `Papers/arxiv_2405_15652/AnomalyTest.lean`: Section 4 information-deviation test
  (`tokenInfo`, `infoDeviation`, `avgInfoDeviation`), exact mean `0` and variance
  `(1 / N²) ∑_n (𝔼[h_n²] - 𝔼[h_n]²)`, log-base invariance, Chebyshev tail bound, exact Gaussian
  two-sided `p`-value identity and `Uniform(0, 1)` null distribution, Section 5 Goldreich
  $O(\varepsilon^{-2})$ distinguishing sample complexity (`scheffeDistinguisher_sample_complexity`),
  and $N$-token indistinguishability bounds (`dist_pi_stegoPMF_le`, `dist_pi_oneStepSplitPMF_le`).
- `Papers/arxiv_2405_15652/Witnesses.lean`: concrete non-degenerate 4-token softmax (at
  temperature `T = 1.1`) and imbalanced-split witnesses verifying joint non-vacuity of all main
  hypotheses.

## Source-to-Lean Correspondence (`arXiv:2405.15652`, `main.tex`)

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2405_15652` |
| :--- | :--- |
| §2 Softmax scaling (`main.tex:87-90`) | `softmaxPMF`, `softmaxPMF_apply_toReal`, `support_softmaxPMF`, `softmaxPMF_add_const`, `softmaxPMF_le_iff_le` |
| §2 Top-$p$ cutoff & renormalization (`main.tex:92-100`) | `topPCutoff`, `topPPMF`, `one_le_topPCutoff`, `topPCutoff_le`, `le_prefixMass_topPCutoff`, `prefixMass_lt_of_lt_topPCutoff`, `topPPMF_apply_toReal`, `topPPMF_one_eq_self`, `dist_topPPMF_le` |
| §2 Information & Shannon entropy (`main.tex:106, 115`) | `tokenSurprisal`, `tokenEntropy`, `tokenEntropy_eq_zero_iff`, `tokenEntropy_eq_zero_iff_subsingleton_support` |
| §3.1 Split entropy `h_s` & `h(δ)` (`main.tex:132, 188, 196`) | `binaryEntropyBits`, `splitEntropyDelta`, `splitEntropy`, `splitEntropy_eq_splitEntropyDelta`, `subsetMass_pos_of_splitEntropy_pos` |
| §3.1 Algorithm 1 (`alg:encodebits`, `main.tex:138-160`) | `encodeLeaf`, `encodeLeaf_spec`, `encodeBitsPMF`, `encodeBitsTokenPMF`, `stegoPMF`, `stegoPMF_eq_uniform_bind_encodeBitsTokenPMF` |
| §3.1 Algorithm 2 (`alg:decodebits`, `main.tex:164-185`) | `decodeBitsAux`, `decodeBits`, `decodeBits_encodeBits`, `decodeBits_length_encodeBits` |
| §3.1 L'Hôpital limit `lim_{δ → 0} (1 - h(δ)) / δ² = 1 / (2 ln 2)` (`main.tex:188`) | `hasDerivAt_one_sub_splitEntropyDelta`, `hasDerivAt_splitEntropyDelta_deriv`, `tendsto_one_sub_splitEntropyDelta_div_sq` |
| §3.1 Cachin security & quadratic bounds (`main.tex:187-189`) | `cachinKLBits`, `sq_div_two_mul_log_two_le_one_sub_splitEntropyDelta`, `one_sub_splitEntropyDelta_le_sq_div_log_two`, `cachinKLBits_le_sq_div_log_two`, `cachinKLBits_le_two_mul_one_sub`, `tendsto_cachinKLBits_div_sq`, `klDiv_oneStepSplitPMF_eq`, `klDiv_cover_oneStepSplitPMF_eq`, `klDiv_oneStepSplitPMF_le_two_mul_one_sub`, `klDiv_stegoPMF_le` |
| §2 & §3.1 Bit-rate entropy bounds (`main.tex:106, 134`) | `expectedEncodedBits`, `expectedEncodedBits_le_entropy_stego`, `expectedDecodedBits`, `mul_expectedDecodedBits_le_entropy_cover` |
| §3.2 Almost-greedy window partitioner (`sec:splitting`, `main.tex:190-202`) | `sortedDescList`, `greedyWindowStart`, `bestWindowSubset`, `bestWindowSubset_optimal`, `bestWindowSubset_max_splitEntropy`, `greedyWindowPartition`, `isValidPartitioner_greedyWindowPartition`, `greedyWindowPartition_none_of_card_le_one`, `adaptiveWindowSize`, `adaptiveWindowSize_mono_on_Iio_one`, `decodeBits_encodeBits_greedyWindow` |
| §4 Information deviation mean & variance (`sec:tests`, `main.tex:206-216`) | `tokenSequencePMF`, `tokenInfo`, `infoDeviation`, `avgInfoDeviation`, `avgInfoDeviationVariance`, `integral_tokenInfo_eq_entropy`, `integral_infoDeviation_eq_zero`, `integral_avgInfoDeviation_eq_zero`, `variance_tokenSurprisal_eq`, `variance_avgInfoDeviation_eq`, `chebyshev_avgInfoDeviation` |
| §4 `z`-score, Gaussian `p`-value & null uniformity (`main.tex:219, 246`) | `standardNormalCdf`, `twoSidedPValue`, `anomalyZScore`, `anomalyPValue`, `anomalyZScore_scale_invariant`, `gaussianReal_abs_ge_eq_anomalyPValue`, `gaussianReal_anomalyPValue_le_eq` |
| §5 Single-split statistical distance `δ` (`main.tex:237`) | `oneStepSplitPMF`, `dist_oneStepSplitPMF_eq`, `dist_oneStepSplitPMF_le_of_splitEntropy`, `dist_stegoPMF_le_linear`, `dist_stegoPMF_le_sqrt` |
| §5 Goldreich `O(ε⁻²)` sample complexity & `N`-token `√N · δ` security (`main.tex:236-237`) | `scheffeEvent`, `scheffeDistinguisher`, `scheffeEvent_mass_gap`, `scheffeDistinguisher_error_P_le`, `scheffeDistinguisher_error_Q_le`, `scheffeDistinguisher_sample_complexity`, `dist_pi_stegoPMF_le`, `dist_pi_oneStepSplitPMF_le` |

## Mathematical Conventions & Notes

- **Parameterization of `δ` across Sections 3.1 and 5:** In Section 3.1 (`main.tex:187-188`),
  `δ` denotes the full probability difference `|∑ P₁ - ∑ P₀|` so `∑ P₀ = (1 - δ) / 2` and
  `∑ P₁ = (1 + δ) / 2`, whereas in Section 5 (`main.tex:237`), `δ` denotes the half-difference
  `1 / 2 - ∑ P₀` so the single-split statistical distance is `|1 / 2 - ∑ P₀| = |δ|`. Both
  parameterizations are formalized faithfully with explicit conversion between them.
- **Exact domain of Cachin's quadratic KL upper bound (`main.tex:187`):** The exact single-split
  forward KL divergence (in bits) is `-(1 / 2) log₂ (1 - δ²)` for all `|δ| < 1`
  (`klDiv_oneStepSplitPMF_eq`), which satisfies the quadratic bound `≤ δ² / log 2` for all
  `δ² ≤ 1 / 2` (automatically implied whenever `1 - H_s ≤ 1 / (4 log 2)`, i.e., `H_s ≥ 0.64`,
  covering the paper's entire operating range `H_s ∈ [0.9, 0.9999]`), whereas the reverse KL
  divergence `1 - h(δ)` satisfies `≤ δ² / log 2` globally on `[-1, 1]`.
- **Logarithm base in Section 4 (`main.tex:209, 219`):** Section 4 writes `h_n = -log p_k^n`
  without specifying the base, following Section 2's base-2 entropy definition. We formalize
  Section 4 in base 2 via `Cslib.Probability.PMF.surprisal` and `Cslib.Probability.PMF.entropy`
  and additionally prove positive-scaling invariance (`anomalyZScore_scale_invariant`,
  `anomalyPValue_scale_invariant`), confirming that the `z`-score and `p`-value are independent of
  the logarithm base.
