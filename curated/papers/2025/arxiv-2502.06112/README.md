# Pcodec: Better Compression for Numerical Sequences

Lean 4 formalization of Martin Loncaric, Niels Jeppesen, and Ben Zinberg, *Pcodec: Better Compression for Numerical Sequences* (`arXiv:2502.06112v1`), proved under standard Lean axioms.

## Formalization Notes

Two minor discrepancies in the appendices of Martin Loncaric, Niels Jeppesen, and Ben Zinberg, *Pcodec: Better Compression for Numerical Sequences* (`arXiv:2502.06112v1`, `pcodec_arxiv.tex`), were identified during formalization and repaired with compiling counterexamples.

### 1. Greedy Monotonic Binning Lemma (Appendix A, `pcodec_arxiv.tex` lines 540–572)

- **Compiled statement & proof**: Lemma `\label{lemma:binning_construction}` states that for any monotonic PMF $X$ and any $k$, there exists a binning with at most $k$ bins such that each bin is either trivial (length $1$) or has weight at most $\frac{3}{2(k - 1)}$. Its proof assigns trivial bins to singletons with $P(x) > \frac{3}{2(k - 1)}$ and claims that all remaining bins produced by greedy accumulation at threshold $\frac{3}{2(k - 1)}$ are nontrivial.
- **Note**: Medium-mass atoms with $\frac{3}{4(k - 1)} < P(x) \le \frac{3}{2(k - 1)}$ can satisfy $P(x) + P(x + 1) > \frac{3}{2(k - 1)}$, causing the greedy loop to emit trivial (singleton) bins whose weights fall below $\frac{1}{k - 1}$. More fundamentally, on $T = 9$ with uniform distribution $P(x) = 1/9$ (which is both nondecreasing and nonincreasing) and $k = 8$, every partition of $\{0, \ldots, 8\}$ into at most $8$ bins must have a nontrivial bin of length at least $2$ and weight at least $2/9 > 3/14 = \frac{3}{2(8 - 1)}$.
- **Counterexample and formalization**:
  - Counterexample: `Papers.arxiv_2502_06112.lemma_binning_construction_erratum_counterexample` (and `InformationTheory.exists_fin_nine_uniform_no_small_nontrivial_bin`).
  - Repairs: Pairing consecutive atoms in $(\frac{3}{4(k - 1)}, \frac{3}{2(k - 1)}]$ into $2$-element bins (`Papers.arxiv_2502_06112.binning_construction_paired`) or raising the greedy threshold to $\frac{2}{k - 1}$ (`Papers.arxiv_2502_06112.binning_construction_weight_le`) restores the bin-count bound $\le k$ and preserves the exact constant $3$ in `monotonic_binning_bound` and `mixture_binning_bound`.

### 2. Residual Collision-Entropy Optimization (Appendix B, `pcodec_arxiv.tex` lines 731–733)

- **Compiled equations**: When maximizing the entropy $H[R_m']$ of a distribution on $\{0, \ldots, m - 1\}$ with one dominant residue probability $p$ and $m - 1$ equal secondary probabilities subject to $\sum_{r=0}^{m-1} P(R_m' = r)^3 = \min(\zeta(2) c_m / c, 1)$, Appendix B writes:
  $$\hat{H}[R_m] \approx -p \log_2(p) - (m - 1)(1 - p)\log_2(1 - p), \qquad p^3 + (m - 1)(1 - p)^3 = \min\!\left(\frac{\zeta(2) c_m}{c}, 1\right).$$
- **Note**: Each of the $m - 1$ secondary residues must have probability $(1 - p) / (m - 1)$ rather than $1 - p$ so that the probabilities sum to $1$. With unnormalized secondary weights $(p, 1 - p, \ldots, 1 - p)$, the total mass is $1 + (m - 2)(1 - p) > 1$ for all $m \ge 3$ and $p < 1$; furthermore, for $m = 10$ and $p \le 1$, $p^3 + 9(1 - p)^3 \ge 9/16 > 1/2$, so the equation $p^3 + (m - 1)(1 - p)^3 = \alpha$ has no root $p \in [0, 1]$ at $\alpha = 1/2$.
- **Counterexample and formalization**:
  - Counterexamples: `Papers.arxiv_2502_06112.appendixB_residual_weights_sum_gt_one`, `Papers.arxiv_2502_06112.appendixB_cubic_ge_nine_sixteenths`, and `Papers.arxiv_2502_06112.appendixB_cubic_no_root`.
  - Repair: Assigning probability $(1 - p)/(m - 1)$ to each secondary residue (`Papers.arxiv_2502_06112.repairedResidualPMF`) yields entropy $-p \log_2(p) - (1 - p)\log_2((1 - p)/(m - 1))$ (`pmfEntropyBase_repairedResidualPMF_eq_logb`) and cubic constraint $p^3 + (1 - p)^3 / (m - 1)^2 = \alpha$, which admits a unique root $p \in [1/m, 1]$ for every $\alpha \in [1/m^2, 1]$ (`existsUnique_repairedResidual_root`, `existsUnique_intMult_residual_param`) and uniquely maximizes base-2 Shannon entropy (`pmfEntropyBase_le_repairedResidualPMF`).

## Source & Attribution

- **Title**: *Pcodec: Better Compression for Numerical Sequences*
- **Author(s)**: Martin Loncaric, Niels Jeppesen, Ben Zinberg
- **Copyright**: Copyright © 2025 Martin Loncaric, Niels Jeppesen, Ben Zinberg (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.06112 (`arXiv:2502.06112v1`); arXiv cs.IT (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope & Summary

This formalization covers the mathematical definitions, algorithms, and theorems of `arXiv:2502.06112v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- **Modes and order-preserving latent bijections** (`Papers.arxiv_2502_06112.Modes`, Section 2.1, Tables 1–2):
  - `Classic` mode bijections on `(n + 1)`-bit IEEE-754 floating-point patterns (`classicFloatEquiv`) and two's-complement signed integers (`classicIntEquiv`), proving strict order preservation (`classicFloatEncode_le_iff`, `classicFloatEncode_lt_iff`, `classicIntEncode_lt_iff_slt`) and verifying the six concrete IEEE-754 float32 examples (`-NaN < -2.0 < -0.0 < +0.0 < +2.0 < +NaN`).
  - `IntMult` (`intMultNatEquiv`, `intMultIntEquiv`), `FloatQuant` (`floatQuantEquiv`), and `FloatMult` (`floatMultEquiv`) mode bijections decomposing numbers into independent quotient and residual latents.
- **Delta encodings, tight exclusive histograms, and DP bin optimization** (`Papers.arxiv_2502_06112.DeltaAndBinning`, Sections 2.2–2.3.1):
  - Iterated order-`o` `Consecutive` and `Lookback` delta encodings and decodings over both `ℤ` and `BitVec w`, with exact roundtrip invertibility theorems (`consecutiveDeltaDecode_encode`, `consecutiveBitVecDecode_encode`, `lookbackDecode_encode`, `lookbackBitVecDecode_encode`).
  - Tight exclusive histograms (`TightExclusiveHistogram`), unique bin assignment (`binIndex_unique`), and offset bit-width bounds (`offset_lt_two_pow_clog`).
  - Contiguous bin-merging cost (`mergedBinCost`, `binMergeRangeCost`) and dynamic programming recurrence (`dpMinCost`) proved equal to the infimum partition cost (`dpMinCost_eq_inf_partitionCost`).
- **`IntMult` automatic detection and residual collision entropy** (`Papers.arxiv_2502_06112.IntMultDetection`, `Papers.arxiv_2502_06112.BinningBound`, Section 2.1.1 and Appendix B):
  - Triple-GCD congruence `x₁ ≡ x₂ ≡ x₃ (mod gcd(x₂ - x₁, x₃ - x₁))` (`triple_gcd_modEq`), asymptotic GCD probability identity `ζ(2) * lim P(gcd(a, b) = m) = 1 / m² = lim P(0 ≡ a ≡ b mod m)` (`tendsto_divPairCount_div_sq`, `tendsto_gcdPairCount_div_sq`, `tendsto_zeta_mul_gcdPairCount_div_sq`), and combined quotient-plus-residual relative bit-cost estimate (`intMultQuotBitCostDiff`, `intMultTargetCollisionProb`, `intMultRelativeBitCost_eq`).
  - Counterexamples and repaired maximum-entropy analysis for the Appendix B residual collision-entropy optimization (`repairedResidualPMF`, `existsUnique_repairedResidual_root`, `pmfEntropyBase_le_repairedResidualPMF`; see `## Formalization Notes`).
- **Binned bit-cost convergence bounds** (`Papers.arxiv_2502_06112.BinningBound`, Section 3.1 and Appendix A):
  - Repaired constructive monotonic binning (`binning_construction_paired`, `binning_construction_weight_le`) and sharpness counterexample (`lemma_binning_construction_erratum_counterexample`; see `## Formalization Notes`).
  - Monotonic PMF redundancy bound (`monotonic_binning_bound`, `monotonic_binning_bound_of_pos`) and main disjoint-interval mixture convergence bound (`mixture_binning_bound`, `piecewise_monotone_binning_bound`, `mixture_binning_simplified_bound`), together with the concrete 64-bit `k = 256` bound (`< 0.76` bits per latent, `mixture_binning_64bit_default_bound`) and an explicit bimodal `s = 2` witness (`bimodal_mixture_witness`).

Empirical benchmark runs on external datasets (Section 3.2, Tables 3–4, and Figures 3–4) are experimental measurements rather than mathematical claims and are outside the theorem scope.

## Module Map

- `Papers/arxiv_2502_06112.lean`: Root export module importing all four paper submodules.
- `Papers/arxiv_2502_06112/Modes.lean`: Pcodec compression modes and order-preserving latent bijections.
- `Papers/arxiv_2502_06112/DeltaAndBinning.lean`: Delta encodings, tight exclusive histograms, and DP bin optimization.
- `Papers/arxiv_2502_06112/IntMultDetection.lean`: `IntMult` triple-GCD detection and residual collision-entropy optimality.
- `Papers/arxiv_2502_06112/BinningBound.lean`: Binned bit-cost convergence bounds for monotonic PMFs and mixtures.
- `## Formalization Notes`: Statement discrepancies identified in `arXiv:2502.06112v1` with counterexamples and repairs.
- `PaperLib/InformationTheory/IntervalBinning/Defs.lean`: Reusable contiguous interval partitions, bin weights, partial entropy, and binned bit cost.
- `PaperLib/InformationTheory/IntervalBinning/Monotonic.lean`: Reusable greedy/paired-singleton partitions and monotonic PMF convergence bounds.
- `PaperLib/InformationTheory/IntervalBinning/Convergence.lean`: Reusable piecewise-monotonic and disjoint-interval mixture convergence bounds.
