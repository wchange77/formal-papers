# Efficiency of ANS Entropy Encoders (`arXiv:2201.02514v4`)

Lean 4 formalization of Dmitry Kosolobov's paper *"Efficiency of ANS Entropy Encoders"*
(`arXiv:2201.02514v4`).

## Formalization Notes

1. **Section 1 (Introduction) vs. Abstract and Section 5 (Theorem 4) — Initial-state additive term `r + k` vs. `r` in rANS with fixed accuracy**:
   - **Source text alignment (`arXiv:2201.02514v4`)**: In `arXiv:2201.02514v4`, both the abstract and Theorem 4 in Section 5 state the sharp redundancy upper bound $\frac{n \log e}{2^k - 1} + r + k$ for $k \ge 1$, matching the telescoping identity $\log_2 w_n = \sum_{i=1}^n \log_2(w_i / w_{i-1}) + r + k$ from the initial state $w_0 = 2^{r+k}$. Only one summary sentence in Section 1 (Introduction) writes the bound as $\frac{n}{2^k - 1}\log e + r$ without the $+ k$ term.
   - **Verification on the paper's domain**: Take $r = 1$ ($n = 2^1 = 2$), $k = 3 \ge 1$, $\sigma = 2$, and the sequence $s = [0, 1]$ with positive frequencies $f_0 = 1$, $f_1 = 1$ summing to $n = 2$. Starting from $w_0 = 2^{r+k} = 16$, the first push produces $w_1 = 32$ and the second push produces $w_2 = 68$, so $\log_2 w_2 = \log_2 68 > 6$. By contrast, the entropy formula is $\sum_a f_a \log_2(n / f_a) = 2$, so the expression without $+ k$ evaluates to $2 + \frac{2 \log_2 e}{7} + 1 < 4 < \log_2 68$. This example confirming the necessity of the $+ k$ term is formalized in `Papers.arxiv_2201_02514.fixedRans_uncorrected_bound_counterexample` (`Papers/arxiv_2201_02514/FixedAccuracyRans.lean`).
   - **Formalized Theorem 4 bounds**: Including the initial-state contribution $\log_2 w_0 = r + k$ (or general $\log_2 w_0$ for $w_0 \ge 2^{r+k}$) yields
     $$\log_2 w_n \le \sum_{a \in [0..\sigma)} f_a \log_2\frac{n}{f_a} + \frac{n \log_2 e}{2^k - 1} + r + k,$$
     or equivalently $\log_2 w_n - k \le \sum_{a \in [0..\sigma)} f_a \log_2\frac{n}{f_a} + \frac{n \log_2 e}{2^k - 1} + r$, proved in `Papers.arxiv_2201_02514.fixedRansEncodeSeq_logb_le`, `Papers.arxiv_2201_02514.fixedRansEncodeSeq_logb_sub_le`, `Papers.arxiv_2201_02514.fixedRansEncodeSeq_redundancy_le`, `Papers.arxiv_2201_02514.fixedRansEncodeSeq_logb_le_of_le`, and `Papers.arxiv_2201_02514.ceil_logb_two_fixedRansEncodeSeq_lt`.

## Source & Attribution

- **Title**: *Efficiency of ANS Entropy Encoders*
- **Author(s)**: Dmitry Kosolobov
- **Copyright**: Copyright © 2022 Dmitry Kosolobov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2201.02514 (`arXiv:2201.02514v4`); arXiv cs.IT / cs.DS / math.IT
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All definitions, algorithms, and theorems in `arXiv:2201.02514v4` are formalized under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms or
imported megatheorems, and all paper-specific declarations reside strictly in
`namespace Papers.arxiv_2201_02514`.

Reusable Shannon entropy and Kullback–Leibler divergence definitions and lemmas are imported from
`PaperLib.InformationTheory.Entropy.SourceCoding` (`InformationTheory.pmfEntropyBase`) and
`PaperLib.InformationTheory.Entropy.Shannon` (`InformationTheory.discreteKLDiv`).

* **Note on Section 1 vs. Section 5, Theorem 4**: As detailed in `## Formalization Notes`,
  `arXiv:2201.02514v4` includes the `+ k` term in both the abstract and Theorem 4, while one
  summary sentence in Section 1 still writes `(n log₂ e) / (2^k - 1) + r`. We formalize both the
  full Theorem 4 bounds (`fixedRansEncodeSeq_logb_le`, `fixedRansEncodeSeq_logb_le_of_le`,
  `fixedRansEncodeSeq_logb_sub_le`, `fixedRansEncodeSeq_redundancy_le`, and
  `ceil_logb_two_fixedRansEncodeSeq_lt`) and the concrete intended-domain example showing why `+ k`
  is needed (`Papers.arxiv_2201_02514.fixedRans_uncorrected_bound_counterexample`).
* **Out-of-scope empirical/open prose**: Benchmark comparisons against FSE (Section 5
  implementation timing notes) and Section 6 open problems `(i)`–`(iv)` are informal discussion/open
  questions rather than proved theorems; the Section 4.1 Kullback–Leibler divergence corollary
  right after Theorem 2 for approximate probabilities is formalized in
  `Papers/arxiv_2201_02514/UpperBounds.lean`.

## Mathematical Overview & Module Mapping

| Paper Section | Lean Module | Main Formalized Content |
|:--- |:--- |:--- |
| Section 2 & general Section 4.1 inequalities | `Papers/arxiv_2201_02514/Defs.lean` | Alphabet `Fin σ`, frequencies `seqFreq`, empirical probabilities `empiricalProb` and `empiricalPMF : PMF (Fin σ)`, Shannon entropy equivalence `entropyFormula_eq_mul_pmfEntropyBase` (via `InformationTheory.pmfEntropyBase`), cumulative frequencies `cumFreq` and `findSymbol`, entropy formula `entropyFormula` (Equation `(1)`), `redundancy`, base-2 logarithmic inequalities, `ceil_logb_two_lt_logb_two_add_one`, single-step bit-growth bound `logb_two_mul_pow_add_sub_le` (Equation `(8)`), and telescoping bound `logb_two_foldl_le_sum_add` (Equation `(7)`). |
| Section 3.1 | `Papers/arxiv_2201_02514/BasicRans.lean` | Basic range ANS top-bit extraction (`topBits1`, `topBits2`, `extractTopBits`, `bitShift`), top-bit encoding `basicRansEncodeTop` (Equation `(3)`) and decoding `basicRansDecodeTop` (Equation `(4)`), streaming operations `basicRansPush`/`basicRansPop` and sequence codec `basicRansEncodeSeq`/`basicRansDecodeSeq` with round-trip correctness, Section 3.1 `O(n)` bit-size bound (`basicRansEncodeSeq_logb_le`, `basicRansEncodeSeq_approx_logb_le_of_le`), Figure 2 distribution `fig2Freq`, and Figure 3 examples `fig3LeftW`, `fig3RightW`. |
| Section 3.2 | `Papers/arxiv_2201_02514/TabledANS.lean` | Prefix counts `rangeCountBefore`, `IsValidRangeTable`, `IsValidShuffle` and bijective `IsValidShufflePerm` (Equation `(6)`), `unshuffleFromRange`, `nthOccurrence`, `shuffleFromRange` (`Set.BijOn` bijectivity `bijOn_shuffleFromRange` and `Equiv.Perm` `shufflePermFromRange`), tANS top-bit encoding `tansEncodeTop` (Equation `(5)`), decoding table `tansDecodeTable`/`tansDecodeTop`, streaming `tansPush`/`tansPop` and sequence codec `tansEncodeSeq`/`tansDecodeSeq` with invertibility, and Figure 4 table `fig4Range`. |
| Section 3.3 | `Papers/arxiv_2201_02514/DudaInit.lean` | Priority-queue key `pqKey`, priority-queue invariant (`pqKey_lt_two_pow_of_lt`, `two_pow_le_pqKey_of_le`), arbitrary-tie-breaking PQ predicate `IsDudaPQRange`, simplified Duda predicate `IsSimpleDudaRange` (Equation `(9)`), precise Duda predicate `IsPreciseDudaRange`, greedy constructors (`dudaGreedyRange`, `simpleDudaRange`, `preciseDudaRange`), and Algorithm 1's direct `d_a`-cursor loop (`alg1InitLoop`, `alg1Range`, `alg1Shuffle`, `alg1Shuffle_eq_shuffleFromRange`). |
| Section 4.1 | `Papers/arxiv_2201_02514/UpperBounds.lean` | Single-step and sequence redundancy bounds for `IsDudaPQRange` (arbitrary PQ tie-breaking for all `offset ∈ [0, 1)`), `IsSimpleDudaRange` (`simpleDudaRange`, `alg1Range 0`, `alg1Shuffle 0`), and `IsPreciseDudaRange` (`preciseDudaRange`), covering general `w₀ ≥ 2^r` (`*_of_le`), `w₀ = 2^r`, and `⌈log₂ w_n⌉` bit-length bounds for Theorem 1 and Theorem 2, plus the Section 4.1 KL divergence corollary via `InformationTheory.discreteKLDiv` (`sum_seqFreq_mul_logb_eq_entropyFormula_add_klDiv`, `discreteKLDiv_empiricalProb_nonneg`). |
| Section 4.2 (construction & Duda equivalence) | `Papers/arxiv_2201_02514/LowerBoundTable.lean` | Lower-bound alphabet size `lowerBoundSigma r = (2^r - 1) / 3 + 1 > 2^r / 3`, frequency table `lowerBoundFreq r`, closed-form entropy evaluation `entropyFormula_lowerBoundFreq` (Equation `(10)`), three-segment range table `lowerBoundRange r`, PQ key minimality `pqKey_lowerBoundRange_le`, `IsDudaPQRange`/`IsSimpleDudaRange`/`IsPreciseDudaRange` proofs, and deterministic equality on `[0..2^r)` with `simpleDudaRange` and Algorithm 1 (`alg1Range 0`, `alg1Shuffle 0`). |
| Section 4.2 (Figure 5 & Theorem 3) | `Papers/arxiv_2201_02514/LowerBound.lean` | Encoder state `ansState`, segments A, B, C and transitions from Figure 5, alternating sequence `lowerBoundSeq r`, and Theorem 3: both `lowerBound_tansEncodeSeq_logb_gt`/`exists_lowerBound_sequence` and the arbitrarily large `n = 2^r` existential statement `exists_lowerBound_sequence_ge` proving `⌈log₂ w_n⌉` (under `alg1Shuffle 0`) and redundancy strictly exceed `(σ - 1) / 4 + r - 2`. |
| Section 5 | `Papers/arxiv_2201_02514/FixedAccuracyRans.lean` | Fixed-accuracy top-bit extraction (`fixedRansTopBits1`, `fixedRansTopBits2`, `fixedRansExtractTopBits`, `fixedRansBitShift`), quotient bounds `2^k ≤ ⌊x / f_a⌋ < 2^{k+1}`, top-bit codec `fixedRansEncodeTop` (Equation `(11)`) and `fixedRansDecodeTop` (Equation `(12)`), streaming and sequence codec `fixedRansPush`/`fixedRansPop`/`fixedRansEncodeSeq`/`fixedRansDecodeSeq` with round-trip theorems, degeneration to basic rANS at `k = 0`, Theorem 4 upper bounds for `w₀ = 2^{r+k}` and `w₀ ≥ 2^{r+k}`, and `fixedRans_uncorrected_bound_counterexample`. |
| Section 5 (Implementation notes & Algorithm 2) | `Papers/arxiv_2201_02514/FixedAccuracyImpl.lean` | Collet's branchless bit-shift trick (`colletShift`, signed `colletOffset : ℤ` covering `d = -2^{r+k} < 0` when `f_a = 2^r`, and `colletShiftInt` with `colletShiftInt_eq_fixedRansBitShift`) and Algorithm 2 (`k = 3`) unrolled division both in `ℕ` (`alg2DivRem`, `alg2Encode`) and in literal two's-complement bitmask arithmetic on `BitVec (r + 8)` (`alg2BitStep`, `alg2BitDivRem`, `alg2BitEncode`, `alg2BitDivRem_correct`, `alg2BitEncode_toNat_eq_fixedRansEncodeTop`, `alg2BitEncode_bounds`). |
