# On Streaming Codes for Simultaneously Correcting Burst and Random Erasures (`arXiv:2405.06621v1`)

Lean 4 formalization of Shobhit Bhatnagar, Biswadip Chakraborty, and P. Vijay Kumar,
*On Streaming Codes for Simultaneously Correcting Burst and Random Erasures*
(`arXiv:2405.06621v1`, compiled source `extended_v1.tex`).

## Scope

- All definitions, constructions, lemmas, propositions, theorems, and examples across Sections I–V
  of `arXiv:2405.06621v1` are formalized inside `namespace Papers.arxiv_2405_06621` and exported
  by [Papers/arxiv_2405_06621.lean](Papers/arxiv_2405_06621/).
- Every theorem is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
  with zero `sorry`s and zero custom axioms.
- Reusable MDS Conjecture predicates (`InformationTheory.MDSConjectureFor`,
  `InformationTheory.MDSConjecture`) are placed in the domain module
  [PaperLib/InformationTheory/Coding/MDSConjecture.lean](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/MDSConjecture.lean)
  and referenced explicitly via hypothesis binders in Theorem 2 (`MDSFieldBound.lean`).

## Module Map

| Module | Paper Section | Key Declarations |
|:--- |:--- |:--- |
| [TwoBurstBasic.lean](Papers/arxiv_2405_06621/TwoBurstBasic.lean) | Sections II-A, IV Remark 1 (Lines 216–223, 407–410) | `ceilDiv`, `burstSet`, `cyclicBurstSet`, `IsTwoBurstPattern`, `IsTwoBurstRecoverable`, `IsCyclicTwoBurstPattern`, `IsCyclicTwoBurstRecoverable`, `IsOneOrOtherCyclicTwoBurstPattern`, `IsOneOrOtherCyclicTwoBurstRecoverable`, `IsBurstPlusRandomPattern`, `IsBurstPlusRandomRecoverable`, `isTwoBurstRecoverable_iff_isBurstPlusRandomRecoverable`, `finrank_le_sub_of_isTwoBurstRecoverable` |
| [SublinearConstruction.lean](Papers/arxiv_2405_06621/SublinearConstruction.lean) | Sections II-A, IV (Lines 216–223, 360–410, 504–520) | `constructionOneParityCheck`, `constructionOneCode`, `isTwoBurstRecoverable_constructionOneCode`, `isCyclicTwoBurstRecoverable_constructionOneCode`, `isOneOrOtherCyclicTwoBurstRecoverable_constructionOneCode`, `finrank_constructionOneCode`, `three_le_hammingMinDist_constructionOneCode`, `hammingMinDist_constructionOneCode_of_two_mul_lt`, `hammingMinDist_constructionOneCode_of_le_two_mul`, `smallestPrimePowGe`, `exists_constructionOneCode_smallestPrimePow` |
| [BurstPlusRandomChannel.lean](Papers/arxiv_2405_06621/BurstPlusRandomChannel.lean) | Sections I, II-B, II-C, III, Figs. 1–3 (Lines 194–338) | `IsBurstPlusRandomWindowPattern`, `IsBurstPlusRandomSWChannelPattern`, `figOneErasurePattern`, `IsBurstPlusRandomStreamingCode`, `IsBurstPlusRandomStreamingCode.mono_τ`, `isBurstPlusRandomStreamingCode_diagonalEmbed`, `figTwo_diagonalEmbed_codeword`, `burstPlusRandomOptRate`, `rate_le_burstPlusRandomOptRate_of_diagonalEmbed`, `exists_diagonalEmbed_burstPlusRandomStreamingCode_optRate`, `exists_primeField_diagonalEmbed_burstPlusRandomStreamingCode_optRate`, `burstPlusRandomOptRate_lt_priorBurstPlusRandomUpperBound`, `periodicBurstPlusRandomPattern`, `IsBurstPlusRandomStreamingCode.rate_le_burstPlusRandomOptRate`, `IsBurstPlusRandomStreamingCode.linear_rate_le_burstPlusRandomOptRate`, `IsBurstPlusRandomStreamingCode.universal_optRate_of_le_add_one` |
| [MDSFieldBound.lean](Papers/arxiv_2405_06621/MDSFieldBound.lean) | Sections III, IV (Lines 338–347, 405–406) | `tailPuncturedCode`, `isMDS_tailPuncturedCode_of_isBurstPlusRandomRecoverable`, `sub_sub_two_le_card_of_isBurstPlusRandomRecoverable_of_mdsConjectureFor`, `sub_sub_two_le_card_of_isBurstPlusRandomRecoverable`, `sub_sub_one_le_card_of_isBurstPlusRandomRecoverable_two`, `sub_sub_two_le_card_of_isBurstPlusRandomRecoverable_three`, `exists_constructionOne_streamingCode_of_a_le_two`, `exists_constructionOne_streamingCode_smallestPrimePow_of_a_le_two`, `exists_constructionOne_streamingCode_of_a_le_three` |
| [OptimalityAndSparsity.lean](Papers/arxiv_2405_06621/OptimalityAndSparsity.lean) | Section IV (Lines 413–438) | `three_le_card_of_isTwoBurstRecoverable`, `not_exists_twoBurst_zmodTwo_of_two_mul_lt`, `constructionOne_min_field_size_of_le_three_mul`, `zmodTwoRepetitionThree_counterexample_thmFour`, `ceilLog2`, `binaryTuple`, `binaryConstructionParityCheck`, `binaryConstructionCode`, `binaryConstructionParityCheck_example`, `isTwoBurstRecoverable_binaryConstructionCode`, `finrank_binaryConstructionCode_one`, `finrank_le_finrank_binaryConstructionCode_of_lt_three_mul`, `binaryConstructionCode_rank_drop_example` |
| [SparsityMatrix.lean](Papers/arxiv_2405_06621/SparsityMatrix.lean) | Section IV (Lines 440–455) | `InSystematicTwoBurstPCMFamily`, `colWeight`, `matrixNnz`, `revMatrix`, `constructionOneRowOp`, `constructionOneSystematicMatrix`, `constructionOneSystematicMatrix_in_family` |
| [SparsityOptimality.lean](Papers/arxiv_2405_06621/SparsityOptimality.lean) | Section IV (Lines 443–458) | `colWeight_constructionOneSystematicMatrix_of_lt`, `matrixNnz_constructionOneSystematicMatrix`, `min_matrixNnz_le_of_inSystematicTwoBurstPCMFamily`, `ceilDiv_sub_one_le_card_of_matrixNnz_eq`, `constructionOne_sparsest_and_near_optimal_field_size`, `exists_constructionOne_sparsest_smallestPrimePow` |
| [CyclicReciprocalMatrix.lean](Papers/arxiv_2405_06621/CyclicReciprocalMatrix.lean) | Sections II-A, II-C, V (Lines 227–228, 291–301, 473–496) | `IsZeroCoeffRun`, `maxZeroRun`, `cyclicReciprocalParityCheck`, `isParityCheckMatrix_cyclicReciprocalParityCheck`, `cyclicCodeGenPoly`, `cyclicCodeCheckPoly`, `cyclicCodeReciprocalPoly`, `isParityCheckMatrix_cyclicReciprocalParityCheck_of_isCyclicCode`, `linearIndepOn_col_cyclicReciprocalParityCheck_lt`, `exists_col_zero_suffix_iff_le_maxZeroRun`, `two_le_hammingMinDist_of_isCyclicCode` |
| [CyclicDistanceBound.lean](Papers/arxiv_2405_06621/CyclicDistanceBound.lean) | Section V (Lines 461–496) | `hammingMinDist_cyclicCode_le_sub_maxZeroRun`, `hammingMinDist_cyclicCode_le_sub_maxZeroRun_of_dvd`, `hammingMinDist_le_sub_maxZeroRun_of_isCyclicCode`, `cyclicCodeBurstSet`, `isSubsetRecoverableFromCompl_cyclicCode_burst`, `isSubsetRecoverableFromCompl_burst_of_isCyclicCode`, `isSubsetRecoverableFromCompl_cyclicBurstSet_of_isCyclicCode`, `hammingMinDist_cyclicCode_eq_sub_maxZeroRun_iff`, `hammingMinDist_cyclicCode_eq_sub_maxZeroRun_iff_of_dvd`, `hammingMinDist_eq_sub_maxZeroRun_iff_of_isCyclicCode`, `hammingMinDist_zmodTwoOrderFourCode`, `not_isMDS_zmodTwoOrderFourCode`, `hammingMinDist_zmodTwoLengthSixCode` |

## Formalization Notes

The notes below record three minor statement/proof precision items identified during formalization of
Shobhit Bhatnagar, Biswadip Chakraborty, and P. Vijay Kumar, *On Streaming Codes for
Simultaneously Correcting Burst and Random Erasures*, `extended_v1.tex`
(`arXiv:2405.06621v1`).

### 1. Omitted Hypothesis `1 < b` in Section IV Theorem 4

- **Source location**: `extended_v1.tex` (`arXiv:2405.06621v1`),
  Theorem 4 (line 415).
- **Note**: The theorem statement asserts that Construction I has the smallest field size of
  any $[n, n - (b + 1)]$ $(b, 1)$-code whenever $(b + 1) < n \le 3b$, without explicitly
  hypothesizing $1 < b$ (whereas the proof on line 418 restricts to "for any $b > 1$"). At
  $b = 1$ and $n = 3$, the condition $(b + 1) < n \le 3b$ holds ($2 < 3 \le 3$), Construction I
  uses $l_{(3, 1)} = 3$ field elements, yet the binary $[3, 1, 3]$ repetition code over $\mathbb{F}_2$
  is a $[3, 3 - (1 + 1)]$ $(1, 1)$-code over a field of size $2 < 3$.
- **Lean repair & witness**: `constructionOne_min_field_size_of_le_three_mul` in
  [OptimalityAndSparsity.lean](Papers/arxiv_2405_06621/OptimalityAndSparsity.lean) includes `(hb : 1 < b)`, and
  `zmodTwoRepetitionThree_counterexample_thmFour` proves that `TauCeti.repetitionCode (ZMod 2) (Fin 3)`
  satisfies `(1 + 1 < 3 ∧ 3 ≤ 3 * 1)`, `Fintype.card (ZMod 2) < ceilDiv 3 1`,
  `Module.finrank (ZMod 2) zmodTwoRepetitionThree = 3 - (1 + 1)`, and
  `IsTwoBurstRecoverable 1 1 zmodTwoRepetitionThree`.

### 2. Rank Drop in $H_{\mathrm{bin}}$ When $b_2 > 1$

- **Source location**: `extended_v1.tex` (`arXiv:2405.06621v1`),
  Section IV (line 425).
- **Note**: Line 425 describes $H_{\mathrm{bin}}$ as the parity-check matrix of a binary
  $[n, n - (b_1 + b_2 \lceil \log_2(l_{(n, b_1)}) \rceil)]$ $(b_1, b_2)$-code. When $b_2 > 1$ and
  the final partial block of length $n \bmod b_1$ does not cover every residue modulo $b_2$, the
  most-significant-bit row for an omitted residue modulo $b_2$ is identically zero, so $H_{\mathrm{bin}}$
  has strictly smaller row rank and the code has strictly larger dimension
  $n - \operatorname{rank}(H_{\mathrm{bin}}) > n - (b_1 + b_2 \lceil \log_2(l_{(n, b_1)}) \rceil)$.
  The stated dimension formula holds whenever $b_2 = 1$ or
  $b_1 \cdot 2^{\lceil \log_2(l_{(n, b_1)}) \rceil - 1} + b_2 \le n$.
- **Lean repair & witness**: In [OptimalityAndSparsity.lean](Papers/arxiv_2405_06621/OptimalityAndSparsity.lean),
  `sub_le_finrank_binaryConstructionCode` establishes the general lower bound
  `n - (b₁ + b₂ * ceilLog2 (ceilDiv n b₁)) ≤ Module.finrank (ZMod 2) (binaryConstructionCode b₁ b₂ n)`,
  `rank_binaryConstructionParityCheck` and `finrank_binaryConstructionCode_one` prove exact equality
  when `b₂ = 1` or `b₁ * 2 ^ (ceilLog2 (ceilDiv n b₁) - 1) + b₂ ≤ n`, and
  `binaryConstructionCode_rank_drop_example` proves that at `b₁ = 4, b₂ = 2, n = 9`,
  `9 - (4 + 2 * ceilLog2 (ceilDiv 9 4)) = 1 < Module.finrank (ZMod 2) (binaryConstructionCode 4 2 9)`.

### 3. Row-Reduction Convention in the Proof of Section IV Theorem 5

- **Source location**: `extended_v1.tex` (`arXiv:2405.06621v1`),
  Section IV Theorem 5 proof (lines 454–455).
- **Note**: Line 440 defines $\mathcal{H}(n, b)$ as systematic parity-check matrices
  $[P \mid I_{b+1}]$ (with $I_{b+1}$ in the last $b + 1$ columns, matching the convention on
  line 405), whereas lines 454–455 state that the single row operation
  $H(0, :) \mapsto H(0, :) - H(b, :)$ on Construction I yields $[I_{b+1} \mid \hat{P}]$ (which
  places $I_{b+1}$ in the first $b + 1$ columns, requiring row and column reversal to enter
  $\mathcal{H}(n, b)$). Direct row elimination on the last $b + 1$ columns of Construction I
  produces a matrix $H' = [P' \mid I_{b+1}] \in \mathcal{H}(n, b)$ directly, with the exact same
  minimum nonzero entry count $(b + 1) + 3(n - (b + 1)) - (l_{(n, b)} - 2)$.
- **Lean repair & witness**: In [SparsityMatrix.lean](Papers/arxiv_2405_06621/SparsityMatrix.lean),
  `constructionOneRowOp` gives the explicit invertible `(b + 1) × (b + 1)` row operation eliminating
  the last `b + 1` columns of `constructionOneParityCheck b 1 n α` to `I_{b+1}`, and
  `constructionOneSystematicMatrix_in_family` proves `H' ∈ InSystematicTwoBurstPCMFamily b n`,
  while `matrixNnz_constructionOneSystematicMatrix` in
  [SparsityOptimality.lean](Papers/arxiv_2405_06621/SparsityOptimality.lean) proves
  `matrixNnz H' = (b + 1) + 3 * (n - (b + 1)) - (ceilDiv n b - 2)`.

## Source & Attribution

- **Title**: *On Streaming Codes for Simultaneously Correcting Burst and Random Erasures*
- **Author(s)**: Shobhit Bhatnagar, Biswadip Chakraborty, P. Vijay Kumar
- **Copyright**: Copyright © 2024 Shobhit Bhatnagar, Biswadip Chakraborty, P. Vijay Kumar (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.06621 (`arXiv:2405.06621v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
