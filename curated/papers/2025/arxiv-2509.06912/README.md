# Rate-Optimal Streaming Codes over Three-Node Relay Networks with Burst Erasures

Lean 4 formalization of:

* **Authors**: Zhipeng Li, Wenjie Ma, and Zhifang Zhang
* **Title**: *Rate-Optimal Streaming Codes over Three-Node Relay Networks with Burst Erasures*
* **Source**: `arXiv:2509.06912v1` ([`https://arxiv.org/abs/2509.06912`](https://arxiv.org/abs/2509.06912))

## Overview & Scope

This package formalizes all definitions, equations, lemmas, theorems, remarks, and explicit examples
of `arXiv:2509.06912v1` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
inside `namespace Papers.arxiv_2509_06912`, built on the canonical streaming-code predicates in
`PaperLib.InformationTheory.StreamingCode.Basic` (`InformationTheory.IsCausalPacketEncoder`,
`InformationTheory.IsSystematicPacketEncoder`, `InformationTheory.IsDelayRecoverable`,
`InformationTheory.IsStreamingCode`, `InformationTheory.IsDCSWChannelPattern`,
`InformationTheory.streamingOptRate`).

No external `megatheorem` axioms or conditional conjecture hypotheses are used.

## Section-to-Module Mapping

| Paper Section | Module | Main Declarations |
|:--- |:--- |:--- |
| Section I & II-A–II-C (eqs. (1)–(5), Definition 1) | `Papers/arxiv_2509_06912/Basic.lean` | `threeNodeRateBound`, `threeNodeRateBound_eq_min_streamingOptRate`, `modOneBased`, `blockMatrix`, `flatBlockMatrix`, `convGenMatrix`, `convEncoder`, `convEncoder_eq_sum_convGenMatrix`, `recoveryMatrix`, `reducedParityPacket_eq_mul_recoveryMatrix`, `isDCSWChannelPattern_zero_iff`, `isDCSWChannelPattern_one_iff_zero`, `HasDelayProfile`, `HasDelayProfile.isStreamingCode_zero`, `HasBurstMatrixDelayProfile`, `hasDelayProfile_convEncoder_of_hasBurstMatrixDelayProfile`, `ThreeNodeStreamingCode`, `IsValidTBSC`, `IsValidTBSC.rate_le_threeNodeRateBound`, `IsRateOptimalTBSC` |
| Section III-A (rules (i)–(iii), eq. (6), Lemma 1) | `Papers/arxiv_2509_06912/SRCode.lean` | `srP`, `srQ`, `sub_eq_srP_mul_add_srQ`, `srP_add_one_eq_ceilDiv`, `srP_add_one_eq_natCeil`, `srP_cond_iff_rat_div_ge_ceil`, `srParityMatrix`, `srEncoder`, `srDelayProfile`, `recoveryBlock_srParityMatrix_pivot`, `hasBurstMatrixDelayProfile_srCode`, `hasDelayProfile_srCode`, `hasDelayProfile_binarySRCode`, `isStreamingCode_srCode` |
| Section III-B (rules (I)–(IV), eq. (9), Lemma 2) | `Papers/arxiv_2509_06912/RDInvertible.lean` | `rdParityMatrix`, `rdParityMatrix_rule_I`, `rdParityMatrix_rule_II`, `rdParityMatrix_rule_III`, `rdTildeEquiv`, `rdTildeP`, `rdTildeP_eq_ite_rdTildeEquiv`, `rdTopBlock`, `rdTopMatrixP0`, `rdP0Equiv`, `rdPermutedP0`, `rdFlatTopMatrixP0`, `rdFlatTopMatrixP0Inv`, `invertibleRdFlatTopMatrixP0`, `isUnit_rdFlatTopMatrixP0`, `isUnit_det_rdFlatTopMatrixP0`, `det_rdFlatTopMatrixP0_zmod2` |
| Section III-B (Lemma 3) | `Papers/arxiv_2509_06912/RDCode.lean` | `rdEncoder`, `eq_zero_of_vecMul_rdTopMatrixP0`, `rdDelayProfile`, `rdCode_recover_case1_direct`, `rdCode_recover_all_top_q`, `hasBurstMatrixDelayProfile_rdCode`, `hasDelayProfile_rdCode`, `hasDelayProfile_binaryRDCode`, `isStreamingCode_rdCode` |
| Section III-C & Section IV (eq. (10), Theorem 4, Theorem 5, Remark 1, Example) | `Papers/arxiv_2509_06912/RelayNetwork.lean` | `revCoord`, `dfRelay`, `isCausalPacketEncoder_dfRelay`, `dfRelay_observeStream_eq`, `dfTBSC`, `dfTBSC_dest_recoverable_sub`, `isValidTBSC_dfTBSC`, `relayShiftL`, `srDelayProfile_add_rdDelayProfile_revCoord_le`, `tbscLt`, `binaryTBSCLt`, `tbscLt_relay_eq`, `isValidTBSC_tbscLt`, `isRateOptimalTBSC_tbscLt`, `isRateOptimalTBSC_binaryTBSCLt`, `isRateOptimalTBSC_binaryTBSCLt_of_ceil`, `tbscGt`, `binaryTBSCGt`, `isRateOptimalTBSC_tbscGt`, `isRateOptimalTBSC_binaryTBSCGt`, `isRateOptimalTBSC_binaryTBSCGt_of_ceil`, `srP_cond_of_rat_ge`, `isRateOptimalTBSC_binaryTBSCLt_of_rat_cond`, `isRateOptimalTBSC_binaryTBSCGt_of_rat_cond`, `exists_rateOptimalBinaryTBSC_of_unified_cond`, `exists_rateOptimalBinaryTBSC_of_rat_cond`, `remark1_regime_two_three`, `isRateOptimalTBSC_example_two_three_five`, `example_srParityMatrices_two_three_seven`, `example_rdParityMatrices_two_three_seven`, `isRateOptimalTBSC_example_two_three_seven`, `isRateOptimalTBSC_example_three_two_seven` |

## Statement Inventory

| Source Location | Paper Item | Lean Declaration(s) |
|:--- |:--- |:--- |
| Section I, eq. (1) | Three-node streaming code rate upper bound $\min\{\frac{T - b_1}{T - b_1 + b_2}, \frac{T - b_2}{T - b_2 + b_1}\}$ | `threeNodeRateBound`, `threeNodeRateBound_eq_min_streamingOptRate`, `threeNodeRateBound_eq_left`, `threeNodeRateBound_eq_right`, `IsValidTBSC.rate_le_threeNodeRateBound` |
| Section II-B, eq. (2) & eq. (3) | Systematic convolutional encoding $X[t] = \sum_{s=0}^t S[s] G_{t-s}$ and $P[t] = \sum_{i=0}^T S[t-i] P_i$ | `convGenMatrix`, `convParityStream`, `convEncoder`, `convEncoder_eq_sum_convGenMatrix` |
| Section II-B, eqs. (4)–(5) | Reduced parity vector after burst erasure of length $b$ and block matrix $\mathbf{P}$ | `recoveryBlock`, `recoveryMatrix`, `reducedParityPacket_eq_mul_recoveryMatrix` |
| Section II-B, Definition 1 | Delay profile $(t_1, \dots, t_k)$ of a $(b, T)$ streaming code over sliding-window burst erasures | `HasDelayProfile`, `HasDelayProfile.isDelayRecoverable`, `HasDelayProfile.isStreamingCode_zero`, `HasBurstMatrixDelayProfile`, `hasDelayProfile_convEncoder_of_hasBurstMatrixDelayProfile` |
| Section III-A, rules (i)–(iii), eq. (6), Lemma 1 | SR code construction and delay profile under $\frac{T - b_2}{b_1} \ge p + 1 = \lceil\frac{T - b_1}{b_2}\rceil$ | `srP_add_one_eq_natCeil`, `srP_cond_iff_rat_div_ge_ceil`, `srParityMatrix`, `srEncoder`, `srDelayProfile`, `hasBurstMatrixDelayProfile_srCode`, `hasDelayProfile_srCode`, `hasDelayProfile_binarySRCode`, `isStreamingCode_srCode` |
| Section III-B, rules (I)–(IV), eq. (9) | RD parity matrices $P'_i$ and left-most submatrix $\mathbf{P}'_0$ | `rdParityMatrix`, `rdParityMatrix_rule_I`, `rdParityMatrix_rule_II`, `rdParityMatrix_rule_III`, `rdTopBlock`, `rdTopMatrixP0` |
| Section III-B, Lemma 2 | Invertibility of the top-$q$-rows $b_2 q \times b_2 q$ submatrix of $\mathbf{P}'_0$ | `rdTildeEquiv`, `rdTildeP_eq_ite_rdTildeEquiv`, `rdFlatTopMatrixP0`, `invertibleRdFlatTopMatrixP0`, `isUnit_rdFlatTopMatrixP0`, `isUnit_det_rdFlatTopMatrixP0`, `det_rdFlatTopMatrixP0_zmod2` |
| Section III-B, Lemma 3 | Delay profile of the RD code | `rdEncoder`, `rdDelayProfile`, `hasBurstMatrixDelayProfile_rdCode`, `hasDelayProfile_rdCode`, `hasDelayProfile_binaryRDCode`, `isStreamingCode_rdCode` |
| Section III-C, eq. (10) | Causal observation-only relay map $R_i[t] = S_{k+1-i}[t - l_i b_1]$ | `revCoord`, `dfRelay`, `isCausalPacketEncoder_dfRelay`, `relayShiftL`, `tbscLt_relay_eq` |
| Section III-C, Theorem 4 | Rate-optimal binary $(b_1, b_2, T)$ TBSC for $b_1 < b_2$ | `srDelayProfile_add_rdDelayProfile_revCoord_le`, `dfTBSC_dest_recoverable_sub`, `isValidTBSC_tbscLt`, `isRateOptimalTBSC_tbscLt`, `isRateOptimalTBSC_binaryTBSCLt`, `isRateOptimalTBSC_binaryTBSCLt_of_ceil` |
| Section III-C, Theorem 5 | Rate-optimal binary $(b_1, b_2, T)$ TBSC for $b_2 < b_1$ under $\frac{T - b_1}{b_2} \ge \lceil\frac{T - b_2}{b_1}\rceil$ | `tbscGt`, `binaryTBSCGt`, `rdDelayProfile_add_srDelayProfile_revCoord_le`, `isValidTBSC_tbscGt`, `isRateOptimalTBSC_tbscGt`, `isRateOptimalTBSC_binaryTBSCGt`, `isRateOptimalTBSC_binaryTBSCGt_of_ceil` |
| Section III-C, Remark 1 | Unified $(\min, \max)$ condition, sufficient rational condition $T - b_1 - b_2 \ge \frac{b_1 b_2}{\lvert b_1 - b_2 \rvert}$, and $(b_1, b_2) = (2, 3)$ parameter comparison | `srP_cond_of_rat_ge`, `isRateOptimalTBSC_binaryTBSCLt_of_rat_cond`, `isRateOptimalTBSC_binaryTBSCGt_of_rat_cond`, `exists_rateOptimalBinaryTBSC_of_unified_cond`, `exists_rateOptimalBinaryTBSC_of_rat_cond`, `remark1_regime_two_three`, `isRateOptimalTBSC_example_two_three_five` |
| Section IV, Example | Concrete binary TBSC for $(b_1, b_2, T) = (2, 3, 7)$ with rate $5/8$, parity matrices $P_1 \dots P_4$ and $P'_1 \dots P'_5$, and delay profiles $(2, 2, 2, 4, 4)$ and $(3, 3, 5, 5, 5)$ | `example_srParityMatrices_two_three_seven`, `example_srDelayProfile_two_three_seven`, `example_rdParityMatrices_two_three_seven`, `example_rdDelayProfile_two_three_seven`, `example_total_delay_two_three_seven`, `isRateOptimalTBSC_example_two_three_seven`, `isRateOptimalTBSC_example_three_two_seven` |

## Source & Attribution

* **Title**: *Rate-Optimal Streaming Codes over Three-Node Relay Networks with Burst Erasures*
* **Authors / Creators**: Zhipeng Li, Wenjie Ma, and Zhifang Zhang
* **Copyright Notice**: Copyright © 2025 Zhipeng Li, Wenjie Ma, and Zhifang Zhang. Retained under the Creative Commons Attribution 4.0 International license.
* **Source Preprint**: [`https://arxiv.org/abs/2509.06912`](https://arxiv.org/abs/2509.06912) (`arXiv:2509.06912v1`)
* **License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`, [`https://creativecommons.org/licenses/by/4.0/`](https://creativecommons.org/licenses/by/4.0/), full legal code at [`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode))
* **Disclaimer of Warranties**: The original work is licensed "as-is" and without warranties of any kind, as set forth in Section 5 of the CC BY 4.0 legal code ([`https://creativecommons.org/licenses/by/4.0/legalcode`](https://creativecommons.org/licenses/by/4.0/legalcode)).
* **Adaptation / Modification Notice**: The Lean 4 modules in `Papers/arxiv_2509_06912/` and `Papers/arxiv_2509_06912.lean`, together with `README.md`, are an AI-generated mathematical formalization adapted from `arXiv:2509.06912v1`.
* **Non-Endorsement Notice**: Nothing in this formalization constitutes or implies endorsement by the original authors or attribution parties.
