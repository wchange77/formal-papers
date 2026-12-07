# Row-Merged Polar Codes: Analysis, Design and Decoder Implementation

Lean 4 formalization of `arXiv:2312.14749v1` (*Row-Merged Polar Codes: Analysis, Design and Decoder Implementation*), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

During formalization of the compiled source of `arXiv:2312.14749v1` (*Row-Merged Polar Codes: Analysis, Design and Decoder Implementation*), four mathematical statement discrepancies were identified and verified against compiling Lean 4 counterexamples on genuine carriers under standard Lean axioms.

### 1. Unguarded Weight-Non-Increasing Frozen Set (`sec_design.tex:41`)

- **Source location**: `sec_design.tex`, line 41 (used in Algorithm 1 Phase 2 at line 99).
- **Source statement**: After defining $\mathcal{F}_i^* = \{f \in \mathcal{F} \setminus \mathbb{Z}_i \mid w_{\mathrm{H}}(g_i \oplus g_f) > w_{\mathrm{H}}(g_i)\}$ (line 39), line 41 defines the complementary frozen pool as
  $$\mathcal{F}_i^\circ = \mathcal{F} \setminus \mathcal{F}_i^*,$$
  omitting the subsequent-index restriction $\setminus \mathbb{Z}_i$. In Phase 2 of Algorithm 1 (`sec_design.tex:99`), candidate pairs $(i, f)$ are drawn from $(\mathcal{F}_i^* \cup \mathcal{F}_i^\circ) \setminus \mathcal{D}$, which with $\mathcal{F}_i^\circ = \mathcal{F} \setminus \mathcal{F}_i^*$ admits indices $f < i$ and violates the standing upper-triangularity condition `sec_design.tex:10` ($t_{i, j} = 0$ for $i > j$).
- **Counterexample (`CosetFramework.erratum1_literalWeightNonIncreasingFrozen_counterexample`)**: For $n = 4$ ($N = 16$) and $\mathcal{I} = \{3, 13\}$, we have $i = 3 \in \mathcal{I}_{w_{\min}}^*$ ($w_{\min} = 4$), $0 \in \mathcal{F} \setminus \mathcal{F}_3^*$ (`literalWeightNonIncreasingFrozen 4 {3, 13} 3`), $0 < 3$, and pairing $(3, 0)$ violates both `ValidRowMerges` and `(rowMergeMatrix {3, 13} {(3, 0)}).IsUpperTriangular`.
- **Formalized statement**: `Defs.weightNonIncreasingFrozen` defines $\mathcal{F}_i^\circ = (\mathcal{F} \setminus \mathbb{Z}_{i+1}) \setminus \mathcal{F}_i^*$ (equivalently $\{f \in \mathcal{F} \mid i < f\} \setminus \mathcal{F}_i^*$), matching `sec_design.tex:36, 52` and guaranteeing `IsPreTransformMatrix` and upper-triangularity across all Phase 1 and Phase 2 merges (`RowMergeDesign.validRowMerges_mergeRowsWindowed`).

### 2. Algorithm 1 Outer Acceptance Check Rejects Distance-Increasing Merges (`sec_design.tex:111`)

- **Source location**: `sec_design.tex`, line 111 (Algorithm 1, `alg:row_merge`).
- **Source statement**: Inside the inner scan (lines 105–106), Algorithm 1 tracks the best candidate $(i^*, f^*)$ according to strict lexicographic spectrum improvement:
  $$(d_{\min} = d_{\min}^* \text{ and } A_{d_{\min}} < A_{d_{\min}}^*) \;\text{ or }\; d_{\min} > d_{\min}^*.$$
  However, the outer acceptance test at line 111 checks only
  $$A_{d_{\min}}^* < A_{d_{\min}}^{**},$$
  omitting the strict distance-increase clause $d_{\min}^* > d_{\min}^{**}$. Consequently, whenever a merge raises the minimum distance from $d_{\min}^{**}$ to $d_{\min}^* > d_{\min}^{**}$ while producing $A_{d_{\min}}^* \ge A_{d_{\min}}^{**}$ codewords at the new higher weight $d_{\min}^*$, the outer test rejects the merge and terminates Phase 1 prematurely.
- **Counterexample (`RowMergeEval.erratum2_literalMergeRows_rejects_distance_increase`)**: On the $[16, 2]_2$ polar code $\mathcal{P}(4, \{3, 15\})$, the plain code has $d_{\min} = 4$ and $A_4 = 1$ (`plain_spectrum_four_three_fifteen`). Merging $(3, 13)$ strictly doubles the minimum distance to $d_{\min} = 8$ with $A_8 = 2 \not< 1$. Thus the literal algorithm `RowMergeDesign.literalMergeRows 4 {3, 15}` rejects all merges and returns $\emptyset$ with $d_{\min} = 4$, whereas repaired `RowMergeDesign.mergeRows 4 {3, 15}` accepts $\{(3, 13)\}$ and achieves $d_{\min} = 8$.
- **Formalized statement**: `RowMergeDesign.ImprovesSpectrum` checks `(d > dPrev) ∨ (d = dPrev ∧ a < aPrev)` uniformly in both inner selection and outer acceptance (`mergeRowsWindowed`), proving monotonic lexicographic improvement (`spectrum_mono_mergeRowsWindowed`) and local optimality (`mergeRows_locally_optimal`).

### 3. Unparenthesized `- N - 1` in PFT Node-to-Bit Indexing (`sec_decoding.tex:126`)

- **Source location**: `sec_decoding.tex`, lines 121–128 (Eq. `eq:node2bitIdx`).
- **Source statement**: The formula for the bit index $i \in \mathbb{Z}_N$ associated with local index $i_v \in \mathbb{Z}_{N_v}$ inside layer-$s$ node $v \in \mathbb{Z}_{2^{n-s}-1 : 2^{n-s+1}-1}$ is written
  $$i(i_v) = i_v + \left(2^s \cdot v + \sum_{j=0}^{s-1} 2^j\right) - N - 1$$
  instead of subtracting $(N - 1)$, yielding a shift of $-2$ relative to the intended $- (N - 1) = -N + 1$ term.
- **Counterexample (`FastSSCLDecoding.erratum3_literalNodeToBitIdx_neg`, `erratum3_literalNodeToBitIdx_fig2`)**: For every block-length exponent $n$ and layer $s \le n$, evaluating `literalNodeToBitIdx` at the leftmost layer-$s$ node $v = 2^{n-s} - 1$ and $i_v = 0$ produces $-2 < 0$ (in particular `literalNodeToBitIdx 4 2 3 0 = -2` for Rate-0 node $v = 3$ in Figure 2(b)), outside $\mathbb{Z}_N = \{0, \dots, N - 1\}$.
- **Formalized statement**: `FastSSCLDecoding.pftNodeToBitNat` subtracts $(2^n - 1)$ (`i_v + (2^s * v + ∑_{j<s} 2^j) - (2^n - 1)`), simplifying to $i_v + 2^s (v - (2^{n-s} - 1))$ (`pftNodeToBitNat_eq`) and inducing the verified bijection `FastSSCLDecoding.pftNodeBitEquiv : PftLayerNode n s × Fin (2 ^ s) ≃ Fin (2 ^ n)`.

### 4. Table V Dynamic-Frozen Count for $\mathcal{C}(1024, 512)$ (`tables/precoding_checks.tex:10`)

- **Source location**: `tables/precoding_checks.tex`, line 10 (referenced at `sec_results.tex:153–163`), compared with `tables/row_merges.tex`, lines 15–17, and `sec_design.tex`, line 204 (`ex:P5121024`).
- **Source statement**: Table V reports $|\mathcal{D}| = 13$ for the $\mathcal{C}(1024, 512)$ row-merged ("Repetition") code, whereas Section VI-C states that Table V summarizes the three previously designed codes from Table II (`tables/row_merges.tex`), whose $\mathrm{DE}(1024, 512 + 7)@\SI{0}{\dB}$ entry (lines 15–17) explicitly lists $12$ row-merge pairs with $12$ distinct dynamic frozen targets $\{769, 770, 774, 777, 833, 897, 898, 900, 904, 912, 928, 960\}$.
- **Formal verification (`RateProfileDesign.example3RowMerges_valid_and_zero_xor`, `example3_nonvacuity_witness`)**: Under Section II-D (`sec_preliminaries.tex:86, 101–103`), for any $(1024, 512)$ rate-profile compatible with `example3RowMerges` (including the concrete witness profile `example3WitnessProfile`), `(dynamicFrozenSet I (rowMergeMatrix I example3RowMerges)).card = 12` (not $13$) and $N_{\mathrm{XOR}} = 0$.

## Source & Attribution

- **Title**: *Row-Merged Polar Codes: Analysis, Design and Decoder Implementation*
- **Author(s)**: Andreas Zunker, Marvin Geiselhart, Lucas Johannsen, Claus Kestel, Stephan ten Brink, Timo Vogt, Norbert Wehn
- **Copyright**: Copyright © 2023 Andreas Zunker, Marvin Geiselhart, Lucas Johannsen, Claus Kestel, Stephan ten Brink, Timo Vogt, Norbert Wehn (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2312.14749 (`arXiv:2312.14749v1`); arXiv cs.IT (2023)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All mathematical definitions, theorems, algorithms, algebraic identities, constituent decoder rules, worked examples, and structural code verifications in the active compiled text of `arXiv:2312.14749v1` are formalized in Lean 4 and proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero external axiomatized theorems.

**Empirical and numerical scope note**: Section VI (`sec_results.tex`) and associated tables/figures also report experimental and numerical evaluations that are outside deductive mathematical proof: Monte-Carlo AWGN-BPSK BLER simulation curves and PPV/RCU saddle-point approximations (Figures 4–6), 12 nm FinFET ASIC synthesis and place-and-route timing/area/utilization/power measurements (Table VI and Figure 7), single-core C/Numba runtime benchmarks (Table IV), density-evolution channel reliability runs and SNR threshold sweeps (`2.9 dB`, `0.1 dB`, `0 dB`, `2.2 dB`), exhaustive degree-$\le 20$ PAC polynomial searches, and full numerical weight-spectrum counts $A_w$ for block lengths $N \in \{128, 256, 1024\}$ (Tables I, III, and partial spectrum tables). For those codes, all algebraic identities ($T_{\mathrm{c}}$, $\mu_{\mathrm{A}}$, $\mu_{\mathrm{E}}$, power density), Reed–Muller minimum-distance corollaries, rate-profile dimensions and minimal generator sets, and Table II / Table V dynamic-frozen counts and zero XOR overhead ($N_{\mathrm{XOR}} = 0$) are formally verified. Inactive draft material (`\toremove{...}` blocks and uncompiled auxiliary `.tex` files) is excluded.

Four compiled statement discrepancies discovered during formalization are documented with compiling Lean counterexamples and amended formulations in `## Formalization Notes`.

## Module Map

### Paper-Independent Polar Coding Foundations (`PaperLib`)

Built on canonical `TauCeti` linear coding and `Mathlib` primitives:

| Module | Contents |
|:--- |:--- |
| [`PaperLib/InformationTheory/Coding/PolarCode/Transform.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/PolarCode/Transform.lean) | Arıkan kernel $F$, Kronecker recursion for $G_{2^n}$, involution $G_{2^n}^2 = I_{2^n}$, row weights $\mathrm{wt}(g_i) = 2^{\mathrm{wt}(i)}$, pairwise sum weight equivalence $\mathrm{wt}(g_i \oplus g_k) > \mathrm{wt}(g_i) \iff 2 \le \lvert \mathrm{supp}(k) \setminus \mathrm{supp}(i) \rvert$, universal coset weight lower bound |
| [`PaperLib/InformationTheory/Coding/PolarCode/Basic.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/PolarCode/Basic.lean) | Polar generator matrix $(G_{2^n})_{\mathcal{I}}$, plain polar code $\mathcal{P}(n, \mathcal{I})$, dimension $\lvert\mathcal{I}\rvert$, minimum distance $w_{\min}(\mathcal{I})$, exact REP and SPC subcode identities |
| [`PaperLib/InformationTheory/Coding/PolarCode/PartialOrder.lean`](https://github.com/google-deepmind/formal-papers/blob/main/PaperLib/InformationTheory/Coding/PolarCode/PartialOrder.lean) | Binary domination, left swap, polar partial order $\preccurlyeq$, suffix-weight majorization decidability, decreasing monomial codes, minimal generators, and permutation equivalence $\mathcal{P}(\mathcal{RM}(r, n)) \sim \mathrm{RM}_2(r, n)$ |

### Paper Modules (`Papers.arxiv_2312_14749`)

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv_2312_14749.lean`](Papers/arxiv_2312_14749/) | Root export umbrella | Exports all seven paper modules |
| [`Defs.lean`](Papers/arxiv_2312_14749/Defs.lean) | Sec. II-A, II-B, II-D, III-A | `ptpcCode`, `IsPreTransformMatrix`, `exists_ptpcCode_eq_of_linearCode` (Footnote 1), `IsCrcAidedPreTransform`, `pacPreTransformMatrix`, `rowMergedPolarCode`, `totalDynamicFrozenXorCount_rowMergeMatrix_eq_zero`, `weightIncreasingFrozen`, `weightNonIncreasingFrozen` |
| [`AwgnUnionBound.lean`](Papers/arxiv_2312_14749/AwgnUnionBound.lean) | Sec. II-B (`eq:unionbound`) | `gaussianQ`, `awgnNoiseMeasure`, `awgnBpskMlFer_eq_zero_codeword`, `awgnBpskMlFer_le_unionBound`, `awgnBpskTruncatedUnionBound_le_unionBound`, `nonvacuity_rowMergedPolarCode_witness` |
| [`CosetFramework.lean`](Papers/arxiv_2312_14749/CosetFramework.lean) | Sec. III-A (`thm:dmin=wmin`), Ex. 1–2, Tab. II/V | `ptpcCoset`, `ptpcCode_coe_eq_singleton_zero_union_biUnion_ptpcCoset`, `weightDistribution_ptpcCode_eq_sum_ptpcCosetWeightSet`, `minRowWeight_le_hammingMinDist_ptpcCode`, `hammingMinDist_ptpcCode_eq_of_isDecreasingPolarSet`, `erratum1_literalWeightNonIncreasingFrozen_counterexample`, `example1RowMerges`, `example2RowMerges` |
| [`RowMergeDesign.lean`](Papers/arxiv_2312_14749/RowMergeDesign.lean) | Sec. III-B (Alg. 1, Rem. 1) | `mergeRowsWindowed`, `mergeRows`, `mergeRowsTwo`, `literalMergeRows`, `validRowMerges_mergeRowsWindowed`, `spectrum_mono_mergeRowsWindowed`, `mergeRows_locally_optimal` |
| [`RowMergeEval.lean`](Papers/arxiv_2312_14749/RowMergeEval.lean) | Sec. III-B computable verification | `rowMergedMinDistList`, `rowMergedMinWeightCountList`, `mergeRowsWindowedList`, soundness equivalences, `erratum2_literalMergeRows_rejects_distance_increase`, `mergeRowsTwo_eq_mergeRows_four_three_fifteen` |
| [`FastSSCLDecoding.lean`](Papers/arxiv_2312_14749/FastSSCLDecoding.lean) | Sec. IV, Sec. V, Figs. 2–3 | `pftLeftMinSum`, `pftRightLlr`, `pftCombinePartialSums_eq_polarTransform`, `pftNodeBitEquiv`, `erratum3_literalNodeToBitIdx_neg`, `nodePathMetricUpdate_eq_foldl_sclPathMetricStep`, `ibeExtract`, `backtrackOriginPath`, `ptpcDynamicFrozenVector`, `constituentAffineCoset_iff`, `rate0DynFrozen_coset_eq_singleton`, `repDynFrozen_coset_eq_pair`, `nodePathMetricUpdate_repDynFrozenPrimary_le_of_mem_coset`, `dynamicFrozenPartialSum_single_zero`, `spcDynFrozenDecode`, `nodePathMetricUpdate_spcDynFrozenDecode_le`, `fig2_and_fig3_verified_example` |
| [`RateProfileDesign.lean`](Papers/arxiv_2312_14749/RateProfileDesign.lean) | Sec. III-C.2 (Alg. 2, Ex. 3), Tab. II/V, Sec. VI-A/C | `rateProfileDesign`, `rateProfileDesign_spec`, `rateProfileDesign_eq_none_of_full_rate`, `nonDecreasing_of_rateProfileDesign_gt_minRowWeight`, `alg2_witness_sixteen_six_six`, `example3RowMerges_valid_and_zero_xor`, `example3_nonvacuity_witness`, `rowMergedPolarCode_polarReedMullerSet_minDist`, `powerDensity_eq_energyEfficiency_mul_areaEfficiency` |

## Main Verified Results

- **AWGN-BPSK Union Bound** (`AwgnUnionBound.awgnBpskMlFer_le_unionBound`): Using coordinate sign-flip measure preservation of `Measure.pi (fun _ ↦ gaussianReal 0 1)`, the ML frame error rate is independent of the transmitted codeword and bounded above by $\sum_{w=1}^{N} A_w(\mathcal{C})\, Q(\sqrt{2 w R E_{\mathrm{b}} / N_0})$.
- **Minimum-Distance Invariance on Decreasing Rate-Profiles** (`CosetFramework.hammingMinDist_ptpcCode_eq_of_isDecreasingPolarSet`): On every decreasing monomial profile $\mathcal{I}$, $i^\circ = \max(\mathcal{I}_{w_{\min}}) = 2^n - 2^n / w_{\min}$ lies in $\mathcal{I}_{w_{\min}}^\circ$ because the entire tail $\mathbb{Z}_{i^\circ : 2^n}$ is contained in $\mathcal{I}$, forcing $g_{i^\circ} \in \mathcal{P}(\mathcal{I}, T)$ and hence $d_{\min}(\mathcal{P}(\mathcal{I}, T)) = d_{\min}(\mathcal{P}(\mathcal{I})) = w_{\min}$.
- **Greedy Row-Merge Design & Two-Index Simplification** (`RowMergeDesign.mergeRows`, `RowMergeEval`): Formalizes the lexicographic spectrum-improvement loop over $\mathcal{F}_i^*$ followed by $\mathcal{F}_i^\circ$, proves validity, zero XOR overhead, spectrum monotonicity, and single-pair local optimality at termination, and proves exact soundness of computable evaluation mirrors.
- **Iterative Non-Decreasing Rate-Profile Design** (`RateProfileDesign.rateProfileDesign_spec`): Verifies dimension preservation, validity, zero dynamic-frozen XOR overhead, target minimum-distance satisfaction on successful termination, and Theorem 1 necessity ($\neg \mathrm{IsDecreasingPolarSet}\;n\;\mathcal{I}$ whenever $d_{\min} > w_{\min}$), with explicit $[16, 6, 6]_2$ and $[1024, 512]_2$ witnesses.
- **Dynamic-Frozen FSSCL Decoding & Hardware Kernels** (`FastSSCLDecoding`): Establishes the affine coset theorem for dynamic-frozen constituent nodes ($\beta - \chi \in \mathcal{P}(s, \mathcal{I}_v)$), ML path-metric optimality for Rate-0, REP (with exact gap $|\sum_j \alpha_j (-1)^{\chi_j}|$), and SPC Wagner decoding (including $\chi$-elimination $\chi = e_0 u_d$), information bit extraction invariance, path-pointer backtracking, and full circuit verification of Figures 2 and 3.
