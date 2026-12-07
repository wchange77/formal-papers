# Extending the Applicability of Bloom Filters by Relaxing their Parameter Constraints

Lean 4 (`v4.36.0`) formalization of *"Extending the Applicability of Bloom Filters by Relaxing
their Parameter Constraints"* by Paul Walther, Wejdene Mansour, Johann Maximilian Zollner, and
Martin Werner (`arXiv:2502.02193v1`). All declarations live under `namespace Papers.arxiv_2502_02193`
and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero
`sorry`s.

## Source & Attribution

- **Title**: *Extending the Applicability of Bloom Filters by Relaxing their Parameter Constraints*
- **Author(s)**: Paul Walther, Wejdene Mansour, Johann Maximilian Zollner, Martin Werner
- **Copyright**: Copyright © 2025 Paul Walther, Wejdene Mansour, Johann Maximilian Zollner, Martin Werner (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2502.02193 (`arXiv:2502.02193v1`); DOI: https://doi.org/10.1007/978-3-032-05727-3_2
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

This formalization covers all mathematical definitions, algorithms, lemmas, theorems, corollaries,
and the processing-time conjecture in `main.tex` (Sections 2–4),
together with a rigorous formal explanation of the empirical artifacts reported in Section 5.
In particular, while Theorem 1 holds for the continuous exponential false positive formula
$p_{\mathrm{FP}}^{\mathrm{exp}}(m, n, k) = (1 - e^{-kn/m})^k$ at $k^* = \frac{m}{n}\ln 2$, we also
prove concrete counterexamples showing (i) that $k^*$ does not minimize the finite-$m$ exact-base
formula $(1 - (1 - 1/m)^{kn})^k$ invoked in Case b (repaired by $k^*_{\mathrm{exact}} =
\frac{\ln 2}{-n \ln(1 - 1/m)}$), and (ii) that for the actual probabilistically activated
Rational Bloom Filter of Definitions 1–2 and Algorithm 1, Jensen's inequality makes the true false
positive rate strictly higher than $q^k$—and strictly higher than standard integer Bloom filters
at both the paper's Section 3 example ($m = 10, n = 5$), Section 5 experiment ($m = 131{,}072,
n = 60{,}000$), and in an exact finite uniform-hash probability space ($m = 2, n = 1$) without any
asymptotic approximation. See `## Formalization Notes` below.

## Module Overview

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2502_02193.Defs` | Standard Bloom filters (`BloomFilter`), Equations (1)–(3) and (10), Definitions 1–2 (`ProbActivatedHash`, `RationalBloomFilter`), and Algorithm 1 constructors (`ofThreshold`, `ofReusedHash`). |
| `Papers.arxiv_2502_02193.RationalBloom` | Lemma 1 (`rbf_no_false_negatives`), Algorithm 1 activation bounds, Theorem 1 under `fpRateExp`, exact-base repair (`rbf_fpRateExact_le_bf_fpRateExact`) and counterexample (`fpRateExact_optimalK_gt_one_counterexample`), operational RBF FP rate (`rbfActualFpRate`, `rbfActualFpRateExp`), Jensen gap (`rbfActualFpRate_gt_pow`), and exponential-fill + exact finite-space counterexamples (`rbfActualFpRateExp_10_5_gt_bf_one`, `rbfActualFpRateExp_131072_60000_gt_bf_one`, `rbfTwoOneFpProb_gt_bf_one`, `alg1TwoOneHalfFpProb_gt_bf_one`). |
| `Papers.arxiv_2502_02193.BlockBloom` | Definitions 3–5 (`IsVariableSized`, `binaryBlocks`, `subsetHash`, `VSBBF`), Lemma 2 (existence, uniqueness, examples `m = 11` and `m = 25`), Algorithm 2 (`doubleHashVSBBF`), Lemma 3 (`vsbbf_no_false_negatives`), Theorem 2 (`vsbbf_fp_prob_eq_prod`), Corollary 1 (`vsbbf_binaryBlocks_fpRateExp_eq`), Corollary 2 (`vsbbf_zero_storage_overhead`), Conjecture 1 (`ProcessingTimeConjecture`, `hammingWeight_eq_sum_digits`, `vsbbf_processing_time_le_of_cost_bound`), and subset compression. |
| `Papers.arxiv_2502_02193.ClashAnalysis` | Theorem 3 Equations (8)–(13) (`fpRate_half_clash_gt`, `sum_optimalK_eq`, `blockClashApprox_lt_clashApprox`, `vsbbf_blockClashApprox_lt_clashApprox`), exact expected colliding-pair derivation (`expectedCollidingPairs_eq_clashSum`), operational RBF clash reduction (`rbfBlockClash_lt_rbfClash`), exact birthday-problem clash reduction (`exactBlockClashProb_lt_exactClashProb`), and `m = 11` joint non-vacuity witness (`vsbbf_joint_nonvacuity_m11`). |
| `Papers.arxiv_2502_02193` | Root re-export of all four modules. |

## Paper-to-Lean Correspondence

| Source item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2502_02193.*`) |
| :--- | :--- |
| Section 2, Standard BF & no false negatives (`L118-129`) | `BloomFilter`, `BloomFilter.no_false_negatives`, `BloomFilter.no_false_negatives_list` |
| Section 2, Eqns. (1)–(3) (`L144-188`) | `fpRateExact`, `fpRateExp`, `fractionOfZerosExp`, `optimalK`, `fractionOfZerosExp_optimalK`, `fpRateExp_optimalK`, `fpRateExp_le_fpRateExact`, `hash_mod_two_pow_eq_and` |
| Definition 1 (`def:probhashfunc`, `L199-203`) | `ProbActivatedHash` |
| Definition 2 (`L206-208`) | `RationalBloomFilter` |
| Algorithm 1 (`alg:rationalbloom`, `L218-234`) | `RationalBloomFilter.ofThreshold`, `RationalBloomFilter.ofReusedHash`, `alg1_activation_card`, `alg1_activation_prob_bounds`, `alg1_activation_prob_eq` |
| Lemma 1 (`lemma:rational_no_fn`, `L239-250`) | `bf_insertSet_le_rbf_insertSet`, `rbf_no_false_negatives`, `rbf_no_false_negatives_list`, `alg1_no_false_negatives`, `alg1_reusedHash_no_false_negatives` |
| Theorem 1 (`L251-259`) | Continuous exponential model: `rbf_fpRateExp_le_bf_fpRateExp`, `rbf_fpRateExp_lt_bf_case_gt`, `rbf_fpRateExp_lt_bf_case_lt`, `rbf_fpRateExp_eq_bf_case_eq`; exact-base repair & counterexample: `rbf_fpRateExact_le_bf_fpRateExact`, `fpRateExact_optimalK_gt_one_counterexample`; operational RBF refutations: `rbfActualFpRate_gt_pow`, `rbfActualFpRateExp_10_5_gt_bf_one`, `rbfActualFpRateExp_10_5_gt_bf_two`, `rbfActualFpRateExp_131072_60000_gt_bf_one`, `rbfActualFpRateExp_131072_60000_gt_bf_two`, `rbfTwoOneFpProb_gt_bf_one`, `alg1TwoOneHalfFpProb_gt_bf_one` |
| Definition 3 (`def:variable_sized_bf`, `L280-283`) | `IsVariableSized`, `isVariableSized_iff`, `isVariableSized_iff_two_le_hammingWeight` |
| Lemma 2 (`L286-291`) & Figs. 4–5 | `binaryBlocks`, `binaryBlocks_isPowerOfTwo`, `binaryBlocks_pairwise_gt`, `binaryBlocks_sum`, `exists_binary_powerOfTwo_decomposition`, `binaryBlocks_unique`, `binaryBlocks_11`, `binaryBlocks_25` |
| Definition 4 (`L298-301`) | `subsetHash`, `subsetHash_eq_mod_add`, `subsetHash_mem_range`, `subsetHash_disjoint`, `blockSlot_disjoint`, `blockSlot_surjective` |
| Definition 5 (`L304-306`) | `VSBBF`, `vsbbf_blockSlice_insertSet` |
| Algorithm 2 (`alg:blockbloom_insert`, `L321-342`) | `doubleHashVSBBF`, `doubleHashVSBBF_slot_eq`, `doubleHashVSBBF_no_false_negatives` |
| Lemma 3 (`L346-352`) | `vsbbf_no_false_negatives`, `vsbbf_no_false_negatives_list` |
| Theorem 2 (`L355-367`) | `vsbbf_fp_prob_eq_prod_ennreal`, `vsbbf_fp_prob_eq_prod`, `vsbbfFpRateExp` |
| Corollary 1 (`L369-392`) | `vsbbf_fpRateExp_eq_bf_fpRateExp`, `vsbbf_binaryBlocks_fpRateExp_eq` |
| Theorem 3 (`L396-436`) | `fpRate_half_clash_gt`, `sum_optimalK_eq`, `vsbbf_sum_optimalK_eq`, `clashSum_eq_clashApprox`, `clashApprox_sub_blockClashApprox`, `blockClashApprox_lt_clashApprox`, `vsbbf_blockClashApprox_lt_clashApprox`, `expectedCollidingPairs_eq_clashSum`, `rbfBlockClash_lt_rbfClash`, `exactNoClashProb_eq_injective_prob`, `exactBlockClashProb_lt_exactClashProb` |
| Corollary 2 (`L438-448`) | `vsbbfSchedule`, `vsbbf_zero_storage_overhead` |
| Conjecture 1 (`L449-453`) | `ProcessingTimeConjecture`, `hammingWeight_eq_sum_digits`, `vsbbf_processing_time_le_of_cost_bound` |
| Section 4, Compression ratios (`L455`) | `VSBBF.querySubblocks`, `vsbbf_subblocks_no_false_negatives`, `vsbbf_compression_ratio_bounds` |

## Formalization Notes

1. **Theorem 1 (`main.tex:251-259`, `arXiv:2502.02193`) — Continuous formula vs. exact-base minimizer vs. operational RBF false positive rate:**
   - *Continuous exponential formula:* For $p_{\mathrm{FP}}^{\mathrm{exp}}(m, n, k) = (1 - e^{-kn/m})^k$ (Equation (1) RHS), $k^* = \frac{m}{n}\ln 2$ is indeed the unique global minimizer on $(0, \infty)$, achieving fraction of zeros $1/2$ and satisfying all three cases (a, b, c) of Theorem 1 (`rbf_fpRateExp_le_bf_fpRateExp`).
   - *Exact-base formula in Case b (`main.tex:257`):* For the finite-$m$ exact-base formula $p_{\mathrm{FP}}^{\mathrm{exact}}(m, n, k) = (1 - (1 - 1/m)^{kn})^k$ ($m > 1$), the unique global minimizer is $k^*_{\mathrm{exact}} = \frac{\ln 2}{-n \ln(1 - 1/m)} < k^*$ (`rbf_fpRateExact_le_bf_fpRateExact`). Evaluating $p_{\mathrm{FP}}^{\mathrm{exact}}$ at the asymptotic optimum $k^* = \frac{m}{n}\ln 2$ can strictly exceed an integer Bloom filter: `fpRateExact_optimalK_gt_one_counterexample` proves $p_{\mathrm{FP}}^{\mathrm{exact}}(2, 1, 1) = 1/2 < p_{\mathrm{FP}}^{\mathrm{exact}}(2, 1, 2\ln 2)$.
   - *Operational RBF (Definitions 1–2, Algorithm 1, and Section 5 `main.tex:463-471`):* In a probabilistically activated RBF with parameter $k = \lfloor k \rfloor + p$ ($p \in [0, 1)$), a queried uninserted item checks $\lfloor k \rfloor$ bits with probability $1 - p$ and $\lfloor k \rfloor + 1$ bits with probability $p$. Given bit-$1$ fraction $q \in (0, 1)$, the actual query false positive rate is the convex combination $(1 - p) q^{\lfloor k \rfloor} + p q^{\lfloor k \rfloor + 1}$, which strictly exceeds $q^k$ whenever $p \in (0, 1)$ by strict convexity of $t \mapsto q^t$ (`rbfActualFpRate_gt_pow`). Consequently, Theorem 1 does not hold for the operational RBF itself:
     - In the exponential-fill model ($q = 1 - e^{-kn/m}$), the operational RBF at $k^*$ has a strictly higher false positive rate than **both** $k_{\mathrm{BF}} = 1$ and $k_{\mathrm{BF}} = 2$ at the paper's Section 3 example $m = 10, n = 5$ (`rbfActualFpRateExp_10_5_gt_bf_one`, `rbfActualFpRateExp_10_5_gt_bf_two`) and at the paper's Section 5 experimental setting $m = 131{,}072, n = 60{,}000$ (`rbfActualFpRateExp_131072_60000_gt_bf_one`, `rbfActualFpRateExp_131072_60000_gt_bf_two`), giving a mathematical explanation for the local minima at integer $k$ observed empirically in Section 5 (`main.tex:463-471`).
     - In an exact finite uniform-hash probability space with zero asymptotic approximation ($m = 2, n = 1$), `rbfTwoOneFpProb_eq` and `rbfTwoOneFpProb_gt_bf_one` prove that the operational RBF false positive probability equals $\frac{1}{2} + \frac{p^2}{8} > \frac{1}{2} = p_{\mathrm{FP}}^{\mathrm{BF}}(1)$ for every $p \in (0, 1]$ (including $k^* = 2\ln 2$ and exact rational $k = 3/2$). Using Algorithm 1 Line 6's reused decision hash $H_r = H_1$ (`ofReusedHash`) at $m = 2, n = 1, k = 3/2$, `alg1TwoOneHalfFpProb_eq` and `alg1TwoOneHalfFpProb_gt_bf_one` prove an exact false positive probability of $9/16 > 1/2$.
2. **Algorithm 2 (`alg:blockbloom_insert`, `main.tex:335-339`, `arXiv:2502.02193`) and binary-set notation (`main.tex:315`):**
   - In Algorithm 2 (`main.tex:338`), `offset += m_j` is indented inside the inner loop `for i ← 0 to k_j`, which would shift the block base offset on every hash rather than once per block and overflow block `I^j` and total length `m_BF` whenever `k_j ≥ 1`. In `doubleHashVSBBF`, each block `j` uses the fixed block offset `blockOffset (binaryBlocks m) j = ∑_{r < j} m_r` matching Definition 4–5 (`doubleHashVSBBF_slot_eq`).
   - On `main.tex:315`, `{2^{m_i}} ∀ i | m_i = 1` is a minor notation slip for `{2^i | m_i = 1}` (Algorithm 2 Line 7 uses $2^{\text{length}-j-1}$ as intended); `binaryBlocks` uses the bit positions `Nat.bitIndices`.
3. **Theorem 3 (`main.tex:416-434`, `arXiv:2502.02193`) — Expected colliding pairs vs. exact clash probability:**
   - Equation (11), $\sum_{i=1}^{k-1} \frac{i}{m} = \frac{k(k-1)}{2m}$, is the expected number of colliding hash pairs (and first-order union bound on the clash probability), proved in `expectedCollidingPairs_eq_clashSum`. For $k = 3$ and $m \ge 2$, the exact clash probability is $3/m - 2/m^2 < 3/m$ (`exactClashProb_three_lt_clashSum`).
   - Strict clash reduction for all $J > 1$ holds under **all three** measures: the paper's Equations (11)–(13) (`blockClashApprox_lt_clashApprox`, `vsbbf_blockClashApprox_lt_clashApprox`), actual operational RBF expected colliding pairs for any real $\alpha > 1/m$ (`rbfBlockClash_lt_rbfClash`), and the exact birthday-problem clash probability for proportional positive integer hash counts (`exactBlockClashProb_lt_exactClashProb`).
4. **Conjecture 1 (`main.tex:449-453`, `arXiv:2502.02193`):**
   - Formulated as an explicit predicate `ProcessingTimeConjecture` parameterized by abstract insertion/query runtime functions `(tBF, tBlock)`, paired with the Hamming-weight theorem (`hammingWeight_eq_sum_digits`) and the sufficient cost-model criterion stated in `main.tex:452` (`vsbbf_processing_time_le_of_cost_bound`).
