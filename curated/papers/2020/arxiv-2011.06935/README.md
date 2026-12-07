# Mathematical Analysis of Path MTU Discovery With New Generation Networks (`arXiv:2011.06935v2`)

Lean 4 formalization of Ishfaq Hussain and Janibul Bashir, *"Mathematical Analysis of Path MTU Discovery With New Generation Networks"*, `arXiv:2011.06935v2`.

## Source & Attribution

- **Title**: *Mathematical Analysis of Path MTU Discovery With New Generation Networks*
- **Author(s)**: Ishfaq Hussain, Janibul Bashir
- **Copyright**: Copyright © 2020 Ishfaq Hussain, Janibul Bashir (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.06935 (`arXiv:2011.06935v2`, updated 2022-08-05); arXiv cs.NI (2020)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from `arXiv:2011.06935v2`. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- All definitions and theorems live inside `namespace Papers.arxiv_2011_06935` and are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- The formalization covers the entire mathematical content of Sections IV, V, and VI of `arXiv:2011.06935v2` (`main.tex`, `math.tex`, and `Figure_1.pdf`):
  - **Operational PMTUD model & Section IV case study**: multi-round Path MTU Discovery execution (`PmtudPath n`, `pmtudExecute`, `pmtudFinalSize`), termination and final link-fit correctness (`pmtudFinalSize_le_linkMtu`), canonical drop-set path realizations (`dropSetPath`, `worstCasePath`, `singleDropPath`, `multiDropPath`), the 5-intermediate-node (`6`-link) Figure 1 network (`linkMtu = [1800, 1800, 1600, 1500, 1575, 1400]`, drops `[2, 3, 5]`, final MTU `1400`), Equations (1)–(11), and the total-delay decomposition `${}^p T = (n + 1)\,{}^p T_d + {}^p T_w`.
  - **Section V mathematical modelling**: Theorems 1–5 (Equations (12)–(40)) and Corollaries 1–2 (worst-case $\Theta(n^2)$ bounds, linear $\Omega(n)$ scoped/total-time bounds, and joint intended-domain witness).
  - **Section VI combinatorial and probabilistic analysis**: single-drop linear monotonicity and Table II verification (Sections VI-A and VI-B), Theorem 6 (both for general strictly increasing sequences and for the canonical node-position sequence $b_k = k$), relative minimum, maximum, and average time wastage (Equations (44)–(48)) with attaining admissible paths and exact uniform average over all $\binom{n}{a}$ drop combinations, Theorem 7 (exact count $a(n - a) + 1$ of distinct subset sums, Equations (49)–(52)), sum-frequency mirror/complement symmetry and extremal uniqueness (Tables III and V), and Section VI-D Bernoulli-trial drop probabilities $P(a)$ (Equations (53)–(66)) together with induced subset-sum probabilities (Equations (67)–(71)).
- Non-mathematical survey, motivation, and conclusion prose (Sections I–III and VII) and graphical simulator plots (Figures 2–9) are outside formal proof scope.
- Two unconditional claims in the source manuscript—Corollary 2's unconditional $\Omega(n)$ lower bound on time wastage (Section V-B) and the closed-form maximum-frequency formula $\max(\nu(S_i)) = a(n - a) + 1 - n$ / Equation (72) (Section VI-D)—are formally refuted with compiling counterexamples and replaced by sharp valid statements; see `## Formalization Notes` below.

## Formalization Notes

The notes below record the clarified hypotheses, convention choices, and verified mathematical discrepancies identified against the compiled LaTeX source (`main.tex`, `math.tex`, `Figure_1.pdf`) of `arXiv:2011.06935v2`, together with compiling Lean 4 counterexamples and sharp statements in [`Errata.lean`](Papers/arxiv_2011_06935/Errata.lean), [`Asymptotics.lean`](Papers/arxiv_2011_06935/Asymptotics.lean), [`Combinatorics.lean`](Papers/arxiv_2011_06935/Combinatorics.lean), and [`Probability.lean`](Papers/arxiv_2011_06935/Probability.lean).

---

### 1. Corollary 1 (Section V-A, `math.tex:166–180`): Lower-Bound Constant `c₁` in Proof

- **Note**: Corollary 1's statement that worst-case time wastage is $\Theta(n^2)$ holds under positive hop delays (`corollary_1_isTheta`). In the proof (`math.tex:171–178`), the polynomial expansion
  $$f(n) = n^2 \left(\frac{{}^p T_d + {}^p T'_d}{2}\right) + n \left(\frac{{}^p T_d + {}^p T'_d}{2} + T_f\right)$$
  has leading quadratic coefficient $({}^p T_d + {}^p T'_d) / 2$, whereas line 178 states that $c_1 n^2 \le f(n)$ holds as $n \to \infty$ for any $c_1 \le {}^p T_d + {}^p T'_d$. Choosing $c_1 = {}^p T_d + {}^p T'_d$ violates $c_1 n^2 \le f(n)$ whenever
  $$n > 1 + \frac{2 T_f}{{}^p T_d + {}^p T'_d}.$$
  For instance, at ${}^p T_d = 1$, ${}^p T'_d = 1$, $T_f = 1$, and $c_1 = 2$, `n = 3` gives `networkWastage (worstCasePath 3) d₁ = 15 < 18 = 2 * 3^2`.
- **Lean formalization**:
  - Counterexamples and sharp threshold: `erratum_1b_c1_counterexample`, `erratum_1b_concrete_counterexample`, and `erratum_1b_sharp_c1_iff` (proving eventual $c_1 n^2 \le {}^p T_w(n)$ if and only if $c_1 \le ({}^p T_d + {}^p T'_d) / 2$).
  - Main Corollary 1 results: `corollary_1_poly_form`, `corollary_1_explicit_bounds` (valid for $c_1 \le ({}^p T_d + {}^p T'_d) / 2$ and $c_2 \ge {}^p T_d + {}^p T'_d + T_f$), `corollary_1_isTheta`, `corollary_1_network_isTheta`, and `corollary_1_worstCase_totalTime_isTheta`.

---

### 2. Corollary 2 (Section V-B, `math.tex:237–257`): Unconditional $\Omega(n)$ Wastage Claim

- **Note**: Corollary 2 states unconditionally that the asymptotic lower bound for PMTUD time wastage is $\Omega(n)$, and its proof substitutes $n_1 = n$ into Theorem 2 (Equation (21)) to obtain $f(n) = ({}^p T_d + {}^p T'_d) n + T_f$. However, as Theorem 5 (Equation (36)) notes, the smallest single-drop wastage occurs at the first intermediate node $n_1 = 1$, and paths experiencing no drops incur zero wastage. For any fixed dropping node index $n_1 \ge 1$ as path length $n \to \infty$, the admissible single-drop family `singleDropPath (max n n₁) n₁ _` has constant wastage $n_1 ({}^p T_d + {}^p T'_d) + T_f = O(1)$, which is not $\Omega(n)$; likewise, the zero-drop family `dropSetPath n ∅` has wastage $0$.
- **Lean formalization**:
  - Counterexamples: `erratum_2_fixed_node_not_isOmega`, `erratum_2_bestCase_concrete`, and `erratum_2_zero_drop_not_isOmega`.
  - Valid scoped and total-time formulations: `corollary_2_lastNode_isTheta` ($n_1 = n$ yields $\Theta(n)$), `corollary_2_linear_firstDrop_isOmega` and `corollary_2_linear_firstDrop_witness` ($\Omega(n)$ holds whenever the first drop index scales at least linearly in $n$), and `corollary_2_totalTime_isOmega` (total transmission time ${}^p T = (n + 1)\,{}^p T_d + {}^p T_w$ is unconditionally $\Omega(n)$ across all paths under `PositiveDelays d`).

---

### 3. Theorem 5 (Section V-C, `math.tex:314–338`, Equation (36)): Explicit Non-Empty Drop Guard `a ≥ 1`

- **Note**: Theorem 5 states $n_1 ({}^p T_d + {}^p T'_d) + T_f \le {}^p T_w \le S_n ({}^p T_d + {}^p T'_d) + n T_f$. Following the proof's standing premise *"dropping packets at least at one position"* (`math.tex:321`), the lower inequality requires at least one packet drop (`0 < a` / `pmtudExecute path ≠ []`), since zero drops yield ${}^p T_w = 0$.
- **Lean formalization**: `theorem_5_seq`, `theorem_5_global_min_max`, and `theorem_5_network`.

---

### 4. Theorem 6 (Section VI-C, `math.tex:460–464`): Upper Bound Requires Canonical Sequence `b_k = k`

- **Note**: Theorem 6 states that for a size-$a$ subsequence $(b_{n_i})_{i=1}^a$ of a strictly increasing positive sequence $(b_k)_{k=1}^n$,
  $$\sum_{k=1}^{a} b_k \le \sum_{i=1}^{a} b_{n_i} \le \frac{a}{2}(2n - a + 1).$$
  The lower bound holds for every strictly increasing sequence $(b_k)$, while the general sharp upper bound is $\sum_{k=1}^{a} b_{n - k + 1}$. The closed-form upper bound $(a / 2)(2n - a + 1)$ holds specifically for the paper's canonical node-position sequence $b_k = k$ introduced at `math.tex:424–428`, and fails for arbitrary strictly increasing positive sequences (for example, $b_k = 2k$ at $n = 2, a = 1, n_1 = 2$ gives $b_2 = 4 > 2$).
- **Lean formalization**:
  - General and canonical bounds: `theorem_6_general_bounds`, `theorem_6_canonical_nat`, `theorem_6_canonical_real`, and `theorem_6_finset`.
  - Counterexample to the literal general upper bound: `erratum_theorem_6_general_upper_counterexample`.

---

### 5. Theorem 7 (Section VI-C, `math.tex:483–494`, Equations (49)–(50)): Indexing Range and Proof Display Slip

- **Note**: Theorem 7's exact distinct-sum count $nD(S_i) = a(n - a) + 1$ (Equation (50)) holds for all $0 \le a \le n$ on the canonical node-position sequence $b_k = k$ (`theorem_7_card_distinctSubsetSums`, `distinctSubsetSums_eq_Icc`). Two minor notational slips occur in the manuscript:
  1. The statement writes $(S_i)_{i=0}^{a(n-a)+1}$ (which has $a(n - a) + 2$ indices), whereas the proof conclusion (`math.tex:493`), Equations (51)–(52), and Tables III–VII use the 1-based range $i = 1, \dots, a(n - a) + 1$ (`theorem_7_monotone_enum`).
  2. Equation (49) (`math.tex:489`) places $+1$ inside the subtracted sum, printing $\sum_{i=1}^a (n - i + 1) - \sum_{i=1}^a (i + 1) = a(n - a) - a$, rather than $\sum_{i=1}^a (n - i + 1) - \sum_{i=1}^a i + 1 = a(n - a) + 1$ (`erratum_theorem_7_proof_sum_typo`).

---

### 6. Section VI-D (`math.tex:889–901`, Equation (72)): Closed-Form Claim for `max(ν(S_i))` and `P(avg(S_i))`

- **Note**: For odd $nD(S_i) = a(n - a) + 1$ (equivalently, even $a(n + 1)$, so that the average sum $S_{\mathrm{avg}} = a(n + 1) / 2$ is an integer; proved in `odd_numDistinctSums_iff_even_avgNum`), `math.tex:889–890` asserts $\max(\nu(S_i)) = nD(S_i) - n = a(n - a) + 1 - n$, and Equation (72) (`math.tex:899–900`) substitutes this into Equation (69) to write
  $$P(\mathrm{avg}(S_i)) = \left(\frac{1}{n}\right)^a \left(\frac{n - 1}{n}\right)^{n - a} \bigl(a(n - a) + 1 - n\bigr).$$
  This closed form does not equal the true maximum frequency $\nu(a(n + 1) / 2)$:
  - At $n = 4, a = 2$ ($nD = 5$, odd), the formula gives $5 - 4 = 1$, whereas $\max \nu(S_i) = \nu(5) = 2$.
  - At $n = 7, a = 3$ ($nD = 13$, odd), the formula gives $13 - 7 = 6$, whereas $\max \nu(S_i) = \nu(12) = 5$.
- **Lean formalization**:
  - Counterexamples: `erratum_maxFreq_counterexample_4_2`, `erratum_maxFreq_counterexample_7_3`, `erratum_probAvg_counterexample_4_2`, and `erratum_probAvg_counterexample_7_3`.
  - Exact valid probability formulas: `probOfSubsetSum_eq`, `probOfMaxSum_eq` (Equation (70)), `probOfMinSum_eq` (Equation (71)), `probOfMaxSum_eq_probOfMinSum`, and `probOfAvgSum_eq` ($P(\mathrm{avg}(S_i)) = (1 / n)^a ((n - 1) / n)^{n - a} \nu(a(n + 1) / 2)$).

---

## Source-to-Module Mapping

| Source Section (`arXiv:2011.06935v2`) | Mathematical Content | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Sections IV & V (setup, Table I) | Path model, delay parameters, operational PMTUD simulation, wastage functionals, canonical drop-set paths | [`Model.lean`](Papers/arxiv_2011_06935/Model.lean) | `PmtudPath`, `AdmissiblePath`, `HopDelays`, `NonnegDelays`, `PositiveDelays`, `TransHopDelays`, `StrictDropSeq`, `pmtudExecute`, `pmtudFinalSize`, `pmtudFinalSize_le_linkMtu`, `networkWastage`, `totalTransmissionTime`, `dropSetPath`, `worstCasePath`, `singleDropPath`, `multiDropPath` |
| Section IV-A & IV-B (Figure 1, Eqs. (1)–(11)) | 5-node case study (link MTUs `[1800, 1800, 1600, 1500, 1575, 1400]`, drops `[2, 3, 5]`, final MTU `1400`), heterogeneous delay ordering, total delay decomposition `${}^p T = (n + 1)\,{}^p T_d + {}^p T_w` | [`CaseStudy.lean`](Papers/arxiv_2011_06935/CaseStudy.lean) | `caseStudyLinkMtu`, `caseStudyNetwork`, `caseStudyNetwork_admissible`, `pmtudExecute_caseStudyNetwork`, `pmtudFinalSize_caseStudyNetwork`, `caseStudy_round_wastages`, `caseStudyHetWastage`, `caseStudy_het_gt_hom`, `caseStudy_success_delay`, `caseStudy_hom_wastage`, `caseStudy_total_time`, `total_time_decomposition`, `total_time_no_drop` |
| Section V-A, Theorem 1 (Eqs. (12)–(20)) | Worst-case time wastage `S_n (^p T_d + ^p T'_d) + n T_f`, closed form, and maximality across all paths | [`Theorems.lean`](Papers/arxiv_2011_06935/Theorems.lean) | `theorem_1_sum_formula`, `theorem_1_closed_form`, `theorem_1_worstCasePath`, `theorem_1_isMax` |
| Section V-B, Theorem 2 (Eqs. (21)–(29)) | Single intermediate node truncation `n₁ (^p T_d + ^p T'_d) + T_f` and specializations `n₁ = 1, ..., 6` | [`Theorems.lean`](Papers/arxiv_2011_06935/Theorems.lean) | `theorem_2_singleDropPath`, `theorem_2_seq`, `theorem_2_cases_1_to_6` |
| Section V-B, Theorem 3 (Eqs. (30)–(32)) | Multi-node truncation `(∑ i, n_i)(^p T_d + ^p T'_d) + a T_f` for arbitrary paths and drop sequences | [`Theorems.lean`](Papers/arxiv_2011_06935/Theorems.lean) | `theorem_3_formula`, `theorem_3_sum_expanded`, `theorem_3_two_nodes`, `theorem_3_multiDropPath`, `theorem_3_anyPath` |
| Section V-C, Theorem 4 (Eqs. (33)–(35)) | Equality of minimum and maximum time wastage when all `a = n` intermediate nodes drop consecutively | [`Theorems.lean`](Papers/arxiv_2011_06935/Theorems.lean) | `strictMono_fin_Icc_eq`, `theorem_4_formula`, `theorem_4_network` |
| Section V-C, Theorem 5 (Eqs. (36)–(40)) | Lower and upper sandwich `n₁ (^p T_d + ^p T'_d) + T_f ≤ ^p T_w ≤ S_n (^p T_d + ^p T'_d) + n T_f` | [`Theorems.lean`](Papers/arxiv_2011_06935/Theorems.lean) | `theorem_5_seq`, `theorem_5_global_min_max`, `theorem_5_network` |
| Section V-A & V-B, Corollaries 1 & 2 | Quadratic `Θ(n^2)` worst-case complexity, `Ω(n)` scoped/total-time linear bounds, and non-degenerate 5-node witness | [`Asymptotics.lean`](Papers/arxiv_2011_06935/Asymptotics.lean) | `corollary_1_poly_form`, `corollary_1_explicit_bounds`, `corollary_1_isTheta`, `corollary_1_network_isTheta`, `corollary_1_worstCase_totalTime_isTheta`, `corollary_2_lastNode_isTheta`, `corollary_2_linear_firstDrop_isOmega`, `corollary_2_linear_firstDrop_witness`, `corollary_2_totalTime_isOmega`, `intendedDomain_nonvacuous_witness` |
| Section VI-A, VI-B, VI-C (Theorems 6 & 7, Eqs. (44)–(52), Tables II, III, V) | Single-drop linear variation, `C(n, a)` drop combinations, Theorem 6 bounds, relative min/max/avg wastage, Theorem 7 distinct sum count `a(n - a) + 1`, and sum-frequency symmetry | [`Combinatorics.lean`](Papers/arxiv_2011_06935/Combinatorics.lean) | `singleDropWastage_strictMono`, `table_2_single_drop_values`, `dropCombs_card`, `theorem_6_general_bounds`, `theorem_6_canonical_real`, `relMinWastage`, `relMaxWastage`, `relAvgWastage`, `relMinDropPath`, `relMaxDropPath`, `relMinWastage_le_networkWastage_le_relMaxWastage`, `relAvgWastage_eq_mean_over_dropCombs`, `distinctSubsetSums_eq_Icc`, `theorem_7_card_distinctSubsetSums`, `theorem_7_monotone_enum`, `sum_sumFreq_eq_choose`, `sumFreq_mirror_symm`, `sumFreq_complement_symm`, `sumFreq_minSubsetSum`, `sumFreq_maxSubsetSum`, `table_3_n6_a2_frequencies`, `table_5_n6_a3_frequencies` |
| Section VI-D (Eqs. (53)–(71)) | Bernoulli-trial drop probabilities `P(a)`, normalization, mode at `a = 1`, explicit expansions `P(0)..P(5)` & `P(n-5)..P(n)`, and subset-sum probabilities `P(max S_i) = P(min S_i)` & `P(avg S_i)` | [`Probability.lean`](Papers/arxiv_2011_06935/Probability.lean) | `bernoulliDropProb`, `sum_bernoulliDropProb_eq_one`, `bernoulliDropProb_zero_lt_one`, `bernoulliDropProb_succ_le_half`, `bernoulliDropProb_le_one`, `bernoulliDropProb_eq_zero`, `bernoulliDropProb_eq_one`, `bernoulliDropProb_eq_two`, `bernoulliDropProb_eq_three`, `bernoulliDropProb_eq_four`, `bernoulliDropProb_eq_five`, `bernoulliDropProb_eq_sub_five`, `bernoulliDropProb_eq_sub_four`, `bernoulliDropProb_eq_sub_three`, `bernoulliDropProb_eq_sub_two`, `bernoulliDropProb_eq_sub_one`, `bernoulliDropProb_eq_self`, `probOfSubsetSum_eq`, `probOfMaxSum_eq`, `probOfMinSum_eq`, `probOfAvgSum_eq`, `sum_probOfSubsetSum_eq` |
| Sections V & VI (formalization notes) | Compiling counterexamples and sharp characterizations for Corollary 1's proof constant `c₁`, Corollary 2, Theorem 6's general upper bound, Theorem 7's Eq. (49) slip, and Section VI-D's `max(ν(S_i))` / Eq. (72) | [`Errata.lean`](Papers/arxiv_2011_06935/Errata.lean) | `erratum_1b_c1_counterexample`, `erratum_1b_sharp_c1_iff`, `erratum_2_fixed_node_not_isOmega`, `erratum_2_zero_drop_not_isOmega`, `erratum_theorem_6_general_upper_counterexample`, `erratum_theorem_7_proof_sum_typo`, `erratum_maxFreq_counterexample_7_3`, `erratum_maxFreq_counterexample_4_2`, `erratum_probAvg_counterexample_7_3`, `erratum_probAvg_counterexample_4_2` |
