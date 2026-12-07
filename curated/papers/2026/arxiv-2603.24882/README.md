# AutoCSF: Provably Space-Efficient Indexing of Skewed Key-Value Workloads via Filter-Augmented Compressed Static Functions

## Source & Attribution

- **Title**: *AutoCSF: Provably Space-Efficient Indexing of Skewed Key-Value Workloads via Filter-Augmented Compressed Static Functions*
- **Author(s)**: David Torres Ramos, Vihan Lakshman, Chen Luo, Todd Treangen, Benjamin Coleman
- **Copyright**: Copyright © 2026 David Torres Ramos, Vihan Lakshman, Chen Luo, Todd Treangen, Benjamin Coleman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.24882 (`arXiv:2603.24882`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the theoretical results of `arXiv:2603.24882` in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). It builds directly on van Leeuwen's two-queue canonical Huffman construction in `CslibFrontier.Algorithms.Lean.Huffman.TwoQueue` (`Cslib.Algorithms.Lean.Huffman.huffman`, `CodeTree`, `IsHuffmanBuild`, `huffman_optimal`, `huffman_optimal_isUniquelyDecodable`, `exists_isPrefixFree_of_kraft_nat`, `exists_codeTree_of_isPrefixFree`) and Mathlib's `Real.logb`, `Nat.clog`, `Real.binEntropy`, `MonotoneOn.convexOn_of_deriv`, and Bochner expectation API.

Every mathematical result in `main.tex` — the Section 3 BCSF warmup, Algorithm 1 decision soundness and parameter optimality, Theorems 4.1–4.4, Topsøe's logarithmic inequality, bound-gap positivity, exact filter-augmented query semantics, and a non-degenerate joint non-vacuity witness — is proved unconditionally without `sorry` or custom axioms, with three minor proof/statement discrepancies documented and resolved with compiling witnesses in `## Formalization Notes` below.

## Module Structure

- `Papers/arxiv_2603_24882.lean`: umbrella module re-exporting the full formalization.
- `Papers/arxiv_2603_24882/Defs.lean`: CSF and FSF memory cost models (`csfCost`, `fsfCost`, `codebookCost`), AutoCSF lower/upper savings bounds (`autocsfLowerBound`, `autocsfUpperBound`, `autocsfLiteralUpperBound`), Algorithm 1 predicate (`autocsfDecision`), Section 3 BCSF quantities (`bcsfTotalSpace`, `bcsfReducedObjective`, `bcsfOptFpr`, `bcsfAlphaThreshold`), and exact filter-augmented retrieval (`fsfQuery`, `fsfQuery_eq`, `falsePositiveCount`).
- `Papers/arxiv_2603_24882/WeightInterlacing.lean`: sorted weight-step and leaf interlacing (`mergeSum_interlace`, `leaf_interlace`) under a single-symbol frequency decrease `f' ≤ f`.
- `Papers/arxiv_2603_24882/HuffmanDepth.lean`: two-queue Huffman head coupling, symmetric factor-2 maximum-depth bound (`huffmanMaxDepth_factor_two`), canonical codebook difference bounds `|D_e - D_{e'}| ≤ n` (`codebookCost_update_sub_le`, `codebookCost_sub_update_le`), and the 6-symbol depth-drop counterexample (`huffman_depth_drop_gt_one_witness`).
- `Papers/arxiv_2603_24882/HuffmanEntropy.lean`: empirical Shannon entropy (`empiricalEntropy`), Theorem 4.1 (`huffman_optimality`, `huffman_optimality_real`), and Theorem 4.3 (`huffman_entropy_bounds`, `huffman_entropy_bounds_nat`), including zero-frequency symbols.
- `Papers/arxiv_2603_24882/Bounds.lean`: Section 3 BCSF warmup (`bcsf_space_lt_iff`, `bcsf_reduced_min_le`, `bcsf_optFpr_lt_one_iff`, `bcsf_decision_criterion`), Theorem 4.2 (`autocsf_lower_bound`, `autocsf_decision_saves_space`, `autocsf_argmax_optimal`), Topsøe's inequality (`topsoe_neg_log_one_add_le`), Theorem 4.4 (`autocsf_upper_bound_strong`, `autocsf_upper_bound_tight`, `autocsf_upper_bound`), bound-gap positivity (`autocsf_bound_gap_pos`), end-to-end key-value filter-oracle bridges (`autocsf_lower_bound_of_filter`, `autocsf_upper_bound_of_filter`), joint non-vacuity witness (`autocsf_joint_nonvacuity_witness`), and formalization-note counterexamples (`autocsf_upper_bound_literal_false`, `autocsf_intermediate_coeff_false`).

## Formalized Results

| Source item (`main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Section 2 filter-augmented query semantics (`main.tex:150`) | `Papers.arxiv_2603_24882.fsfQuery`, `Papers.arxiv_2603_24882.fsfQuery_eq` |
| Section 3 BCSF space reduction, optimal FPR, and threshold (`main.tex:193-201`) | `Papers.arxiv_2603_24882.bcsf_space_lt_iff`, `Papers.arxiv_2603_24882.bcsf_reduced_min_le`, `Papers.arxiv_2603_24882.bcsf_optFpr_lt_one_iff`, `Papers.arxiv_2603_24882.bcsf_decision_criterion` |
| Algorithm 1 AutoCSF selection & decision soundness (`main.tex:224-244`) | `Papers.arxiv_2603_24882.autocsfDecision`, `Papers.arxiv_2603_24882.autocsf_decision_saves_space`, `Papers.arxiv_2603_24882.autocsf_argmax_optimal` |
| Theorem 4.1 `thm:HuffmanOptimality` (`main.tex:250-255`) | `Papers.arxiv_2603_24882.huffman_optimality`, `Papers.arxiv_2603_24882.huffman_optimality_real` |
| Theorem 4.2 `thm:lower_bound` (`main.tex:260-345`) | `Papers.arxiv_2603_24882.csfCost_sub_fsfCost_ge`, `Papers.arxiv_2603_24882.autocsf_lower_bound`, `Papers.arxiv_2603_24882.autocsf_lower_bound_of_filter` |
| Canonical codebook difference `\|D_e - D_{e'}\| \le n` (`main.tex:316-320, 375`) | `Papers.arxiv_2603_24882.huffmanMaxDepth_factor_two`, `Papers.arxiv_2603_24882.codebookCost_update_sub_le`, `Papers.arxiv_2603_24882.codebookCost_sub_update_le` |
| Theorem 4.3 `thm:HuffmanEntropy` (`main.tex:350-355`) | `Papers.arxiv_2603_24882.huffman_entropy_bounds`, `Papers.arxiv_2603_24882.huffman_entropy_bounds_nat` |
| Topsøe's logarithmic inequality (`main.tex:407`) | `Papers.arxiv_2603_24882.topsoe_neg_log_one_add_le` |
| Theorem 4.4 `thm:upper-bound` (`main.tex:359-448`, normalized form) | `Papers.arxiv_2603_24882.autocsf_upper_bound_strong`, `Papers.arxiv_2603_24882.autocsf_upper_bound_tight`, `Papers.arxiv_2603_24882.autocsf_upper_bound`, `Papers.arxiv_2603_24882.autocsf_upper_bound_of_filter` |
| Bound-gap identity and positivity (`main.tex:458-460`) | `Papers.arxiv_2603_24882.autocsfUpperBound_sub_autocsfLowerBound`, `Papers.arxiv_2603_24882.autocsf_bound_gap_pos` |
| Joint intended-domain non-vacuity witness | `Papers.arxiv_2603_24882.autocsf_joint_nonvacuity_witness` |

## Formalization Notes

1. **Normalization of the filter term in Theorem 4.4 (`thm:upper-bound`, `main.tex:362-363`, `arXiv:2603.24882`)**:
   The displayed inequality in Theorem 4.4 (`main.tex:362-363`) writes `- b(\epsilon)(N - f_0)` on the right-hand side after dividing the left-hand side by `N`, whereas the concluding lines of its proof (`main.tex:443-447`) and the summary display (`main.tex:454-455`) divide the filter term by `N` to obtain `- b(\epsilon)(1 - \alpha)`. `Papers.arxiv_2603_24882.autocsf_upper_bound_literal_false` verifies under standard Lean axioms that the literal unnormalized inequality does not hold in general: for `n = 2`, `N = 100`, `f = ![80, 20]` (`\alpha = 4/5`), `\delta = 1`, `\epsilon = 1/2`, `b(\epsilon) = 1`, and deterministic `f'_0 = 40`, the exact expected bits-per-key savings is `1/5` while `Papers.arxiv_2603_24882.autocsfLiteralUpperBound` evaluates to `-909/50 < 1/5`. The normalized upper bound matching `main.tex:446-447` is formalized and proved in `Papers.arxiv_2603_24882.autocsf_upper_bound` and `Papers.arxiv_2603_24882.autocsf_upper_bound_of_filter`.

2. **Intermediate maximum-depth drop step for canonical codebook bounds (`main.tex:375`, `arXiv:2603.24882`)**:
   In the proof of Theorem 4.4, `main.tex:375` states that replacing `f_0` with `f'_0 \le f_0` decreases the Huffman tree maximum depth by at most `1`. `Papers.arxiv_2603_24882.huffman_depth_drop_gt_one_witness` shows on the 6-symbol distribution `f = [100, 49, 30, 18, 11, 10]` (strictly decreasing, with `f 0 = 100` unique maximum) that decreasing `f 0` to `14` drops the canonical two-queue Huffman maximum depth from `5` to `3` (a drop of `2 > 1`). The resulting codebook inequality `D_e - D_{e'} \le n` (as well as `D_{e'} - D_e \le n` at `main.tex:320`) nevertheless holds unconditionally for van Leeuwen's two-queue canonical Huffman construction: `Papers.arxiv_2603_24882.huffmanMaxDepth_factor_two` proves the symmetric factor-2 coupling `l'_{\max} \le 2 l_{\max}` and `l_{\max} \le 2 l'_{\max}`, which directly implies `|D_e - D_{e'}| \le n` in `Papers.arxiv_2603_24882.codebookCost_update_sub_le` and `Papers.arxiv_2603_24882.codebookCost_sub_update_le`.

3. **Intermediate coefficient simplification in the proof of Theorem 4.4 (`main.tex:445-447`, `arXiv:2603.24882`)**:
   Passing directly from `2\delta - 2\alpha\delta\epsilon \frac{1-\alpha}{3-\alpha}` (`main.tex:443`) to `2\delta - \frac{1}{2}\alpha\delta\epsilon` (`main.tex:446`) would require `2 \frac{1-\alpha}{3-\alpha} \ge \frac{1}{2}`, which does not hold for `\alpha \in (1/3, 3)` (`Papers.arxiv_2603_24882.autocsf_intermediate_coeff_false`, e.g., `2/5 < 1/2` at `\alpha = 1/2`). Both final bounds remain true: using convexity of the exact entropy difference `q \mapsto 1 - \alpha \log_2 \alpha + q \log_2 q - (1 - \alpha + q)\log_2(1 - \alpha + q)` on `[0, \alpha]`, `Papers.arxiv_2603_24882.autocsf_upper_bound_strong` establishes the stronger bound `2\delta - \alpha\delta\epsilon + n/N - b(\epsilon)(1-\alpha)`, which immediately implies both `Papers.arxiv_2603_24882.autocsf_upper_bound_tight` (`main.tex:443-444`) and `Papers.arxiv_2603_24882.autocsf_upper_bound` (`main.tex:446-447`).
