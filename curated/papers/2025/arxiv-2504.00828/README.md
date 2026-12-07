# Linked Array Tree: A Constant-Time Search Structure for Big Data

Lean 4 formalization of the mathematical theory, algorithms, invariants, and worst-case time complexity analysis from Songpeng Liu, *"Linked Array Tree: A Constant-Time Search Structure for Big Data"* (`arXiv:2504.00828`).

## Source & Attribution

- **Title**: *Linked Array Tree: A Constant-Time Search Structure for Big Data*
- **Author(s)**: Songpeng Liu
- **Copyright**: Copyright © 2025 Songpeng Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2504.00828 (`arXiv:2504.00828`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

A **Linked Array Tree (LAT)** is a fixed-radix `r`, fixed-height `h = d + 1` search tree whose leaf level consists of data arrays linked in ascending block order via `nextPtr` pointers, enabling `O(log_r(m))` search, insertion, and deletion (constant time `O(1)` in the number of stored elements `N` for fixed `r, h`) alongside sequential iteration over all allocated data arrays.

All mathematical definitions, algorithms, lemmas, and theorems of Sections 2–3 of `arXiv:2504.00828` (Section 4 consists of empirical C++ benchmarks) are formalized across six modules under `namespace Papers.arxiv_2504_00828`, re-exported via `Papers/arxiv-2504.00828.lean`:

- `Papers/arxiv-2504.00828/Defs.lean`: Depth-indexed `LATNode`/`LATChild` and `LinkedArrayTree` structures, capacity recurrence, **Lemma 2.1**, search with step counting, linked-list iteration, well-formedness invariants (`NonEmptySubtree` and `LinksMatch`), and dynamic height growth (`growHeight`).
- `Papers/arxiv-2504.00828/Optimization.lean`: Algorithm 1 remainder decomposition (`remainders`, `ofRemainders`), Equations (1)–(7), **Lemma 2.2** (bitwise slice optimization for power-of-two radices, including a `BitVec` version), and the ceiling-height remark.
- `Papers/arxiv-2504.00828/FindLeft.lean`: Algorithm 2 (`findLeftNode`, `findLeftDataArray`) for locating the immediately preceding allocated data array, exact correctness, exact step bounds `I_b = h` and `I_w = (2h - 3) r`, slot-indexed cancellation bound, and the `scanUp` clear-check scan.
- `Papers/arxiv-2504.00828/Insert.lean`: Instrumented insertion (`insertWithSteps`, `insert`, `insertSteps`), linked-list splicing (`spliceBlock`), functional correctness, well-formedness preservation, and exact bounds `2h ≤ I_i ≤ h + (2h - 3) r`.
- `Papers/arxiv-2504.00828/Delete.lean`: Instrumented deletion (`deleteWithSteps`, `delete`, `deleteSteps`), bottom-up empty-array freeing, linked-list unlinking (`unlinkBlock`), functional correctness, well-formedness preservation, exact `findLeft + clear` cancellation, and both the sharper (`3hr - 4r + h + 1`) and paper (`3hr - 2r + h + 1`) deletion bounds.
- `Papers/arxiv-2504.00828/Complexity.lean`: `sSup`-based worst-case step functions (`worstSearchSteps`, `worstInsertSteps`, `worstDeleteSteps`), exact tightness witnesses (`singleZeroTree`, `twoExtremeTree`), **Theorems 3.1, 3.2, and 3.3**, `O(1)` bounds in stored element count `N`, verification of the intermediate sum note at `main.tex:268`, and a concrete Figure 1 non-vacuity witness.

## Main Results

| Paper Item (`main.tex`) | Formalized Declaration(s) (`Papers.arxiv_2504_00828.*`) |
|---|---|
| **Lemma 2.1** (`main.tex:123–129`): `m = r^h` | `lemma_2_1_maxSize`, `levelCapacity_eq_pow`, `maxSize_eq_pow`, `card_keyPath_eq_maxSize` |
| **Algorithm 1** (`main.tex:132–145`): Remainder path | `remainders`, `ofRemainders_remainders`, `remainders_injective`, `remainders_example_254` |
| **Algorithm 2** (`main.tex:146–162`): Find left data array | `LATNode.findLeftNode`, `LinkedArrayTree.findLeftDataArray`, `LinkedArrayTree.findLeftDataArray_correct`, `LinkedArrayTree.findLeftDataArray_steps_ge_height`, `LinkedArrayTree.findLeftDataArray_steps_le_worst` |
| **LAT Operations & Growth** (`main.tex:107–168`) | `LinkedArrayTree.WellFormed`, `LinkedArrayTree.iterateBlocks_eq_allocatedBlocks`, `LinkedArrayTree.wellFormed_growHeight`, `LinkedArrayTree.wellFormed_insert`, `LinkedArrayTree.search_insert_self`, `LinkedArrayTree.search_insert_ne`, `LinkedArrayTree.wellFormed_delete`, `LinkedArrayTree.search_delete_self`, `LinkedArrayTree.search_delete_ne` |
| **Lemma 2.2** (`main.tex:172–203`): Bitwise remainder for `r = 2^p` | `lemma_2_2_bitwise_remainder`, `lemma_2_2_remainders_getElem`, `lemma_2_2_bitVec`, `mod_two_pow_eq_bitSlice`, `div_two_pow_eq_shiftRight`, `two_pow_le_maxSize_ceil`, `bitSlice_example_254` |
| **Theorem 3.1** (`main.tex:230–235`): `T_s = O(log_r(m))` | `theorem_3_1_search_time_complexity`, `worstSearchSteps_eq`, `logb_maxSize_eq`, `theorem_3_1_search_constant_in_size` |
| **Theorem 3.2** (`main.tex:243–258`): `T_i = O(log_r(m))` | `theorem_3_2_insertion_time_complexity`, `worstInsertSteps_eq`, `LinkedArrayTree.insertSteps_ge_two_mul_height`, `LinkedArrayTree.insertSteps_le_worst`, `singleZeroTree_insertSteps_best`, `singleZeroTree_insertSteps_worst`, `theorem_3_2_insertion_constant_in_size` |
| **Theorem 3.3** (`main.tex:262–272`): `T_d = O(log_r(m))` | `theorem_3_3_deletion_time_complexity`, `worstDeleteSteps_eq_sharp`, `worstDeleteSteps_le_paper_bound`, `LinkedArrayTree.deleteSteps_le_sharp`, `LinkedArrayTree.deleteSteps_le_paper_bound`, `twoExtremeTree_deleteSteps_worst`, `theorem_3_3_deletion_constant_in_size` |
| **Figure 1 Non-Vacuity Witness** (`r = 4, h = 4, m = 256`) | `figure_1_example_witness` |

## Formalization Notes

- **Intermediate deletion sum at `main.tex:268` (`arXiv:2504.00828`)**: In the proof of Theorem 3.3, the displayed line at `main.tex:268` writes
  $$I_d = I_s + I_w + I_c = h + (2h - 3) r + h r - r + 1 = 3hr - 2r + h + 1.$$
  Collecting the `r` terms yields `-3r - r = -4r`, so the exact sum is `3hr - 4r + h + 1` rather than `3hr - 2r + h + 1` (a difference of `2r` for every `r > 0` and `h ≥ 2`). Both the exact identity and the strict inequality against the written right-hand side are formally verified under standard Lean axioms in `Papers.arxiv_2504_00828.deletion_sum_eq_sharp` and `Papers.arxiv_2504_00828.deletion_sum_ne_paper_rhs`. Because `3hr - 4r + h + 1 ≤ 3hr - 2r + h + 1` (`Papers.arxiv_2504_00828.deletion_sharp_le_paper_bound`), the headline deletion inequality `I_d ≤ 3hr - 2r + h + 1` (`main.tex:270`) and **Theorem 3.3** (`T_d = O(log_r(m))`) remain unconditionally valid for all `2 ≤ r` and `1 ≤ h` (`Papers.arxiv_2504_00828.LinkedArrayTree.deleteSteps_le_paper_bound`, `Papers.arxiv_2504_00828.theorem_3_3_deletion_time_complexity`). For all `h ≥ 3` (or whenever a left data array exists), the sharper bound `I_d ≤ 3hr - 4r + h + 1` holds and is exact (`Papers.arxiv_2504_00828.worstDeleteSteps_eq_sharp`, `Papers.arxiv_2504_00828.twoExtremeTree_deleteSteps_worst`).
