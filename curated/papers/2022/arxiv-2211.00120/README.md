# Formalization of `arXiv:2211.00120`

Lean 4 formalization of Ingo Wald, *"GPU-friendly, Parallel, and (Almost-)In-Place Construction of
Left-Balanced k-d Trees"* (`arXiv:2211.00120v4`, Revision 3, April 4, 2023).

## Source & Attribution

- **Title**: *GPU-friendly, Parallel, and (Almost-)In-Place Construction of Left-Balanced k-d Trees*
- **Author(s)**: Ingo Wald
- **Copyright**: Copyright © 2022–2023 Ingo Wald (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.00120v4 (`arXiv:2211.00120`, Revision 3 / v4)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all mathematical definitions, observations, constant-time index formulas,
parallel construction algorithms (both round-robin and split-widest-dimension), step-by-step
walkthrough verification, and serial/parallel complexity bounds in `main.tex`
(Revision 3 / arXiv v4, April 4, 2023), proved unconditionally under standard Lean axioms.
Empirical GPU benchmark timings (Table 1) and hardware-specific CUDA/thrust/cub remarks lie
outside formal theorem-proving scope.

All declarations live inside `namespace Papers.arxiv_2211_00120` and are re-exported by
[`Papers/arxiv_2211_00120.lean`](Papers/arxiv_2211_00120/). The `TimeM`-instrumented sorting
complexity analysis directly reuses `Cslib.Algorithms.Lean.MergeSort.MergeSort` and
`Cslib.Algorithms.Lean.TimeM`, and the tree-topology bridge directly uses Mathlib's `BinaryTree`.

## Formalized Results

| Source section / label (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2211_00120.*`) | Summary |
| :--- | :--- | :--- |
| §2 (L175–198), §4.2 (L568–569) | `parent`, `lChild`, `rChild`, `level`, `numLevels`, `fullTreeSize`, `clz`, `level_eq_sub_clz32`, `numLevels_eq_sub_clz32` | Level-order binary tree arithmetic and bit-level 32-bit `clz` identities |
| §1 (L85–133), §2.1 (L206–227) | `InSubtree`, `subtreeFinset`, `subtreeSize`, `subtreeSize_eq_one_add_children`, `toBinaryTree`, `isLeftBalanced_toBinaryTree`, `IsKDTree`, `IsRoundRobinKDTree` | Sub-tree membership, exact cardinality decomposition, `BinaryTree` completeness bridge, and k-d tree validity |
| §2.1 **Observation 2.1** (`observation-pivot`, L241–251) | `localPivotPos`, `observation_pivot_dim`, `observation_pivot` | Pivot position `ss(lChild s)` splits any sorted sub-tree point list into valid left/root/right parts |
| §2.2 (L253–279) | `lla`, `lla_zero`, `lla_of_level_le`, `level_lla_of_ge`, `lla_eq_self_of_ge_numLevels`, `card_filter_lla_eq_of_level_eq`, `card_filter_lla_eq_of_level_lt` | Level-`l` ancestor definition, uniqueness, and exact preimage cardinalities |
| §3.1 (L307–329) | `kdLT`, `kdLE`, `kdLEB`, `kdLE_iff_not_kdLT`, `kdLE_trans`, `kdLE_total`, `sortTagged` | Nested `(tag, coordinate)` comparison order and total preorder properties |
| §3.1 **Observation 3.1** (`observation-numllas`, L340–347) | `observation_numllas` | Exact counts of tags on levels `< l` (`F(l)` unique nodes) and on level `l` (`ss(s)` copies per node `s`) |
| §3.1 **Observation 3.2** (`observation-order`, L351–362) | `observation_order` | Sorted layout: settled prefix `[0, F(l))` and contiguous sorted segments `[sb(s, l), sb(s, l) + ss(s))` |
| §3.2 (L367–433) | `updateTagAt`, `updateTags`, `parallelKDTreeStep`, `parallelKDTreeBuild`, `parallelKDTreeBuild_correct`, `parallelKDTreeBuild_generic_correct` | Parallel tag-update kernel, full `L`-step algorithm, and unconditional correctness (for both `mergeSort` and arbitrary comparison sorts) |
| §4.1 (`sec:ss`, L468–528) | `fllc`, `fllc_eq_iterate_lChild`, `fllc_bitvec`, `fllc_no_overflow_32`, `fllc_eq_bitvec32`, `ssFormula`, `ssFormula_eq_subtreeSize` | Constant-time `ss(s)` formula, 32-bit bitwise `~((~s) << m)` identity with no-overflow guarantee for `N < 2^31`, and exact equality with `subtreeSize` |
| §4.2 (`sec:sb`, L530–579) | `nls`, `sbSum`, `sbFormula`, `sbFormula_eq_sbSum`, `sbFormula_end`, `sbFormula_bounds`, `sbFormula_last_level` | Constant-time `sb(s, l)` formula and exact equality with `F(l) + ∑_{i=F(l)}^{s-1} ss(i)` |
| §5 (L581–715) | `walkthroughPts`, `walkthroughExpectedFinal`, `walkthrough_final_build`, `walkthrough_nondegenerate_witness` | Exact verification of all 8 stages of the 10-point `int2` walkthrough and non-degenerate witnesses |
| §6 (L718–790) | `Box`, `sceneBox`, `sceneBox_perm`, `widestDim`, `extent_le_widestDim`, `topDownBox`, `bottomUpBox`, `bottomUpBox_eq_topDownBox`, `packTag`, `unpackNode`, `unpackDim`, `packTag_lt_of_lt`, `updateTagsWidest`, `parallelKDTreeBuildWidest`, `IsWidestDimKDTree`, `parallelKDTreeBuildWidest_correct` | Split-widest-dimension extension: bottom-up vs top-down bounding box equivalence, bit-packed tag order preservation, and full correctness |
| §7.1 (L859–865) | `parallelKDTreeBuildOpt`, `parallelKDTreeBuildOpt_eq`, `sortSkipCount`, `parallelKDTreeBuildSkipPrefix`, `parallelKDTreeBuildSkipPrefix_correct`, `skipFl_sort_counterexample` | Exact equivalence of omitting the lowest-level tag update; counterexample and sharp repair for prefix-skipping |
| Abstract, §6–§8 (L75–78, L781–787, L800–805, L901–904) | `parallelKDTreeBuildTimeM`, `parallelKDTreeBuildTimeM_correct`, `parallelKDTreeBuildTimeM_time_le`, `parallelKDTreeBuildWidestTimeM_time_le`, `roundRobinWorkBound_isBigO`, `widestDimWorkBound_isBigO`, `tagStorage_eq_length`, `parallel_step_bound` | `TimeM`-tracked $O(N \log^2 N)$ serial complexity (via `Cslib` merge sort), `N`-integer temporary storage, and `K`-processor parallel step bound |

## Formalization Notes

1. **Prefix-skipping index bound in Section 7.1 (`main.tex:859-861`, `arXiv:2211.00120`):**
   Section 7.1 remarks that *"in each $l$'th step the sort and tree update kernels can be omitted
   for the first $F(l)$ elements of the array."* While the tag-update kernel (which runs *after*
   step $l$'s sort) indeed leaves indices `[0, F(l))` fixed, before step $l$'s sort only the
   nodes on levels `< l - 1` (indices `[0, F(l - 1))`, or `0` elements at `l = 0`) have already
   been moved to their final positions; the pivots of level `l - 1` still reside at their pivot
   positions inside `[F(l - 1), N)` until step $l$'s sort places them into `[F(l - 1), F(l))`.
   - **Counterexample (`Papers.arxiv_2211_00120.skipFl_sort_counterexample`):** On the 2-point
     1D dataset `[10, 5]`, omitting the sort on `[0, F(l))` at `l = 1` leaves `[5, 10]` (with
     left child `10 > 5`), violating `IsRoundRobinKDTree`.
   - **Sharp repair (`Papers.arxiv_2211_00120.parallelKDTreeBuildSkipPrefix_correct`):**
     Skipping `[0, sortSkipCount l)` (`0` at `l = 0`, `F(l - 1)` for `l ≥ 1`) during step `l`'s
     sort and skipping `[0, F(l))` during step `l`'s tag-update kernel preserves the settled
     prefix in place and produces a valid left-balanced round-robin k-d tree for all inputs.
