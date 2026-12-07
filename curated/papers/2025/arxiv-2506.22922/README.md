# Global Predecessor Indexing: Avoiding Binary Search in Weighted Job Scheduling (`arXiv:2506.22922`)

Lean 4 (`v4.36.0`) formalization of Amit Joshi, *Global Predecessor Indexing: Avoiding Binary
Search in Weighted Job Scheduling* (`arXiv:2506.22922`), covering the theoretical definitions,
algorithms, correctness proofs, and worst-case time and query complexity bounds from Sections 1–3
and 5 strictly under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). The
empirical Python/C++ benchmark plots in Section 4 (and average-case distributional analyses of
Bucket Sort and Spreadsort) are outside the scope of this formalization.

## Source & Attribution

- **Title**: *Global Predecessor Indexing: Avoiding Binary Search in Weighted Job Scheduling*
- **Author(s)**: Amit Joshi
- **Copyright**: Copyright © 2025 Amit Joshi (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2506.22922 (`arXiv:2506.22922`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

All declarations live in `namespace Papers.arxiv_2506_22922` and are exported via
`Papers/arxiv_2506_22922.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2506_22922/Defs.lean` | `Job`, `Job.Valid`, `Job.Compatible`, `IsCompatibleSchedule`, `scheduleWeight`, `IsOptimalWeight`, permutation invariance (`isOptimalWeight_comp_equiv`), `ExpandedJob`, `IsEndOrdered`, `IsStartOrderPerm`, and `IsPredecessor`. |
| `Papers/arxiv_2506_22922/Predecessors.lean` | Binary search (`findPredecessor`, `findPredecessorQ`, `findPredecessorM` via `Cslib.Algorithms.Lean.lowerBound` and `Cslib.Query.lowerBoundQ`), predecessor monotonicity (`findPredecessor_mono_of_startOrder`), Algorithm 2 (`computePredecessorsM`) and its zero-binary-search variant (`computePredecessorsNoBSM`), loop-invariant correctness, `O(n)` runtime, and parallel segment partitioning (`parallel_segments_correct_and_work_le`). |
| `Papers/arxiv_2506_22922/DynamicProgramming.lean` | `O(n)` DP table (`dpTableM`), strong-induction optimality (`dpTableM_isOptimalWeight`), `O(n)` schedule backtracking (`backtrackM_spec`), DP dependency DAG acyclicity (`dpDepEdge_acyclic`), Algorithm 1 (`classicalWJSM`), and full GPI pipelines (`gpiWJSM`, `gpiWJSNoBSM`) with `O(S(n) + n)` and `O(n)` complexity bounds. |
| `Papers/arxiv_2506_22922/LinearSort.lean` | Verified `O(n + K)` stable Counting Sort (`countingSortSorter` via `Cslib.Algorithms.CountingSort`), `O(d(n + b))` LSD Radix Sort (`radixSortSorter`), `O(n log n)` comparison Merge Sort (`mergeSortSorter` via `Cslib.Query.mergeSort`), end-to-end linear-time GPI corollaries, and compatibility bridge to `Cslib.Logic.PL.VeriPB.IntervalScheduling`. |
| `Papers/arxiv_2506_22922/Examples.lean` | Exact verification of Figure 1, Table 1, and Table 2 (`fig1Jobs_table2_predecessors`, `fig1Jobs_gpi_witness`, `fig1Jobs_parallel_witness`), unsorted linear-time GPI witness (`boundedUnsortedJobs_linear_gpi_witness`), and positive-duration sharpness counterexample (`zero_length_job_sharpness`). |

## Mapping to `main.tex`

| Source section / item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2506_22922` |
| :--- | :--- |
| §2.1 Compatibility & WJS objective (`main.tex:64-73`) | `Job.Compatible`, `IsCompatibleSchedule`, `scheduleWeight`, `IsOptimalWeight`, `isOptimalWeight_iff_intervalScheduling` |
| Algorithm 1: Classical DP WJS (`main.tex:74-91`) | `findPredecessor`, `findPredecessorQ`, `classicalWJSM`, `classicalWJSM_isOptimalWeight`, `classicalWJSM_time_le`, `countQueries_classicalAllPredecessorsQ_le` |
| §2.2 Counting Sort (`O(n + K)`) & Radix Sort (`O(d(n + b))`) (`main.tex:95-102`) | `countingSortM`, `countingSortM_monotone`, `countingSortM_stable`, `countingSortM_time_le`, `radixSortM`, `radixSortM_monotone`, `radixSortM_time_le` |
| §3.1–3.2 End-order expansion & start-order permutation `π` (`main.tex:117-196`) | `ExpandedJob`, `expandWithEndOrder`, `IsEndOrdered`, `IsStartOrderPerm`, `isOptimalWeight_comp_equiv`, `endOrderedJobs`, `startOrderedExpanded` |
| §3.3 Algorithm 2 (`ComputePredecessors`) & `end_index = n` variant (`main.tex:198-240`) | `endsNoLaterThanStarts`, `scanBackM`, `computePredecessorsRangeM`, `computePredecessorsM`, `computePredecessorsNoBSM` |
| §3.3 Time Complexity `O(n)` (`main.tex:257-266`) | `scanBackM_time_eq`, `computePredecessorsRangeM_time_le`, `computePredecessorsM_time_le_detailed`, `computePredecessorsM_time_le`, `computePredecessorsNoBSM_time_le` |
| §3.3 Correctness, Monotonicity `p(π(i - 1)) ≤ p(π(i))`, Loop Invariant (`main.tex:267-288`) | `findPredecessor_mono_of_startOrder`, `findPredecessor_pred_le_of_startOrder`, `scanBackM_at_findPredecessor`, `computePredecessorsRangeM_spec`, `computePredecessorsM_correct`, `computePredecessorsNoBSM_correct` |
| §3.3 Parallelizability (`main.tex:289-290`) | `computePredecessorsSegmentM`, `computePredecessorsSegmentM_correct`, `computePredecessorsSegmentM_time_le`, `parallel_segments_correct_and_work_le` |
| §3.4 DP Recurrence, Optimality, Backtracking, DAG (`main.tex:292-304`) | `dpTableM`, `dpTableM_zero`, `dpTableM_succ`, `dpTableM_time`, `dpTableM_isOptimalPrefixWeight`, `dpTableM_isOptimalWeight`, `backtrackM`, `backtrackM_spec`, `backtrackM_time_le`, `dpDepEdge_acyclic`, `predDepEdge_unique_parent` |
| Abstract, §1, §3, §5 End-to-End `O(S(n) + n)` & `O(n)` GPI (`main.tex:43,57-59,109-115,391`) | `gpiWJSM`, `gpiWJSM_spec`, `gpiWJSM_eq_classicalWJSM`, `gpiWJSM_time_le`, `gpiWJSM_time_linear_of_linear_sort`, `gpiWJSNoBSM_spec`, `gpiWJSNoBSM_time_le`, `gpiWJS_countingSort_spec`, `gpiWJS_radixSort_spec`, `gpiWJS_mergeSort_noBS_spec` |
| Figure 1, Table 1, Table 2 (`main.tex:132-255`) | `fig1Jobs`, `fig1Pi`, `fig1Jobs_table2_predecessors`, `fig1Jobs_gpi_witness`, `fig1Jobs_parallel_witness` |

## Upstream Library Reuse

- `Cslib.Algorithms.Lean.TimeM` (`TimeM` time-complexity monad)
- `Cslib.Algorithms.Lean.Query.FreeM` (`FreeM`, `eval`, `countQueries`, `timeMRet_liftM`)
- `Cslib.Algorithms.Lean.Query.Sort.Merge.Lemmas` (`Cslib.Query.mergeSort`, `mergeSort_perm`, `mergeSort_sorted`, `mergeSort_countQueries_le`)
- `CslibFrontier.Algorithms.Lean.Query.BinarySearch` (`Cslib.Algorithms.Lean.lowerBound`, `lowerBound_spec`, `Cslib.Query.lowerBoundQ`, `countQueries_lowerBoundQ_le`)
- `CslibFrontier.Algorithms.Sorting.Counting` (`Cslib.Algorithms.CountingSort.position`, `count_lt_succ`, `position_lt`, `position_lt_same`, `position_lt_key`, `position_injective`, `position_bijective`)
- `CslibFrontier.Logics.Propositional.PseudoBoolean.IntervalScheduling` (`compat`, bridged via `compat_adj_iff_job_compatible` and `isOptimalWeight_iff_intervalScheduling`)

## Formalization Notes

- **Positive job duration (`Job.Valid`: `s_i < e_i`)**: Following the standard Weighted Job
  Scheduling convention (Kleinberg–Tardos, Section 6.1) and the examples in Figure 1 and
  Experiments 2–4 of `arXiv:2506.22922`, every job interval is assumed to satisfy `s_i < e_i`.
  Theorem `Papers.arxiv_2506_22922.zero_length_job_sharpness` verifies that relaxing `s_i < e_i`
  to `s_i ≤ e_i` allows a zero-length job `(5, 5)` followed by `(6, 7)` for which Algorithm 2's
  backward scan (`main.tex:227-229`) assigns a self-predecessor `p[0] = 1` (violating `p(i) < i`),
  and allows two zero-length jobs `[(5, 5), (5, 5)]` with a tie-breaking start-order permutation
  violating `p(π(0)) ≤ p(π(1))`.
- **Empty input (`n = 0`)**: Algorithm 2 (`main.tex:224`) initializes `end_index` via
  `FindPredecessor(π(n))`, which presupposes `n ≥ 1`; `computePredecessorsM` handles `n = 0`
  directly by returning the empty vector, while the alternative `end_index = n` initialization
  (`main.tex:203`, formalized in `computePredecessorsNoBSM` and `gpiWJSNoBSM`) operates uniformly
  for all `n ≥ 0` with zero binary searches.
- **Loop invariant phrasing (`main.tex:271`)**: In the prose statement of the loop invariant,
  `main.tex:271` writes `π(start_index) = i` where the Maintenance proof (`main.tex:277`) correctly
  refers to job `π(i)` at iteration `start_index = i`; `computePredecessorsRangeM_spec` formalizes
  the intended invariant `endIdx' = findPredecessor jobs (π idx)`.
- **DP dependency graph (`main.tex:304`)**: The DP recurrence `dp[i] = max(dp[i - 1], w_i + dp[p[i]])`
  reads both `dp[i - 1]` and `dp[p[i]]`. Both the full recurrence dependency relation `dpDepEdge`
  and the predecessor-only relation `predDepEdge` are strictly index-increasing (`dpDepEdge_lt`)
  and hence acyclic (`dpDepEdge_acyclic`), with `predDepEdge` forming a rooted tree on
  `Fin (n + 1)` (`predDepEdge_unique_parent`).
- **General weight domain and cost model**: The DP and GPI correctness theorems hold for arbitrary
  weights in any `[AddCommMonoid W] [LinearOrder W] [IsOrderedAddMonoid W]` (covering `ℕ`, `ℤ`,
  `ℚ`, `ℝ`, and `ℝ≥0`, including negative weights). Runtime bounds are verified in
  `Cslib.Algorithms.Lean.TimeM ℕ`, charging one tick per primitive comparison, pointer decrement,
  array initialization/update, or DP/backtracking step; binary-search and comparison-sort query
  counts are independently verified in `Cslib.FreeM`.
