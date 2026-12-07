# Chunk List - Concurrent Data Structures (`arXiv:2101.00172v1`)

Lean 4 (`v4.36.0`) formalization of Daniel J. Szelogowski, *Chunk List - Concurrent Data Structures* (`arXiv:2101.00172v1`), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

This formalization models the `ChunkList` data structure and all operations from Sections 1–3 and the Appendix, proves all sound functional invariants, concurrency commutativity properties, and valid complexity bounds, provides repaired `O(C)` logical-index operations, and formally refutes the source paper's mathematically false indexing, binary-search, concurrency, and asymptotic complexity claims with explicit compiling counterexamples and information-theoretic lower bounds.

## Source & Attribution

- **Title**: *Chunk List - Concurrent Data Structures*
- **Author(s)**: Daniel J. Szelogowski
- **Copyright**: Copyright © 2021 Daniel J. Szelogowski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2101.00172v1 (`arXiv:2101.00172v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

- `Papers/arxiv_2101_00172.lean`: top-level umbrella re-exporting all submodules under `namespace Papers.arxiv_2101_00172`.
- `Papers/arxiv_2101_00172/Defs.lean`: `ChunkList` structure, structural and ordering invariants (`WellFormed`, `Packed`, `UniformFull`, `ChunkSorted`, `GloballySorted`), `Cslib.Algorithms.Lean.TimeM` cost-tracked operations, repaired logical indexing (`getLogicalM`, `setLogicalM`, `removeAtLogicalM`), `ConcurrentRemoveOutcome`, parallel makespan definitions, and `ChunkProbeQuery`.
- `Papers/arxiv_2101_00172/Operations.lean`: functional correctness of `ofList`, `getDirect`, `getRec`, `getLogical`, `setLogical`, `removeAtLogical`, `add`, `reflow`, `setChunkSize`, `chunkBinarySearch`, `removeSeq`, `ConcurrentRemoveOutcome`, `removeAll`, `contains`, and `sort`, chunk-parallel schedule independence (`runChunkSchedule_perm_range`), Figure 2 verification, and the unconditional non-degenerate witness `ChunkList.nondegenerate_chunkList_witness`.
- `Papers/arxiv_2101_00172/Complexity.lean`: parallel work-span inequality, exact step counts and `Asymptotics.IsBigO` bounds for all valid claims in Sections 2.1, 3.1, 3.2, and the Appendix, corrected bounds for refuted table entries, and the AM-GM square-root chunking tradeoff.
- `Papers/arxiv_2101_00172/Refutations.lean`: formal counterexamples, `Cslib.FreeM` chunk-probe adversary lower bound, `Cslib.Query.IsSort.lowerBound_infinite` comparison-sorting lower bound, and asymptotic disproofs of false complexity claims.

## Upstream Dependencies Reused

- `CslibFrontier.Foundations.Data.List.ToChunks`: `List.toChunks`, `List.flatten_toChunks`, `List.length_pos_and_le_of_mem_toChunks`.
- `Cslib.Algorithms.Lean.TimeM`: `TimeM`, `TimeM.tick`, monadic cost accounting.
- `Cslib.Algorithms.Lean.MergeSort.MergeSort`: `TimeM.mergeSort`, `TimeM.mergeSort_sorted`, `TimeM.mergeSort_perm`, `TimeM.mergeSort_time`.
- `CslibFrontier.Algorithms.Lean.Query.BinarySearch`: `Cslib.Algorithms.Lean.lowerBound`, `Cslib.Algorithms.Lean.lowerBound_spec`, `Cslib.Query.lowerBoundQ`, `Cslib.Query.countQueries_lowerBoundQ_le`.
- `Cslib.Algorithms.Lean.Query.FreeM`, `Cslib.Algorithms.Lean.Query.Bounds`, `Cslib.Algorithms.Lean.Query.Sort.LowerBound`: `Cslib.FreeM`, `Cslib.Query.IsSort.lowerBound_infinite`, `Cslib.Query.LowerBound.le_upperBound`.
- `Mathlib.Analysis.Asymptotics.Defs`, `Mathlib.Analysis.Real.Sqrt`, `Mathlib.Analysis.SpecialFunctions.Log.Basic`: `Asymptotics.IsBigO`, `Real.sqrt`, `Real.log`.

## Formalization Notes

### Disproved Source Claims and Repairs

All disproofs below are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on well-formed `ChunkList` instances matching the source definitions (`arXiv:2101.00172v1`):

- **Section 2.3.1 recursive `get(index + 1)`** — refuted by `Papers.arxiv_2101_00172.refute_getRec_logical_index` and `Papers.arxiv_2101_00172.refute_getRec_total_below_size`; repaired in `Papers.arxiv_2101_00172.ChunkList.getLogical_eq_getList`, `Papers.arxiv_2101_00172.ChunkList.getList_setLogical`, and `Papers.arxiv_2101_00172.ChunkList.getList_removeAtLogical`.
- **Section 2.4.1 / Table 3.1 `Add` worst-case `O(log C)`** — refuted by `Papers.arxiv_2101_00172.refute_add_worstCase_isBigO_log` (resolving the discrepancy with the Appendix `O(C)` bound for `Add`).
- **Section 1.2 / Section 2.4.2 `BinarySearch`-based `remove` on unsorted chunks** — refuted by `Papers.arxiv_2101_00172.refute_binarySearch_unsorted_chunk`; exactness under `ChunkSorted` is proved in `Papers.arxiv_2101_00172.ChunkList.chunkBinarySearch_isSome_iff_mem`.
- **Section 2.4.2 unsynchronized `Parallel.ForEach` + `state.Break()` single-element `remove`** — refuted by `Papers.arxiv_2101_00172.refute_concurrentRemove_single_deletion`.
- **Section 2.4.2 / Table 3.1 / Appendix `Remove` `O((log C * log N) / P)` and `O(log C * log N)`** — refuted by `Papers.arxiv_2101_00172.chunkProbe_lowerBound`, `Papers.arxiv_2101_00172.refute_remove_parallel_isBigO_logC_logN`, and `Papers.arxiv_2101_00172.refute_remove_seq_isBigO_logC_logN`.
- **Table 3.1 / Appendix `RemoveAll` `O((log C * N) / P)` and `O(log C * N)`** — refuted by `Papers.arxiv_2101_00172.refute_removeAll_parallel_isBigO_logC_N` and `Papers.arxiv_2101_00172.refute_removeAll_seq_isBigO_logC_N`.
- **Section 2.4.3 / Table 3.2 / Appendix `Contains` average-case `O((log C * log N) / P)`** — refuted by `Papers.arxiv_2101_00172.singleTarget_contains_avg_sum` and `Papers.arxiv_2101_00172.refute_contains_avg_isBigO_logC_logN`.
- **Section 2.4.4 / Table 3.2 / Appendix `Sort` `O(C * N * log N)` and `O(C * N^2)`** — refuted by `Papers.arxiv_2101_00172.refute_sortM_isBigO_CN2`, `Papers.arxiv_2101_00172.refute_sortM_isBigO_CN_logN`, and `Papers.arxiv_2101_00172.refute_anyComparisonSort_isBigO_CN_logN`.
- **Section 2.1 square-root chunking achieving `O(log n)`** — refuted by `Papers.arxiv_2101_00172.refute_sqrt_chunking_isBigO_log`.

### Clarifications and Modeling Conventions

- **Constructor initial state (Section 2.1, `arXiv:2101.00172v1`)**: The prose states that the outer list starts with a single inner chunk, whereas the C# listing initializes `myList = new List<List<T>>()`. Both constructors (`ChunkList.empty` and `ChunkList.emptyWithSingleChunk`) are formalized and proved well-formed (`wellFormed_empty`, `wellFormed_emptyWithSingleChunk`).
- **Typo in `setChunkSize` reflow loop (Section 2.3.2, `arXiv:2101.00172v1`)**: The C# listing writes `foreach (var item in items) { add(items); }`, clearly intending `add(item)`. The formalization models the intended element-wise insertion via `reflowM`.
- **Recursive `get(index + 1)` vs. logical indexing (Section 2.3.1, `arXiv:2101.00172v1`)**: When chunks are `Packed` (no holes prior to the final chunk), `getDirect` and `getRec` agree exactly with `getList[index]?` in `1` step (`getDirect_eq_getList_of_packed`, `getRec_eq_getList_of_packed`, `time_getRecM_of_packed`), and for any well-formed Chunk List `getRecM` terminates in at most `C * N - index` steps (`time_getRecM_le_worstCase`). When removals introduce holes, however, `getRec` breaks logical indexing and totality (`refute_getRec_logical_index`, `refute_getRec_total_below_size`). The repaired chunk-length-walking operations `getLogical`, `setLogical`, and `removeAtLogical` restore exact agreement with `getList` in `≤ C` steps.
- **`log C` complexity-table convention (Section 3.1, Table 3.1, Section 3.2, Table 3.2, and Appendix, `arXiv:2101.00172v1`)**: Section 3.1 remarks that `log C` is used informally to represent "a divisional portion of the data" rather than a logarithmic number of chunk inspections, and Table 3.1 (`Add` worst-case `O(log C)`) also conflicts with the Appendix (`Add` `O(C)`). Under standard asymptotic Big-O (`Asymptotics.IsBigO`), sequential scanning across `C` chunks is `Θ(C)` (parallel `Θ(⌈C / P⌉)`), formally established in `Complexity.lean` and separated from `O(log C)` in `Refutations.lean`.
- **`GetList` upper bound (Section 3.2, Table 3.2, and Appendix, `arXiv:2101.00172v1`)**: `getListM` visits each chunk and element once in `C + size = Θ(C * N)` steps (`time_getListM`, `time_getListM_isBigO_CN`), so the table's `O(C^2 * N)` holds as a valid loose upper bound (`time_getListM_isBigO_C2N`).
- **Sorting model (Section 2.4.4, `arXiv:2101.00172v1`)**: C#'s `List<T>.Sort()` (IntroSort, worst-case `O(M log M)`) is modeled using `Cslib.Algorithms.Lean.TimeM.mergeSort` (`O(M log M)` comparisons), and the comparison-sorting lower bound `refute_anyComparisonSort_isBigO_CN_logN` applies universally to every `Cslib.Query.IsSort` comparison sort.

## Source-to-Lean Mapping

| Paper Section (`arXiv:2101.00172v1`) | Claim / Construction | Lean Declaration(s) | Status |
| :--- | :--- | :--- | :--- |
| §1.1, §2.1 | `ChunkList`, `DEFAULT_SIZE = 1000`, `WellFormed`, `Packed`, `ofList` | `ChunkList`, `defaultChunkSize`, `ChunkList.empty`, `ChunkList.ofList`, `ChunkList.wellFormed_ofList` | Verified |
| §2.1 | Optimal `√n` chunk sizing vs. `O(log n)` | `sqrt_chunking_am_gm`, `sqrt_chunking_near_optimal`, `refute_sqrt_chunking_isBigO_log` | Tradeoff verified; `O(log n)` refuted |
| §2.2 | Unsynchronized per-chunk parallel iteration | `ChunkList.applyChunkAt_comm`, `ChunkList.runChunkSchedule_perm_range`, `ChunkList.removeAll_schedule_independent` | Verified for chunk-disjoint ops |
| §2.3, Fig. 2 | `index / chunkSize`, `index % chunkSize`, Figure 2 | `ChunkList.getDirect_eq_getList_of_packed`, `ChunkList.figure2_index_example` | Verified on `Packed` |
| §2.3.1, Table 3.1 | Recursive `get(index + 1)` & worst-case `O(C * N - I)` | `ChunkList.time_getRecM_le_worstCase`, `refute_getRec_logical_index`, `refute_getRec_total_below_size`, `ChunkList.getLogical_eq_getList` | Bound verified; correctness refuted & repaired |
| §2.3.2, §3.2, Table 3.2 | `getList`, `setChunkSize` (`O(1)` grow, `O(C^2 * N)` shrink) | `ChunkList.getList_setChunkSize`, `ChunkList.time_getListM_isBigO_C2N`, `ChunkList.time_setChunkSizeM_of_lt`, `ChunkList.time_setChunkSizeM_shrink_isBigO` | Verified |
| §2.4.1, Table 3.1, Appendix | `add`: invariants, `O(1)` open-head, `O(C)` vs. `O(log C)` | `ChunkList.wellFormed_add`, `ChunkList.getList_add_perm`, `ChunkList.time_addM_of_head_not_full`, `ChunkList.time_addM_of_uniformFull`, `refute_add_worstCase_isBigO_log` | `O(1)`/`O(C)` verified; `O(log C)` refuted |
| §1.2, §2.4.2, Table 3.1, Appendix | `remove`: binary search, concurrency, `O((log C * log N)/P)` | `ChunkList.chunkBinarySearch_isSome_iff_mem`, `ChunkList.remove_total_binarySearch_work_le`, `refute_binarySearch_unsorted_chunk`, `refute_concurrentRemove_single_deletion`, `chunkProbe_lowerBound`, `refute_remove_parallel_isBigO_logC_logN` | Sorted spec verified; unsorted/race/`log C` refuted |
| §2.4.2, Table 3.1, Appendix | `removeAll`: filter spec, work `C * N`, `O((log C * N)/P)` | `ChunkList.getList_removeAll`, `ChunkList.time_removeAllM_of_uniformFull`, `refute_removeAll_parallel_isBigO_logC_N`, `refute_removeAll_seq_isBigO_logC_N` | Functional spec verified; `log C` refuted |
| §2.4.3, Table 3.2, Appendix | `contains`: membership, worst `O(C * N)`, avg `O((log C * log N)/P)` | `ChunkList.contains_eq_true_iff_mem_getList`, `ChunkList.time_containsM_isBigO_CN`, `singleTarget_contains_avg_sum`, `refute_contains_avg_isBigO_logC_logN` | Spec & worst case verified; avg case refuted |
| §2.4.4, Table 3.2, Appendix | `sort`: permutation/sortedness, `O(C * N * log N)`, `O(C * N^2)` | `ChunkList.sort_getList_perm`, `ChunkList.sort_globallySorted`, `ChunkList.sort_packed`, `ChunkList.time_sortM_le`, `refute_sortM_isBigO_CN2`, `refute_anyComparisonSort_isBigO_CN_logN` | Correctness verified; both table bounds refuted |
| §3.2, Table 3.2, Appendix | `size` (`Count`) in `O(C)` | `ChunkList.ret_sizeM`, `ChunkList.time_sizeM`, `ChunkList.time_sizeM_isBigO` | Verified |
