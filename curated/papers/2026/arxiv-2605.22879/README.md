# Budgeted Dynamic Trace Structures for Token-Efficient Sequential Computation

This directory contains a Lean 4 formalization of every mathematical definition, algorithm, lemma, proposition, theorem, complexity lower bound, appendix proof, and operational example in *Budgeted Dynamic Trace Structures for Token-Efficient Sequential Computation* (`arXiv:2605.22879`) by Faruk Alpay and Levent Sarioglu, proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Budgeted Dynamic Trace Structures for Token-Efficient Sequential Computation*
- **Author(s)**: Faruk Alpay, Levent Sarioglu
- **Copyright**: Copyright © 2026 Faruk Alpay, Levent Sarioglu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.22879 (`arXiv:2605.22879`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2605_22879` and are exported through [`Papers/arxiv_2605_22879.lean`](Papers/arxiv_2605_22879/).

| Module | Contents |
| :--- | :--- |
| [`TraceGraph.lean`](Papers/arxiv_2605_22879/TraceGraph.lean) | `EdgeState`, `TraceEdge`, `TraceGraph`, `WellFormed`, Definition 2.1 (`CurrentParentInvariant`), filtered `children`/`desc` (linked to `Cslib.Reachability.search`), `filteredDist`, `reachableEdgeCount` ($m_P(u)$), abstract `upsert`/`setState`, and `avlToList` for `Cslib.DataStructure.AVLTree`. |
| [`BalancedTraceGraph.lean`](Papers/arxiv_2605_22879/BalancedTraceGraph.lean) | AVL-bucketed `BalancedTraceGraph`, `ValidRep`, Algorithm 2 (`upsertTimed`, `setStateTimed`), sorted child listing (`listChildrenTimed`), shape-free deterministic BFS descendant enumeration (Appendix A.1), and Theorem 5.1 (`graph_operation_bounds`). |
| [`HistoryCompaction.lean`](Papers/arxiv_2605_22879/HistoryCompaction.lean) | Definitions 2.2–2.3 (`BudgetPolicy`, `approxTokens`, UTF-8 boundary-safe `middleTruncate`), Definition 3.1 (`TraceReferenceConsistent`), Algorithm 1 (`pageHistory`, `pageHistoryTimed`), `CompactionWindow`, `BoundedCostCache` and Proposition 3.2 (`cache_noninterference`), Algorithm 3 (`compact`, `compactSuffix`, `compactChargedSummary`), Lemma 4.1 (`suffix_maximality`), Appendix A.2 (`replacement_validity`), Appendix A.3 (`budget_monotonicity`), Theorem 5.2 (`compaction_bounds`), and Section 5.2 (`budget_lower_bound`). |
| [`AuxStructures.lean`](Papers/arxiv_2605_22879/AuxStructures.lean) | Definition 3.3 (`SoftCappedLog`), Algorithm 4 (`enforceSoftCap`, `appendSoftCap`, `trimToTargetTimed`), Lemma 3.4 (`newest_entry_preservation`), Proposition 4.2 (`amortized_trimming`), `mergeSortTimed`/`sortDedupTimed`, Definition 3.5 (`ObsMode`, `EffectiveMode`, `effectiveMode`), Algorithm 5 (`ObservationRegistry`, `registerTimed`, idempotence, effective-mode dominance, `projectNotifications`), and `DeltaOverlay` with Lemma 4.3 (`overlay_exactness`). |
| [`CombinedBDTS.lean`](Papers/arxiv_2605_22879/CombinedBDTS.lean) | Doubling-array `GrowableHistory` (`O(1)` amortized append), combined `BDTS` and Proposition 5.3 (`space_bound`), composed batch execution and Proposition C.1 (`composed_batch_cost`), and non-degenerate ground witnesses (`fig_trace_graph_witness`, `extended_example_witness`, `soft_capped_log_witness`). |

## Upstream Libraries Reused

- **`Mathlib`**: `Finset`, `List`, `Relation.TransGen`, `Asymptotics.IsBigO`, `Real.log`, `Nat.log`/`Nat.clog`, `Nat.floor`, `symmDiff`, `Lex`, `String.isValidUTF8`.
- **`Cslib`**: `Cslib.Algorithms.Lean.TimeM` (`TimeM`, `TimeM.tick`, `TimeM.ret`, `TimeM.time`).
- **`CslibFrontier`**:
  - `CslibFrontier.DataStructure.AVLTree.{Basic,Erase,Impl}` (`Cslib.DataStructure.AVLTree`, `Valid`, `elements`, `insert`, `erase`, `searchVisits`, `eraseVisits`, `cachedHeight_le_two_mul_log`),
  - `CslibFrontier.Algorithms.Reachability.BreadthFirst` (`Cslib.Reachability.search`, `mem_search_iff`),
  - `CslibFrontier.Foundations.Analysis.Asymptotics.CostBound` (`Cslib.CostIsBigO`, `CostIsBigO.of_le_nat`).

## Declaration Mapping (`main.tex`)

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2605_22879.*`) |
| :--- | :--- |
| Definition 2.1: Current-parent invariant (`main.tex:176-181`) | `TraceGraph.CurrentParentInvariant`, `TraceGraph.currentParentInvariant_iff_exists_parentFun` |
| Section 2.1: Filtered children & descendants (`main.tex:190-198`) | `TraceGraph.children`, `TraceGraph.desc`, `TraceGraph.desc_subset_of_closed`, `TraceGraph.mem_desc_iff_exists_child_mem_search` |
| Definition 2.2: Budget policy & approx. tokens (`main.tex:211-222`) | `BudgetMode`, `BudgetPolicy`, `approxTokens`, `approxTokens_spec` |
| Definition 2.3: Boundary-safe truncation (`main.tex:244-252`, `713-723`) | `IsUtf8CharBoundary`, `IsBoundarySafe`, `middleTruncate`, `isBoundarySafe_middleTruncate`, `utf8CharBytes_middleTruncate_le` |
| Figure 1: Status-filtered trace graph (`main.tex:272-298`) | `fig1Edges`, `fig1Graph`, `fig1Balanced`, `fig_trace_graph_witness` |
| Section 2.5: Charged-summary compaction (`main.tex:306-311`) | `compactChargedSummary` |
| Definition 3.1: Trace-reference consistency (`main.tex:368-382`) | `TraceReferenceConsistent`, `TraceReferenceConsistent.{upsert,setState,append,compact}` |
| Algorithm 1: `Page` (`main.tex:394-409`) | `PageResult`, `pageHistory`, `pageHistoryTimed`, `pageHistoryTimed_time_le`, `flatten_collectPages_zero` |
| Proposition 3.2: Cache noninterference (`main.tex:426-438`) | `BoundedCostCache`, `BoundedCostCache.Recomputable`, `cache_noninterference` |
| Section 3.6: Compaction window (`main.tex:440-447`) | `CompactionWindow`, `CompactionWindow.advance` |
| Definition 3.3: Soft-capped log (`main.tex:460-465`) | `SoftCappedLog`, `logBytes` |
| Lemma 3.4: Newest-entry preservation (`main.tex:467-476`) | `newest_entry_preservation` |
| Definition 3.5: Effective observation mode (`main.tex:496-508`) | `ObsMode`, `EffectiveMode`, `effectiveMode`, `ObservationRegistry.CountConsistent.effectiveModeAt_spec` |
| Algorithm 2: `Upsert` & state update (`main.tex:536-552`) | `BalancedTraceGraph.upsertTimed`, `BalancedTraceGraph.setStateTimed`, `BalancedTraceGraph.ValidRep.{upsertTimed,setStateTimed}` |
| Algorithm 3: `Compact` (`main.tex:562-586`) | `compact`, `compactSuffix`, `wholeSuffix` |
| Lemma 4.1: Suffix maximality (`main.tex:597-611`) | `suffix_maximality` |
| Algorithm 4: `EnforceSoftCap` (`main.tex:622-637`) | `trimToTarget`, `trimToTargetTimed`, `enforceSoftCap`, `appendSoftCap` |
| Proposition 4.2: Amortized trimming (`main.tex:639-652`) | `amortized_trimming`, `amortized_trimming_after_enforceSoftCap` |
| Algorithm 5: `Register` & notifications (`main.tex:661-685`) | `ObservationRegistry.registerTimed`, `ObservationRegistry.registerTimed_spec`, `ObservationRegistry.registerTimed_idempotent`, `ObservationRegistry.unregisterOne`, `ObservationRegistry.projectNotifications` |
| Lemma 4.3: Overlay exactness (`main.tex:697-711`) | `DeltaOverlay`, `OverlayOp`, `DeltaOverlay.ExactStoreRun`, `DeltaOverlay.overlay_exactness` |
| Theorem 5.1: Graph operation bounds (`main.tex:742-759`) | `graph_operation_bounds` |
| Theorem 5.2: Compaction bounds (`main.tex:761-774`) | `compactCachedTimed_spec`, `compactUncachedTimed_spec`, `compaction_bounds` |
| Proposition 5.3: Space bound (`main.tex:776-786`) | `GrowableHistory`, `BDTS`, `BDTS.spaceUsage_le`, `space_bound` |
| Section 5.2: Budget lower bound (`main.tex:824-834`) | `CostQueryAlg`, `maxFittingSuffixLen`, `budget_lower_bound` |
| Appendix A.1: Deterministic BFS order (`main.tex:1189-1198`) | `BalancedTraceGraph.bfsDescendantsTimed_deterministic`, `BalancedTraceGraph.ValidRep.bfsDescendantsTimed_spec`, `BalancedTraceGraph.ValidRep.bfsDescendantsTimed_time_le` |
| Appendix A.2: Replacement validity (`main.tex:1199-1207`) | `IsValidReplacement`, `replacement_validity` |
| Appendix A.3: Budget monotonicity (`main.tex:1208-1216`) | `budget_monotonicity` |
| Appendix C: Extended example (`main.tex:1235-1285`) | `extended_example_witness`, `soft_capped_log_witness` |
| Proposition C.1: Composed batch cost (`main.tex:1287-1307`) | `BatchQuery`, `BatchQuery.amortizedTime_le`, `composed_batch_cost` |
