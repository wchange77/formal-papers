# Sublinear Dynamic Interval Scheduling (on one or multiple machines) (`arXiv:2203.14310`)

A complete, `sorry`-free Lean 4 (`v4.36.0`) formalization of Paweł Gawrychowski and Karol Pokorski,
*Sublinear Dynamic Interval Scheduling (on one or multiple machines)* (`arXiv:2203.14310v1`), proving
every theorem, proposition, lemma, corollary, and reduction in the compiled paper under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero custom axioms.

All Dynamic Interval Scheduling (`DIS` and `DIS+`) upper bounds (Sections 1–3 and Appendix A) and
the fine-grained reductions from Minimum Weight $(2\ell+1)$-Clique to $(2\ell+1)$-circle layered
cycles and Dynamic Weighted Interval Scheduling (`DWIS`, Appendix B) are proved unconditionally
under standard Lean axioms. The conditional `DWIS` lower bound (`theorem_dwis_lower_bound`) takes
the Minimum Weight $(2\ell+1)$-Clique Hypothesis of Lincoln, Vassilevska Williams, and Williams as
an explicit `Prop` hypothesis (`SatisfiesMinWeightCliqueBound`), non-vacuously inhabited on a
concrete `O(|S|)`-query DP implementation (`linearQueryDwisImpl_satisfies_bound`).

## Source & Attribution

- **Title**: *Sublinear Dynamic Interval Scheduling (on one or multiple machines)*
- **Author(s)**: Paweł Gawrychowski, Karol Pokorski
- **Copyright**: Copyright © 2022 Paweł Gawrychowski, Karol Pokorski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2203.14310 (`arXiv:2203.14310v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Conditional Hypotheses

- **Explicit conjecture/preprint hypotheses (not kernel axioms):** `Papers.arxiv_2203_14310.SatisfiesMinWeightCliqueBound` (formalizing Conjecture 25, the Minimum Weight $(2\ell+1)$-Clique Hypothesis of Lincoln, Vassilevska Williams, and Williams, as an explicit `Prop` hypothesis in `Papers.arxiv_2203_14310.theorem_dwis_lower_bound`, non-vacuously inhabited by `Papers.arxiv_2203_14310.linearQueryDwisImpl_satisfies_bound`).

## Upstream Libraries Reused

This formalization builds directly on `Mathlib` and `CslibFrontier`:

- `CslibFrontier.DataStructure.StateTransition`, `StateTransition.Amortized`, and
  `StateTransition.StepFunction` (`Cslib.DataStructure.StateTransitionSpec`, `StateTransitionImpl`,
  `StepResult`, `Execution.ofStep`, `Executes`, `total`, `Amortized`, `Amortized.exists_executes`)
  for adaptive client semantics and exact amortized operation-cost accounting.
- `CslibFrontier.DataStructure.AVLTree.Basic` and `AVLTree.Erase` (`AVLTree`) for balanced
  search-tree foundations underlying `AVLMap` and `MinAVL`.

## Theorem & Definition Mapping

All declarations live in `namespace Papers.arxiv_2203_14310` and are re-exported by
[Papers/arxiv_2203_14310.lean](Papers/arxiv_2203_14310/).

| Source item (`arXiv:2203.14310v1`, `main.tex`) | Lean 4 declaration(s) (`Papers.arxiv_2203_14310.*`) | Module |
| :--- | :--- | :--- |
| Theorem 1 (`main.tex:227-231`) | `combinedDisBound`, `theorem_combined` | `Combined.lean` |
| Definition 2 (`LC`, `main.tex:246-251`) | `leftmostCompatible`, `leftmostCompatible_eq_some_iff` | `Defs.lean` |
| Theorem 3 (`main.tex:348-353`) | `theorem_n13`, `theorem_n13_client` | `OneMachineCubeRoot.lean` |
| Definition 4 (active/inactive intervals, `main.tex:400-405`) | `IsActive`, `activeSet`, `mem_activeSet_iff` | `Defs.lean` |
| Lemma 5 (`main.tex:407-411`) | `lemma_only_active`, `greedyChain_activeSet` | `Defs.lean` |
| Lemma 6 (`main.tex:439-444`) | `DecActiveState`, `lemma_decremental_active` | `OneMachineDecActive.lean` |
| Proposition 7 (`main.tex:485-490`) | `proposition_predecessors_range`, `proposition_predecessors_range_none` | `OneMachineDecActive.lean` |
| Definition 8 (depth & layer, `main.tex:588-592`) | `greedyDepth`, `greedyLayer` | `Defs.lean` |
| Remark 9 (delete-only / insert-only `DIS`, `main.tex:594-616`) | `DecGreedyTree`, `remark_decremental_dis`, `IncGreedyTree` | `OneMachineMonotoneDis.lean` |
| Definition 10 (*directly wants to switch*, `main.tex:629-639`) | `DirectlyWantsToSwitch`, `directlyWantsToSwitch_iff` | `OneMachineSwitch.lean` |
| Definition 11 (*wants to switch*, `main.tex:650-654`) | `WantsToSwitch` | `OneMachineSwitch.lean` |
| Proposition 12 (`main.tex:664-673`) | `prop_switching_ranges`, `directSwitchRangesWithCost_spec` | `OneMachineSwitch.lean` |
| Definition 13 (greedy state $G_t$, `main.tex:775-781`) | `simStep`, `simList`, `Slot`, `slotSimList`, `round_unround_exact` | `MultiMachineSlot.lean` |
| Corollary 14 (`main.tex:815-818`) | `nextGreedyState`, `prop_next_greedy_state` | `MultiMachineNext.lean` |
| Lemma 15 (`main.tex:877-883`) | `InGreedyState`, `lemma_inactive_active_inside` | `MultiMachineCombinatorics.lean` |
| Lemma 16 (`main.tex:895-911`) | `skipChainPrefix`, `skipChainLast`, `lemma_greedy_tree_skip`, `lemma_greedy_tree_skip_at_star` | `MultiMachineCombinatorics.lean` |
| Corollary 17 (`main.tex:946-953`) | `greedyTreeSkipWithCost`, `prop_greedy_tree_skip` | `MultiMachineSkip.lean` |
| Theorem 18 (`main.tex:960-965`) | `theorem_n12_two`, `theorem_n12_two_client` | `MultiMachineTwo.lean` |
| Lemma 19 (`main.tex:967-978`) | `lemma_two_machine_cases` | `MultiMachineNext.lean` |
| Definition 20 ($\textsc{FMR}(I_1, I_2)$, `main.tex:1090-1097`) | `fmrScan`, `fmrFull`, `fmrFull_dp_eq` | `MultiMachineFMR.lean` |
| Lemma 21 (all-pairs $\textsc{FMR}$, `main.tex:1110-1113`) | `fmrAllPairsWithCost`, `lemma_fmr_all_pairs`, `fmrAllSlotsWithCost_spec` | `MultiMachineFMR.lean` |
| Definition 22 (compressible greedy state, `main.tex:1149-1162`) | `IsCompressible`, `IsCompressibleSlot` | `MultiMachineFMR.lean` |
| Lemma 23 (`main.tex:1164-1168`) | `lemma_compressible`, `lemma_compressible_slot` | `MultiMachineFMR.lean` |
| General $m \ge 3$ algorithm (Section 3.2, `main.tex:1085-1248`) | `theorem_multi_machine`, `theorem_multi_machine_client` | `MultiMachineGeneral.lean` |
| Theorem 24 (`main.tex:1257-1262`) | `theorem_sqrtlog`, `theorem_sqrtlog_client` | `OneMachineSqrtAlg.lean` |
| Conjecture 25 (Min Weight $(2\ell+1)$-Clique Hypothesis, `main.tex:1354-1359`) | `WeightedCompleteGraph`, `minWeightKClique`, `SatisfiesMinWeightCliqueBound` | `WeightedLowerBoundClique.lean`, `WeightedLowerBound.lean` |
| Theorem 26 (`main.tex:1365-1372`) | `LayeredCircleGraph`, `cliqueToLayeredCycle`, `thm_minweightkcyclehard` | `WeightedLowerBoundClique.lean` |
| Theorem 27 (`DWIS` conditional lower bound, `main.tex:1375-1379`) | `optWIS_layeredInstance_spec`, `dwis_sublinear_gives_subcubic_clique`, `theorem_dwis_lower_bound` | `WeightedLowerBoundIntervals.lean`, `WeightedLowerBound.lean` |
| Concrete non-vacuity witnesses | `sampleIntervals_optISPlus_values`, `witness_sqrtlog_client`, `witness_n13_client`, `witness_n12_two_client`, `witness_multi_machine_client`, `witness_combined`, `witness_appendixB_clique_cycle_dwis`, `witness_linearQueryDwis_no_sublinear` | `Witnesses.lean` |

## Module Overview

The formalization comprises 49 submodules organized into six components:

- **Core definitions & balanced data structures**: `Defs.lean`, `GreedyOptimality.lean`,
  `AVLMap.lean`, `MinAVL.lean`, `StaticMap.lean`, `RangeMinTree.lean`, `RangeTree2D.lean`,
  `EpochPartition.lean`, `SeqAVL.lean`, `TrackedSeqAVLCore.lean`, `TrackedSeqAVL.lean`.
- **Dynamic Euler-tour greedy tree**: `GreedyTreeTour.lean`, `GreedyTreeSplice.lean`,
  `GreedyTreeETT.lean`, `GreedyTreeETTInsert.lean`.
- **One-machine algorithms (Appendix A & Section 2)**: `OneMachineActive.lean`,
  `OneMachineSqrt.lean`, `OneMachineSqrtQuery.lean`, `OneMachineSqrtAlg.lean`
  ($\mathcal{O}(n^{1/2} \log n)$); `OneMachineDecActive.lean`, `OneMachineMonotoneDis.lean`,
  `OneMachineSwitch.lean`, `OneMachineBufferDP.lean`, `OneMachineCubePart.lean`,
  `OneMachineCubeRoot.lean` ($\mathcal{O}(n^{1/3} \log^3 n)$).
- **Multi-machine algorithms (Section 3)**: `MultiMachineSlot.lean`, `MultiMachineNext.lean`,
  `MultiMachineCombinatorics.lean`, `MultiMachineSkip.lean`, `MultiMachineFMR.lean`,
  `MultiMachinePartition.lean`; two-machine `MultiMachineTwoBase.lean`,
  `MultiMachineTwoFormA.lean`, `MultiMachineTwoPart.lean`, `MultiMachineTwoEntry.lean`,
  `MultiMachineTwo.lean` ($\mathcal{O}(n^{1/2} \log^2 n)$); general $m \ge 3$
  `MultiMachineGeneralBase.lean`, `MultiMachineGeneralCases.lean`,
  `MultiMachineGeneralPart.lean`, `MultiMachineGeneralEntry.lean`,
  `MultiMachineGeneralEnum.lean`, `MultiMachineGeneralAux.lean`,
  `MultiMachineGeneralEpoch.lean`, `MultiMachineGeneral.lean`
  ($\mathcal{O}_m(n^{1-1/m} \log^3 n)$); and Theorem 1 dispatch `Combined.lean`.
- **Weighted lower bound (Appendix B)**: `WeightedLowerBoundClique.lean`,
  `WeightedLowerBoundIntervals.lean`, `WeightedLowerBound.lean`.
- **Concrete end-to-end witnesses**: `Witnesses.lean`.

## Formalization Notes

During formalization of `arXiv:2203.14310v1`, three intermediate statements in the source preprint
required small, locally repairable adjustments so that every downstream theorem holds without
change to the main complexity bounds. Each case is accompanied by a public, `sorry`-free
counterexample theorem under standard Lean axioms and a verified repaired theorem used in the full
proof:

1. **Decremental greedy-tree reconnection parent (Section 2.2, `main.tex:521-527`)**:
   In Section 2.2 (*Decremental structure*), when an active interval $I_i \in \mathcal{A}_j$ is
   deleted and $I_1 \prec \dots \prec I_k$ are newly activated, the text sets
   $I_{k+1} = \textsc{LC-decr}(I_i)$ and states that $I_1, \dots, I_k, I_{k+1}$ are the only
   possible new parents for the children of $I_i$. On the distinct-endpoint all-active collection
   $S = \{c = (0, 1), I = (2, 4), K = (3, 5)\}$ (`decremental_reconnection_lc_counterexample` in
   `OneMachineDecActive.lean`), $\mathrm{LC}(S, c) = I$ and $\mathrm{LC}(S, I) = \bot$, deleting
   $I$ activates no new intervals, yet $\mathrm{LC}(S \setminus \{I\}, c) = K \neq \mathrm{LC}(S, I)$.
   Replacing $I_{k+1}$ with the immediate successor of $I_i$ in $\mathcal{A}_j$ (`activeSucc S I`)
   restores the exact contiguous-range reconnection partition
   (`decremental_reconnection_partition`) and yields the full $\mathcal{O}(\mathrm{polylog}\, n)$
   decremental structure (`OneMachineMonotoneDis.lean`, `OneMachineCubeRoot.lean`).

2. **Layer order in Proposition 12 (`main.tex:664-673`)**:
   Proposition 12 states that the active intervals directly wanting to switch
   to a buffer interval $I_i \in \mathcal{B}_j$ form either a contiguous range of a single layer
   $d$, or a suffix of layer $d$ and a prefix of layer $d+1$. Because greedy-tree depth is antitone
   with respect to increasing finish-time order $\prec$, on the distinct-endpoint collection
   $D = \{(0, 8), (4, 12), (10, 16), (14, 20)\}$ with $I_2 = (17, 19)$
   (`prop_switching_ranges_increasing_order_counterexample` in `OneMachineSwitch.lean`), the
   switching set $\{(4, 12), (10, 16)\}$ is a suffix of layer $2$ and a prefix of layer $1$ in
   increasing $\prec$ order (equivalently a suffix of layer $1$ and a prefix of layer $2$ in
   reverse-$\prec$ / BFS order). The exact repaired statement (`prop_switching_ranges`) proves that
   the switching set is either a contiguous subrange of layer $d$ or a suffix of layer $d+1$ and a
   prefix of layer $d$ in increasing $\prec$ order, preserving the $\mathcal{O}(1)$ orthogonal
   range-query structure used in `OneMachineBufferDP.lean` and `OneMachineCubeRoot.lean`.

3. **Pairwise-overlap condition in Lemma 16 (`main.tex:895-911`, `main.tex:1216-1219`)**:
   Lemma 16 is stated for any greedy state $G = \{I_1, \dots, I_m\}$ of
   active intervals without assuming that the intervals of $G$ pairwise overlap. When $G$ contains
   non-overlapping active intervals, the greedy-tree path from an earlier machine can visit
   intervals finishing strictly before $\max_j f_j$ (and for $m \ge 3$, the earliest common
   ancestor $I_*$ itself can precede $\max_j f_j$), as verified by
   `lemma_greedy_tree_skip_counterexample_m2` ($m = 2$, 5 intervals) and
   `lemma_greedy_tree_skip_counterexample_m3` ($m = 3$, 6 intervals) in
   `MultiMachineCombinatorics.lean`. Adding the hypothesis that the active intervals in $G$
   pairwise overlap yields the exact repaired lemma and skip-query corollary (Corollary 17)
   (`lemma_greedy_tree_skip`, `lemma_greedy_tree_skip_at_star`, `prop_greedy_tree_skip`), while
   non-overlapping active states in the $m \ge 3$ case analysis are handled cleanly by advancing
   via $\textsc{Next}$ without invoking the skip lemma (`MultiMachineGeneralCases.lean`),
   preserving the full `theorem_n12_two` and `theorem_multi_machine` bounds.
