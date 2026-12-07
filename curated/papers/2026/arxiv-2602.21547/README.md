# RAC: Relation-Aware Cache Replacement for Large Language Models

## Source & Attribution

- **Title**: *RAC: Relation-Aware Cache Replacement for Large Language Models*
- **Author(s)**: Yuchong Wu, Zihuan Xu, Wangze Ni, Peng Cheng, Lei Chen, Xuemin Lin, Heng Tao Shen, Kui Ren
- **Copyright**: Copyright © 2026 Yuchong Wu, Zihuan Xu, Wangze Ni, Peng Cheng, Lei Chen, Xuemin Lin, Heng Tao Shen, Kui Ren (retained under CC BY 4.0)
- **Source**: https://arxiv.org/abs/2602.21547 (`arXiv:2602.21547`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This package formalizes all formal mathematical definitions, algorithmic correctness invariants, motivating example, and theorems of `arXiv:2602.21547` (`main.tex`) in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), reusing canonical definitions from `Mathlib`, `TauCeti`, `Cslib`, and `CslibFrontier` (`Digraph`, `Relation.Acyclic`, `Digraph.reverse`, `Digraph.IsBranching`, `Matrix.rowStochastic`, `Matrix.colStochastic`, `Matrix.IsIrreducible`, `Matrix.IsPrimitive`, `ProbabilityTheory.Kernel.IsIrreducible`, `ProbabilityTheory.Kernel.IsAperiodic`, `Matrix.rowStochastic.toKernel`, `Cslib.Probability.MarkovChain`, and `Cslib.DataStructure.Paging`).

Empirical evaluation experiments, real/synthetic trace benchmarks, and plots in Section 4 (`main.tex:840-1128`) are out of scope for theorem proving; the mathematical definition and infinite-cache upper bound of the normalized hit ratio $HR_{\mathrm{norm}}(C) = HR_{\mathrm{algo}}(C) / HR_{\mathrm{full}}$ (`main.tex:958-965`) are formalized.

## Modules

- `Papers/arxiv_2602_21547.lean`: Top-level re-export umbrella.
- `Papers/arxiv_2602_21547/Defs.lean`: Topic episode run-length collapse, time-respecting intra-topic dependency DAGs, topic-mixture law of total probability, Definition 1 (`def:tp`, Topical Prevalence), Definition 2 (`def:tsi`, Topic Structural Importance), Eq. (1) (`relationValue`), and semantic hit / normalized hit ratio metrics.
- `Papers/arxiv_2602_21547/OnlineAlgorithms.lean`: Exact $O(1)$ online maintenance for `TP` (Algorithm 2, `alg:tp_mainflow`), dependency link scoring, branching acyclicity of one-parent links, exact $O(1)$ online maintenance for `TSI` (Algorithm 3, `alg:tsi-update-lite`), hard-capacity eviction loop (Algorithm 1, `alg:tp_tsi_mainflow`), gated Top-1 topic retrieval (Algorithm 4, `alg:topic_retrieval`), within-topic verification, anchor-based TSI-max representative maintenance with lazy refresh (Algorithm 5, `alg:topic_index_maint`), and Example 1 (`ex:core_branch_batch`) comparing LRU against offline optimal paging on `Cslib.DataStructure.Paging`.
- `Papers/arxiv_2602_21547/DependencyMiss.lean`: Theorem 1 (`thm:dep_miss`) and its complete proof in Appendix A.1 (`app:dep_proof:full`), including Eq. (2) (`eq:deltaT_def`), exact double-counting $\Delta_T(q_k) = \mathrm{dep}_T(q_k)$, prerequisite-semantics lower bounds, long-run convergence $\Delta_T(q_k)/T \to \mathrm{dep}(p, q_k)$, monotonicity and scaling invariance, plus a 4-query DAG non-vacuity witness.
- `Papers/arxiv_2602_21547/DependencyPageRank.lean`: Appendix A.2 (`app:dep_proof:dag`), proving Proposition 1 (`prop:exist_unique_uniform`) — irreducibility, aperiodicity, existence and uniqueness of the stationary distribution, Markov-kernel/chain invariance, and geometric convergence of power iteration — and the Neumann path-sum expansion Eq. (4) (`eq:path_sum_uniform`), together with a formal analysis and counterexample for the dangling-node sum omission in Eq. (3) (`eq:rw_restart_uniform`) and concrete 2-node and 3-node DAG witnesses.

## Source Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2602_21547` |
| :--- | :--- |
| Example 1 (`ex:core_branch_batch`, L399–420) | `example1Trace`, `example1_lru_zero_hits`, `example1_offline_schedule_two_hits`, `example1_offline_lower_bound` |
| Topic episodes & collapse (Sec. 2, L460–470) | `episodeCollapse`, `episodeExpand`, `episodeExpand_episodeCollapse`, `episodeCollapse_pos`, `episodeCollapse_adj_ne`, `episodeCollapse_paper_example` |
| Time-respecting dependency DAG (Sec. 2, L472–474) | `IsTimeRespecting`, `IsTimeRespecting.acyclic` |
| Topic mixture & Eq. (1) (Sec. 3.1, L515–545) | `marginalQueryProb`, `marginalQueryProb_split_inTopic`, `sum_marginalQueryProb_eq_one`, `relationValue`, `relationValue_le_iff_of_same_topic` |
| Algorithm 1 (`alg:tp_tsi_mainflow`, L555–572) | `evictMinOne`, `evictMinOne_victim_isMin`, `evictToCapacity`, `evictToCapacity_spec` |
| Definition 1 (`def:tp`, L581–588) | `topicHitTimes`, `topicalPrevalence`, `topicalPrevalence_succ`, `topicalPrevalence_zero_decay`, `topicalPrevalence_antitone_decay`, `topicalPrevalence_lt_geom_bound` |
| Online `TP` identity & Algorithm 2 (`alg:tp_mainflow`, L592–642) | `topicalPrevalence_eq_decay_mul_of_no_hits`, `TPOnlineState`, `tpOnlineRun_invariant`, `tpOnlineRun_evalLazy_eq` |
| Definition 2 (`def:tsi`, L653–663) | `dependents`, `depMass`, `tsi`, `tsi_nonneg`, `tsi_zero_weight`, `tsi_mono_lam` |
| Theorem 1 (`thm:dep_miss`, L669–672) & App. A.1 (L1190–1234), Eq. (2) (`eq:deltaT_def`, L1203–1208) | `unavoidableMissCount`, `unavoidableMissCount_eq_sum_indicator`, `unavoidableMissCount_eq_depMass`, `cumulativeMissIncrease_ge_depMass`, `tendsto_unavoidableMissRate_depMass`, `thm_dep_miss_longRun_lower_bound`, `thm_dep_miss_longRun_mono`, `thm_dep_miss_scaled_mono`, `thm_dep_miss_nonvacuity_witness` |
| Link detector & Algorithm 3 (`alg:tsi-update-lite`, L682–735) | `linkScore`, `linkScore_strictMono_recency`, `parentDigraph`, `parentDigraph_isBranching`, `parentDigraph_acyclic`, `TSIOnlineState.update`, `TSIOnlineState.update_preserves_invariant` |
| Normalized hit ratio (Sec. 4.2, L958–965) | `semanticHit`, `hitCount`, `hitRatio`, `normalizedHitRatio`, `hitCount_le_fullCache`, `normalizedHitRatio_le_one` |
| Appendix A.2 walk, Eq. (3)–(4) (`eq:rw_restart_uniform`, `eq:path_sum_uniform`), Proposition 1 (`prop:exist_unique_uniform`, L1244–1295) | `revOutNeighbors`, `revWalkMatrix`, `uniformRestartMatrix`, `uniformRestartMarkovChain`, `uniformRestartKernel`, `rankStep`, `IsStationaryRank`, `structuralImportanceRank`, `uniformRestartMatrix_isIrreducible`, `uniformRestartKernel_isIrreducible`, `uniformRestartKernel_isAperiodic`, `existsUnique_isStationaryRank`, `structuralImportancePMF_isStationary`, `uniformRestartKernel_invariant_structuralImportancePMF`, `l1Dist_iterate_rankStep_le`, `tendsto_powerIter_structuralImportanceRank`, `hasSum_pathSum_structuralImportanceRank`, `structuralImportanceRank_eq_pathSum`, `prop_exist_unique_uniform`, `prop_exist_unique_uniform_nonvacuity_witness` |
| Algorithm 4 (`alg:topic_retrieval`, L1304–1322) & verification (L1401–1408) | `retrieveTopic`, `retrieveTopic_none_iff`, `retrieveTopic_some_spec`, `verifyInTopic_iff_semanticHit` |
| Algorithm 5 (`alg:topic_index_maint`, L1337–1379) | `TopicAnchorState`, `TopicAnchorState.AnchorMaxInvariant`, `TopicAnchorState.refresh_restores_invariant`, `TopicAnchorState.onInsert_preserves_invariant`, `TopicAnchorState.onEvict_preserves_invariant` |

## Formalization Notes

1. **Dangling-node summation scope in Eq. (3) (`eq:rw_restart_uniform`, `main.tex:1264-1268`, `arXiv:2602.21547`)**:
   In Appendix A.2, `main.tex:1255-1262` defines the reversed-graph transition probabilities $P(u \mid v)$ with a uniform jump $P(u \mid v) = 1 / |V|$ whenever $v$ is a dangling node ($|\mathrm{Out}(v)| = 0$), and `main.tex:1287` writes the stationary equation in vector form as $r = (1 - \beta) u + \beta P^\top r$, whose coordinate expansion sums over all $v \in V$:
   $$r(u) = (1 - \beta) \frac{1}{|V|} + \beta \sum_{v \in V} P(u \mid v) r(v).$$
   In Eq. (3) (`main.tex:1267`), the summation index is written restrictively as $\sum_{v : (v \to u) \in E} P(u \mid v) r(v)$, which omits dangling nodes $v$ (since dangling nodes have no outgoing edges in the reversed walk graph). Because every nonempty finite acyclic prerequisite digraph $G = (V, E)$ has at least one root anchor (a dangling node in the reversed graph; `Papers.arxiv_2602_21547.exists_revOutNeighbors_eq_empty_of_acyclic`), omitting dangling nodes causes the total mass to fall strictly below $1$, so no probability distribution over $V$ satisfies the literal restricted-sum equation for any $\beta \in (0, 1)$. This is formally proved in general by `Papers.arxiv_2602_21547.not_exists_probDist_restricted_eq_of_acyclic` and witnessed concretely on the 2-node prerequisite DAG $0 \to 1$ at $\beta = 1/2$ by `Papers.arxiv_2602_21547.finTwoPrereqDAG_discrepancy_and_repair` (where the full-sum Markov stationary distribution is uniquely $(3/5, 2/5)$, ranking anchor $0$ strictly above dependent $1$). Proposition 1 (`prop_exist_unique_uniform`) and the path-sum expansion Eq. (4) (`structuralImportanceRank_eq_pathSum`) are formalized for the full-sum Markov equation `rankStep` matching `main.tex:1255-1262` and `main.tex:1287`.

2. **Reversed-edge notation in Appendix A.2 (`main.tex:1245-1250`, `arXiv:2602.21547`)**:
   `main.tex:1245-1247` defines $(u \to v) \in E$ to mean that $u$ is a prerequisite anchor for $v$ and runs the ranking walk on the reversed links $(v \to u)$; `main.tex:1250` then writes $\mathrm{Out}(v) \triangleq \{u \in V : (v \to u) \in E\}$ while describing it in prose as "the outgoing neighbors of $v$ in the reversed graph". The formalization follows the prose and reverse-edge construction faithfully by defining `revOutNeighbors G v` via `G.reverse.Adj v u` (equivalently `G.Adj u v`), so importance flows from dependent queries back to their prerequisite context anchors.
