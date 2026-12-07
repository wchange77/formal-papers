# Efficient Fault-Tolerant Search by Fast Indexing of Subnetworks (`arXiv:2412.17776`)

## Source & Attribution

- **Title**: *Efficient Fault-Tolerant Search by Fast Indexing of Subnetworks*
- **Author(s)**: Davide Bilò, Keerti Choudhary, Sarel Cohen, Tobias Friedrich, Martin Schirneck
- **Copyright**: Copyright © 2024 Davide Bilò, Keerti Choudhary, Sarel Cohen, Tobias Friedrich, Martin Schirneck (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.17776 (`arXiv:2412.17776`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live in `namespace Papers.arxiv_2412_17776` and are re-exported by [`Papers/arxiv_2412_17776.lean`](Papers/arxiv_2412_17776/):

- [`SamplingTree.lean`](Papers/arxiv_2412_17776/SamplingTree.lean): Complete $\alpha$-ary sampling trees (`SamplingTree`), independent Bernoulli subsampling (`subsample`), per-element product decomposition (`sampleTreeFrom_eq_map_pi`), Algorithm 1 (`queryTreePath`, `queryForest`), Lemma 1 (`lem_tree_property_prob`, `lem_tree_property_indep`, `lem_tree_property_forest`), and Lemma 2 (`lem_parent_to_child_reach`, `lem_parent_to_child_retain_joint`, `lem_parent_to_child_retain_cond`).
- [`ReplacementPathCovering.lean`](Papers/arxiv_2412_17776/ReplacementPathCovering.lean): Weighted directed networks on `Matrix V V (MinTropical (WithTop ℝ))`, edge/node/mixed failure deletion (`deleteEdges`, `deleteNodes`, `deleteMixed`), optimized parameters (`rpcHeight`, `rpcProb`, `rpcAlpha`, `rpcNumTrees`), Lemma 4 (`lem_tree_property_node_failure`), Lemma 3 (`lem_correctness`, `lem_correctness_nodes`, `lem_correctness_mixed`), and Theorem 1 (`thm_stand_alone_trees`).
- [`BinomialBound.lean`](Papers/arxiv_2412_17776/BinomialBound.lean): Self-contained proof of `binomial_le_mean_ge_quarter` ($\Pr[\mathrm{Bin}(m, p) \le m p] \ge 1/4$ for all $m \in \mathbb{N}$ and $p \in [0, 1/2]$) via CDF derivative antitonicity, symmetry at $p = 1/2$, exact truncated moment telescoping, Cauchy–Schwarz, and Stirling's formula, together with the bridge `subsample_card_inter_le_ge_quarter` to `subsample p A`.
- [`DistanceSensitivity.lean`](Papers/arxiv_2412_17776/DistanceSensitivity.lean): Exact APSP leaf tables via Floyd–Warshall (`apspMatrix`), the $L$-hop $f$-DSO (`dsoQuery`, `dsoQuery_ge_trueDist`), Theorem 2 (`thm_short_distance_exact`), a self-contained mod-2 cut proof of the Afek et al. (2002) / Chung–Garey (1984) edge-deletion diameter bound (`afek_edge_deletion_dist_le`), and Corollary 3 (`cor_bounded_diam_exact`).
- [`MotifTree.lean`](Papers/arxiv_2412_17776/MotifTree.lean): Inheritance-respecting static motif selectors (`MotifSelector`) with constructive existence (`canonicalMotifSelector`), motif sampling trees (`MotifTree`, `sampleMotifTreeFrom`, `sampleMotifForest`), deterministic soundness (`motifForest_no_false_positives`), Lemma 5 (`lem_well_behaved_p1`, `lem_well_behaved_p2`, `lem_well_behaved_p1_p2_indep`, `lem_well_behaved_p3`), and finite-sample w.h.p. correctness (`motifForest_whp_correct`).
- [`MotifOracles.lean`](Papers/arxiv_2412_17776/MotifOracles.lean): Concrete motif families for directed $k$-Path (`directedKPathMotifs`), undirected $k$-Path (`undirectedKPathMotifs`), and undirected $k$-Clique (`undirectedKCliqueMotifs`), asymptotic regime analysis under $f = o(\log k)$, Theorem 4 (`thm_k_path`), and Theorem 5 (`thm_k_clique`).
- [`Witnesses.lean`](Papers/arxiv_2412_17776/Witnesses.lean): Non-degenerate intended-domain joint-hypothesis witnesses instantiating Theorems 1–5, Corollary 3, and the Afek et al. diameter bound on concrete 4-vertex graphs and strictly growing parameter families.

## Paper-to-Lean Correspondence

| Paper Item | Source Location (`arXiv:2412.17776`) | Lean Declaration (`Papers.arxiv_2412_17776.*`) |
| :--- | :--- | :--- |
| Theorem 1 (`thm:stand-alone-trees`) | `main.tex:334-344` | `thm_stand_alone_trees` |
| Theorem 2 (`thm:short-distance-exact`) | `main.tex:360-372` | `thm_short_distance_exact`, `dsoQuery_ge_trueDist` |
| Corollary 3 (`cor:bounded-diam-exact`) | `main.tex:384-393` | `cor_bounded_diam_exact`, `afek_edge_deletion_dist_le`, `undirDso_whp_exact` |
| Theorem 4 (`thm:k-path`) | `main.tex:425-436` | `thm_k_path` |
| Theorem 5 (`thm:k-clique`) | `main.tex:449-458` | `thm_k_clique` |
| Lemma 1 (`lem:tree-property`) | `main.tex:524-530` | `lem_tree_property_prob`, `lem_tree_property_indep`, `lem_tree_property_forest` |
| Algorithm 1 (`alg:tree-exact`) | `main.tex:532-560` | `queryTreePath`, `queryForest`, `queryForest_card_le`, `queryForest_avoids_failures`, `queryForestSteps_le` |
| Lemma 2 (`lem:parent-to-child`) | `main.tex:587-598` | `lem_parent_to_child_reach`, `lem_parent_to_child_retain_joint`, `lem_parent_to_child_retain_cond` |
| Lemma 3 (`lem:correctness`) | `main.tex:648-654` | `lem_correctness`, `lem_correctness_nodes`, `lem_correctness_mixed` |
| Lemma 4 (`lem:tree-property_node_failure`) | `main.tex:707-713` | `lem_tree_property_node_failure` |
| Lemma 5 (`lem:well-behaved`) | `main.tex:823-835` | `lem_well_behaved_p1`, `lem_well_behaved_p2`, `lem_well_behaved_p1_p2_indep`, `lem_well_behaved_p3` |

## Upstream Libraries Reused

- **CSLib Frontier (`CslibFrontier`)**: `Cslib.Probability.PMF.{coin, pi, iid, pi_map, pi_bind, pi_map_eval, pi_map_restrict, toOuterMeasure_pi_inter_eq_mul, toOuterMeasure_pi_forall, toOuterMeasure_iid_forall, toOuterMeasure_bind_ge_mul, toOuterMeasure_apply_toReal, toOuterMeasure_toReal_add_compl}`, `Cslib.Algorithms.ShortestPaths.{walkWeight, NoNegCycle, IsShortestDistances, fwStep, withOneDiag, isShortestDistances_foldl_fwStep}`, `MinTropical.{sum_le_of_mem, exists_sum_eq}`, `Real.one_sub_pow_le_exp`, `Finset.card_filter_card_le_eq_sum_choose`, and `SimpleGraph.Adj.edist_le_edist_add_one`.
- **Mathlib (`Mathlib`)**: `Digraph`, `SimpleGraph` (`deleteEdges`, `edist`, `IsNClique`, `Walk`), `Matrix`, `MinTropical`, `PMF`, `Asymptotics` (`IsBigO`, `IsLittleO`), `Stirling` (`stirlingSeq`, `sqrt_pi_le_stirlingSeq`, `stirlingSeq'_antitone`), `strictConcaveOn_log_Ioi`, and `ZMod 2`.

## Verification

Verified with `lake` (`--wfail`, `module-system`, `axioms`, and `runLinter`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`, `admit`, `native_decide`, or custom axioms.
