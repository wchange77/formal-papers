# Path Assignment in Mesh Networks at the Edge of Wireless Networks

Lean 4 formalization of Siddhartha Kumar, Mohammad Hossein Moghaddam, Andreas Wolfgang, and Tommy
Svensson, *Path Assignment in Mesh Networks at the Edge of Wireless Networks*,
`arXiv:2411.10228v1`.

## Source & Attribution

- **Title**: *Path Assignment in Mesh Networks at the Edge of Wireless Networks*
- **Author(s)**: Siddhartha Kumar, Mohammad Hossein Moghaddam, Andreas Wolfgang, Tommy Svensson
- **Copyright**: Copyright © 2025 Siddhartha Kumar, Mohammad Hossein Moghaddam, Andreas Wolfgang, Tommy Svensson (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.10228 (`arXiv:2411.10228v1`); arXiv cs.NI (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Mathematical Scope

All declarations live in `namespace Papers.arxiv_2411_10228` and are verified under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).

- **Formalized mathematical content**:
  - **Section I**: Finite integer interval notations $[b] = \{0, \dots, b - 1\}$ and $[a, b] = \{a, \dots, b - 1\}$, and the disjoint index partition $[B + U] = [B] \sqcup [B, B + U]$.
  - **Section II & Figure 1**: Fixed wireless access mesh network topology with $B$ base stations, $C$ core base stations, and $U$ users on `SimpleGraph (Fin (B + U))`; core-reaching and valid bounded-hop simple paths $\rho$ (`IsCoreReachingPath`, `IsValidCorePath`) and sub-paths $\sigma \subseteq \rho$; concrete 9-node network (`fig1Mesh`).
  - **Section II-A & Figure 2**: Adjacency matrix $\mathbf{A}$ and row-support neighborhoods $\mathcal{N}_i = \mathrm{supp}\{\mathbf{a}_i\} \setminus \{i\}$; planar node placement in `EuclideanSpace ℝ (Fin 2)` with derived Euclidean distances and unoriented incidence angles $\alpha, \beta$ (`InnerProductGeometry.angle`), directional millimeter-wave received power $P^{\mathrm{rx}}_{ij}$, pairwise co-channel interference power $P^{\mathrm{in}}_{i_1 i_0 j_0 j_1}(\alpha, \beta)$, total interference power $P^{\mathrm{tot},\mathrm{in}}_{i_1}$, and concrete planar channel `fig1RadioChannel`.
  - **Section II-B**: Directional link SNIR $C_{ij} = P^{\mathrm{rx}}_{ij} / (P^{\mathrm{n}}_i + P^{\mathrm{tot},\mathrm{in}}_i)$, directional asymmetry $C_{ij} \neq C_{ji}$, bottleneck path SNIR $\hat{C}_{ij} = \min_{(i', j') \in \rho_{ij}} C_{i' j'}$, and optimal user path selection.
  - **Section III, Example 1, Figures 3–4**: Rooted DFS exploration trees $T_i$, the tree identity $e = v - 1$, constructive DFS exploration tree builder and pruning (`buildValidExplorationTree`) with soundness and completeness against `IsValidCorePath`, concrete construction steps and complete exploration tree $T_0$ (`fig4TreeT0`) for $u_0 = n_7$, dependent path combinations $\tilde{N}_i = \prod_{i' \in [U] \setminus \{i\}} N_{i'}$, combination cost $\tilde{C}_{ij}$, user optimal cost $C_i$, and global assignment $\hat{\imath} = \mathrm{argmax}_{i' \in [U]} C_{i'}$.
  - **Section III-A**: Bottom-up backtracking recurrence $\bar{C}_i = \min\{\max_{k \in [d_i - 1]} \bar{C}_k, C_{ij}\}$ and optimal sub-path $\bar{\sigma}_i$ (`subtreeBacktrackCost`, `subtreeBacktrackPath`), sign-duality between Section III-A and Algorithm 1 (`subtreeBacktrackCost_dual_neg`), and equivalence with `optimalUserPathCost` (`rootBacktrackCost_eq_optimalUserPathCost`).
  - **Section III-B**: User partitioning into $G$ disjoint groups of arbitrary sizes $U_j$ and strict search-space reduction over the ungrouped search for both general non-uniform and uniform group sizes (`groupedSearchSpace_lt_ungroupedSearchSpace`, `groupedSearchSpace_lt_ungroupedSearchSpace_uniform`).
  - **Section III-C & Appendix A (`\label{sec:complexity-analysis}`, `\label{eq:13}`–`\label{eq:20}`)**: Recursive line-by-line Algorithm 1 operation counter (`dfsOpCount`, proving the exact $8v - 4 + vx$ count), exact operation counts for Items 1–4, per-group bound $\Theta_j$, path evaluation bound $y \le 3x + 3$, leading-order algebraic complexity bound (`totalComplexity_le_upperBound`), exact un-approximated complexity bounds on actual `SearchTree` families (`treeTotalOpCount_le_three_mul_upperBound`, `fullUnapproximatedComplexity_le_three_mul_upperBound`), and uniform asymptotic Big-$O$ bounds over all varying parameters (`treeTotalOpCount_isBigO_upperBound`, `fullUnapproximatedComplexity_isBigO_upperBound`).
  - **Section IV**: Cost of Algorithm ($\mathrm{CoA}$) definition and optimality (`exists_optimalSolution_costOfAlgorithm`), and concrete Table II analytical complexity comparisons against 50 runs of the genetic algorithm (`table2_ga_avg_network{1,2,3}`, `table2_network1_ours_lt_ga`, `table2_network2_ours_lt_ga`, `table2_network3_ga_lt_ours`).
- **Empirical simulations**: Section IV's Monte Carlo simulations on randomly generated 60 GHz networks (Table I numerical outputs and Figure 5) are empirical simulation results and are not formalized as mathematical theorems.

## Module Map

| Module | Source Sections | Key Declarations |
|:--- |:--- |:--- |
| `Papers.arxiv_2411_10228.Defs` | Sections I, II, II-A, III | `intIntervalZero`, `intInterval`, `MeshTopology`, `IsCoreReachingPath`, `IsValidCorePath`, `RadioChannel`, `RadioChannel.receivedPower`, `RadioChannel.interferencePower`, `SearchTree`, `SearchTree.edgeCount_eq_vertexCount_sub_one` |
| `Papers.arxiv_2411_10228.MeshNetwork` | Sections II, II-A, II-B; Figures 1–2 | `MeshTopology.nodeNeighbors_eq_neighborFinset`, `card_walkLinks_of_isPath`, `fig1Mesh`, `fig1RadioChannel`, `linkCost`, `RadioChannel.linkSNIR`, `meshLinkCost_ne_symm_of_denom_ne`, `pathCost`, `pathCost_le_of_isSubPath`, `optimalUserPathCost`, `exists_optimalUserPath` |
| `Papers.arxiv_2411_10228.ExplorationTree` | Section III, Example 1; Figures 3–4 | `SearchTree.pruneToCore`, `MeshTopology.buildRawExplorationTree`, `MeshTopology.buildValidExplorationTree`, `buildValidExplorationTree_complete`, `buildValidExplorationTree_sound`, `fig3StepA`–`fig3StepE`, `fig4TreeT0`, `buildValidExplorationTree_fig1_u0`, `fig4TreeT0_counts` |
| `Papers.arxiv_2411_10228.BacktrackingCoA` | Sections III, III-A, III-B, IV (CoA) | `SearchTree.subtreeBacktrackCost`, `SearchTree.subtreeBacktrackPath`, `SearchTree.subtreeBacktrackCost_eq_max_branchCost`, `SearchTree.subtreeBacktrackCost_dual_neg`, `SearchTree.rootBacktrackCost_eq_optimalUserPathCost`, `DependentComb`, `costOfAlgorithm`, `exists_optimalSolution_costOfAlgorithm`, `groupedSearchSpace_lt_ungroupedSearchSpace` |
| `Papers.arxiv_2411_10228.Complexity` | Sections III-C, IV (Table II); Algorithm 1; Appendix A | `SearchTree.dfsOpCount`, `SearchTree.dfsOpCount_eq_exact`, `totalComplexity_le_upperBound`, `treeTotalOpCount_le_four_mul_upperBoundGen`, `treeTotalOpCount_le_three_mul_upperBound`, `fullUnapproximatedComplexity_le_three_mul_upperBound`, `treeTotalOpCount_isBigO_upperBound`, `fullUnapproximatedComplexity_isBigO_upperBound`, `fig1Hop4_complexity_nonvacuous`, `fig4TreeT0_hop5_complexity_nonvacuous`, `table2_network1_ours_lt_ga`, `table2_network2_ours_lt_ga`, `table2_network3_ga_lt_ours` |
