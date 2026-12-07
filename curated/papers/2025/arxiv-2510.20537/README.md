# Path-Based Conditions for the Identifiability of Non-additive Nonlinear Networks with Full Measurements

Lean 4 formalization of Renato Vizuete and Julien M. Hendrickx, *Path-Based Conditions for the
Identifiability of Non-additive Nonlinear Networks with Full Measurements* (`arXiv:2510.20537v1`).

## Source & Attribution

- **Title**: Path-Based Conditions for the Identifiability of Non-additive Nonlinear Networks with
  Full Measurements
- **Authors**: Renato Vizuete and Julien M. Hendrickx
- **Copyright**: Copyright © 2025 Renato Vizuete and Julien M. Hendrickx, retained under the
  Creative Commons Attribution 4.0 International license.
- **Source**: https://arxiv.org/abs/2510.20537 (`arXiv:2510.20537v1`, math.OC, 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (`CC BY 4.0`),
  https://creativecommons.org/licenses/by/4.0/ (legal code:
  https://creativecommons.org/licenses/by/4.0/legalcode).
- **Disclaimer of Warranties**: Provided without warranties of any kind, as set forth in Section 5
  of the Creative Commons Attribution 4.0 International Public License
  (https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules (`Papers/arxiv_2510_20537.lean` and
  `Papers/arxiv_2510_20537/*.lean`) together with `README.md` constitute an
  AI-generated formalization adapted from the original preprint by translating and formalizing its
  definitions, statements, examples, and proofs into Lean 4. No endorsement by or affiliation with
  the original authors or copyright holders is implied.

## Formalization Notes

- **Non-triviality hypothesis (`1 < Fintype.card V`) in Lemma 1 and Proposition 3**: In a 1-node
  digraph (`Fintype.card V = 1`), the unique node is an isolated source with no outgoing edges and
  an empty input space (`NodeInputIdx G d i` is empty). When `Ne = ∅`, such a 1-node directed tree
  is vacuously identifiable because its unique node's constant dynamics is completely determined by
  the measurement at the empty input, so the necessity direction ("an unexcited source prevents
  identifiability") does not hold on a single-node graph. Accordingly, the formalized statements of
  Lemma 1 for weakly connected graphs (`source_unexcited_not_identifiable_of_weaklyConnected` and
  `source_unexcited_not_identifiable_of_weaklyConnected_validEdgeDependence` in
  `Papers.arxiv_2510_20537.SinksSourcesAndMapping`) and Proposition 3 for directed trees
  (`tree_generic_identifiability_iff_sources_excited`,
  `tree_generic_identifiability_nonAdditive_iff_sources_excited`, and
  `tree_generic_identifiability_validEdge_iff_sources_excited` in
  `Papers.arxiv_2510_20537.TreesAndWitness`) include the explicit hypothesis `1 < Fintype.card V`.
  Equivalently, the direct Lemma 1 variants (`source_unexcited_not_identifiable` and
  `source_unexcited_not_identifiable_of_validEdgeDependence`) assume that the unexcited source `s`
  has an out-neighbor `j` with `G.Adj s j`, matching the paper's proof.
- **Source-measurement redundancy convention in Lemma 1**: In the paper, a source node $i$ has
  output $y_i^k = u_i^{k-1}$ with no unknown dynamics, making its measurement redundant. Because
  `NodeDynamics` allows an arbitrary constant term on an empty input space, the formalization
  makes this convention explicit in `source_measurement_unnecessary`,
  `measuredFunctionSet_eq_iff_ne_source`, and `measuredFunctionSet_eq_iff_ne_source_of_eq` by
  assuming known/matching constant dynamics at the source node.

## Scope

All definitions, propositions, lemmas, theorems, and examples of `arXiv:2510.20537v1` are
formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`),
with zero `sorry`s and zero external `megatheorem`s or conditional conjecture hypotheses. Reusable
supporting theorems on multivariate polynomial implicitization and exponential/quadratic-sum
analytic uniqueness reside in `PaperLib.AlgebraicGeometry.Variety.PolynomialImplicitization` and
`PaperLib.Analysis.Analytic.ExponentialSeriesUniqueness`.

## Section-to-Module Mapping

| Paper Section & Item | Lean Module | Main Declarations |
| :--- | :--- | :--- |
| Section 2.1 — Network model, delays, recursive DAG output, NFIR causal horizon, Assumptions 1–2 | `Papers.arxiv_2510_20537.Defs`, `Papers.arxiv_2510_20537.Model` | `DelayConfig`, `NodeInputIdx`, `NodeDynamics`, `IsValidEdgeDependence`, `IsWeaklyConnected`, `nodeOutput`, `measuredFunction`, `measuredFunction_eq_of_eq_on_excitedAncestors` |
| Section 2.2 — Definitions 1–3 (measured function set, generic identifiability, analytic class $\mathcal{F}^A$) | `Papers.arxiv_2510_20537.Defs`, `Papers.arxiv_2510_20537.Model` | `measuredFunctionSet`, `IsIdentifiableNodeAt`, `IsIdentifiableNetworkAt`, `IsGenericallyIdentifiableNode`, `IsGenericallyIdentifiableNetwork`, `IsAnalyticNodeFn`, `IsAnalyticNodeDynamics` |
| Section 3 — $K$-analytic parametrization, Definitions 4–5 ($K$-generic & generic properties), unfolded digraph $H_v(G)$, network matrix $J_{H_v(G)}$ | `Papers.arxiv_2510_20537.Defs`, `Papers.arxiv_2510_20537.Model`, `Papers.arxiv_2510_20537.Foundations` | `AnalyticTail`, `edgeDelayFn`, `fullyAdditiveDynamics`, `nonAdditiveDynamics`, `IsKGeneric`, `IsGenericProperty`, `unfoldedDigraph`, `unfoldedJacobianMatrix`, `transferMatrix`, `transferMatrix_eq_neumannSum` |
| Section 3 — Proposition 1 (generic rank of square submatrices) | `Papers.arxiv_2510_20537.Foundations`, `Papers.arxiv_2510_20537.SubmatrixMaxRank`, `Papers.arxiv_2510_20537.SubmatrixGlobalRank` | `generic_rank_submatrix`, `submatrixMaxRank`, `generic_rank_submatrix_eq_maxRank`, `generic_rank_submatrix_maxRank_isGenericProperty`, `globalMaxSubmatrixRank`, `generic_rank_submatrix_eq_globalMaxRank` |
| Section 4.1 — Lemma 1 (sources & sinks) and Lemma 2 (surjective differential open mapping) | `Papers.arxiv_2510_20537.SinksSourcesAndMapping` | `source_unexcited_not_identifiable`, `source_unexcited_not_identifiable_of_weaklyConnected`, `sink_excitation_unnecessary`, `source_measurement_unnecessary`, `measuredFunctionSet_eq_iff_ne_source`, `range_contains_nhds_of_surjective_fderiv` |
| Section 4.1 — Definition 6 (vertex-disjoint paths) and Proposition 2 (generic full rank of transfer submatrices under vertex-disjoint paths) | `Papers.arxiv_2510_20537.TransferRank` | `linearPathWitness`, `exists_trimmed_vertexDisjointPaths`, `exists_full_rank_transfer_submatrix_of_vertexDisjointPaths`, `exists_full_rank_transfer_submatrix_in_unfoldedAt` |
| Section 4.1 — Theorem 1 (vertex-disjoint path sufficiency for generic identifiability in $\mathcal{F}^A$) | `Papers.arxiv_2510_20537.LinearCancel`, `Papers.arxiv_2510_20537.Sufficiency` | `fderiv_nodeOutput_linearCancel_zero_eq`, `generic_identifiability_nonAdditive_of_vertexDisjointPaths`, `generic_identifiability_nonAdditive_validEdge_of_vertexDisjointPaths`, `generic_identifiability_fullyAdditive_of_vertexDisjointPaths`, `generic_identifiability_paramFamily_of_vertexDisjointPaths` |
| Section 4.1 — Proposition 3 (directed trees) and non-vacuity witness | `Papers.arxiv_2510_20537.TreesAndWitness` | `IsDirectedTree`, `tree_hasVertexDisjointPaths_of_sources_excited`, `tree_generic_identifiability_iff_sources_excited`, `tree_generic_identifiability_nonAdditive_iff_sources_excited`, `tree_generic_identifiability_validEdge_iff_sources_excited`, `threeNodeCollider_nonAdditive_identifiable` |
| Section 4.2 — Example 1 (Dirichlet-series identifiability on 4-node diamond DAG) | `Papers.arxiv_2510_20537.Examples` | `diamondDigraph`, `no_disjoint_paths_diamond`, `exp_series_eq_zero_imp_coeff_eq_zero`, `example1_dirichlet_identifiable`, `example1_diamond_witness` |
| Section 4.2 — Definitions 7–8 ($\mathcal{F}^{\mathrm{Pol}}$ and affine algebraic varieties), Lemma 3 (polynomial implicitization), Theorem 2 (polynomial unidentifiability when vertex-disjoint paths fail) | `Papers.arxiv_2510_20537.Necessity` | `IsPolynomialNodeFn`, `IsPolynomialNodeDynamics`, `affineAlgebraicVariety`, `exists_nonzero_mvPolynomial_aeval_eq_zero`, `parametric_image_subset_affineAlgebraicVariety`, `exists_disconnectingSet_card_lt_of_not_paths`, `not_identifiable_polynomial_of_not_vertexDisjointPaths`, `not_identifiable_polynomial_validEdge_of_not_vertexDisjointPaths` |
| Section 5 — Example 2 (7-node DAG separating additive and non-additive nonlinear identifiability) | `Papers.arxiv_2510_20537.Examples` | `sevenNodeDigraph`, `no_disjoint_paths_sevenNode`, `sevenNode_nonAdditive_polynomial_unidentifiable`, `example2_additive_identifiable`, `example2_additive_identifiable_quadratic`, `example2_sevenNode_additive_identifiable_network`, `example2_sevenNode_witness` |
