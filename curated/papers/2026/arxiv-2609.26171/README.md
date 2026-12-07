# When Concealed Links Cannot Be Recovered: A Structural Identifiability Bound and Evaluation Pitfalls in Offshore Leak Networks

Lean 4 formalization of the mathematical theory in Joseph Bingham, *When Concealed Links Cannot Be Recovered: A Structural Identifiability Bound and Evaluation Pitfalls in Offshore Leak Networks* (`arXiv:2609.26171v1`).

## Scope

All mathematical definitions, theorems, corollaries, expressivity bounds, and evaluation-trap mechanisms from `arXiv:2609.26171v1` are formalized inside `namespace Papers.arxiv_2609_26171` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Empirical measurements on the proprietary/external ICIJ Offshore Leaks dataset (e.g., node and edge counts in Section 3, empirical AUC tables in Section 6, and empirical trap benchmarks in Section 7) are dataset-specific measurements rather than mathematical theorems; for each mechanism, the underlying mathematical theorem and concrete typed-graph witnesses are formalized in full.

## Module Map

- [`Basic.lean`](Papers/arxiv_2609_26171/Basic.lean): Typed graphs `TypedGraph V T`, concealed target removal `TypedGraph.withoutTarget`, attribute/type coarsening `TypedGraph.coarsenType`, typed isomorphisms `TypedIso`, automorphism group `TypedAut`, target-entity stabilizer subgroup `entityStab`, structural indistinguishability class `indistClass`, structural recovery rules `IsStructuralRule`, observed footprint degree `footprintDeg`, isolated vertices `IsIsolated`, and bounded-radius reachability `ReachableWithin` (Sections 2.1, 3.4, 4.1, 4.2, 6.2, 10).
- [`Identifiability.lean`](Papers/arxiv_2609_26171/Identifiability.lean): Score constancy across $\mathrm{Stab}(e)$-orbits, **Theorem 1** (`main.tex:288–298`, Indistinguishability floor: empirical and distributional ROC-AUC equal to $1/2$ via `ProbabilityTheory.empiricalAuc` and `ProbabilityTheory.distributionalAuc`, plus tie-broken and linear-extension top-1 ranking probability upper bounds $\le 1/|C|$), **Corollary 1** (`main.tex:316–322`, Isolation floor: transpositions `isolatedSwap` and symmetric-group embeddings `isolatedPerm` / `isolatedPermOfNotMem` of isolated officers into $\mathrm{Stab}(e)$, plus exact $1/2$ ROC-AUC floor), and concrete non-vacuity and disconnection-vs.-isolation separation witnesses (Sections 4.1, 4.2).
- [`Information.lean`](Papers/arxiv_2609_26171/Information.lean): Orbit-level conditional observed-graph invariance, symmetry bridges from $\mathrm{Stab}(e)$-equivariant conditional graph laws under arbitrary priors (`isOrbitGraphInvariant_of_stab_equivariance`, `isOrbitGraphInvariant_of_indistClass_equivariance`) and fixed observed graphs (`isOrbitGraphInvariant_of_fixed_graph`), **Corollary 2** (`main.tex:332–338`, Zero information: vanishing conditional mutual information $I(T; G \mid T \in C) = 0$ via `InformationTheory.mutualInfoRV` and `InformationTheory.condMutualInfoRVReal`, posterior equality to the prior, prior optimality across all measurable decision rules, and a concrete non-uniform-prior witness), and invariance under independent random node features / positional encodings (Sections 4.2, 10).
- [`WeisfeilerLeman.lean`](Papers/arxiv_2609_26171/WeisfeilerLeman.lean): Inductive $k$-round 1-Weisfeiler–Leman colour refinement (`WLColor`, `wlColor`, `wlColorClass`), monotone refinement across rounds, containment $\mathrm{Stab}(e) \cdot o \subseteq \mathrm{Aut}(G,\tau) \cdot o \subseteq [o]_{\mathrm{WL}}^{(k)}$ and the computable upper bound $1 / |[o]_{\mathrm{WL}}^{(k)}| \le 1 / |\mathrm{Stab}(e) \cdot o|$, single-colour collapse of isolated nodes and WL-matched decoy ROC-AUC $1/2$, $L$-layer message-passing GNN (`MPNNModel`) factorization through 1-WL colours and collapse on isolated nodes (with or without degree features), and bounded-radius reachability fraction `reachFrac` with a non-isolated zero-reach witness (Sections 2.1, 4.3, 4.4, 6.2–6.5, 7, 9).
- [`EvaluationTraps.lean`](Papers/arxiv_2609_26171/EvaluationTraps.lean): Formalization of **Traps 1–5** with concrete finite-graph witnesses for Traps 1, 2, 4, and 5 (`trap1_witness`, `trap2_witness`, `trap4_witness`, `trap5_witness`) and general false-merge collision-rate and unique-name recall-ceiling theorems for Trap 3 and cross-source attribute resolution (`falseMergeRate_ge_of_at_most_one_true`, `falseMergeRate_ge_nine_elevenths_of_ten_plus`, `nameResolution_recall_le_one_sub_unique`), immunity of purely relational scores to Trap 5, and the unified faithful same-population vary-owner evaluation protocol `faithful_evaluation_floor` (Sections 7, 8.1).

## Formalization Notes

None.

## Source & Attribution

- **Title**: *When Concealed Links Cannot Be Recovered: A Structural Identifiability Bound and Evaluation Pitfalls in Offshore Leak Networks*
- **Author(s)**: Joseph Bingham
- **Copyright**: Copyright (c) 2027 Joseph Bingham (`arXiv:2609.26171v1`, 2026)
- **Source**: https://arxiv.org/abs/2609.26171 (`arXiv:2609.26171v1`); arXiv cs.IR (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
