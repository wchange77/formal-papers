# A Simple Lower Bound for Set Agreement in Dynamic Networks (`arXiv:2501.07036`)

Lean 4 formalization of Pierre Fraigniaud, Minh Hang Nguyen, and Ami Paz, *A Simple Lower Bound for Set Agreement in Dynamic Networks* (`arXiv:2501.07036`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Simple Lower Bound for Set Agreement in Dynamic Networks*
- **Author(s)**: Pierre Fraigniaud, Minh Hang Nguyen, Ami Paz
- **Copyright**: Copyright © 2025 Pierre Fraigniaud, Minh Hang Nguyen, Ami Paz (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.07036 (`arXiv:2501.07036`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

The paper gives a self-contained topological proof of the round-complexity lower bound for $k$-set agreement in the synchronous `KNOW-ALL` dynamic-network model (originally due to Castañeda, Fraigniaud, Paz, Rajsbaum, Roy, and Travers), relying only on Kuhn's triangulation and Sperner's lemma.

All declarations live in `namespace Papers.arxiv_2501_07036` and are exported via `Papers/arxiv_2501_07036.lean`:

| Module | Contents |
| :--- | :--- |
| `Papers/arxiv_2501_07036/KnowAll.lean` | `KNOW-ALL` dynamic networks (`DynamicNetwork`), `r`-round information-flow digraph `H_r` (`reachDigraph`), digraph dominating number `γ(H)` (`dominatingNumber`), synchronous message-passing protocols (`SyncAlgorithm`), `k`-set agreement (Definition 1), causal-cone indistinguishability, flooding upper bound, 1D consensus proof, and large-input warm-up bound. |
| `Papers/arxiv_2501_07036/Subdivision.lean` | Finite simplicial subdivisions of a `d`-simplex (`SimplicialSubdivision`), Sperner colorings (`IsSpernerColoring`), facet incidence (`card_simplices_containing_facet`: `1` on the boundary, `2` in the interior), and boundary restriction to `x 0 = 0` (`restrictFacetZero`). |
| `Papers/arxiv_2501_07036/Sperner.lean` | Parity form of general Sperner's lemma (`sperner_lemma_odd_card`, `sperner_lemma`, `sperner_lemma_injOn`, `lem:Sperner`) proved by induction on dimension via door-counting (`Cslib.Sperner.odd_card_doors_iff_surjective`). |
| `Papers/arxiv_2501_07036/KuhnTriangulation.lean` | Monotone `k`-simplex `Δ`, lattice vertices `V(T)` (`IsKuhnVertex`), primitive simplices via `Cslib.Sperner.KuhnSimplex` (`kuhnAscVertex`, `kuhnStepPerm`), and construction of Kuhn's triangulation as a `SimplicialSubdivision` (`kuhnSubdivision`). |
| `Papers/arxiv_2501_07036/Assignments.lean` | Input assignment `inp` (`inputAssignment`), Corollary `corollary:inpAssignment` (`diffNodes_inputAssignment_sub`), Lemma `lem:inpAssignment` (first bullet, sharp repaired second bullet, and compiling counterexample to the literal exact-size wording), process assignment `node` (`processAssignment`), Lemma `lem:view` (`fullInfoView_processAssignment_eq`), and Lemma `lem:SpernerCol` (`isSpernerColoring_spernerColoring`). |
| `Papers/arxiv_2501_07036/MainTheorem.lean` | Theorem `theo:main` (`dominatingNumber_reachDigraph_le_of_solvesSetAgreement`, `round_complexity_lower_bound`), tight upper-and-lower characterization (`exists_solvesSetAgreement_iff_dominatingNumber_le`), and concrete intended-domain verification on the 5-node directed cycle `C⃗₅` from Figure 2. |

## Statement Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2501_07036` |
| :--- | :--- |
| Definition 1 (`main.tex:117-123`) | `SyncAlgorithm.SolvesSetAgreement`, `SyncAlgorithm.SolvesSetAgreementOn` |
| Flooding upper bound (`main.tex:144-146`) | `floodingAlgorithm`, `floodingAlgorithm_solvesSetAgreementOn`, `exists_solvesSetAgreement_of_dominatingNumber_le` |
| Theorem `theo:main` (`main.tex:148-151`) | `dominatingNumber_reachDigraph_le_of_solvesSetAgreement`, `round_complexity_lower_bound`, `exists_solvesSetAgreement_iff_dominatingNumber_le` |
| Consensus lower bound (`main.tex:155-158`) | `consensus_dominatingNumber_le` |
| Large-input warm-up (`main.tex:226-227`) | `dominatingNumber_le_of_solvesSetAgreementOn_of_embedding` |
| Figure 2 example `C⃗₅` (`main.tex:236-378`) | `directedCycle5`, `directedCycle5_min_rounds_two`, `directedCycle5_no_one_round_twoSetAgreement`, `directedCycle5_exists_two_round_twoSetAgreement` |
| Kuhn's triangulation (`main.tex:398-411`) | `simplexVertex`, `IsKuhnVertex`, `kuhnAscVertex`, `IsPrimitiveInDelta`, `kuhnSubdivision` |
| Lemma `lem:inpAssignment` (`main.tex:484-506`) | `card_diffNodes_consecutive`, `diffNodes_kuhnAscVertex_subset`, `card_sdiff_diffNodes_kuhnAscVertex_le_one`, `card_diffNodes_kuhnAscVertex_le`, `card_diffNodes_kuhnAscVertex_eq_iff`, `inpAssignment_literal_exact_card_counterexample` |
| Corollary `corollary:inpAssignment` (`main.tex:508-510`) | `diffNodes_inputAssignment_sub` |
| Lemma `lem:view` (`main.tex:528-535`) | `fullInfoView_processAssignment_eq`, `output_processAssignment_eq` |
| Lemma `lem:Sperner` (`main.tex:560-562`) | `sperner_lemma_odd_card`, `sperner_lemma`, `sperner_lemma_injOn` |
| Lemma `lem:SpernerCol` (`main.tex:566-584`) | `spernerColoring`, `isSpernerColoring_spernerColoring` |

## Upstream Reuse

- `Mathlib.Combinatorics.Digraph.Basic` (`Digraph`)
- `Mathlib.Analysis.Convex.SimplicialComplex.Basic` (`Geometry.SimplicialComplex`)
- `Mathlib.Data.Fin.Tuple.Sort` (`Tuple.sortDesc`, `Tuple.isStable_sortDesc`)
- `CslibFrontier.Foundations.Combinatorics.Sperner.Kuhn` (`Cslib.Sperner.KuhnSimplex`, `Cslib.Sperner.kuhnSimplices`, `Cslib.Sperner.odd_card_doors_iff_surjective`)

## Formalization Notes

1. **Second bullet of Lemma `lem:inpAssignment` (`main.tex:484-506`, `arXiv:2501.07036`):**
   The statement at `main.tex:488` writes that for every primitive simplex $\mathbf{y}_0, \dots, \mathbf{y}_k$ of $\mathbf{T}$ and every $i \in \{1, \dots, k\}$, there are *exactly* $i$ nodes with different input values in $\mathrm{inp}(\mathbf{y}_i)$ and $\mathrm{inp}(\mathbf{y}_0)$, with $V_i \subset V_{i+1}$ and $|V_{i+1} \setminus V_i| = 1$. Whenever two coordinates of $\mathbf{y}_0$ among the first $i$ incremented indices are equal, both increments alter the same node, so $|V_i|$ can be strictly smaller than $i$ and $|V_{i+1} \setminus V_i|$ can be $0$. For instance, on the primitive simplex $\mathbf{y}_0 = (0, 0)$, $\mathbf{y}_1 = (1, 0)$, $\mathbf{y}_2 = (1, 1)$ appearing in Figure 2(a) (`main.tex:260-304`, $n = 5$, $k = 2$), the assigned inputs are $00000$, $10000$, and $20000$, giving $V_1 = V_2 = \{1\}$, $|V_2| = 1 \neq 2$, and $|V_2 \setminus V_1| = 0$. The paper's own proof (`main.tex:505`) concludes the accurate inequalities $V_i \subseteq V_{i+1}$ and $|V_{i+1} \setminus V_i| \le 1$, which suffice for Corollary `corollary:inpAssignment`, Lemma `lem:view`, and Theorem `theo:main`. We prove the counterexample to the literal exact-cardinality wording in `inpAssignment_literal_exact_card_counterexample` (for all $n \ge 1$ and $k \ge 2$) and formalize the sharp bounds together with the exact equality criterion in `diffNodes_kuhnAscVertex_subset`, `card_sdiff_diffNodes_kuhnAscVertex_le_one`, `card_diffNodes_kuhnAscVertex_le`, and `card_diffNodes_kuhnAscVertex_eq_iff`.

2. **Round-`0` convention for `H_r` and Theorem `theo:main` (`main.tex:142, 148-151, 390`):**
   We define the information-flow digraph `reachDigraph S r` uniformly for all $r \in \mathbb{N}$ (with `H_0` having arcs $(u, v) \iff u = v$, so $\gamma(H_0) = |V|$). Under this convention, Theorem `theo:main` (`round_complexity_lower_bound`) holds unconditionally for all finite process sets $V$ and all $k \in \mathbb{N}$ with `r` the least natural number satisfying $\gamma(H_r) \le k$, agreeing with the smallest positive integer whenever $|V| > k$ and matching the trivial 0-round solution when $|V| \le k$. Note also that prose at `main.tex:514, 544` writes $r$ in place of $r - 1$, whereas `main.tex:390, 529, 546` consistently use $r - 1$ rounds (captured by arbitrary $t \in \mathbb{N}$ with $\gamma(H_t) > k$ in `processAssignment`, `fullInfoView_processAssignment_eq`, and `spernerColoring`).
