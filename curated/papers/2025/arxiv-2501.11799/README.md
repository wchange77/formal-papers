# `arXiv:2501.11799v1` — Normative Conflict Resolution via Argumentation and Graph Colouring

Lean 4 formalization of Johnny Joyce, *"Policy-Adaptable Methods For Resolving Normative Conflicts
Through Argumentation and Graph Colouring"* (`arXiv:2501.11799v1`), proving every mathematical
definition, example, algorithm property, proposition, counterexample, and complexity bound in
Sections 2, 4, and 5 under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`)
with zero `sorry`s and zero external axioms.

## Formalization Notes

The notes below record compiled mathematical discrepancies identified during the formalization of
Johnny Joyce, *"Policy-Adaptable Methods For Resolving Normative Conflicts Through Argumentation and
Graph Colouring"* (`arXiv:2501.11799v1`, `dissertation.tex`).

### 1. Pointwise Promotion Curtailment Claim in Section 4.4.1 (`arXiv:2501.11799v1`)

- **Source location**: `dissertation.tex`,
  Section 4.4.1, paragraph 3 (line 702):
  > *"ColourCurtailComplete outperforms ColourCurtail since it `completes' the colour class at
  > each iteration. Therefore, if a norm is admitted at an earlier iteration (due to completion) than
  > it otherwise would have been, then it will be curtailed with respect to fewer norms than
  > otherwise. Therefore, although ColourCurtail and ColourCurtailComplete both admit all norms, we
  > can see that ColourCurtailComplete admits norms in a less curtailed state."*

- **Note**:
  For vertices promoted into the first iteration (`c_1`), completion indeed eliminates all
  curtailments (`curtailedBy v = ∅`). However, for a norm `v` promoted into a later iteration
  `i ≥ 2` earlier than its initial colour `r > i`, completion at earlier iterations `j < i` can also
  promote lower-priority neighbours `w` of `v` (originally scheduled at `r' > r`) ahead of
  iteration `i`. When that happens, `v` is curtailed with respect to `w` in
  `ColourCurtailComplete` whereas `w` was curtailed with respect to `v` in `ColourCurtail`.
  Moreover, because both algorithms partition `V` into independent sets (`V'_1, ..., V'_k`) and
  curtail every conflict edge `{u, v} ∈ E(G)` at the later endpoint, the total number of
  pairwise curtailments summed across all vertices is identically equal to `#G.edgeFinset` in both
  algorithms (`sum_card_curtailedBy_colourCurtailRun_eq_card_edgeFinset` and
  `sum_card_curtailedBy_colourCurtailCompleteRun_eq_card_edgeFinset`).

- **Formal counterexample (`Papers/arxiv_2501_11799/Curtailment.lean`)**:
  `exists_promoted_vertex_more_curtailed_colourCurtailComplete` constructs an explicit `6`-vertex
  conflict graph `curtailPromoGraph : SimpleGraph (Fin 6)` with surjective proper `4`-colouring
  `curtailPromoColoring = ![0, 1, 2, 3, 2, 2]` and `lexPosteriorHeuristic (id : Fin 6 → Fin 6)`
  yielding the unique tie-free descending colour schedule `[0, 1, 2, 3]` (`4 > 2 > 1 > 0`,
  `isDescendingColourSchedule_curtailPromo_iff`) and vertex traversal `[0, 1, 2, 3, 4, 5]`:
  - Under `ColourCurtail`, norm `2` is admitted at iteration `3` (`c = 2`) with curtailment set
    `{0}` (`1` norm), because neighbour `3` is only admitted at iteration `4`.
  - Under `ColourCurtailComplete`, norm `3` is promoted into iteration `1` (`c = 0`), and norm `2`
    is then promoted from iteration `3` (`c = 2`) to iteration `2` (`c = 1`), yet its curtailment
    set becomes `{0, 3}` (`2` norms strictly exceeding `1`) and its curtailed scope shrinks
    strictly on explicit real-interval context scopes.

- **Sharp amended statements (`Papers/arxiv_2501_11799/Curtailment.lean`)**:
  - **Round-1 zero curtailment & complete extension**
    (`exists_completeExtension_subset_colourCurtailCompleteRun`,
    `curtailedBy_colourCurtailCompleteRun_eq_empty_of_mem_round_one`): every norm admitted in the
    first iteration `Ω_1 = curtailResolveCompleteFor G C c_1 order` (which extends `colourResolve`)
    is a complete extension of `G.toDigraph` admitted completely uncurtailed (`curtailedBy v = ∅`).
  - **Conditional pointwise promotion monotonicity**
    (`curtailedBy_colourCurtailCompleteRun_subset_of_no_promoted_neighbor`): if no conflicting
    neighbour `w` originally scheduled after `v` is promoted ahead of `v`'s completed colour in
    `ColourCurtailComplete`, then `curtailedBy_CCC(v) ⊆ curtailedBy_CC(v)`.
  - **Exact edge-curtailment conservation**
    (`sum_card_curtailedBy_colourCurtailCompleteRun_eq_colourCurtailRun`):
    `∑ v : V, #(curtailedBy_CCC v) = ∑ v : V, #(curtailedBy_CC v) = #G.edgeFinset`.

### 2. Formalization Notes on Terminology & Presentation Choices

These notes document standard definitional disambiguations rather than mathematical discrepancies:

- **Preferred vs. maximum-cardinality admissible extensions** (Section 2.1,
  line 252): The prose defines a preferred extension as a `⊆`-maximal admissible set (Dung 1995),
  whereas the inline display formula writes `|Ω| = max {|E| | E ⊂ A admissible}`. We formalize
  both predicates independently in `PaperLib.Combinatorics.Digraph.Argumentation` as
  `Digraph.IsPreferredExtension` (`Maximal D.IsAdmissible S`) and `Digraph.IsMaximumAdmissible`
  (`#T ≤ #S`), proving the exact equivalence on symmetric conflict graphs (`G.toDigraph`) with
  `Maximal G.IsIndepSet` and `G.IsMaximumIndepSet`, respectively, and matching Section 4.3's
  `G_6` counterexample (`not_isMaximumAdmissible_colourResolve_counterexampleGraphG6`, size `2 < 3`)
  as well as Proposition 2 (`isCompleteExtension_colourResolveComplete`,
  `isPreferredExtension_colourResolveComplete`).
- **Direction of `lex posterior`** (Section 3.1, line 337 vs. Section 4.2,
  line 450): Definition 1 counts `T_v < T_{v'}` while the prose mentions prioritising more recent
  norms and the appendix script tests `>`. `ColourResolve.lean` formalizes `lexPosteriorHeuristic`
  faithfully for any `[Preorder τ]` (`T v < T v'`) and shows every preorder/preference variant
  is an instance of `prefHeuristic` (Definition 3).
- **Exact vertex-index ordering in `DSatur` and tie-breaking**: Both `DSatur` (Algorithm 2) and
  `ColourResolve` / `ColourCurtail*` leave ties arbitrary in the source; our formalizations prove
  the main soundness theorems for *every* choice satisfying `IsDSaturChoice`, `IsMaximisingColour`,
  or `IsDescendingColourSchedule` (respectively, `bestColour`).
- **Figure 2(a) caption vs. rendered graphic** (Section 2.3,
  `colouringexample3.svg`): The text caption calls Figure 2(a) a *"valid 5-colouring"*, whereas the
  embedded 6-vertex $K_{3,3}$ graphic (`colouringexample3.svg`) uses `4` distinct colours (green, red,
  yellow, blue). `ColourResolve.lean` models the exact 6-vertex $K_{3,3}$ graph and its rendered
  `4`-colouring (`colouringExampleFour`, which is also a valid `5`-colouring under the paper's
  "at most `k` colours" definition).

## Source & Attribution

- **Title**: *Policy-Adaptable Methods For Resolving Normative Conflicts Through Argumentation and Graph Colouring*
- **Author(s)**: Johnny Joyce
- **Copyright**: Copyright © 2025 Johnny Joyce (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2501.11799 (`arXiv:2501.11799v1`); arXiv cs.AI / cs.LO / math.LO (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Foundations

- **Axiomatic basis**: All theorems in `Papers.arxiv_2501_11799` and the supporting library module
  `PaperLib.Combinatorics.Digraph.Argumentation` hold unconditionally under **standard Lean axioms**
  (`propext`, `Classical.choice`, `Quot.sound`), with zero additional axioms and zero open-conjecture
  hypotheses.
- **Canonical shared carriers**:
  - Undirected conflict graphs and proper colourings use Mathlib's `SimpleGraph V`,
    `SimpleGraph.Coloring α`, `SimpleGraph.chromaticNumber`, `SimpleGraph.IsIndepSet`,
    `SimpleGraph.IsMaximumIndepSet`, and `SimpleGraph.indepNum`.
  - Dung's abstract argumentation semantics (acceptability, `defenseSet`, admissibility, complete /
    preferred / maximum-cardinality admissible / stable / grounded extensions, Zorn and Knaster–Tarski
    existence theorems, and symmetric / `SimpleGraph.toDigraph` equivalences) are built on
    `Digraph V` (`PaperLib.Combinatorics.Digraph.KernelPerfect`) in
    `PaperLib.Combinatorics.Digraph.Argumentation`.
- **Unformalized empirical / non-mathematical parts**: Empirical Python trial averages and matplotlib
  plots in Section 5 (`\label{sectiontest1}`–`\label{sectiontest3}`, excluding the formalized
  combinatorial edge counts and `K_{16}` top-norm score theorems) and non-mathematical thesis
  front/back matter are outside the formal mathematical scope. Note also the Section 4.4.1 pointwise
  promotion discrepancy documented with a verified `Fin 6` counterexample and sharp amended theorems
  in `## Formalization Notes`.

## Section-to-Module Mapping

| Paper Section / Labels | Formalized Content | Lean Module |
|:--- |:--- |:--- |
| §2.1 | Dung argumentation semantics on `Digraph V`, fundamental lemma, Zorn & Knaster–Tarski extensions, `SimpleGraph.toDigraph` bridge | `PaperLib/Combinatorics/Digraph/Argumentation.lean` |
| §§2.2–2.3 | `andyConflictGraph` (`Fin 6`, `χ = 2`), `colouringExampleGraph` (`K_{3,3}` on `Fin 6`, `χ = 2`, `4`-/`2`-colourings, invalid `3`-assignment) | [`ColourResolve.lean`](Papers/arxiv_2501_11799/ColourResolve.lean) |
| §4.1 | `ColourResolve` (`colourResolveOn`, `colourResolve`), Proposition 1 admissibility (`isAdmissible_colourResolve`), Brélaz's `DSatur` (`dsaturColoring`, `dsaturColoringFin`) | [`ColourResolve.lean`](Papers/arxiv_2501_11799/ColourResolve.lean) |
| §§4.2, 5 (`\label{deflexpos}`–`\label{defhnum}`) | `prefHeuristic`, `lexPosteriorHeuristic`, `lexSuperiorHeuristic`, `lexSpecialisHeuristic`, `netPrefHeuristic` zero-sum laws & `K_{16}` score `15`, `maxClassHeuristic` | [`ColourResolve.lean`](Papers/arxiv_2501_11799/ColourResolve.lean) |
| §4.3 | 3-sun counterexample `counterexampleGraphG6` (`χ = 3`, rigidity of 3-colourings, `α = 3`, `4`-colouring witness), `pathGraph 3` non-completeness, `ColourResolveComplete`, Proposition 2 complete/preferred/stable extensions, order-dependence (`pathGraph 4`), simultaneous-recolouring failure | [`CompleteExtension.lean`](Papers/arxiv_2501_11799/CompleteExtension.lean) |
| §4.4 | `colourPrefLe`, `IsDescendingColourSchedule`, `curtailScope` / `curtailScopeAgainst` & `[9, 17]` vs `[12, 13]` timeline, `activeConflictGraph`, `ColourCurtail`, `ColourCurtailComplete`, Round-1 uncurtailed complete extension & conflict elimination | [`Curtailment.lean`](Papers/arxiv_2501_11799/Curtailment.lean) |
| §§4.4.1–4.5 | Inclusion hierarchy, total edge conservation `∑ #(curtailedBy v) = #G.edgeFinset`, sharp promotion monotonicity, `6`-vertex promotion counterexample, and `2 * n ^ 3` / `O(n^3)` worst-case loop complexity | [`Curtailment.lean`](Papers/arxiv_2501_11799/Curtailment.lean) |

Umbrella export: [`../arxiv-2501.11799.lean`](Papers/arxiv_2501_11799/).
