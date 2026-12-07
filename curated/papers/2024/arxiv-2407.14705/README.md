# Reactive graphs in action (extended version) (`arXiv:2407.14705`)

Lean 4 formalization of the mathematical definitions, operational semantics, behavioural and
structural properties, intrusive products, and concrete reactive-graph case studies from
*Reactive graphs in action (extended version)* (`arXiv:2407.14705`), verified unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) on top of `Cslib.LTS` and
`Cslib.LTS.Bisimilarity`.

## Source & Attribution

- **Title**: *Reactive graphs in action (extended version)*
- **Author(s)**: David Tinoco, Alexandre Madeira, Manuel A. Martins, José Proença
- **Copyright**: Copyright © 2024 David Tinoco, Alexandre Madeira, Manuel A. Martins, José Proença (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.14705 (`arXiv:2407.14705`); DOI: https://doi.org/10.1007/978-3-031-71261-6_6
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

All formal mathematical definitions, operational rules, behavioural properties, and concrete models
in Sections 1–2 and Appendix A of `main.tex` (`arXiv:2407.14705`) are
formalized in Lean 4 under `namespace Papers.arxiv_2407_14705` and proved unconditionally under
standard Lean axioms. Section 3 (`sec:tool`) describes the Scala/JavaScript/Mermaid/CAOS web
interface of MARGe and its UI widgets; its mathematical analyses (LTS generation, state/edge counts,
strong bisimulation, deadlocks, contradictory effects, and products) are covered by the formalized
definitions and theorems below.

## Modules

- [`Papers/arxiv_2407_14705.lean`](Papers/arxiv_2407_14705/) — Umbrella module re-exporting all
  four components.
- [`Papers/arxiv_2407_14705/Defs.lean`](Papers/arxiv_2407_14705/Defs.lean) — Multi-action reactive graphs (`ReactiveGraph`,
  `def:Mar`, `main.tex:624-638`), hyperedge traversal and activation/deactivation (`fromEdges`,
  `TriggeredFrom`, `fromStar`, `on`, `off`, `main.tex:660-685`), operational semantics (`Config`,
  `updateActive`, `Step`, `toLTS : Cslib.LTS`, `def:sem`, `main.tex:697-716`), fixed-point,
  finite-uniqueness, and `Relation.TransGen` characterizations of `from*`, deactivation-precedence
  and commutation characterization (`updateActive_comm_iff_not_contradictory`), the five
  properties (`IsDeadlock`/`HasDeadlock`, `IsReachableState`/`IsUnreachableState`,
  `BehaviourallyEquiv`/`BehaviourallyEquivGraphs`,
  `HasContradictoryEffectAt`/`HasReachableContradictoryEffect`,
  `IsReachableEdge`/`IsUnreachableEdge`, `main.tex:715-747`), and a concrete multi-hop
  contradictory-effect witness (`exists_multiHop_contradictory_effect`).
- [`Papers/arxiv_2407_14705/Products.lean`](Papers/arxiv_2407_14705/Products.lean) — Intrusive edge specifications
  (`IntrusiveEdges`, `main.tex:756-757`), cross-machine and synchronous updates (`crossUpdate₁`,
  `crossUpdate₂`, `syncUpdate₁`, `syncUpdate₂`), asynchronous (`asyncProductLTS`, `main.tex:838-857`)
  and synchronous (`syncProductLTS`, `main.tex:859-880`) intrusive product LTSs, empty-intrusion
  reduction, swap symmetry up to strong bisimilarity, empty-intrusion bisimilarity congruence, a
  non-empty-intrusion synchronous step witness (`syncProductLTS_nonempty_intrusive_step`), and
  formal analysis of the synchronous-product intrusive indices (`literalSyncActive₁`).
- [`Papers/arxiv_2407_14705/VendingMachine.lean`](Papers/arxiv_2407_14705/VendingMachine.lean) — Formalization of the
  vending machine `VM` (`vmGraph`, `fig:vd1`, `main.tex:483-555, 641-650`), verification of
  `off(e₁, E) = {e₁, e₂}` (`vmGraph_off_buyChoco_univ`, `main.tex:691-694`), exact 7-state /
  6-transition characterization and strong bisimilarity with Figure 2 (`vmExpectedLTS`,
  `vmGraph_bisimilar_expected`, `vmGraph_reachable_card`, `vmGraph_reachable_transitions_card`,
  `fig:vd2`, `main.tex:554-599, 710`), deadlock/reachability/conflict analysis of `VM`, the
  intrusive product `Usr //_{∅, Γ^⊖} VM` (`usrGraph_no_deadlock`, `usrVm_has_deadlock`,
  `fig:VM_U`, `main.tex:768-835`), and exponential LTS state-space blowup
  (`expBlowupGraph_reachable_card`, `main.tex:553`).
- [`Papers/arxiv_2407_14705/FeatureTransitionSystem.lean`](Papers/arxiv_2407_14705/FeatureTransitionSystem.lean) —
  Appendix A Feature Transition System (`ftsGraph`, `fig: FM tikz`, `main.tex:980-1060`), proving
  exact source counts (7 states, 14 ground edges, 8 hyperedges), exact encoded LTS counts (51
  reachable states and 101 transitions, `ftsGraph_reachable_card`,
  `ftsGraph_reachable_transitions_card`, `ftsGraph_expansion_ratios`, `main.tex:554, 1044`),
  absence of deadlocks (`ftsGraph_no_deadlock`), absence of contradictory effects
  (`ftsGraph_no_contradictory_effects`, `main.tex:1045-1046`), and full reachability of all 7
  states and 22 edges.

## Upstream Reuse

The formalization builds directly on canonical `Cslib` labelled transition system carriers:

- `Cslib.LTS`, `Cslib.LTS.UnlabelledTr`, `Cslib.LTS.IsTerminal`, `Cslib.LTS.MTr`,
  `Cslib.LTS.CanReach`, `Cslib.LTS.TrInv`, `Cslib.LTS.mtrInv_of_trInv`
  (`Cslib.Foundations.Semantics.LTS.Basic`)
- `Cslib.LTS.IsBisimulation`, `Cslib.LTS.Bisimilarity`, `Cslib.LTS.HomBisimilarity`,
  `Cslib.LTS.HomBisimilarity.eqv`, `Cslib.LTS.Bisimilarity.symm`, `Cslib.LTS.Bisimilarity.trans`,
  `Cslib.LTS.IsBisimulation.traceEq` (`Cslib.Foundations.Semantics.LTS.Bisimulation`)
- `Cslib.LTS.HomTraceEq` (`Cslib.Foundations.Semantics.LTS.TraceEq`)

## Formalization Notes

1. **Synchronous intrusive product index clarification (`main.tex:867-874`, `arXiv:2407.14705`).**
   In the displayed synchronous-product rule (`main.tex:860-880`), the active-edge updates are
   printed as
   `α₁' = (α₁ ∪ on(e₁, α₁) ∪ Γ^⊕(e₁)) \ (off(e₁, α₁) ∪ Γ^⊖(e₁))` and
   `α₂' = (α₂ ∪ on(e₂, α₂) ∪ Γ^⊕(e₂)) \ (off(e₂, α₂) ∪ Γ^⊖(e₂))`.
   Because `Γ^⊕, Γ^⊖ ⊆ (E₁ × E₂) ∪ (E₂ × E₁)` with `e₁ ∈ E₁` and `e₂ ∈ E₂`, the relational images
   `Γ^⊕(e₁), Γ^⊖(e₁)` lie in `E₂` rather than `E₁`. Under the literal disjoint-union formula
   (`Papers.arxiv_2407_14705.literalSyncActive₁`), any activating intrusive edge
   `(e₁, e₂) ∈ Γ^⊕ \ Γ^⊖` causes `α₁'` to contain `Sum.inr e₂ ∉ E₁`
   (`literalSyncActive₁_escapes_left`), and any deactivating intrusive edge `(e₂, e₁') ∈ Γ^⊖`
   targeting `M₁` has no effect on `α₁'` (`literalSyncActive₁_misses_cross_deactivation`), as
   witnessed on a concrete two-state reactive-graph pair in
   `Papers.arxiv_2407_14705.literalSyncActive₁_concrete_counterexample`. In `syncUpdate₁`,
   `syncUpdate₂`, and `syncProductLTS`, the cross-machine intrusive terms `Γ^⊕(e₂), Γ^⊖(e₂)` are
   applied to `α₁` and `Γ^⊕(e₁), Γ^⊖(e₁)` to `α₂`, matching the stated cross-machine interference
   semantics (`main.tex:753-754`) and preserving `α₁' ⊆ E₁`, `α₂' ⊆ E₂`
   (`intrusiveImage_syncUpdate₁`, `intrusiveImage_syncUpdate₂`).

2. **Inductive least fixed point for `from*` on arbitrary edge sets (`main.tex:665-669`, `arXiv:2407.14705`).**
   Definition 1 does not restrict the edge set `E` to be finite, so naive recursion on `α \ {e}`
   in Definition 2 (`main.tex:665-669`) is formalized inductively as `ReactiveGraph.TriggeredFrom`
   / `ReactiveGraph.fromStar`. `ReactiveGraph.fromStar_eq` proves that `fromStar` satisfies the
   exact recursive unfolding equation for all (finite or infinite) `α`, while
   `ReactiveGraph.fromStar_unique_of_finite` proves it is the unique solution on every finite
   active edge set `α`.

3. **Arrow orientation of `Get product` in `Usr` (`main.tex:771` vs. `fig:VM_U`, `main.tex:824-825`).**
   Figure 3 (`fig:VM_U`, `main.tex:824-825`) draws `Coin` from `User` to `Select` and `Get product`
   from `Select` back to `User` (matching the two-step cycles in `VM`), whereas the inline tuple on
   `main.tex:771` prints `⟨User, Get product, Select⟩`. `usrGraph` follows the cyclic diagram of
   Figure 3 (`main.tex:824-825`), in which `Usr` alone is deadlock-free (`usrGraph_no_deadlock`)
   while the intrusive deactivation of `Get product` by `0.5€` induces a reachable deadlock in
   `Usr //_{∅, Γ^⊖} VM` (`usrVm_has_deadlock`).
