# Model-Checking Real-Time Systems: Revisiting the Alternating Automaton Route

Lean 4 (`v4.36.0`) formalization of *"Model-checking real-time systems: revisiting the alternating automaton route"* by Patricia Bouyer, B Srivathsan, and Vaishnavi Vishwanath (`arXiv:2501.17576v1`).

All definitions, examples, lemmas, propositions, and theorems from the main text and Appendices A–D are formalized in `namespace Papers.arxiv_2501_17576` and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`, `admit`, or `native_decide`. Where a literal intermediate lemma in the source preprint admits a counterexample, the formalization provides a compiling counterexample theorem alongside the sharp repaired formulation and proves all downstream headline results unconditionally (see [Formalization Notes](#formalization-notes)).

## Source & Attribution

- **Title**: *Model-checking real-time systems: revisiting the alternating automaton route*
- **Author(s)**: Patricia Bouyer, B Srivathsan, Vaishnavi Vishwanath
- **Copyright**: Copyright (c) 2025 Patricia Bouyer, B Srivathsan, Vaishnavi Vishwanath
- **Source**: https://arxiv.org/abs/2501.17576 (`arXiv:2501.17576v1`, January 2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Upstream Libraries Reused

- **Mathlib**: `Finset`, `Fintype`, `NNReal`, `Int.floor`/`Int.fract`, `Order.WellQuasiOrdered` (`WellQuasiOrdered`, `WellQuasiOrdered.prod`, `WellQuasiOrdered.pi`, `Finite.wellQuasiOrdered`), `Order.OrderIsoNat.exists_increasing_or_nonincreasing_subseq`.
- **CSLib** & **cslib-frontier**: `Cslib.Logic.PL` (`CNF`, `Clause`, `Literal`), `Cslib.Complexity` (`NPHard`, `PolyTimeReducible`, `encCNF`), `CslibFrontier.Computability.Complexity.Problems.ExactThreeSAT` (`ExactThreeSAT`, `ExactThreeSAT_npHard`), and `CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.*` (`ComputableInPolyTime`, `encList`, `encPair`, `encNat`, `encUnary`, `encBool`, `encOption`, `encIntBin`, polynomial-time combinators).

## Module Overview

- `Papers/arxiv_2501_17576.lean` — Umbrella module publicly exporting all 14 submodules below.
- `Papers/arxiv_2501_17576/Defs.lean` — Intervals, active/inactive clock valuations, positive Boolean transition formulas `Φ(Q)` and DNF conversion, 1-ATAs with deactivation (Definition 2.1, `def:1-ata`), configurations, runs, width, and Example 2.2 (`eg:run-of-A1`).
- `Papers/arxiv_2501_17576/MTL.lean` — Metric Temporal Logic syntax and timed-word semantics, pure LTL and one-sided MTL predicates, improved MTL-to-1-ATA construction (`mtlToATA` and `mtlToATALiteral`), and Lemma 3.1 (`lem:constcorr`).
- `Papers/arxiv_2501_17576/MTLWidth.lean` — Bounded-width theorem for one-sided MTL (Lemma 3.3, `lem:mtltobddcon`) and the Figure 3 one-sided witness (`fig:example-mtl-improvement`).
- `Papers/arxiv_2501_17576/DistanceGraph.lean` — Extended difference bounds `(ℤ × {<, ≤}) ∪ {∞}`, distance graphs, negative-cycle characterization (Lemma C.6, `lem:nvecycle`), and Floyd–Warshall canonicalization.
- `Papers/arxiv_2501_17576/DistanceGraphOps.lean` — Canonical variable restriction (`DistGraph.restrict`) and time elapse (`DistGraph.timeElapse`).
- `Papers/arxiv_2501_17576/ZoneGraph.lean` — Zones, zone nodes `(Z, IA)`, zone successor operator `zoneSucc`, sharp Lemma B.2 (`lem:succ-zone`), and Theorem B.3 (`thm:zonecas`).
- `Papers/arxiv_2501_17576/ZoneGraphCex.lean` — Compiling counterexample (`succZone_literal_counterexample`) to the literal equality in Lemma B.2.
- `Papers/arxiv_2501_17576/Entailment.lean` — Region equivalence (Definition C.1, `def:regeq`), configuration/zone-node entailment (Definition 5.1, `def:entailment-relation`), `RegionSim`, Lemmas C.3–C.5 (`lem:configb`, `lem:coninvsim`, `lem:zoneent`), literal counterexamples for C.3 and C.4, and Example 5.2 (`eg:z2z3`).
- `Papers/arxiv_2501_17576/TwoCyc.lean` — Valuation-level region equivalence, region distance graphs `G_r`, sharp Lemma C.7 (`lem:2cyc`) with literal counterexample, and quadratic union-of-zones decomposition of `N_r`.
- `Papers/arxiv_2501_17576/EntailmentAlgo.lean` — Location-preserving injections, valuation-level entailment `ValNodeEntails`, sharp Lemma 5.3 (`lem:entalgo`), separation bridge `nodeEntails_iff_valNodeEntails_of_separated`, and literal counterexample to Lemma 5.3.
- `Papers/arxiv_2501_17576/Monotone3SAT.lean` — Monotone 3-SAT language and polynomial-time NP-hardness reduction from `Cslib.Complexity.ExactThreeSAT_npHard`.
- `Papers/arxiv_2501_17576/ComplexityGadget.lean` — Finite zone-node specifications, binary encoding `encZoneNonEntailmentInstance`, `OneATAZoneNonEntailment`, `Z_φ`/`Z'_φ` gadgets, and polynomial-time computability of `monotone3SATToZones`.
- `Papers/arxiv_2501_17576/Complexity.lean` — Lemmas C.8–C.12 (`lem:assignval`, `lem:oneclause`, `lem:zfalcl`, `lem:z'assign`, and final equivalence) and Theorem 5.4 (`oneATAZoneNonEntailment_npHard`).
- `Papers/arxiv_2501_17576/BoundedWidth.lean` — Higman's lemma, WQO of configuration entailment and bounded-width zone entailment `⊑^b_M`, termination of bounded-width reachability, and Appendix D compound timed-automaton × 1-ATA model checking (`sec:zg-mc`).

## Formalization Mapping

| Source item (`arXiv:2501.17576v1`, `main.tex`) | Lean declaration(s) (`Papers.arxiv_2501_17576.*`) |
| :--- | :--- |
| §2, Def. 2.1 (`def:1-ata`, L143–240): 1-ATA with deactivation, runs, width | `Interval`, `ClockVal`, `Formula`, `OneATA`, `Config`, `OneATA.Step`, `OneATA.Run`, `OneATA.Lang`, `Config.width`, `OneATA.HasWidth` |
| §2, Ex. 2.2 (`eg:run-of-A1`, L241–255): run of `A₁` | `exampleA1`, `exampleA1_accepts_eg`, `exampleA1_rejects_unit` |
| §3, App. A (L257–304, L1323–1406): MTL & improved 1-ATA translation | `MTLFormula`, `MTLFormula.isPureLTL`, `MTLFormula.IsOneSided`, `MTLFormula.Lang`, `mtlToATA`, `mtlToATALiteral` |
| §3, Lem. 3.1 (`lem:constcorr`, L305–320): language equivalence `L(A_φ) = L(φ)` | `mtlToATA_lang_eq`, `mtlToATALiteral_lang_eq` |
| §3, Lem. 3.3 (`lem:mtltobddcon`, L333–399): bounded width for one-sided MTL & Fig. 3 | `mtlToATA_hasWidth_of_isOneSided`, `mtlToATALiteral_hasWidth_of_isOneSided`, `exists_width_mtlToATA_of_isOneSided`, `fig3Formula_isOneSided_and_width_one`, `fig3Formula_accepts_witness` |
| §4, App. B, Ex. B.1 (`eg:config-zones`, L401–724, L1407–1426): zone graph & nodes | `Zone`, `ZoneNode`, `ZoneNode.semantics`, `ZoneNode.init`, `zoneSucc`, `ZoneGraph.Step`, `ZoneGraph.Reachable` |
| App. B, Lem. B.2 (`lem:succ-zone`, L1427–1458): zone successor characterization | `succZone_complete`, `succZone_sound_subset`, `succZone_exact_of_consistent`, `succZone_literal_counterexample` |
| App. B, Thm. B.3 (`thm:zonecas`, L1459–1464): zone-graph soundness & completeness | `zoneGraph_sound_and_complete` |
| §5, App. C, Def. C.1 (`def:regeq`, L1470–1486): `M`-region equivalence | `ClockRegionEquiv`, `ClockFractOrderEq`, `RegionEquiv` |
| §5, Def. 5.1 (`def:entailment-relation`, L765–786): `⊑_M` on configs & zone nodes | `ConfigEntails`, `NodeEntails`, `RegionSim` |
| §5, Ex. 5.2 (`eg:z2z3`, L840–847): zone entailment example | `exampleZ1`, `exampleZ2`, `example_z2z3_entails` |
| App. C, Lem. C.3 (`lem:configb`, L1504–1558): timed & discrete step preservation | `regionEquiv_timed_step`, `regionSim_step`, `configb_literal_counterexample` |
| App. C, Lem. C.4 (`lem:coninvsim`, L1559–1581): simulation & acceptance preservation | `regionSim_acceptsFrom`, `coninvsim_literal_counterexample` |
| App. C, Lem. C.5 (`lem:zoneent`, L1582–1587): entailment preserves reachability | `zoneent_reaches_accepting` |
| App. C, Lem. C.6 (`lem:nvecycle`, L1619–1624): negative cycle iff empty semantics | `DistGraph.hasNegCycle_iff_semantics_empty`, `DistGraph.canonicalize_semantics` |
| App. C, Lem. C.7 (`lem:2cyc`, L1625–1645): two-cycle condition & zone union `N_r` | `regionDistGraph`, `twoCyc_iff`, `twoCyc_literal_counterexample`, `nonEntailedSet_eq_iUnion_zones` |
| §5, Lem. 5.3 (`lem:entalgo`, L916–923, L1646–1676): entailment via `⋂_r N_r` | `LocPresInj`, `ValNodeEntails`, `NonEntailedForInj`, `entalgo_val_iff`, `nodeEntails_iff_valNodeEntails_of_separated`, `entalgo_set_iff_of_separated`, `entalgo_literal_counterexample` |
| §5, App. C (L966–979, L1677–1739): Monotone 3-SAT & gadget reduction | `MonotoneThreeSAT`, `monotoneThreeSAT_npHard`, `OneATAZoneNonEntailment`, `monotone3SATToZones`, `computableInPolyTime_monotone3SATToZones` |
| App. C, Lem. C.8 (`lem:assignval`, L1740–1746): well-defined assignment `α_{v'}` | `assignOfVal`, `assignval_wellDefined` |
| App. C, Lem. C.9 (`lem:oneclause`, L1747–1763): clause containment in `r(Z_φ)` | `oneclause_contains_clause` |
| App. C, Lem. C.10 (`lem:zfalcl`, L1764–1776): entailment iff `α_{v'}` falsifies a clause | `zfalcl_iff` |
| App. C, Lem. C.11 (`lem:z'assign`, L1777–1790): realizing valuation `v'_α ∈ ⟦Z'_φ⟧` | `valOfAssign`, `z'assign_exists` |
| App. C, Lem. C.12 (L1791–1797) & §5, Thm. 5.4 (L962–964): NP-hardness | `monotone3SAT_iff_nonEntails`, `mem_OneATAZoneNonEntailment_monotone3SATToZones_iff`, `polyTimeReducible_MonotoneThreeSAT_OneATAZoneNonEntailment`, `oneATAZoneNonEntailment_npHard` |
| §5 (L802–815, L925–955): WQO of `⊑_M`, bounded entailment `⊑^b_M`, termination | `wellQuasiOrdered_sublistForall`, `wellQuasiOrdered_configEntails`, `wellQuasiOrdered_zoneNode_prod`, `BoundedNodeEntails`, `boundedNodeEntails_reaches_accepting`, `wellQuasiOrdered_boundedNodeEntails`, `boundedWidth_termination` |
| App. D, `sec:zg-mc` (L1798–1860): compound timed automaton × 1-ATA model checking | `TimedAutomaton`, `CompoundConfig`, `CompoundStep`, `CompoundAcceptsFrom`, `CompoundConfigEntails`, `CompoundRegionSim`, `compoundRegionSim_acceptsFrom`, `compoundConfigEntails_acceptsFrom`, `CompoundZoneNode`, `CompoundNodeEntails`, `compoundNodeEntails_preserves_accepting`, `wellQuasiOrdered_compoundConfigEntails`, `CompoundBoundedNodeEntails`, `wellQuasiOrdered_compoundBoundedNodeEntails` |

## Formalization Notes

During formalization of `arXiv:2501.17576v1` (`main.tex`), we noted one minor specification discrepancy in Appendix A (Note 1 below, where both the literal and deactivated variants satisfy Lemmas 3.1 and 3.3) and five literal intermediate lemmas that admitted edge-case counterexamples when checked mechanically against all stated hypotheses (Lemmas B.2, C.3, C.4, C.7, and 5.3; Notes 2–5 below). In every case, the intended paper-level conclusions hold unconditionally; we record both the compiling counterexample theorems and the sharp repaired statements below.

1. **Appendix A next-operator transition rule (`main.tex:1346` vs. `main.tex:297-302, 1400`)**:
   In the Appendix A definition of the modified MTL-to-1-ATA translation (`main.tex:1346`), the clause for `δ(X_I φ₁, a)` writes `x.(X_I φ₁)^r` (an unconditional clock reset), omitting the clock deactivation `x̄.(X_I φ₁)^r` for pure-LTL formulas `X_{[0,∞)} φ₁` that is assumed in Section 3 (`main.tex:297-302`) and in the bounded-width proof (`main.tex:1400`). Both variants — `mtlToATA` (which deactivates the clock on pure-LTL `X_{[0,∞)} φ₁`) and `mtlToATALiteral` (which follows `main.tex:1346` literally) — are formalized and proved unconditionally to satisfy both Lemma 3.1 (`Papers.arxiv_2501_17576.mtlToATA_lang_eq`, `Papers.arxiv_2501_17576.mtlToATALiteral_lang_eq`) and Lemma 3.3 (`Papers.arxiv_2501_17576.mtlToATA_hasWidth_of_isOneSided` with width bound `widthBound φ`, and `Papers.arxiv_2501_17576.mtlToATALiteral_hasWidth_of_isOneSided` with width bound `widthBound φ + |cl(φ)|`).

2. **Lemma B.2 (`lem:succ-zone`, `main.tex:1427-1434`)**:
   Lemma B.2 states that `⟦(Z', IA')⟧ = { γ' | ∃ γ ∈ ⟦(Z, IA)⟧, γ →_{d, a} γ' }` for a single per-variable target choice `t`. When two distinct variables `u, u'` of `Z` share the same control location `q` and take equal values in a valuation `v ∈ ⟦Z⟧`, they represent a single state `(q, v(u))` of the configuration `γ = configOf(v)` (which is a set), whereas `zoneSucc` may assign two distinct disjuncts `t(u) ≠ t(u')` to `u` and `u'`, producing a valuation in `⟦(Z', IA')⟧` that is not a genuine single-disjunct transition of `γ`.
   - **Counterexample**: `Papers.arxiv_2501_17576.succZone_literal_counterexample` (`ZoneGraphCex.lean`) exhibits a 1-ATA `succZoneCexATA`, a zone node `(Z, ∅)` with two variables at the same location, and a valid choice `t` where `zoneSucc` strictly over-approximates the true successors.
   - **Sharp repair and downstream completeness**: `Papers.arxiv_2501_17576.succZone_complete` proves the forward inclusion unconditionally; `Papers.arxiv_2501_17576.succZone_sound_subset` proves that every configuration in `⟦zoneSucc⟧` is a superset (up to merging duplicated same-location states) of a reachable configuration — which suffices for 1-ATA emptiness because acceptance is downward-closed — and `Papers.arxiv_2501_17576.succZone_exact_of_consistent` establishes exact equality when the choice `t` agrees on equal-value same-location variables. Theorem B.3 (`Papers.arxiv_2501_17576.zoneGraph_sound_and_complete`) then holds unconditionally as stated.

3. **Lemmas C.3 and C.4 (`lem:configb`, `main.tex:1504-1512`; `lem:coninvsim`, `main.tex:1559-1567`) and Lemma C.5 (`lem:zoneent`, `main.tex:1582-1587`)**:
   - Lemma C.3 claims that if `γ₁ ∼_M γ₂` and `γ₁ →_{t, a} γ'₁`, then there exists `t'` and `γ'₂` with `γ₂ →_{t', a} γ'₂` and `γ'₁ ∼_M γ'₂`. When two active states `(q₁, x₁)` and `(q₂, x₂)` have distinct values above `M` (`M < x₁ < x₂`) in `γ₂` but equal values (`M < y₁ = y₂`) in `γ₁`, a transition sending both `q₁` and `q₂` to the same location `q₃` without reset merges them into one state `(q₃, y₁)` in `γ'₁` while keeping two distinct states `(q₃, x₁)` and `(q₃, x₂)` in `γ'₂`, breaking bijective `RegionEquiv` (and similarly breaking `ConfigEntails` in Lemma C.4).
   - **Counterexamples**: `Papers.arxiv_2501_17576.configb_literal_counterexample` and `Papers.arxiv_2501_17576.coninvsim_literal_counterexample` (`Entailment.lean`) construct explicit 3-location witnesses over `M = 1`.
   - **Sharp repair and Lemma C.5**: Timed delay preservation holds literally (`Papers.arxiv_2501_17576.regionEquiv_timed_step`). Replacing the bijection in `ConfigEntails` by a location- and region-preserving map `RegionSim M γ₁ γ₂` (which `ConfigEntails M γ₁ γ₂` implies via `ConfigEntails.toRegionSim`) yields exact step and acceptance preservation (`Papers.arxiv_2501_17576.regionSim_step`, `Papers.arxiv_2501_17576.regionSim_acceptsFrom`), from which Lemma C.5 (`Papers.arxiv_2501_17576.zoneent_reaches_accepting`) follows unconditionally. (In the statement of Lemma C.5 at `main.tex:1584-1585`, the text prints `IA` where `IA'` is meant for the accepting configuration `γ'_a`; `zoneent_reaches_accepting` handles the intended direction `N.inactive ⊆ N'.inactive` directly.)

4. **Lemma C.7 (`lem:2cyc`, `main.tex:1625-1631`)**:
   In the bounded branch `v'(y') ≤ M` of Lemma C.7 (`main.tex:1629`), the pairwise criterion is written using the weak integer difference `(⌈v'(y)⌉ - ⌊v'(y')⌋, ≤)` added to `G.weight y y'`. When `v'(y)` and `v'(y')` lie in the same unit interval with `fract(v'(y)) < fract(v'(y'))` (so `y' - y > 0` across the region of `v'`), `⌈v'(y)⌉ - ⌊v'(y')⌋ = 1` over-approximates the exact region constraint `y - y' < 0`, so `(1, ≤) + (0, ≤) ≥ 0` misses the negative cycle in `G ∩ G_{reg(v')}`.
   - **Counterexample**: `Papers.arxiv_2501_17576.twoCyc_literal_counterexample` (`TwoCyc.lean`) exhibits `V = Fin 2`, `M = 2`, the canonical non-empty distance graph `G` representing `{0 ≤ y' ≤ y}`, and `v' = (1/5, 4/5)` where `G ∩ G_{reg(v')}` has a negative cycle yet `literalTwoCycCond 2 G v' y y'` is false for every pair `y, y'`.
   - **Sharp repair**: Replacing the bounded branch with `¬ (G.weight y y').Sat (v'(y') - v'(y))` (`twoCycCond`) yields the exact equivalence `Papers.arxiv_2501_17576.twoCyc_iff` and the finite quadratic union-of-zones decomposition `Papers.arxiv_2501_17576.nonEntailedSet_eq_iUnion_zones` (`TwoCyc.lean`).

5. **Lemma 5.3 (`lem:entalgo`, `main.tex:916-923, 1646-1674`)**:
   Lemma 5.3 states that `(Z, IA) ⊑_M (Z', IA')` iff `IA ⊆ IA'` and `⋂_r N_r = ∅`, where `r` ranges over location-preserving injections `Var(Z) ↪ Var(Z')`. Because configurations in `⟦(Z, IA)⟧` are finite *sets* of states, two distinct variables at the same location collapse to a single state whenever they take equal values in a valuation, so both directions of the equivalence fail in general without variable separation at shared locations.
   - **Counterexample**: `Papers.arxiv_2501_17576.entalgo_literal_counterexample` (`EntailmentAlgo.lean`) disproves both directions for `M = 1`: (i) `N₁ = ({x₁ = x₂ = 0}, ∅)` and `N'₁ = ({x₁ = 0}, ∅)` satisfy `NodeEntails 1 N₁ N'₁` while `LocPresInj` is empty and `⋂_r N_r` is nonempty; (ii) `N₂ = ({x₁ = 2, x₂ = 3}, ∅)` and `N'₂ = ({x₁ = 2, x₂ = 2}, ∅)` fail `NodeEntails 1 N₂ N'₂` while `N₂.inactive ⊆ N'₂.inactive` and `⋂_r N_r = ∅`.
   - **Sharp repair and downstream NP-hardness**: The intersection `⋂_r N_r = ∅` characterizes valuation-level entailment `ValNodeEntails M N N'` unconditionally (`Papers.arxiv_2501_17576.entalgo_val_iff`), and coincides identically with set-based `NodeEntails M N N'` whenever `Z` and `Z'` separate same-location variables (`Zone.SeparatesSameLoc`, proved in `Papers.arxiv_2501_17576.nodeEntails_iff_valNodeEntails_of_separated` and `Papers.arxiv_2501_17576.entalgo_set_iff_of_separated`). Because both NP-hardness gadgets `Z_φ` and `Z'_φ` satisfy `SeparatesSameLoc`, Theorem 5.4 (`Papers.arxiv_2501_17576.oneATAZoneNonEntailment_npHard`) holds unconditionally for the literal set-based `NodeEntails`. (In the proof of Lemma C.9 `lem:oneclause`, `main.tex:1755`, the intermediate claim that a single pair `0 ≤ y - x ≤ 2` forces `j' = j` does not hold in isolation — e.g. `x_{b,0} = 14b+2, y_{b,1} = 14b+3` — but the full 6-variable chain `x₁, y₁, x₂, y₂, x₃, y₃` forces `b₁ = b'₁ = b₂ = b'₂ = b₃ = b'₃` and `j₁ = j'₁ = 0, j₂ = j'₂ = 1, j₃ = j'₃ = 2`, so Lemma C.9 itself holds unconditionally as stated.)
