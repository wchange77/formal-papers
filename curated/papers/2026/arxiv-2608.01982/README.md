# Octopus: Practical Equivalence Checking of P4 Packet Parsers

Lean 4 formalization of the automata model, relational first-order bit-vector logic, symbolic
leap-bisimulation equivalence-checking algorithm, certificate validation, store-filtered
equivalence, concrete IP/UDP/TCP packet parser, and synthetic parser families from Jort van Leenen
and Tobias Kappé, *Octopus: Practical Equivalence Checking of P4 Packet Parsers*
(`arXiv:2608.01982`, `arXiv:2608.01982v1`).

## Formalization Notes

The formalization follows Sections 2–5 of `arXiv:2608.01982v1` directly without mathematical
deviations. To make the bounded-buffer invariant $|w| < |\mathrm{op}(q)|$ uniform across all
states, terminal states (`accept` and `reject`) are given buffer capacity `1` (`bufCap = 1`), so
that $|w| < 1$ enforces an empty buffer $w = \epsilon$ and terminal transitions discard one input
bit to `reject` (with corresponding symbolic transformers `spDiscardLeft` and `spDiscardRight`).

## Source & Attribution

- **Title**: *Octopus: Practical Equivalence Checking of P4 Packet Parsers*
- **Author(s)**: Jort van Leenen, Tobias Kappé
- **Copyright**: Copyright © 2026 Jort van Leenen, Tobias Kappé (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.01982 (`arXiv:2608.01982`, `arXiv:2608.01982v1`); DOI: https://doi.org/10.1007/978-3-032-32519-8_11; In proceedings of CAV 2026 (1), pp 198-211
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, algorithms, and claims in Sections 2–5 of `arXiv:2608.01982`
(`arXiv:2608.01982v1`) are formalized and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), with zero custom axioms or external assumptions:

- **Formalized in full**:
  - Section 2 (Listing 1.3): width-indexed bit-vector store expressions
    (including big-endian slicing and concatenation), operation blocks (`extract`, field
    assignment, sequential composition), `select` transition blocks, and the concrete 128-bit
    IP/UDP/TCP packet parser with 16-bit UDP length endianness swapping.
  - Section 3: typed header stores $St$, finite configuration spaces
    $C$ with exact cardinality formulas, single-bit and multi-bit transition semantics $\delta$,
    unpointed deterministic automata $\langle C, \delta, F \rangle$, and pointed `DFA` acceptance
    across uninitialized stores. (Following standard P4 parser automaton semantics matching the
    terminal clause $\delta(\langle q, s, w \rangle, b) = \langle \mathtt{reject}, s, \epsilon \rangle$
    for $q \in \{\mathtt{accept}, \mathtt{reject}\}$, terminal states have buffer capacity $1$, i.e.
    empty buffer $w = \epsilon$, and discard one input bit to transition to $\mathtt{reject}$.)
  - Section 4 (Definition 4.1, Definition 4.2, Algorithm 1, Figure 2):
    bisimulations and language equivalence on deterministic automata; multi-bit leap bisimulations
    and their soundness and completeness via intermediate-prefix closure (`leapClosure`);
    template-guarded formulas (TGFs) over relational first-order bit-vector formulas with decidable
    satisfaction and finite-model entailment; simultaneous syntactic substitution and exactness of
    $\mathsf{Extend}$, Figure 2 strongest postconditions $\mathrm{SP}^\lessgtr$, exclusive
    `select`-branch symbolic transitions $\mathrm{ST}^\lessgtr$, and symbolic successor generation;
    certificate validation; and termination, counterexample packet extraction, worklist containment,
    soundness, and completeness of Algorithm 1 (`checkEquivalence`).
  - Section 5 (mathematical claims): refined acceptance coherence modulo
    downstream external store-filtering predicates (`checkFilteredEquivalence`), strict unfiltered
    language inclusion vs. filtered equivalence (`strictFilterParser`, `lenientFilterParser`),
    self-comparison counterexample behavior on parsers sensitive to uninitialized header fields
    (`uninitDependentParser`), the geometric tree state-count identity
    $\sum_{i=0}^d f^i = (f^{d+1} - 1) / (f - 1)$ for `parse-complex`, and cross-family equivalences
    among the parameterized `Whippersnapper` synthetic parser classes (`parseFieldParser`,
    `parseHeaderParser`, `parseComplexFanoutOneParser`).
- **Outside mathematical formalization scope**: empirical wall-clock runtime and peak memory
  benchmark tables and plots in Section 5 (Table 1, Figure 3, and the 34-program public corpus
  timings) and narrative discussions in Sections 1, 6, and 7.

## Module Overview

| Module | Paper Sections | Key Contents |
|:--- |:--- |:--- |
| `Papers/arxiv-2608.01982/AutomataModel.lean` | Sections 2–4 | `Store`, width-indexed `Expr`, `OpBlock`, `TransBlock`, `DetAutomaton`, `IsBisimulation`, `P4Parser`, finite `P4Parser.Config` and `P4Parser.card_config`, `leapLen`, `IsLeapBisimulation`, `IsFilteredLeapBisimulation`, `leapClosure`, `isBisimulation_leapClosure` |
| `Papers/arxiv-2608.01982/SymbolicLogic.lean` | Section 4 (Def. 4.2) | Relational bit-vector `Term` and `Formula`, decidable `Formula.Holds` / `Formula.Sat` / `Formula.Entails`, de Bruijn shifting and simultaneous `StateSubst` (`Formula.holds_subst_iff`), `Template`, `TGF`, `initTGF`, `denoteTGFSet`, `disjSameTemplate` |
| `Papers/arxiv-2608.01982/SymbolicTransitions.lean` | Section 4 (Fig. 2, Alg. 1) | `extendFormula` (`sat_extendFormula_iff`), Figure 2 strongest postconditions `spOpLeft` / `spOpRight` / `spOp` (`sat_spOpLeft_iff`, `sat_spOpRight_iff`), terminal `spDiscardLeft` / `spDiscardRight`, exclusive `stTransLeft` / `stTransRight`, `succTGFs` (`exists_succTGFs_models_iff`) |
| `Papers/arxiv-2608.01982/ParserExamples.lean` | Sections 2–5 | `exampleParser` (`exampleParser_op_bitSize`, `card_exampleParser_config`, `mem_accepts_exampleParser_iff`, `exampleParser_udp_swaps_length`), `refactoredExampleParser`, `uninitDependentParser`, `strictFilterParser` / `lenientFilterParser`, `parseComplexStateCount_eq_div`, `parseFieldParser` / `parseHeaderParser` / `parseComplexFanoutOneParser` |
| `Papers/arxiv-2608.01982/EquivalenceChecking.lean` | Sections 4–5 (Alg. 1) | `IsValidCertificate` (`isLeapBisimulation_denoteTGFSet_of_isValidCertificate`), Algorithm 1 (`bisimLoop`, `bisimLoopFrom`, `checkEquivalence`), lexicographic termination (`card_denoteTGFFinset_lt_insert_of_not_entails`), counterexample extraction, soundness & completeness (`checkEquivalence_equivalent_iff`), filtered equivalence (`checkFilteredEquivalence_equivalent_iff`), and end-to-end certified parser examples |
| `Papers/arxiv-2608.01982.lean` | All | Top-level paper umbrella re-exporting all five modules |
