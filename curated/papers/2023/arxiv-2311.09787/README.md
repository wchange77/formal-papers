# 3vLTL: A Tool to Generate Automata for Three-valued LTL (`arXiv:2311.09787`)

Lean 4 (`v4.36.0`) formalization of all mathematical definitions, constructions, example automata,
and theorems in Sections 2 and 3 of Francesco Belardinelli, Angelo Ferrando, and Vadim Malvone,
*3vLTL: A Tool to Generate Automata for Three-valued LTL* (`arXiv:2311.09787`, EPTCS 395 /
FMAS 2023). Every result is proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`) with zero `sorry`s, reusing `Cslib.Logic.Kleene.Value`,
`Cslib.ωSequence`, `Cslib.ωLanguage`, `Cslib.Automata.NA`, and `Cslib.Automata.ωAcceptor`.

> **Scope note:** Section 4 (`Implementation`, `main.tex:746-1140`) describes the Java/ANTLR/DOT/HOA
> software implementation and empirical timing plot (`Figure 3`), which contain no mathematical
> theorem statements. Two minor statement discrepancies in Definitions 5–6 (`main.tex:388,401` and
> `main.tex:468`) are formalized with compiling counterexample theorems and sharp repairs under
> [Formalization Notes](#formalization-notes) below.

## Source & Attribution

- **Title**: *3vLTL: A Tool to Generate Automata for Three-valued LTL*
- **Author(s)**: Francesco Belardinelli, Angelo Ferrando, Vadim Malvone
- **Copyright**: Copyright © 2023 Francesco Belardinelli, Angelo Ferrando, Vadim Malvone (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2311.09787 (`arXiv:2311.09787`); DOI: https://doi.org/10.4204/EPTCS.395.13
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2311_09787` and are re-exported by
[`Papers/arxiv_2311_09787.lean`](Papers/arxiv_2311_09787/):

- [`LTL.lean`](Papers/arxiv_2311_09787/LTL.lean): Three-valued `TransitionModel` (`def:kripke`), LTL syntax `Formula`
  (`def:LTL`), AST size / operator count / closure (`closure`), `Literal` and consistent literal
  sets, and three-valued satisfaction `evalTrace` / `TransitionModel.evalPath` / `evalLitTrace` /
  `Paths` (`3satisfaction`).
- [`GNBA.lean`](Papers/arxiv_2311_09787/GNBA.lean): `GNBA` extending `Cslib.Automata.NA` with `ωAcceptor` instance
  (Definition 4), propositional and local consistency (`IsConsistent`, `IsLocallyConsistent`,
  `IsElementary`, `ElementarySet` with computable `Fintype`, Definition 5), and the automaton
  `gnba` / `literalGNBA` (Definition 6), together with the counterexamples
  `literalConsistent_counterexample` and `literalGNBA_counterexample`.
- [`MainTheorem.lean`](Papers/arxiv_2311_09787/MainTheorem.lean): Canonical run completeness (`paths_subset_gnba_language`),
  structural-induction soundness (`mem_acceptingRun_iff_evalTrace`, `gnba_language_subset_paths`),
  language equality (`gnba_language_eq_paths`, `literalGNBA_language_eq_paths_of_atoms_univ`,
  `gnba_accepts_transitionModel_path_iff`), sharp exponential state-space bounds
  (`card_elementarySet_le_three_pow_subformulas`, `card_elementarySet_le_three_pow_size`,
  `card_elementarySet_le_three_pow_ops`), acceptance-family bound
  (`acceptSetsOf_finite_and_ncard_le`), exact exponential witness family
  (`card_elementarySet_iterNext`), and combined Theorem 1 (`theorem_main`).
- [`Example.lean`](Papers/arxiv_2311_09787/Example.lean): Full verification of Example 1 and Figure 1 (`ψ = X a`,
  `v = uu`: closure, all 9 states `B₁, …, B₉`, initial states `{B₁, B₂, B₃}`, acceptance family
  `{Q}`, all 27 transitions, and concrete accepted/rejected words), plus the unconditional
  3-state non-deterministic joint-hypothesis witness `witnessModel_nonvacuity` realizing all three
  truth values (`tt`, `ff`, `uu`) for `q₀ U q₁`.

## Statement Correspondence

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2311_09787`) |
| :--- | :--- |
| Definition 1: Transition Model (`def:kripke`, L266–280) | `TransitionModel`, `TransitionModel.IsPath`, `TransitionModel.exists_isPath` |
| Definition 2: LTL syntax (`def:LTL`, L286–297) & `R` (L304–305) | `Formula`, `Formula.release`, `Formula.size`, `Formula.numOps` |
| Definition 3: Three-valued satisfaction (`3satisfaction`, L310–331) | `evalTrace`, `TransitionModel.evalPath`, `TransitionModel.evalState`, `evalTrace_until_eq_true_iff`, `evalTrace_until_eq_false_iff` |
| Definition 4: GNBA (L335–364) | `GNBA`, `GNBA.IsAcceptingRun`, `GNBA.instOmegaAcceptor`, `GNBA.isAcceptingRun_iff_frequently` |
| Definition 5: Closure and Elementarity (`closure`/`consistent`/`locallyconsistent`, L380–432) | `Formula.subformulas`, `Formula.closure`, `IsConsistent`, `IsLocallyConsistent`, `IsElementary`, `ElementarySet`, `literalConsistent_counterexample` |
| Definition 6: Automaton `A_{ψ, v}` (`aut`, L445–502) | `startStates`, `StepRel`, `acceptSetFor`, `acceptSetsOf`, `gnba`, `literalGNBA`, `gnba_eq_literalGNBA_of_atoms_univ`, `literalGNBA_counterexample` |
| Example 1 & Figure 1 (`example`/`next`, L511–708) | `exampleFormula`, `exampleFormula_closure`, `exampleB1`–`exampleB9`, `example_card_states`, `example_all_states_eq`, `example_start_states`, `example_acceptSets`, `example_every_run_accepting`, `example_transitions_from_init`, `example_transitions_from_posNext`, `example_transitions_from_negNext`, `example_word_membership` |
| Theorem 1 (`main`, L713–730) | `gnba_language_eq_paths`, `literalGNBA_language_eq_paths_of_atoms_univ`, `gnba_accepts_transitionModel_path_iff`, `card_elementarySet_le_three_pow_subformulas`, `card_elementarySet_le_three_pow_size`, `card_elementarySet_le_three_pow_ops`, `acceptSetsOf_finite_and_ncard_le`, `card_elementarySet_iterNext`, `theorem_main` |

## Formalization Notes

1. **Transition literal guard for atoms outside `ψ` (`main.tex:468`, `main.tex:713-730`, `arXiv:2311.09787`):**
   Definition 6 defines transitions on a letter `A ⊆ Lit` via the literal condition
   "If `A ≠ B ∩ Lit`, then `π(B, A) = ∅`", where `B ⊆ cl(ψ)` and `AP` is a fixed ambient set of
   atomic propositions (`main.tex:255`). Whenever `AP` contains an atom `q` not occurring in `ψ`,
   no elementary set `B ⊆ cl(ψ)` contains `q` or `¬q`, so every consistent trace setting `q` to
   `tt` or `ff` fails `A = B ∩ Lit` at step 0 and is rejected by the literal automaton
   `literalGNBA ψ v`. This discrepancy is formally witnessed by
   `Papers.arxiv_2311_09787.literalGNBA_counterexample` (`AP = Fin 2`, `ψ = q₀`, `v = tt`,
   evaluated on a 1-state `TransitionModel`).
   - **Sharp repair:** Restricting the literal comparison to literals in the closure while
     requiring letter consistency (`ConsistentLitSet A ∧ A ∩ Literal.closureLiterals ψ = B.literals`,
     implemented in `gnba ψ v`) yields `ωAcceptor.language (gnba ψ v) = Paths ψ v` unconditionally
     for every `AP`, `ψ`, and `v` (`gnba_language_eq_paths`) without enlarging the state space `Q`
     or acceptance family `ℱ`.
   - **Exact agreement when `AP = atoms(ψ)`:** Whenever every atom in `AP` occurs in `ψ`,
     `gnba_eq_literalGNBA_of_atoms_univ` shows `gnba ψ v = literalGNBA ψ v`, so the literal
     Definition 6 automaton satisfies `ωAcceptor.language (literalGNBA ψ v) = Paths ψ v` verbatim
     (`literalGNBA_language_eq_paths_of_atoms_univ`).

2. **Scope of the double-negation consistency clause (`main.tex:388,401`, `arXiv:2311.09787`):**
   Definition 5 states propositional consistency "for all `ψ₁ ∧ ψ₂, ¬φ ∈ cl(ψ)`" followed by
   clause (iv) "`¬¬φ ∈ B` iff `φ ∈ B`". Quantifying clause (iv) literally over all `¬φ ∈ cl(ψ)`
   rather than over double negations `¬¬φ ∈ cl(ψ)` excludes elementary states such as `B₂ = {a}` in
   Example 1 (`ψ = X a`, `main.tex:521-522`), because `¬a ∈ cl(X a)` while `¬¬a ∉ cl(X a)`. This is
   formally verified by `Papers.arxiv_2311_09787.literalConsistent_counterexample`. Scoping clause
   (iv) to `¬¬φ ∈ cl(ψ)` (`IsConsistent.neg_neg_mem`) reproduces all 9 elementary states of Example 1
   and suffices for the full soundness and completeness proofs.

3. **Minor notation notes:** In Example 1 (`main.tex:523`), the text labels `B₇ = {a, ¬ X a}` and
   `B₈ = {¬a, X a}`, whereas Figure 1 (`main.tex:588-602`) transposes the subscripts `B₇` and `B₈`
   while drawing the exact same underlying sets and transitions; `Example.lean` follows the text
   numbering (`exampleB7`, `exampleB8`) and verifies all 27 transitions of Figure 1. In
   Definition 3 (`main.tex:313-316`), the universal state-quantifier clause `((M, s) ⊨³ A ψ)` is
   also formalized as `TransitionModel.evalState`.
