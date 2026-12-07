# On the Expressive Power of the Normal Form for Branching-Time Temporal Logics

Lean 4 (`v4.36.0`) formalization of Alexander Bolotov,
*"On the Expressive Power of the Normal Form for Branching-Time Temporal Logics"*
(`arXiv:2204.06736`, DOI: `10.4204/EPTCS.358.19`).

All definitions, theorems (Theorems 1–3), the Section 7 worked example, non-degenerate joint
witnesses, and formalization-note counterexamples are proved unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) in `namespace Papers.arxiv_2204_06736`.

## Source & Attribution

- **Title**: *On the Expressive Power of the Normal Form for Branching-Time Temporal Logics*
- **Author(s)**: Alexander Bolotov
- **Copyright**: Copyright © 2022 Alexander Bolotov (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2204.06736 (`arXiv:2204.06736`); DOI: https://doi.org/10.4204/EPTCS.358.19
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

The paper proves that the Branching Normal Form (BNF) used in clausal temporal resolution for
CTL-type logics has the same expressive power (at the level of satisfiability / non-emptiness) as
nondeterministic Büchi tree automata on infinite trees.

| Module | Paper Section | Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2204_06736.Trees` | Section 2 | Rooted trees, paths/fullpaths, prefix/suffix/fusion/limit closure, branching degrees, `ω`-trees, ordered `BranchingTree D` |
| `Papers.arxiv_2204_06736.BNF` | Section 3 | BNF clause syntax, CTL/BNF formulas, indexed tree-like models, fixpoint characterizations, tree unwinding, finite active-index reduction |
| `Papers.arxiv_2204_06736.BuchiAutomata` | Section 4 | Nondeterministic Büchi tree automata, runs, accepting runs (`Cslib.ωSequence.infOcc`), frequency characterization |
| `Papers.arxiv_2204_06736.BuchiToBNF` | Section 5 | Characteristic BNF encoding, **Theorem 1**, and counterexamples for literal Section 5 clauses |
| `Papers.arxiv_2204_06736.TableauDefs` | Section 6 | Augmentation `C_Aug`, generalized Fischer–Ladner closure `GFL`, Hintikka states, pseudo-fulfillment, greatest-fixed-point reduced tableau |
| `Papers.arxiv_2204_06736.Tableau` | Section 6 | **Theorem 2** (soundness + Emerson–Halpern round-robin model extraction) and Definition 11 counterexample |
| `Papers.arxiv_2204_06736.BNFToBuchi` | Sections 6–7 | Reduced-tableau Büchi tree automaton, **Theorem 3**, Section 7 example, and joint non-vacuity witnesses |

Upstream reuse: `Cslib.ωSequence`, `Cslib.ωSequence.infOcc`,
`Cslib.ωSequence.frequently_in_finite_type`, `Mathlib.SetTheory.Descriptive.Tree`
(`Descriptive.tree ℕ`), and `Mathlib.Order.FixedPoints` (`OrderHom.gfp`).

## Source-to-Lean Mapping

| Paper Item (`main.tex`) | Lean Declaration(s) (`Papers.arxiv_2204_06736.*`) |
| :--- | :--- |
| Definition 1 (`def:tree,fullpaths-intro1`, `main.tex:203-212`) | `RootedTree`, `RootedTree.IsPath`, `RootedTree.IsFullpath`, `RootedTree.paths`, `RootedTree.fullpaths`, `RootedTree.IsConnected` |
| Definition 2 (`def:prefix-suffix`, `main.tex:221-233`) | `RootedTree.pathPrefix`, `RootedTree.pathSuffix`, `RootedTree.suffix_closure`, `RootedTree.fusion_closure`, `RootedTree.limit_closure` |
| Definition 3 (`Labelled Tree`, `main.tex:260-264`) | `LabelledTree` |
| Definition 4 (`def:branching-degree-of-state`, `main.tex:266-281`) | `RootedTree.HasBranchingDegree`, `RootedTree.HasBranchingFactor` |
| Definition 5 (`omega-tree-def`, `main.tex:291-304`) | `OmegaTree`, `BranchingTree`, `BranchingTree.toOmegaTree` |
| Definition 6 (`def:snfctl`, `main.tex:359-367`) | `Literal`, `BNFClause`, `Formula`, `bnfFormula` |
| Definition 7 (Satisfiability & Validity, `main.tex:495-504`) | `IndexedModel`, `IndexedModel.Sat`, `IndexedModel.SatisfiesBNF`, `Satisfiable`, `Valid` |
| Definition 8 (`buchi-automaton-def`, `main.tex:548-570`) | `BuchiTreeAutomaton`, `BuchiTreeAutomaton.IsRun`, `BuchiTreeAutomaton.IsAcceptingRun`, `BuchiTreeAutomaton.Accepts`, `BuchiTreeAutomaton.HasAcceptingRun` |
| **Theorem 1** (`theorem-snfctl-satisfiable-iff-accepting-run`, `main.tex:754-762`) | `characteristicBNF`, `buchi_hasAcceptingRun_iff_characteristicBNF_satisfiable` |
| Definition 9 (`def-tres-augmentation`, `main.tex:818-861`) | `Eventuality`, `AugProp`, `augmentClause`, `augment`, `satisfiable_augment_iff` |
| Definition 10 (`ctl-fl-closure`, `main.tex:935-959`) | `subformulasList`, `gflList`, `gfl`, `mem_gfl_self`, `gfl_subformula`, `gfl_ag`, `gfl_ef`, `gfl_af`, `gfl_neg`, `gfl_least` |
| Definition 11 (`ctl-pseudo-fulfilment-of-eventualities`, `main.tex:1019-1037`) | `TableauNode`, `TableauEdge`, `IsAFPseudoFulfilled`, `IsEFPseudoFulfilled`, `reducedTableau`, `bnfReducedTableau` |
| **Theorem 2** (`emerson-tableau-decidability`, `main.tex:1051-1054`) | `emerson_tableau_decidability` |
| **Theorem 3** (`theorem-corectness-snf-to-buchi-automaton`, `main.tex:1072-1080`) | `tableauBuchiAutomaton`, `bnf_satisfiable_iff_tableauBuchi_hasAcceptingRun` |
| Section 7 Example (`example`, `main.tex:1094-1193`) | `section7Automaton`, `section7Automaton_accepts_allR`, `section7Automaton_rejects_allP`, `section7Automaton_hasAcceptingRun`, `section7Automaton_characteristicBNF_satisfiable` |
| Joint non-vacuity & sharpness witnesses | `BranchingTree.binaryTree_witness`, `multiArityAutomaton_witness`, `sampleSatisfiableBNF_witness`, `sampleUnsatisfiableBNF_witness` |

## Formalization Notes

During formalization of `arXiv:2204.06736`, we observed and documented four points in the
draft clause and tableau definitions of `main.tex` (with items 1–3 each accompanied by a
compiling counterexample theorem proved under standard Lean axioms):

1. **Section 5 acceptance clauses using indexed `E ◇` (`main.tex:717-719`, equations `(4.3)–(4.5)`)**:
   In `main.tex:717-719`, the Büchi acceptance condition is written with indexed existential
   clauses `u ⇒ E ◇ l_{ind_i}`, `l ⇒ E ○ w_{ind_i}`, and `w ⇒ E ◇ l_{ind_i}`, which check
   recurrence only along constant-direction rays (`ind_i, ind_i, …`) rather than along arbitrary
   infinite branches that alternate directions.
   `Papers.arxiv_2204_06736.counterexample_indexed_ef_acceptance` proves (using the 4-state
   deterministic binary automaton `Papers.arxiv_2204_06736.altCounterexampleAutomaton`) that the
   literal indexed-`E ◇` encoding `Papers.arxiv_2204_06736.characteristicBNFWithIndexedEF` is
   satisfiable even when the automaton has no accepting run (the alternating branch `1, 0, 1, 0, …`
   never visits an accepting state). In `Papers.arxiv_2204_06736.characteristicBNF`, we repair
   this using BNF's universal path operators (`u ⇒ A ◇ l`, `l ⇒ A ○ w`, `w ⇒ A ◇ l` via
   `BNFClause.aSometime` and `BNFClause.aStep`), together with explicit non-root state
   mutual-exclusion and symbol-conditioned transition clauses (which were partially commented out in
   `main.tex:651-664`), yielding an unconditional proof of Theorem 1
   (`Papers.arxiv_2204_06736.buchi_hasAcceptingRun_iff_characteristicBNF_satisfiable`).

2. **Section 5 shared labelling variable `v` (`main.tex:696-698`, equations `(3.2)–(3.3)`)**:
   Equations `(3.2)–(3.3)` introduce a single auxiliary variable `v` shared across multiple states
   with distinct label constraints; whenever two states require incompatible symbols, the shared
   implications `v ⇒ p` and `v ⇒ ¬p` force `v` to be false and make the resulting clause set
   unsatisfiable. `Papers.arxiv_2204_06736.counterexample_shared_labelling_var` proves this
   unsatisfiability explicitly. In `Papers.arxiv_2204_06736.characteristicBNF`, state and input
   propositions are cleanly separated via `BuchiProp.state` and `BuchiProp.sym`.

3. **Section 6 Definition 11 pseudo-fulfillment of `A ◇ l` (`main.tex:1025-1028`)**:
   Definition 11 states that `A ◇ l` is pseudo-fulfilled at `s` if there is a finite subgraph
   rooted at `s` whose terminal nodes satisfy `l`, without explicitly requiring acyclicity.
   Without acyclicity, a self-looping consistent tableau state `{s}` has no terminal nodes and
   satisfies the condition vacuously even for unsatisfiable clause sets, as formally proved by
   `Papers.arxiv_2204_06736.counterexample_cyclic_subgraph_vacuous` against
   `Papers.arxiv_2204_06736.LiteralCyclicAFSubgraph`. Our formalization
   (`Papers.arxiv_2204_06736.IsAFPseudoFulfilled` / `IsAFPseudoFulfilledIn`) enforces finite
   depth-bounded acyclic full-branching witness trees (the standard Emerson–Halpern condition),
   under which Theorem 2 (`Papers.arxiv_2204_06736.emerson_tableau_decidability`) holds
   unconditionally.

4. **Section 6 acceptance set `F_B = S = N` (`main.tex:1069`) and Section 7 hand-written clauses (`main.tex:1140-1179`)**:
   Setting `F_B = S = N` in `tableauBuchiAutomaton` (`main.tex:1069`) faithfully preserves
   non-emptiness / satisfiability as stated in Theorem 3
   (`Papers.arxiv_2204_06736.bnf_satisfiable_iff_tableauBuchi_hasAcceptingRun`), while
   characterizing exact tree-language equivalence for individual trees would additionally enforce
   eventuality fairness along every infinite branch. In Section 7 (`main.tex:1140-1179`), the
   hand-transcribed illustrative BNF equations contain typographical slips (e.g., transitioning to
   `(q_1, q_2)` regardless of input symbol in eq. `(12)` and referencing `q_1` instead of the
   accepting state `q_2` in eq. `(14)`). Our formalization defines
   `Papers.arxiv_2204_06736.section7Automaton` directly from `main.tex:1097-1111` and verifies
   its acceptance, rejection, non-emptiness, and satisfiability under `characteristicBNF`.
