# Verification of Robust Properties for Access Control Policies

Lean 4 formalization of Alexander V. Gheorghiu, *Verification of Robust Properties for Access Control Policies* (`arXiv:2603.13181`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Verification of Robust Properties for Access Control Policies*
- **Author(s)**: Alexander V. Gheorghiu
- **Copyright**: Copyright © 2026 Alexander V. Gheorghiu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.13181 (`arXiv:2603.13181`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This formalization covers the entire mathematical development of `arXiv:2603.13181`:

1. **Base-extension semantics for robust access control properties (Section 3)**: robust property formulas reuse `Cslib.Logic.PL.Proposition` (`atom`, corruption `0`, implication `⇒`, conjunction `⊗`, disjunction `⊕`, and defined negation `¬φ := φ ⇒ 0`). The support judgment `⊩_P φ` and conditional support judgment `Γ ⊩_P φ` match Figure 1 (`fig:support`) clause for clause, and monotonicity under policy extension (`Proposition 6`) is proved both parametrically over any monotone atomic derivability relation and concretely for uniform proof-search.
2. **Second-order atomic logic programming and uniform proof-search (Section 4.1)**: well-scoped clauses `H ::= A | H ⊃ H | ∀ X. H` are formalized via de Bruijn-indexed `Clause Atom n` (with closed clauses `Clause Atom 0` and finite policies `Program Atom := Finset (Clause Atom 0)`). Uniform proof-search (`Derives`, `Focus`) is proved monotone under policy extension (`Lemma 8`), equivariant under arbitrary atom renamings, closed under cut (`Lemma 7`) via predicative structural cut elimination on clause size, and equivalent both to a five-rule program-extending formulation (`ExtDerives`) and to intuitionistic natural deduction (`IntuitDerives`, matching Miller et al. 1991).
3. **Continuation-passing goal encoding and soundness/completeness (Sections 4.2–4.3)**: the goal encoding `⌜·⌝` (`Definition 10`) is formalized and proved sound and complete (`Theorem 12`: `Supports P φ ↔ Derives P (encode φ)`), along with the disjunction unit law `⊩_P (φ ⊕ 0) ↔ ⊩_P φ`, componentwise conjunction equivalence `⊩_P (φ ⊗ ψ) ↔ ⊩_P φ ∧ ⊩_P ψ`, and finite-context conditional support reduction.
4. **Running examples, non-vacuity, and source notes**: Examples 9 and 11 (the conference management policy and the 3-way pending chair separation-of-duty encoding) are formalized alongside joint intended-domain non-vacuity witnesses and compiling counterexamples for every statement discrepancy noted below.

## Structure

- [`Papers/arxiv_2603_13181.lean`](Papers/arxiv_2603_13181/): root module exporting all submodules.
- [`Papers/arxiv_2603_13181/Language.lean`](Papers/arxiv_2603_13181/Language.lean): `Formula` (`Cslib.Logic.PL.Proposition`), `Clause`, `Program`, variable substitution, atomic instantiation, weakening, and atom renaming.
- [`Papers/arxiv_2603_13181/ProofSearch.lean`](Papers/arxiv_2603_13181/ProofSearch.lean): `Derives`, `Focus`, `ExtDerives`, `IntuitDerives`, monotonicity (`Lemma 8`), predicative cut elimination (`Lemma 7`), atomic CPS stability, and uniform-proof adequacy.
- [`Papers/arxiv_2603_13181/Support.lean`](Papers/arxiv_2603_13181/Support.lean): `SupportsWith`, `CondSupportsWith`, `Supports`, `CondSupports`, Figure 1 clause characterizations, and monotonicity (`Proposition 6`).
- [`Papers/arxiv_2603_13181/Soundness.lean`](Papers/arxiv_2603_13181/Soundness.lean): `encode` (`Definition 10`), `soundness_and_completeness` (`Theorem 12`), and semantic corollaries.
- [`Papers/arxiv_2603_13181/Examples.lean`](Papers/arxiv_2603_13181/Examples.lean): `TruthModel`, conference management policy (`Example 9`), 3-way disjunction encoding equivalence (`Example 11`), non-vacuity witnesses, and formalization-notes counterexamples.

## Main Results

All declarations live in `namespace Papers.arxiv_2603_13181` (assuming `[DecidableEq Atom]` and `[Infinite Atom]` so that fresh eigenvariable atoms exist for any finite policy and clause, matching `main.tex:751, 773, 828-829`):

| Source item (`arXiv:2603.13181`, `main.tex`) | Lean declaration(s) |
| :--- | :--- |
| Figure 1 (`fig:support`, L629–660): support & conditional support | `SupportsWith`, `Supports`, `CondSupports`, `supports_atom_iff`, `supports_imp_iff`, `supports_and_iff`, `supports_or_iff`, `supports_falsum_iff`, `supports_neg_iff` |
| Unit of disjunction (`main.tex:572-573`) | `supports_or_falsum_iff`, `supports_falsum_or_iff` |
| Proposition 6 (`prop:monotonicity`, L691–695, repaired `P ⊆ Q`) | `supportsWith_mono`, `supports_mono`, `condSupports_mono` |
| Section 4.1 (`main.tex:746-781`): uniform proof-search & adequacy | `Derives`, `Focus`, `ExtDerives`, `IntuitDerives`, `extDerives_iff_derives`, `intuitDerives_iff_derives` |
| Lemma 7 (`lem:cut`, L784–788): Cut | `derives_cut`, `derives_cut_self`, `derives_mp` |
| Lemma 8 (`lem:mono-lp`, L790–794, repaired `P ⊆ Q`) | `derives_mono`, `focus_mono` |
| Example 9 (`ex:lp`, L799–821): Conference policy | `conferencePolicy`, `conferencePolicy_derives_conflicted`, `conferencePolicy_not_derives_violation`, `conferencePolicy_consistent`, `conferencePolicy_supports_canReview_imp_violation` |
| Definition 10 (`def:encoding`, L833–846): Goal encoding | `encode`, `encode_atom`, `encode_falsum`, `encode_imp`, `encode_and`, `encode_or`, `encode_neg` |
| Example 11 (`ex:encoding`, L865–895): 3-way disjunction encoding | `tripleOrClause`, `derives_encode_or_triple_left_iff`, `derives_encode_or_triple_right_iff` |
| Theorem 12 (`thm:soundness`, `thm:completeness`, L900–909) | `soundness_and_completeness`, `soundness`, `completeness`, `soundness_and_completeness_neg`, `supports_iff_extDerives`, `supports_iff_intuitDerives` |
| Non-vacuity witness | `main_theorems_nonvacuity` |

## Formalization Notes

Three minor statement discrepancies in the compiled source `main.tex` (`arXiv:2603.13181`) were identified and resolved during formalization; each is accompanied by a compiling counterexample theorem under standard Lean axioms in `Examples.lean`:

1. **Extension direction in Proposition 6 and Lemma 8 (`main.tex:693, 792`)**: The paper defines `\baseext` as `\supseteq` (`main.tex:29`) and specifies that `𝒬 ⊇ 𝒫` means `𝒬` extends `𝒫` (`main.tex:355`), which is used in the proof of Proposition 6 (`main.tex:700-704`). However, the displayed statements of Proposition 6 (`prop:monotonicity`, `main.tex:693`) and Lemma 8 (`lem:mono-lp`, `main.tex:792`) print the reversed relation `𝒫 ⊇ 𝒬`. Under the literal printed direction `𝒬 ⊆ 𝒫`, both claims fail on `𝒫 = {0}`, `𝒬 = ∅`, and atomic goal `0` (proved in `prop_monotonicity_literal_counterexample` and `lem_mono_lp_literal_counterexample`). The intended statements with `𝒫 ⊆ 𝒬` (i.e., `𝒬 ⊇ 𝒫`) are proved in `supportsWith_mono`, `supports_mono`, and `derives_mono`.
2. **Literal five-rule operational semantics vs. uniform proof-search (`main.tex:766-777`)**: Section 4.1 identifies `𝒫 ⊢_O G` with Miller et al.'s uniform proof-search (equivalently intuitionistic derivability for `H ::= A | H ⊃ H | ∀ X. H`, `main.tex:760-764, 779-781`), and the paper's examples and proofs use both curried backchaining (`main.tex:807-817, 989-990`) and instantiating `∀ X. D` with the goal atom `A` itself (`main.tex:1009, 1047`). However, the bulleted summary at `main.tex:766-777` restricts `Backchain` to single-premise implications `G ⊃ A ∈ 𝒫` (`main.tex:768-769`) and restricts `Instance` to a fresh atom `β ≠ A` (`main.tex:774-776`). Formalizing the literal rules (`LiteralDerives`) and each restriction in isolation (`Depth1Derives`, `RestrictedInstDerives`) shows that either restriction alone breaks completeness of Theorem 12 (`literalDerives_completeness_counterexample_falsum_imp`, `literalDerives_completeness_counterexample_and`, `depth1Derives_completeness_counterexample`, `restrictedInstDerives_completeness_counterexample`), and depth-1 `Backchain` also prevents deriving `conflicted(alice, p007)` in Example 9 (`conferencePolicy_literal_not_derives_conflicted`). Using standard focused uniform proof-search (`Derives`/`Focus`, proved equivalent to repaired five-rule `ExtDerives` and intuitionistic natural deduction `IntuitDerives`), Cut (`Lemma 7`), Monotonicity (`Lemma 8`), Examples 9 and 11, and Soundness and Completeness (`Theorem 12`) all hold unconditionally.
3. **Robust conjunction vs. individual support (`main.tex:512-515`)**: In the informal motivation for Section 3.3 (`main.tex:512-515`), the text states that a policy can support `φ` and `ψ` individually while failing to support `φ ⊗ ψ`. Under the monotone base-extension semantics of Figure 1, however, monotonicity (`Proposition 6`) directly implies that `⊩_P φ` and `⊩_P ψ` always entail `⊩_P (φ ⊗ ψ)` (`supportsWith_and_of_and`, `supports_and_iff_and`, and `supports_conjunction_prose_disproof`).
