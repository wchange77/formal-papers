# Towards Relational Contextual Equality Saturation (`arXiv:2507.11897`)

Lean 4 (`v4.36.0`) formalization of the set-theoretic framework, lattice-theoretic foundations, and
case-study constructions from Tyler Hou, Shadaj Laddad, and Joseph M. Hellerstein,
*Towards Relational Contextual Equality Saturation* (`arXiv:2507.11897`).

## Source & Attribution

- **Title**: *Towards Relational Contextual Equality Saturation*
- **Author(s)**: Tyler Hou, Shadaj Laddad, Joseph M. Hellerstein
- **Copyright**: Copyright © 2025 Tyler Hou, Shadaj Laddad, Joseph M. Hellerstein (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2507.11897 (`arXiv:2507.11897`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all formal definitions, examples, and propositions in Section 4 and
Appendix A of `main.tex` (`arXiv:2507.11897`), together with
verified mathematical instantiations of the relational query-optimization (Section 3.1) and
conditional-simplification (Section 3.2) case studies. Sections 1, 2, 3.3, and 5 consist of
informal motivation, systems-architecture discussion, and open design questions without formal
theorem statements.

All theorems are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) using Mathlib's canonical order-theoretic and set-theoretic carriers (`SemilatticeInf`,
`SemilatticeSup`, `Lattice`, `OrderBot`, `OrderHom`, `Setoid`, `Quotient`, `Setoid.classes`,
`Relation.TransGen`, and `Cardinal.mk`).

### Minor Notation Clarifications

- In Proposition `prop:coarser` item (1) (`main.tex:480-483`), the source temporarily writes `R`
  (carrying over the notation for the term set from the earlier example) for the carrier set `A`
  named in the proposition preamble and Figure `fig:factors`; the Lean statement uses a single
  universe-polymorphic carrier `A : Type u`.
- In Appendix A Definition 1 (`main.tex:579`), the partial order `a ≤ b` defined by `a ⊓ b = a`
  belongs to the meet semilattice being defined (the source text momentarily writes "join
  semilattice"); both meet and join semilattice orderings are formalized cleanly alongside Mathlib's
  `SemilatticeInf` and `SemilatticeSup`.

## Module Structure

- `Papers.arxiv_2507_11897` (`Papers/arxiv_2507_11897.lean`): top-level export umbrella.
- `Papers.arxiv_2507_11897.Appendix` (`Papers/arxiv_2507_11897/Appendix.lean`): algebraic and
  order-theoretic characterizations of meet semilattices, join semilattices, lattices, the integer
  lattice `(ℤ, min, max)`, subset-of-product binary/equivalence relations, and transitive closure.
- `Papers.arxiv_2507_11897.QuotientLattice` (`Papers/arxiv_2507_11897/QuotientLattice.lean`):
  quotient sets and quotient projections, first-order terms `Term Σ`, e-nodes `ENode Σ Id`, the
  canonicalized database `(R/∼)*`, the lattice of equivalence relations (`S ⊓ T = S ∩ T`,
  `S ⊔ T = (S ∪ T)⁺`, `S ≤ T ↔ S ⊆ T`), and Proposition `prop:coarser` / Figure `fig:factors`
  (including `1 ↔ 2 → 3` and a `Fin 3` sharpness witness showing `3 ↛ 2`).
- `Papers.arxiv_2507_11897.ContextualEquiv` (`Papers/arxiv_2507_11897/ContextualEquiv.lean`):
  context-annotated equivalence relations `ContextAnnotatedEquivRel L A` (`L →o Setoid A`),
  functorial context factoring and lower-bound canonicalization recovery, antitonicity of e-class
  cardinality, the branch-intersection update `ψ(⊥) = φ(⊥) ⊔ (φ(t) ⊓ φ(f))`, and concrete
  case-study instantiations for Sections 3.1 and 3.2.

## Statement-by-Statement Correspondence

| Source item (`main.tex`) | Lean declaration(s) in `Papers.arxiv_2507_11897` |
| :--- | :--- |
| Section 4 Definition: Quotient set (`main.tex:397-401`) | `quotientMap`, `quotientMap_eq_iff`, `classQuotientMap`, `classQuotientMap_eq_iff` (on `Quotient`, `Setoid.classes`) |
| Section 4 Example & `(R/∼)*` (`main.tex:403-420`, `512-534`) | `Term`, `ENode`, `canonicalizeNode`, `canonicalizeClass`, `canonicalizedDatabase`, `canonicalizeNode_eq_of_args_rel`, `card_canonicalizeClass_le`, `natCard_canonicalizeClass_le`, `canonicalizeNode_factor_of_le`, `exists_strict_canonicalizeClass_shrinkage` |
| Section 4 Proposition: Lattice of equivalence relations (`main.tex:422-427`) | `equivRel_sup_iff_transGen`, `equivRel_relSet_inf`, `equivRel_relSet_sup`, `equivRel_lattice_proposition`, `exists_equivRel_sup_strict_transGen` (with `Setoid.completeLattice` and `Setoid.inf_iff_and`) |
| Section 4 Definition `def:labeled-lattice`: Context-annotated equivalence relation (`main.tex:436-443`) | `ContextAnnotatedEquivRel`, `context_base_le`, `context_le_of_le`, `contextFactorMap`, `contextFactorMap_comp`, `context_card_antitone`, `context_canonicalizeNode_factor` |
| Section 3.1 & Section 4: Query optimization context lattice (`main.tex:221-306`, `453-458`) | `QueryPlan`, `QueryPlan.eraseJoinImpl`, `queryOptContextEquiv`, `queryOptContextEquiv_strict` |
| Section 3.2 & Section 4: Conditional simplification & branch meet update (`main.tex:308-344`, `460-467`) | `bot_sup_branch_inf_eq`, `branchMeetUpdate`, `branchMeetUpdate_bot`, `branchMeetUpdate_rel_bot_iff`, `CondExpr`, `condContextEquiv`, `condContextEquiv_branchMeetUpdate_simplifies` |
| Section 4 Proposition `prop:coarser` & Figure `fig:factors` (`main.tex:475-507`) | `QuotientFactors`, `QuotientCoarser`, `QuotientCardLe`, `quotientFactorMap`, `quotientFactorMap_comp_mk`, `quotientFactorMap_unique`, `quotientFactors_iff_quotientCoarser`, `quotientCardLe_of_quotientCoarser`, `natCard_quotient_le_of_le`, `prop_coarser`, `prop_coarser_implications`, `exists_quotientCardLe_not_quotientCoarser`, `exists_strict_coarser_witness` |
| Appendix A Definition 1: Meet semilattice (`main.tex:576-581`) | `meetSemilattice_algebraic_laws`, `meetSemilatticeOfAlgebraic`, `le_iff_meet_eq_of_algebraic` (on `SemilatticeInf`) |
| Appendix A Definition 2: Join semilattice (`main.tex:583-588`) | `joinSemilattice_algebraic_laws`, `joinSemilatticeOfAlgebraic`, `ge_iff_join_eq_of_algebraic` (on `SemilatticeSup`) |
| Appendix A Definition 3: Lattice (`main.tex:590-595`) | `lattice_algebraic_laws`, `latticeOfAlgebraic`, `algebraic_lattice_le_iff` (on `Lattice`) |
| Appendix A Example: `(ℤ, min, max)` (`main.tex:597-608`) | `int_min_max_lattice_properties` |
| Appendix A Definition 4: Binary & equivalence relations (`main.tex:610-615`) | `BinaryRel`, `IsEquivRel`, `isEquivRel_iff`, `relSet`, `setoidOfEquivRel`, `relSet_subset_iff`, `transClosureSet` |
