# Towards verifying unsafe Rust programs against Rust's pointer-aliasing restrictions (`arXiv:2603.28326`)

Lean 4 formalization of the `λ_PA` mini-language, fractional-heap separation logic, view-shift
and Hoare proof rules, operational borrow-flow soundness model, verified proof outlines, and
aliasing-impossibility theorems from Wannes Tas and Bart Jacobs (`arXiv:2603.28326`), verified
entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Towards verifying unsafe Rust programs against Rust's pointer-aliasing restrictions*
- **Author(s)**: Wannes Tas, Bart Jacobs
- **Copyright**: Copyright © 2026 Wannes Tas, Bart Jacobs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2603.28326 (`arXiv:2603.28326v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

All declarations live inside `namespace Papers.arxiv_2603_28326` across the six modules under
`Papers/arxiv_2603_28326/`:

- `Papers/arxiv_2603_28326/Syntax.lean`: `λ_PA` provenance partition (`Provenance`, `Pointer`,
  `owningPointers`, `mutRefs`, `sharedRefs`), values, pure expressions, expressions (`Expr`,
  `Expr.seq`), and capture-avoiding substitution (`PureExpr.subst`, `Expr.subst`).
- `Papers/arxiv_2603_28326/Logic.lean`: fractional-heap semantics (`Chunk`,
  `FractionalHeap := Chunk →₀ ℚ≥0`, `FractionalHeap.Valid`, `[0, 1]`-bounded `Assertion`),
  separation-logic connectives (`emp`, `pure`, `sepConj`, `pointsTo`, `refEnd`, `ex`),
  commutative monoid and fractional splitting/merging laws (`pointsTo_add`, `refEnd_add`), view
  shifts (`ViewShift`), and the Hoare proof system (`Hoare`).
- `Papers/arxiv_2603_28326/MachineState.lean`: concrete borrow-flow operational state
  (`MachineState`), canonical fractional-heap map (`toFractionalHeap`), well-formedness
  invariant (`MachineState.WF`), Kirchhoff permission conservation (`addrMass_eq`), aliasing
  bounds (`shared_perm_lt_one`, `live_borrow_lender_perm_lt_one`,
  `owning_perm_one_no_borrows`), and transition preservation for `alloc`, `dealloc`, and
  `writeAddr`.
- `Papers/arxiv_2603_28326/Transitions.lean`: well-formedness and fractional-heap preservation
  for mutable borrows (`doMutBorrow`), shared borrows (`doShrBorrow`), and ghost borrow-ending
  (`endBorrow`).
- `Papers/arxiv_2603_28326/Semantics.lean`: ghost borrow-ending steps (`GhostStep`,
  `GhostSteps`), big-step operational aliasing semantics (`Eval`), inversion lemmas, and
  soundness of view shifts (`viewShift_sound`) and Hoare triples (`hoare_sound`,
  `hoare_empty_safe`).
- `Papers/arxiv_2603_28326/Examples.lean`: concrete `λ_PA` programs from Sections 1, 3.1, 3.2,
  and 4 (`listing1`, `mutBorrowExample`, `sharedBorrowExample`,
  `sharedWriteWhileLiveExample`, `sharedWriteThroughRefExample`, `freeMutRefExample`,
  `recursiveFreezingExample`), Hoare derivations, general view-shift immutability theorems,
  unprovability theorems for invalid aliasing programs, and a concrete non-vacuity witness.

## Main Definitions and Theorems

| Paper reference (`arXiv:2603.28326`) | Lean declaration(s) (`Papers.arxiv_2603_28326.*`) | Summary |
| :--- | :--- | :--- |
| §2, Figure 1 (Provenances & Pointers) | `Provenance`, `Pointer`, `owningPointers`, `mutRefs`, `sharedRefs`, `pointer_partition` | Three pairwise-disjoint provenance classes partitioning pointers |
| §2, Figure 1 (`λ_PA` syntax) | `Value`, `PureExpr`, `Expr`, `Expr.seq`, `Expr.subst` | Core language syntax and substitution |
| §3 (Fractional heaps & assertions) | `Chunk`, `FractionalHeap`, `FractionalHeap.Valid`, `Assertion`, `emp`, `pure`, `sepConj`, `pointsTo`, `refEnd`, `pointsTo_add`, `refEnd_add` | Semantic predicates over `[0, 1]`-bounded fractional multisets (`∀ c, h c ≤ 1`) with exact fractional splitting/merging |
| §3, §3.1, §3.2 (View shifts & Hoare logic) | `ViewShift`, `Hoare`, `Hoare.mutBorrow`, `Hoare.shrBorrow`, `hoare_seq`, `hoare_mutBorrow_basic`, `hoare_shrBorrow_basic` | `VS-subset`, `VS-transitive`, `VS-frame`, `reference-end`, and all `λ_PA` Hoare rules |
| Operational model & soundness | `MachineState`, `MachineState.WF`, `MachineState.WF.addrMass_eq`, `MachineState.WF.shared_perm_lt_one`, `MachineState.WF.live_borrow_lender_perm_lt_one`, `viewShift_sound`, `hoare_sound`, `hoare_empty_safe` | Kirchhoff borrow-flow conservation and soundness of the `λ_PA` program logic |
| §1, Listing 1 (R) | `listing1`, `listing1_eval_impossible`, `listing1_not_derivable` | Proves Listing 1 cannot evaluate safely and has no Hoare derivation for any postcondition |
| §3.1 (Mutable borrow proof outline) | `mutBorrowExample`, `mutBorrowExample_derivable`, `mutBorrowExample_safe` | Full Hoare derivation and safety corollary for the mutable-borrow example |
| §3.2 (Shared borrow proof outline) | `sharedBorrowExample`, `sharedBorrowExample_derivable`, `sharedBorrowExample_safe` | Full Hoare derivation (`1 → 1/2, 1/2 → 1/4, 1/2, 1/4` splitting, reads `*y` and `*z`, borrow-ending `y` then `z`, write `*x := 43`, free) |
| §3.2 (Immutability while shared borrow is live) | `shared_borrow_forbids_lender_write_vs`, `shared_ref_forbids_write_vs`, `sharedWriteWhileLiveExample_not_derivable`, `sharedWriteThroughRefExample_not_derivable` | General view-shift immutability theorems and unprovability of invalid shared-borrow writes |
| §3 (`free` requires `OwningPointers`) | `freeMutRefExample`, `freeMutRefExample_not_derivable` | Unprovability of freeing a mutable reference |
| §4 (Recursive Freezing) | `recursiveFreezingExample`, `recursiveFreezingExample_derivable`, `recursiveFreezingExample_safe` | Formal derivation confirming that `λ_PA` without recursive freezing allows writing through `&mut T` read from `&&mut T` |
| Joint non-vacuity witness | `nonvacuity_shared_borrow_state` | Concrete well-formed multi-borrow state realizing the §3.2 `1/4, 1/2, 1/4` fractional heap |

## Formalization Notes

- **TeX source scope**: In `main.tex`, Sections 2 and 3 include three external TeX fragments
  (`lang-syntax.tex`, `program-logic.tex`, and `examples.tex`) that are not bundled alongside
  `main.tex` in the staged TeX excerpt. The formalization faithfully reproduces the `λ_PA`
  syntax (Section 2, Figure 1), fractional-heap separation logic, view-shift rules, Hoare
  rules, and Section 3.1–3.2 proof outlines of `arXiv:2603.28326` together with Section 1,
  Listing 1 (R) and the Section 4 Recursive Freezing observation.
- **Operational soundness semantics**: As noted in Section 4 (Conclusion), the paper
  presents work in progress and leaves proving soundness of the program logic to future work.
  To make the paper's claims about pointer-aliasing violations (Listing 1) and shared-borrow
  immutability (Section 3.2) provable in Lean, this formalization introduces a concrete
  borrow-flow operational semantics (`MachineState`, `GhostStep`, `Eval`) governed by a
  Kirchhoff permission-conservation invariant (`MachineState.WF.kirchhoff`) and proves full
  soundness (`viewShift_sound`, `hoare_sound`) under standard Lean axioms.
- **Fraction-range totalization guard**: Fractional assertions `pointsTo p q v` and
  `refEnd p' q p` (as well as `ViewShift.refEnd`, `Hoare.read`, and `Hoare.shrBorrow`)
  explicitly require `0 < q ∧ q ≤ 1`, ensuring `pointsTo p 0 v = ∅` (so zero-fraction chunks
  never collapse to `emp` via `Finsupp.single _ 0 = 0`) and `pointsTo p q v = ∅` for `q > 1`
  (and similarly for `refEnd`). In addition, `Assertion` restricts to heaps satisfying
  `FractionalHeap.Valid` (`∀ c, h c ≤ 1`), which is preserved by `sepConj` and proved for all
  well-formed machine states in `MachineState.WF.toFractionalHeap_valid`.
