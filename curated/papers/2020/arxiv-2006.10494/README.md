# The Only Undoable CRDTs are Counters (`arXiv:2006.10494`)

Complete, unconditional Lean 4 (`v4.36.0`) formalization of Stephen Dolan, *"The Only Undoable CRDTs are Counters"* (`arXiv:2006.10494`, PODC '20), proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *The Only Undoable CRDTs are Counters*
- **Author(s)**: Stephen Dolan
- **Copyright**: Copyright © 2020 Stephen Dolan
- **Source**: https://arxiv.org/abs/2006.10494 (`arXiv:2006.10494`); DOI: https://doi.org/10.1145/3382734.3405749
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Module Structure

All declarations live in `namespace Papers.arxiv_2006_10494` and are re-exported by [Papers/arxiv_2006_10494.lean](Papers/arxiv_2006_10494/). The fundamental theorem of finitely generated abelian groups is instantiated directly from Mathlib's `AddCommGroup.equiv_free_prod_directSum_zmod` (`Mathlib.GroupTheory.FiniteAbelian.Basic`).

- [Defs.lean](Papers/arxiv_2006_10494/Defs.lean): Operation-based CRDTs (`CRDT`, `UndoableCRDT`), Axiom 1 (`ax_commute`), Axiom 2 (`IsUndoable`, `UndoableCRDT.undo`), Propositions 1–2 (`prop_commute`, `prop_undo`), CRDT equivalence (`CRDTEquiv`), binary and `n`-ary tuple constructions (`CRDT.prod`, `CRDT.tuple`, `UndoableCRDT.prod`, `UndoableCRDT.tuple`), and counter / modulo-counter CRDTs (`counterCRDT`, `modCounterCRDT`, `CounterSpec`, `counterTupleCRDT`).
- [ActionGroup.lean](Papers/arxiv_2006_10494/ActionGroup.lean): Partial equivalence relation `≡_s` (`CRDT.ActionEquiv`), Facts 1–6 (`fact_concat_binary`, `fact_action_twice`, `fact_undo_twice`, `fact_undo_before`, `fact_inverses`, `fact_ab_bok`), the finitely generated abelian group of actions `G_s = P* / ≡_s` (`ActionGroup`, `instAddCommGroup`, `instAddGroupFGActionGroup`), canonical state bijection `ActionGroup.evalEquiv : G_{s₀} ≃ S`, and Proposition 3 (`prop_iso`).
- [Classification.lean](Papers/arxiv_2006_10494/Classification.lean): Action-group isomorphisms for counters (`actionGroupCounterEquiv`), modulo counters (`actionGroupModCounterEquiv`), and tuples (`actionGroupTupleDirectSumEquiv`); the fundamental theorem of finitely generated abelian groups (`fg_abelian_group_equiv_directSum_cyclic`); the Main Theorem (`undoable_crdt_equiv_counter_tuple`); and Section 3 Discussion consequences (`opOk_of_opOk`, `all_ops_always_valid`, `exists_state_applyAction_eq_init`, `finite_action_cyclic`, `set_crdt_tradeoff_trilemma`).
- [Examples.lean](Papers/arxiv_2006_10494/Examples.lean): Section 1 concrete CRDTs and Section 2–3 witnesses: G-Set (`gSetCRDT`, `gSetCRDT_not_undoable`), OR-Set (`orSetCRDT`, Figure 1 traces `orSet_fig1_traces`, `orSetCRDT_not_undoable`), PN-Set (`pnSetCRDT`, `pnSetLogCRDT`, `pnSet_negative_state`, `pnSetLog_equiv_pnSet`, `pnSet_equiv_counterTuple`), T-Set (`tSetCRDT`, `tSet_add_eq_remove`, `tSet_equiv_mod2CounterTuple`), counter with "increment twice" (`counter_equiv_counterWithInc2`), nonnegative counter impossibility (`nonnegCounter_not_commute`, `no_undoable_crdt_with_partial_op`), dead-operation witness (`counterWithDeadOpUndoableCRDT`), and non-degenerate Main Theorem witness (`mixedCounterWitness_nonvacuous`).

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2006_10494.*`) |
| :--- | :--- |
| §1.1 Counter & modulo-`n` counter (`main.tex:120-133`) | `counterCRDT`, `counterUndoableCRDT`, `modCounterCRDT`, `modCounterUndoableCRDT` |
| §1.2 G-Set & non-undoability (`main.tex:135-148`) | `gSetCRDT`, `gSetCRDT_not_undoable` |
| §1.3 & Fig. 1 OR-Set (`main.tex:156-257`) | `orSetCRDT`, `orSet_fig1_traces`, `orSetCRDT_not_undoable` |
| §1.4 PN-Set & `-1` state (`main.tex:259-284`) | `pnSetCRDT`, `pnSetLogCRDT`, `pnSet_negative_state`, `pnSetLog_equiv_pnSet`, `pnSet_equiv_counterTuple` |
| §1.5 T-Set (`main.tex:286-296`) | `tSetCRDT`, `tSet_add_eq_remove`, `tSet_equiv_mod2CounterTuple` |
| §2 Axiom 1 Commutativity (`ax-commute`, `main.tex:362-365`) | `CRDT.commute`, `CRDT.ax_commute` |
| §2 Axiom 2 Undoability (`ax-undo`, `main.tex:370-374`) | `CRDT.IsUndoable`, `UndoableCRDT.undo` |
| §2.1 Proposition 1 (`prop-commute`, `main.tex:389-391`) | `CRDT.prop_commute` |
| §2.1 Proposition 2 (`prop-undo`, `main.tex:392-395`) | `UndoableCRDT.prop_undo` |
| §2.2 Equivalent CRDTs (`equivalent`, `main.tex:397-424`) | `CRDTEquiv`, `counter_equiv_counterWithInc2`, `pnSetLog_equiv_pnSet` |
| §2.3 Tuple construction (`main.tex:426-438`) | `CRDT.prod`, `CRDT.tuple`, `UndoableCRDT.prod`, `UndoableCRDT.tuple` |
| §2.3 Main Theorem (`main.tex:442-444`) | `undoable_crdt_equiv_counter_tuple` |
| §2.4 Fact 1 (`concat-binary`, `main.tex:467-469`) | `CRDT.fact_concat_binary` |
| §2.4 Fact 2 (`main.tex:473-475`) | `CRDT.fact_action_twice` |
| §2.4 Fact 3 (`main.tex:478-480`) | `UndoableCRDT.fact_undo_twice` |
| §2.4 Fact 4 (`main.tex:483-485`) | `UndoableCRDT.fact_undo_before` |
| §2.4 Fact 5 (`inverses`, `main.tex:487-489`) | `UndoableCRDT.fact_inverses` |
| §2.4 Abelian group `G_s = P* / ≡_s` (`main.tex:491-498`) | `ActionGroup`, `ActionGroup.instAddCommGroup` |
| §2.5 Fact 6 (`ab-bok`, `main.tex:508-510`) | `UndoableCRDT.fact_ab_bok` |
| §2.5 `G_s` finitely generated (`main.tex:500-520`) | `actionGroup_closure_generators`, `instAddGroupFGActionGroup` |
| §2.6 Proposition 3 (`prop-iso`, `main.tex:528-531`) | `crdtEquivOfActionGroupEquiv`, `prop_iso` |
| §2.6 Action groups of counters & tuples (`main.tex:533-539`) | `actionGroupCounterEquiv`, `actionGroupModCounterEquiv`, `actionGroupTupleDirectSumEquiv` |
| §2.6 Fundamental Theorem (`main.tex:545-548`) | `fg_abelian_group_equiv_directSum_cyclic` |
| §3 Operation validity & negative states (`main.tex:560-565`) | `UndoableCRDT.opOk_of_opOk`, `UndoableCRDT.all_ops_always_valid`, `UndoableCRDT.exists_state_applyAction_eq_init`, `nonnegCounter_not_commute`, `no_undoable_crdt_with_partial_op` |
| §3 Set-CRDT trade-off trilemma (`main.tex:568-578`) | `UndoableCRDT.finite_action_cyclic`, `CRDT.set_crdt_tradeoff_trilemma` |

## Formalization Notes

- **Never-valid primitive operations in Section 3 Discussion (`main.tex:560-565`, `arXiv:2006.10494`)**: All formal axioms, facts, propositions, and theorems of Section 2 (including `prop_iso` and the Main Theorem `undoable_crdt_equiv_counter_tuple`) hold verbatim without assuming that every primitive operation is valid in some state, because a never-valid ("dead") operation can be mapped to the empty action `[]` under `CRDTEquiv`. However, the two informal consequences in Section 3 ("All operations are always valid" and "Negative states always exist") apply to operations and actions that are valid in at least one state: `counterWithDeadOpUndoableCRDT` satisfies every Section 2 axiom of an undoable CRDT while containing an operation `DeadCounterOp.dead` that is valid in no state (`counterWithDeadOp_dead_not_ok`). For any operation or action valid in at least one state, Section 3's conclusions hold unconditionally (`UndoableCRDT.opOk_of_opOk`, `UndoableCRDT.actionOk_of_actionOk`, `UndoableCRDT.exists_state_applyAction_eq_init`), and when every primitive operation is valid in at least one state every operation is valid in all states (`UndoableCRDT.all_ops_always_valid`).
- **Bound-variable convention in  (`main.tex:414`, `arXiv:2006.10494`)**: The third bullet of the equivalence definition writes `φ⁻¹(s') ⋅ ψ'(p) = φ⁻¹(s' ⋅ p')` with `p` for `p'`; `CRDTEquiv.invMap_step` uses `p'` consistently.
- **Additive notation for `ActionGroup`**: The abelian group of actions `G_s = P* / ≡_s` is equipped with Mathlib's `AddCommGroup` class (`0` for the empty action `[]`, `+` for action concatenation `++`, and `-` for action undo) so it interfaces directly with `ℤ`, `ZMod n`, `DirectSum`, `AddGroup.FG`, and `AddCommGroup.equiv_free_prod_directSum_zmod`.
