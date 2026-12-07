# Sound Conflict Analysis for Timed Contract Automata (`arXiv:2410.12585`)

Lean 4 formalization of Shaun Azzopardi and Gordon J. Pace, *Sound Conflict Analysis for Timed Contract Automata* (`arXiv:2410.12585v1`). All definitions, lemmas, theorems, corollaries, and the Section 6 case study are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with one clarified alphabet repair documented in `## Formalization Notes`.

## Source & Attribution

- **Title**: *Sound Conflict Analysis for Timed Contract Automata*
- **Author(s)**: Shaun Azzopardi, Gordon J. Pace
- **Copyright**: Copyright © 2024 Shaun Azzopardi, Gordon J. Pace (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.12585 (`arXiv:2410.12585v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Modules

All declarations live in `namespace Papers.arxiv_2410_12585` and are exported via `Papers/arxiv_2410_12585.lean`:

- [Defs.lean](Papers/arxiv_2410_12585/Defs.lean): clock valuations, shifts, latest-satisfaction exceedance, partial resets, observed/attempted actions, timed traces, timed norms (`O`, `P`, `F`), timed contract automata, well-formedness, temporal and deontic operational semantics over `Cslib.LTS`, pointwise conflicts, and conflict-freedom (Sections 2–3).
- [Flattening.lean](Papers/arxiv_2410_12585/Flattening.lean): abstract active-norm sets `active_α`, discharge timing conditions `tc` and `Τ`, the ephemeral flattening `M⁺`, determinism and well-formedness preservation, norm-step lemmas, semantic trace correspondence, and violation/conflict-freedom equivalences (Section 4 and Appendix).
- [ConflictAnalysis.lean](Papers/arxiv_2410_12585/ConflictAnalysis.lean): soundness of static local-conflict analysis on `M⁺` (both over all states in `Q⁺` and sharpened to syntactically reachable states) plus a formal counterexample for the attempted-action implicit-transition alphabet note (Section 5).
- [CaseStudy.lean](Papers/arxiv_2410_12585/CaseStudy.lean): the Figure 1 resource-release and high-priority-transaction case study over `ℝ`, conflict detection in `M⁺`, concrete conflicting timed trace, conflict resolution by adding `F(A : start)` in `q₃`, formal incompleteness of the static check, and a non-degenerate witness for Theorem 2 (Section 6).

## Upstream Reuse

The formalization builds on `Cslib.Foundations.Semantics.LTS.Basic` (`Cslib.LTS`, `Cslib.LTS.MTr`, `Cslib.LTS.CanReach`, `Cslib.LTS.Deterministic`, `Cslib.LTS.IsTerminal`, `Cslib.LTS.TrInv`, `Cslib.LTS.MTrInv`, `Cslib.LTS.mtrInv_of_trInv`) to model both syntactic state reachability (`TimedContractAutomaton.syntacticLTS`) and multi-step operational configuration transitions (`TimedContractAutomaton.configLTS`), together with Mathlib's ordered additive groups and real numbers.

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2410_12585.*`) |
| :--- | :--- |
| Clock valuations, `v ≫ δ`, `v > max(τ)`, `v ⊕ ρ` (`main.tex:265`) | `ClockValuation`, `ClockPredicate`, `ClockReset`, `shift`, `exceeds`, `override` |
| Enriched alphabet `A_attempted`, `TimedTrace` (`main.tex:268`) | `ObservedAction`, `TimedEvent`, `TimedTrace` |
| Timed contract automaton, well-formedness, `reachable` (`main.tex:271-280`) | `TimedContractAutomaton`, `TimedContractAutomaton.IsWellFormed`, `TimedContractAutomaton.SyntacticallyReachable` |
| Configurations, `⇒_temp`, `vio`/`sat`, `⇒_norm`, `⇒` (`main.tex:285-343`) | `RunningConfig`, `Config`, `TimedContractAutomaton.TempStep`, `vio`, `sat`, `TimedContractAutomaton.NormStep`, `TimedContractAutomaton.Step`, `TimedContractAutomaton.configLTS` |
| Normative conflict `✠(N, v)` (Definition 1, `main.tex:348-356`) | `ConflictAt` |
| Conflict-freedom (Definition 2, `main.tex:361-371`) | `TimedContractAutomaton.IsConflictFree` |
| `active` and `active_α` (`main.tex:385-388`) | `active`, `activeAbstract` |
| Lemma 1 (`main.tex:390-392`) | `active_mem_activeAbstract` |
| `tc` and `Τ` (`main.tex:394-408`) | `tc`, `matchesAction`, `tauCond`, `tauCond_iff_eq_active` |
| Lemma 2 (`main.tex:412-414, 625-635`) | `tauCond_mutually_exclusive` |
| Lemma 3 (`main.tex:423-425, 637-646`) | `tc_of_sat` |
| Ephemeral flattening `M⁺` (`main.tex:433-463`) | `FlatteningState`, `FlatteningTrans`, `TimedContractAutomaton.flattening` |
| Lemma 4 (`main.tex:467-469, 648-659`) | `TimedContractAutomaton.flattening_isDeterministic`, `TimedContractAutomaton.flattening_isWellFormed` |
| Lemma 5 (`main.tex:479-484`) | `TimedContractAutomaton.normStep_violated_flattening`, `TimedContractAutomaton.normStep_violated_flattening_iff` |
| Lemma 6 (`main.tex:488-493, 661-668`) | `TimedContractAutomaton.normStep_running_flattening` |
| Theorem 1 (`main.tex:497-499, 670-699`) | `TimedContractAutomaton.semantics_correspondence`, `TimedContractAutomaton.semantics_correspondence_state`, `TimedContractAutomaton.semantics_correspondence_exists`, `TimedContractAutomaton.violated_correspondence` |
| Corollary 1 (`main.tex:511-513`) | `TimedContractAutomaton.isViolated_iff_flattening` |
| Corollary 2 (`main.tex:516-521`) | `TimedContractAutomaton.isConflictFree_iff_flattening` |
| `local-conflict(N)` (`main.tex:531`) | `LocalConflict` |
| Theorem 2 (`main.tex:535-537`) | `TimedContractAutomaton.isConflictFree_of_no_localConflict`, `TimedContractAutomaton.isConflictFree_of_no_reachable_localConflict` |
| Incompleteness remark (`main.tex:242, 539`) | `conflictAnalysis_incomplete` |
| Section 6 Case Study & Figure 1 (`main.tex:544-610`) | `caseStudyAutomaton`, `caseStudyAutomaton_isWellFormed`, `caseStudyAutomaton_q4_localConflict`, `caseStudyAutomaton_not_isConflictFree`, `resolvedCaseStudyAutomaton`, `resolvedCaseStudyAutomaton_isConflictFree` |
| Joint non-vacuity witness for Theorem 2 | `conflictFreeWitnessAutomaton`, `conflictFreeWitnessAutomaton_isWellFormed`, `conflictFreeWitnessAutomaton_no_localConflict`, `conflictFreeWitnessAutomaton_isConflictFree` |

## Formalization Notes

1. **Attempted actions in `M⁺`'s implicit transitions (`main.tex:268, 274, 380, 450, 498`, `arXiv:2410.12585v1`)**:
   Section 2 defines timed traces over the enriched alphabet `A_attempted = A ∪ {a_attempt | a ∈ A}` (`main.tex:268`), whereas the transition relation of a timed contract automaton is written over `A` (`main.tex:274`). In Section 4, the ephemeral flattening `M⁺` is intended to complete the automaton so that the implicit do-nothing rule is never triggered (`main.tex:380`). If `M⁺`'s implicit transitions are restricted only to non-attempted actions `A` (`ActionOnlyFlatteningTrans` / `TimedContractAutomaton.actionOnlyFlattening`), then an attempted action `p : a_attempt` can discharge an expired persistent prohibition or permission in `M` while triggering the do-nothing rule in `M⁺`, leaving the state component of `M⁺` out of sync with the surviving persistent norms and falsifying Theorem 1 (`main.tex:497-499`). This discrepancy is formally witnessed under all standing well-formedness hypotheses by `Papers.arxiv_2410_12585.attemptedActionCounterexampleAutomaton_isWellFormed` and `Papers.arxiv_2410_12585.actionOnlyFlattening_semantics_counterexample`. Indexing transition labels over `ObservedAction A` (`A_attempted`)—so that original automata with transitions on performed actions embed directly while `M⁺` adds implicit transitions for every observed action (both performed and attempted)—restores completeness (`flattening_hasEnabledTrans`) and proves Lemmas 1–6, Theorems 1–2, and Corollaries 1–2 in full generality.
2. **Notation and scope clarifications**:
   - Following Footnote 1 (`main.tex:257`, omitting timeouts) and the Appendix proofs (`main.tex:657, 698`), the undefined placeholder `τ_to` appearing in the displayed implicit-transition rule (`main.tex:457`) is omitted (identically `True`).
   - Following the Appendix proof of Theorem 1 (`main.tex:682-686`), each single step composes `⇒_norm` followed by `⇒_temp`, and the implicit temporal rule (`main.tex:303-312`) preserves the current state `q` (correcting the minor print typo `q'` at `main.tex:310`).
   - Although the Conclusions (`main.tex:613`) briefly refer to "clock reset-free" automata, Sections 2, 4, and 6 (including `reset(t)` in Figure 1, `main.tex:593`) include arbitrary partial clock resets preserving the global clock `γ`, and all formalized results hold with arbitrary such resets over any linearly ordered additive commutative group `T` (instantiated to `ℝ` in `ConflictAnalysis.lean` and `CaseStudy.lean`).
   - Theorem 1 (`semantics_correspondence` / `semantics_correspondence_state`) is proved in the stronger universal form used in the Appendix proof and needed for Corollary 2, from which the literal existential wording (`semantics_correspondence_exists`) follows immediately.
