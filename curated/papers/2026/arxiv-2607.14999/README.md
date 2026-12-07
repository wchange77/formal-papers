# Verification of a DPLL Transition System in Rocq (`arXiv:2607.14999`)

Lean 4 (`v4.36.0`) formalization of *Verification of a DPLL Transition System in Rocq* by Julia
Dijkstra and Benedikt Ahrens (`arXiv:2607.14999`). All definitions, lemmas, corollaries, theorems,
and worked examples in Sections 2–4 (`main.tex:221-1017`) are formalized and proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and
zero external axioms.

## Source & Attribution

- **Title**: *Verification of a DPLL Transition System in Rocq*
- **Author(s)**: Julia Dijkstra, Benedikt Ahrens
- **Copyright**: Copyright © 2026 Julia Dijkstra, Benedikt Ahrens (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2607.14999 (`arXiv:2607.14999`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Upstream Reuse

All mathematical definitions, lemmas, corollaries, theorems, and examples from Sections 2–4.2 of
`main.tex` are formalized inside `namespace Papers.arxiv_2607_14999`
and exported via `Papers/arxiv_2607_14999.lean`. Section 4.3 (`main.tex:1018-1050`) discusses
Rocq-to-OCaml extraction directives and empirical SAT benchmark tests (`zebra.cnf`), which are
Rocq/OCaml engineering artifacts rather than mathematical claims and are outside Lean theorem scope.

The formalization directly reuses upstream canonical carriers and relation theory:
- `Cslib.Logic.PL.{Literal, Clause, CNF, negate_negate, CNF.vars, CNF.mem_vars, CNF.Satisfiable}`
  from `CslibFrontier.Logics.Propositional.CNF`
- `Cslib.Algorithms.Lean.CDCL.{Entry, Trail}` from `CslibFrontier.Algorithms.Lean.CDCL.System`
- `Relation.{ReflTransGen, TransGen, Normal, Terminating}` and
  `Relation.Terminating.{to_transGen, to_normalizing}` from `Cslib.Foundations.Relation.Termination`

## Module Structure

| Module | Paper section | Contents |
| :--- | :--- | :--- |
| `Papers.arxiv_2607_14999.Syntax` | §2 (`main.tex:221-491`) | Atoms, literals, clauses, CNF, partial assignments, well-formedness, 3-valued evaluation (`lEval`, `cEval`, `fEval`), `Model`, `Sat`, `Unsat`, equivalence `sat_iff_cslib_satisfiable` |
| `Papers.arxiv_2607_14999.Transition` | §3.1, §3.2, §4.1 | `State`, `TransSystem`, classical DPLL `Trans` (`C`), base DPLL `TransB` (`B`), derivations, finality, `final_model`, `fail_predecessor`, `final_iff_finalB`, derivation examples |
| `Papers.arxiv_2607_14999.Normalization` | §3.2 (`main.tex:651-726`) | 4-step normalization (`fTotalize`, `convertProp`, `bound`, `dedupe`, `normalize`), all normalization invariants, `normalize_derivation_aux`, `normalize_derivation`, `final_sat_refl` |
| `Papers.arxiv_2607_14999.Termination` | §3.3 (`main.tex:795-936`) | `PrefixLt`, `wf_prefix_lt`, `score`, `scoreTotal`, `StateLt`, `wf_state_lt`, `trans_imp_stateLt`, `wf_trans`, score example |
| `Papers.arxiv_2607_14999.Entailment` | §3.2 (`main.tex:730-793`) | `ModelPreserving`, `LocallyModelPreserving`, `Entails`, `entailment`, `trans_entails`, `derivation_entails`, `final_unsat_refl` |
| `Papers.arxiv_2607_14999.Solve` | §4.1–§4.2 (`main.tex:938-1017`) | Abstract `Strategy`, terminating `solve`, concrete deterministic `nextState`, `nextState_sound`, `nextState_exists`, `concreteStrategy`, `concreteSolve`, non-vacuity witnesses |
| `Papers.arxiv_2607_14999` | Umbrella | Re-exports all six submodules |

## Source-to-Lean Correspondence

| Paper item (`main.tex`) | Lean declaration (`Papers.arxiv_2607_14999.*`) |
| :--- | :--- |
| Def. Atom, Lit, Neg, Clause, CNF (`L229-254`) | `Atom`, `Lit`, `neg`, `Clause`, `CNF` |
| Def. PA, WellFormed, NoDuplicates, Bounded (`L433-439`) | `PA`, `WellFormed`, `NoDuplicates`, `Bounded` |
| Def. `l_eval`, `c_eval`, `f_eval` (`L445-482`) | `lEval`, `cEval`, `fEval` |
| Example non-well-formed evaluation (`L484-486`) | `example_non_wellFormed_eval` |
| Def. Model, Sat, Unsat (`L487-490`) | `Model`, `Sat`, `Unsat` (+ `sat_iff_cslib_satisfiable`) |
| Def. State, TransRule, TransSystem, Derivation, DerivationStrict, Final, FinalB (`L495-522`) | `State`, `TransRule`, `TransSystem`, `Derivation`, `DerivationStrict`, `Final`, `FinalB` |
| Def. Classical DPLL `Trans` & Base DPLL `TransB` (`L534-586`) | `Trans`, `TransB`, `trans_iff_transSystem`, `transB_iff_transSystem` |
| Examples DPLL sat & `example:rules_2` (`L592-627`) | `example_dpll_sat`, `example_dpll_unsat` |
| Theorem `final_model` (`L636-641`) | `final_model` (generalized without `WellFormed`) |
| Def. `normalize` & Example (`L651-663`) | `fTotalize`, `convertProp`, `bound`, `dedupe`, `normalize`, `example_normalize` |
| Lemma `normalize_f` (`L667-671`) | `normalize_f` |
| Lemma `normalize_all_def` (`L673-677`) | `normalize_all_def` |
| Lemma `normalize_only_dec` (`L679-683`) | `normalize_only_dec` |
| Lemma `normalize_bounded` (`L685-689`) | `normalize_bounded` |
| Lemma `normalize_no_duplicates` (`L691-695`) | `normalize_no_duplicates` |
| Lemma `normalize_derivation_aux` (`L697-701`) | `normalize_derivation_aux` |
| Corollary `normalize_derivation` (`L709-713`) | `normalize_derivation` |
| Theorem `final_sat_refl` (`L721-726`) | `final_sat_refl` |
| Def. model-preserving & `Entails` (`L731-743`) | `ModelPreserving`, `LocallyModelPreserving`, `Entails` |
| Lemma `entailment` (`L747-750`) | `entailment` |
| Lemma `trans_entails` (`L761-764`) | `trans_entails` |
| Lemma `derivation_entails` (`L766-770`) | `derivation_entails` |
| Lemma `fail_predecessor` (`L772-776`) | `fail_predecessor` |
| Theorem `final_unsat_refl` (`L780-785`) | `final_unsat_refl` |
| Def. `PrefixLt` & Lemma `wf_prefix_lt` (`L868-880`) | `PrefixLt`, `prefixLt_iff`, `wf_prefix_lt` |
| Def. `score`, `score_total`, Example (`L883-909`) | `score`, `scoreTotal`, `example_scores` |
| Def. `StateLt` & Lemma `wf_state_lt` (`L912-926`) | `FailLt`, `ScoreLtBound`, `StateLt`, `wf_state_lt` |
| Theorem `wf_trans` (`L931-935`) | `trans_imp_stateLt`, `wf_trans` |
| Def. `Strategy` (`L944-951`) | `Strategy` |
| Lemma `final__final_b` (`L959-963`) | `final_iff_finalB` |
| Def. `solve` & correctness (`L971-975`) | `solve`, `solve_derivation`, `solve_final`, `solve_eq_fail_iff`, `solve_eq_state_model` |
| Def. `next_state` (`L987-1005`) | `nextState`, `concreteStrategy`, `concreteSolve` |
| Lemma `next_state_sound` (`L1008-1011`) | `nextState_sound` |
| Lemma `next_state_exists` (`L1012-1015`) | `nextState_exists` |

## Representation & Implementation Notes

- **Partial assignment ordering**: Partial assignments are stored newest-first as
  `Cslib.Algorithms.Lean.CDCL.Trail`, so head-to-tail lookup in `lEval` evaluates the most recent
  occurrence first, matching `main.tex:484-486` (`m = ¬x x` gives `x ↦ T`, `¬x ↦ F`), the
  normalization example (`main.tex:652-663`), and chronological extension `extendPA m₁ m₂ = m₂ ++ m₁`.
- **Unbundled `State` and generalizations**: `State` is defined directly as `fail | state PA CNF`
  without bundling a `WellFormed` proof field. Accordingly, `final_model` holds for arbitrary final
  states (generalizing `theorem:final_model`) and `wf_trans` establishes termination of `Trans` on
  all states, while `trans_imp_stateLt` shows strict descent in `StateLt f` on well-formed states.
- **Score truncation**: In `score f m`, the list of segment scores `[t - |m₀|, ..., t - |mₙ|]` is
  padded with `t = numVars f` and truncated to length `t`. For every well-formed partial assignment
  with `n = t` decisions, the `(t + 1)`-th segment `mₜ` is necessarily empty (score `t`), so length
  `t` stays within `PrefixLt t` while matching the score table (`main.tex:898-909`) identically.
