# Lamport's Arrow of Time: The Category Mistake in Logical Clocks

Lean 4 formalization of the mathematical definitions, displayed equations, and structural claims in Paul Borrill, *"Lamport's Arrow of Time: The Category Mistake in Logical Clocks"* (`arXiv:2602.21730`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Lamport's Arrow of Time: The Category Mistake in Logical Clocks*
- **Author(s)**: Paul Borrill
- **Copyright**: Copyright © 2026 Paul Borrill (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2602.21730 (`arXiv:2602.21730`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

`arXiv:2602.21730` is a conceptual and foundational manuscript rather than a traditional theorem-proof paper: its compiled source (`main.tex`) contains one formal definition environment (`Definition 2.1`), three mathematical display equations (`Eq. (1)` `\label{eq:lamport}`, `Eq. (2)` `\label{eq:mutual}`, and `Eq. (3)` `\label{eq:switch}`), two informal prose slogans (`Eqs. (4)–(5)`), and prose-level mathematical claims across §§1–12, with zero `\begin{theorem}` or `\begin{proof}` environments.

This formalization covers all formalizable mathematical content in the paper under `namespace Papers.arxiv_2602_21730`, reusing canonical carriers and upstream theorems from `Mathlib`, `Cslib`, and `CslibFrontier` wherever available:

- **Formalized definitions & original structural theorems**: observer-indexed causal models and `Definition 2.1` (`SatisfiesFITO`), entailment and finite-domain equivalence between FITO Clauses (1) and (2), strict independence of Clause (3) via relativistic inertial frames, verification that Lamport's happens-before construction satisfies FITO, symmetry of Shannon mutual information (`Eq. (2)`), TLA+ forward-only temporal operators, forward stuttering non-reversibility, weak vs. strong fairness separation, `(1+1)`-dimensional Minkowski Lorentz boosts (invariance of causal lightcones vs. frame-dependence of spacelike ordering), closed timelike curves violating FITO, the controlled quantum switch (`Eq. (3)`, unitarity, impossibility of definite-order realization when `A * B ≠ B * A`, Pauli `X`/`Z` control-flip witness, and entangled Pauli `X`/Hadamard witness), Bell/CHSH under Locality + Realism + FITO versus retrocausal local restoration, and a finite local-to-global causal consistency obstruction.
- **Direct 1:1 recalls of cited classical results from `Cslib` / `CslibFrontier`**: Lamport's happens-before rules and clock condition (`Eq. (1)`), Fidge–Mattern vector-clock characterization and 1D scalar-clock insufficiency (`CslibFrontier.Computability.Distributed.VectorClock`), Alpern–Schneider safety/liveness decomposition (`Cslib.Computability.Languages.SafetyLiveness`), FLP consensus impossibility (`Cslib.Computability.Distributed.FLP.Impossibility`), and CHSH classical/quantum values (`CslibFrontier.Computability.PCP.TwoProverGame.{CHSH,Tsirelson}`).
- **Non-formal philosophical prose (not formalized)**: §3 (Ryle's category mistake and Spekkens' toy model commentary), §6 informal commentary on Two Generals and CAP, §11 informal slogans (`Eqs. (4)–(5)`) and thermal-time discussion, and §§13–14 (Discussion & Conclusion).

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2602_21730.FITO` | `CausalModel`, Definition 2.1 (`SatisfiesFITO`), clause relations, Lamport happens-before, `Eq. (1)`, vector clocks, and non-vacuity witness |
| `Papers.arxiv_2602_21730.TemporalAndImpossibility` | `Eq. (2)` mutual information symmetry, TLA+ temporal operators (`□`, `◇`, `⇝`), stuttering non-reversibility, Alpern–Schneider safety/liveness, `WF`/`SF` fairness, and FLP impossibility |
| `Papers.arxiv_2602_21730.PhysicsAndCausalOrder` | Minkowski Lorentz boosts & spacelike frame dependence, closed timelike curves, `Eq. (3)` quantum switch, Bell/CHSH FITO conditional vs. retrocausality, and local-to-global causal obstruction |
| `Papers.arxiv_2602_21730` | Public umbrella re-exporting all three modules |

## Source-to-Lean Correspondence

All declarations live in `namespace Papers.arxiv_2602_21730` and reference compiled line numbers in `main.tex` (`arXiv:2602.21730`).

| Paper Section / Label (`main.tex`) | Lean Declaration(s) | Upstream Carrier / Theorem Used |
| :--- | :--- | :--- |
| §1 Eq. (1) `\label{eq:lamport}` (L217–220) | `lamportClock_condition` | `Cslib.Distributed.VectorClock.Execution.lamportClock_strictMono` |
| §2 Lamport rules & DAG (L239–245) | `happensBefore_of_programOrder`, `happensBefore_of_messageOrder`, `happensBefore_trans`, `happensBefore_isStrictOrder` | `CslibFrontier.Computability.Distributed.VectorClock.Basic` |
| §2 & §12 Vector clocks (L246–247, L590–591) | `vectorClock_iff_happensBefore`, `lamport_1d_insufficient` | `CslibFrontier.Computability.Distributed.VectorClock.Clocks` |
| §2 Definition 2.1 `\label{def:fito}` (L251–259) | `CausalModel`, `CausalModel.precedes`, `CausalModel.precedes_iff`, `TemporalMonotonicity`, `AsymmetricCausation`, `GlobalCausalReference`, `globalCausalReference_iff`, `SatisfiesFITO`, `satisfiesFITO_iff`, `asymmetricCausation_iff_acyclic`, `strictMono_transGen_of_clock`, `temporalMonotonicity_imp_asymmetricCausation`, `not_asymmetricCausation_of_cycle`, `not_temporalMonotonicity_of_cycle`, `not_satisfiesFITO_of_cycle`, `asymmetricCausation_imp_temporalMonotonicity_of_finite`, `exists_asymmetricCausation_not_temporalMonotonicity`, `satisfiesFITO_iff_global_clock`, `lamportCausalModel`, `lamportCausalModel_satisfiesFITO`, `lamport_fito_nonvacuous` | `Cslib.Distributed.VectorClock.Execution`, `Mathlib.Logic.Relation` |
| §4 Eq. (2) `\label{eq:mutual}` (L318–321) | `mutualInfo_symm`, `mutualInfo_map_symm`, `mutualInfo_correlated_bool_eq_one` | `CslibFrontier.Probability.MutualInformation` |
| §5 TLA+ operators (L356–365) | `Always`, `Eventually`, `LeadsTo`, `always_imp_eventually`, `not_always_iff_eventually_not`, `always_always_iff`, `leadsTo_refl`, `leadsTo_trans` | `Cslib.ωSequence` |
| §5 Stuttering (L367–376) | `IsStutterExpansion`, `isStutterExpansion_refl`, `isStutterExpansion_trans`, `isStutterExpansion_always_state_iff`, `isStutterExpansion_eventually_state_iff`, `stutter_non_reversible` | `Cslib.ωSequence` |
| §5 Safety & Liveness (L377–386) | `safety_iff_finite_prefix_violation`, `liveness_iff_every_prefix_extensible`, `safety_liveness_decomposition` | `Cslib.Computability.Languages.SafetyLiveness` |
| §5 Fairness `WF`/`SF` (L387–397) | `WeakFairness`, `StrongFairness`, `strongFairness_imp_weakFairness`, `exists_weakFair_not_strongFair` | `Nat`, `Even` |
| §6 FLP Impossibility (L420–423) | `flp_impossibility_one`, `flp_impossibility` | `Cslib.Computability.Distributed.FLP.Impossibility` |
| §7 Special Relativity (L438–445, L261) | `minkowskiIntervalSq`, `MinkowskiCausalFuture`, `MinkowskiSpacelike`, `lorentzGamma`, `lorentzBoost`, `lorentzGamma_pos`, `lorentzGamma_sq_mul`, `lorentzBoost_preserves_intervalSq`, `lorentzBoost_preserves_causalFuture`, `minkowskiSpacelike_iff_intervalSq_neg`, `lorentzBoost_preserves_spacelike`, `spacelike_frame_dependent_order`, `minkowskiFrameModel`, `minkowskiFrameModel_asymmetricCausation`, `minkowskiFrameModel_not_satisfiesFITO`, `fito_clause3_independent` | `Mathlib.Analysis.Real.Sqrt` |
| §7 Closed Timelike Curves (L451–455) | `ctcCausalModel`, `ctcCausalModel_has_cycle`, `ctcCausalModel_not_satisfiesFITO` | `Relation.TransGen` |
| §8 Eq. (3) `\label{eq:switch}` Quantum Switch (L471–478) | `plusControl`, `minusControl`, `star_plusControl_dotProduct_minusControl`, `quantumSwitchOp`, `quantumSwitchState`, `quantumSwitchOp_mulVec_plus`, `quantumSwitchOp_mem_unitaryGroup`, `quantumSwitchOp_ne_definiteOrder`, `quantumSwitchState_not_product`, `quantumSwitch_pauliXZ_flips_control`, `hadamard`, `hadamard_mem_unitaryGroup`, `quantumSwitch_pauliX_hadamard_entangled` | `CslibFrontier.Foundations.Quantum.Pauli`, `Matrix.unitaryGroup`, `Matrix.kronecker`, `LinearIndependent` |
| §9 Bell's Theorem & FITO Conditional (L498–517) | `chsh_classical_value`, `chsh_quantum_epr_value`, `chsh_quantum_violates_classical`, `fitoLhvChshWinProb`, `fito_lhv_chsh_le`, `fito_lhv_chsh_lt_quantum`, `retrocausalLhvChshWinProb`, `retrocausal_local_chsh_eq_one` | `CslibFrontier.Computability.PCP.TwoProverGame.{CHSH,Tsirelson}` |
| §10 Local-to-Global Causal Obstruction (L533–536) | `LocalCausalCover`, `LocalCausalCover.localOrder`, `HasGlobalCausalExtension`, `exists_locallyConsistent_no_globalOrder` | `IsStrictOrder`, `Set` |

## Formalization Notes

- **Conceptual structure of `arXiv:2602.21730`**: Because `main.tex` states `Definition 2.1` (`def:fito`) in prose and presents its supporting arguments without numbered theorems or proofs, each mathematical claim above formalizes the concrete mathematical statement discussed in the cited section rather than a numbered theorem environment.
- **Clause (1) vs. Clause (2) in `Definition 2.1`**: In our formalization of `Definition 2.1` (`SatisfiesFITO`), Clause (1) (`TemporalMonotonicity`) quantifies over well-ordered timestamp maps per observer so that Clause (3) (`GlobalCausalReference`) is not implicitly duplicated inside Clause (1). Under this formalization, Clause (1) always implies Clause (2) (`temporalMonotonicity_imp_asymmetricCausation`), Clauses (1) and (2) coincide on finite event spaces (`asymmetricCausation_imp_temporalMonotonicity_of_finite`), and Clause (3) is strictly independent of Clauses (1) and (2) (`fito_clause3_independent`).
