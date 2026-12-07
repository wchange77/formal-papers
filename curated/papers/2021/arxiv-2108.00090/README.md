# Reactive Synthesis Modulo Theories Using Abstraction Refinement

Lean 4 formalization of *Reactive Synthesis Modulo Theories Using Abstraction Refinement* by Benedikt Maderbacher and Roderick Bloem (`arXiv:2108.00090v1`).

## Source & Attribution

- **Title**: *Reactive Synthesis Modulo Theories Using Abstraction Refinement*
- **Author(s)**: Benedikt Maderbacher, Roderick Bloem
- **Copyright**: Copyright © 2021 Benedikt Maderbacher, Roderick Bloem (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2108.00090v1 (`arXiv:2108.00090v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

All definitions, algorithms, lemmas, theorems, corollaries, and theoretical examples from Sections 2–4 of `arXiv:2108.00090v1` are formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero megatheorems.

The formalization models first-order theories using `Mathlib.ModelTheory.{Syntax,Semantics,Complexity}`, infinite traces using `Cslib.Foundations.Data.OmegaSequence`, and undecidability via `Mathlib.Computability.{Halting,Primrec,Reduce,StateTransition,TuringMachine}` and the universal single-tape Turing machine `Turing.TM0.Universal.M₀'` from `CslibFrontier`. In addition, `LRASolver.lean` constructs a verified Fourier–Motzkin quantifier-elimination and satisfiability `TheorySolver` over Linear Rational Arithmetic (`ℚ`), used in `Examples.lean` to instantiate the full CEGAR framework on concrete multi-step witnesses.

## Modules

| Module | Contents |
| :--- | :--- |
| `Papers.arxiv_2108_00090.TSL` | `TSL(T)` syntax, update-choice and value-equality trace semantics, `TheorySolver`, `TheoryMealyMachine`, `TheoryMooreMachine` (Section 2). |
| `Papers.arxiv_2108_00090.BooleanAbstraction` | Propositional LTL abstraction `propEncode`, `BooleanMealyMachine`, `BooleanMooreMachine`, **Lemma 3**, counterstrategy concretization (Sections 3.1–3.2). |
| `Papers.arxiv_2108_00090.ConsistencyAnalysis` | **Algorithm 1** (`isConsistent`), **Lemma 1**, **Lemma 2**, and Section 3.4 unsat-core generalizations (Sections 3.3–3.4). |
| `Papers.arxiv_2108_00090.Synthesis` | **Algorithm 2** (`SynthExec`, `synthFuel`), **Theorem 1**, and **Theorem 2** (Sections 4.1–4.2). |
| `Papers.arxiv_2108_00090.CounterMachine` | Minsky two-counter and three-counter machines and Gödel-number compilation `compileThreeToTwo`. |
| `Papers.arxiv_2108_00090.TwoCounterMachine` | Single-tape `TM0` to three-counter compilation and unconditional undecidability of Minsky two-counter halting (`not_computablePred_twoCounter_halts`). |
| `Papers.arxiv_2108_00090.Undecidability` | Three-variable `IntCounterLang` reduction and **Theorem 3** (`not_computablePred_tslRealizable`, `not_computablePred_tslValueRealizable`) (Section 4.3). |
| `Papers.arxiv_2108_00090.UndecidabilityOneVar` | Single-state-variable `TripleCounterLang` reduction and **Theorem 3 one-variable corollary** (`not_computablePred_tslRealizable_oneVar`, `not_computablePred_tslValueRealizable_oneVar`) (Section 4.3). |
| `Papers.arxiv_2108_00090.LRASolver` | Constructive Linear Rational Arithmetic (`LRALang`, `ℚ`) and Fourier–Motzkin `TheorySolver` (`lraSolver`). |
| `Papers.arxiv_2108_00090.Examples` | Intended-domain witnesses for Algorithms 1–2 and Theorems 1–2, Section 4.3 examples, and compiling counterexamples for the formalization notes below. |

## Paper-to-Lean Result Map

| Source item (`arXiv:2108.00090v1`, `main.tex`) | Lean declaration(s) (in `namespace Papers.arxiv_2108_00090`) |
| :--- | :--- |
| Section 2: Theory solver, updates, `TSL(T)` syntax & semantics (`main.tex:168-221`) | `TheorySolver`, `UpdateAlphabet`, `UpdateFn`, `TSLFormula`, `TheoryTrace`, `IsValidRun`, `TSLFormula.Satisfies`, `TSLFormula.ValueSatisfies`, `TSLFormula.Satisfies.toValueSatisfies_of_positiveUpdates` |
| Section 2: Theory Mealy & Moore machines (`main.tex:223-248`) | `TheoryMealyMachine`, `TheoryMealyMachine.Realizes`, `TheoryMealyMachine.ValueRealizes`, `TheoryMooreMachine`, `TheoryMooreMachine.Realizes`, `not_realizes_of_theoryMoore_not` |
| Section 3.1: Propositional LTL abstraction (`main.tex:261-283`) | `LTLFormula`, `PropAtom`, `encodeRaw`, `updateMutex`, `propEncode` |
| Section 3.2: Boolean Mealy & Moore machines, simulation (`main.tex:285-315`) | `BooleanMealyMachine`, `MealySim`, `BooleanMooreMachine`, `BooleanMooreMachine.stateFormula`, `BooleanMooreMachine.stateTSLFormula`, `BooleanMooreMachine.RealizesCounterstrategy`, `MooreSim`, `mooreCounterstrategy_concretize` |
| **Lemma 3** (`lem:BoolRealImpliesTheoryReal`, `main.tex:669-679`) | `boolReal_implies_theoryReal`, `boolReal_implies_valueReal_of_positiveUpdates` |
| **Algorithm 1** (`alg:consistency:inputs`, `main.tex:353-382, 777`) | `ReachableState`, `ReachableTrans`, `weakestPrecond`, `transSatFormula`, `case3CheckFormula`, `learnedPred`, `ConsistencyResult`, `isConsistent` |
| **Lemma 1** (`lem:consistent`, `main.tex:445-456`) | `exists_theoryMoore_of_isConsistent` |
| **Lemma 2** (`lem:tautogicalAssumptions`, `main.tex:458-483`) | `isConsistent_assumptions_tautological`, `isConsistent_assumptions_realized_by_mealy`, `isConsistent_assumptions_realized_by_moore`, `isConsistent_assumptions_valueSatisfies` |
| Section 3.4: Unsat-core counterexample generalization (`main.tex:486-539`) | `generalizedCase1_tautological`, `generalizedCase2_tautological`, `generalizedCase3_tautological` |
| **Algorithm 2** (`alg:synth`, `main.tex:551-570`) | `SynthOutcome`, `SynthExec`, `LTLSynthStepResult`, `synthFuel`, `synthFuel_sound` |
| **Theorem 1** (`main.tex:659-667`) | `synth_unrealizable_exists_theoryMoore`, `synth_unrealizable_sound`, `synthFuel_unrealizable_sound` |
| **Theorem 2** (`main.tex:681-688`) | `synth_realizable_sound`, `synth_realizable_valueSound_of_positiveUpdates`, `synthFuel_realizable_sound` |
| Section 4.2: Example `(x = 0) → G([x ← x + 1] ∧ x < 3)` (`main.tex:716-721`) | `example_synth_unrealizable_witness` |
| **Theorem 3** (`main.tex:726-749`) | `TSLRealizable`, `TSLValueRealizable`, `IntCounterLang`, `encodeTwoCounterToTSL`, `encodeTwoCounterToTSL_realizable_iff`, `encodeTwoCounterToTSL_valueRealizable_iff`, `primrec_encodeTwoCounterToTSL`, `not_computablePred_tslRealizable`, `not_computablePred_tslValueRealizable` |
| **Theorem 3, one-variable corollary** (`main.tex:750-751`) | `TripleCounterLang`, `encodeTwoCounterToTripleTSL`, `encodeTwoCounterToTripleTSL_realizable_iff`, `encodeTwoCounterToTripleTSL_valueRealizable_iff`, `primrec_encodeTwoCounterToTripleTSL`, `not_computablePred_tslRealizable_oneVar`, `not_computablePred_tslValueRealizable_oneVar` |
| Section 4.3: Non-termination examples (`main.tex:755-767`) | `example_reachability_realizable`, `example_badLasso_unrealizable` |

## Formalization Notes

During formalization of `arXiv:2108.00090v1`, four minor presentation details in `main.tex` were clarified so that every main theorem holds verbatim; each clarification is accompanied by a compiling counterexample under standard Lean axioms in `Papers/arxiv_2108_00090/Examples.lean`:

1. **Update satisfaction semantics (`main.tex:217` vs. Lemma 3 and Theorems 1–2):** Line 217 defines update satisfaction `σ ⊨ [x ← e]` via literal next-state value equality `r_{k+1}(x) = ⟦e⟧(r_k, i_k)` rather than syntactic update-choice equality `u_k(x) = e`. When an update alphabet contains two syntactically distinct but semantically equivalent update terms (such as `x` and `x + 0` over `ℚ`), the literal value-equality semantics makes:
   - Lemma 3 (`lem:BoolRealImpliesTheoryReal`, `main.tex:669`) and Theorem 2 (`main.tex:681`) fail for formulas containing negated updates (`φ = ¬[x ← x + 0]`), witnessed by `Papers.arxiv_2108_00090.counterexample_valueSemantics_lemma3`;
   - Theorem 1 (`main.tex:659`) fail even for positive-update formulas (`φ = [x ← x] ∧ [x ← x + 0]`), because the propositional `updateMutex` constraint (`main.tex:267`) allows only one update atom per register at each step, witnessed by `Papers.arxiv_2108_00090.counterexample_valueSemantics_theorem1`.

   We therefore formalize both semantics: update-choice semantics `TSLFormula.Satisfies` / `TheoryMealyMachine.Realizes` (under which Lemmas 1–3 and Theorems 1–3 hold unconditionally), and literal value-equality semantics `TSLFormula.ValueSatisfies` / `TheoryMealyMachine.ValueRealizes` (under which Lemma 2, Theorem 3, the one-variable corollary, and positive-update forms of Lemma 3 and Theorem 2 hold via `boolReal_implies_valueReal_of_positiveUpdates` and `synth_realizable_valueSound_of_positiveUpdates`).

2. **Initial register valuation convention (`main.tex:232` vs. `main.tex:593, 663`):** Section 2 (`main.tex:232`) includes a fixed initial register valuation `c₀` in the tuple of a Theory Mealy machine, whereas Section 4 (`main.tex:593, 663`) evaluates realizability universally over all initial register valuations so that an environment counterstrategy controls the initial valuation. If a Theory Mealy machine could choose its own initial register valuation `r₀`, Theorem 1 (`main.tex:659`) would fail on `φ = (x = 0) → ⊥`, witnessed by `Papers.arxiv_2108_00090.counterexample_fixedInit_theorem1`. Following Section 4, `TheoryMealyMachine.Realizes` quantifies over all initial register valuations `r₀ : R → T` (and `TheoryMooreMachine.Realizes` provides the environment-chosen initial valuation).

3. **Missing `Until` operator in the Theorem 3 reduction formula (`main.tex:743`):** The displayed formula on line 743 writes `(ic = 0 ∧ r₁ = 0 ∧ r₂ = 0) → ((⋁_{l ∈ L} ⟦l : i⟧) ∧ F(ic = h))`, omitting the temporal `Until` operator (intended as `(⋁_{l ∈ L} ⟦l : i⟧) U (ic = h)` so every step prior to halting executes the instruction at the current counter `ic`). Without `Until`, the disjunction only constrains step `0`, allowing a non-halting program `[.jz .r1 0 0]` to be realized by jumping to `ic = 1` at step `1`, witnessed by `Papers.arxiv_2108_00090.counterexample_theorem3_omitted_until`. Our Theorem 3 encodings (`encodeTwoCounterToTSL` and `encodeTwoCounterToTripleTSL`) use the intended `Until` operator (`stepDisj.untilOp (ic = h)`).

4. **Explicit instruction target labels in Minsky programs (`main.tex:731-739`):** Line 731 describes `inc`/`dec` instructions as jumping to `l + 1`, whereas lines 735–736 use explicit target labels `l'`. Our `TwoCounterInstr` syntax uses explicit target labels `next` (which subsumes `l + 1` as a special case) and proves Minsky halting undecidability directly for `TwoCounterProg` via `not_computablePred_twoCounter_halts`.
