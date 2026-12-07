# A Deductive Verification Framework For Higher Order Programs

Lean 4 formalization of Tiago Lopes Soares, *A Deductive Verification Framework For Higher Order
Programs* (`arXiv:2011.14044v1`). All definitions, verification conditions, case studies,
defunctionalization translation rules, and metatheorems are proved unconditionally under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Deductive Verification Framework For Higher Order Programs*
- **Author(s)**: Tiago Lopes Soares
- **Copyright**: Copyright © 2020 Tiago Lopes Soares (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2011.14044 (`arXiv:2011.14044v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the full technical content of `arXiv:2011.14044v1` inside
`namespace Papers.arxiv_2011_14044` across self-contained modules under `Papers/arxiv_2011_14044/`:

1. **Section 2 & Appendix A (`ArrayList.lean`)**: The introductory WhyML `ArrayList` record with
   invariant `0 ≤ size ≤ arr.size` and its `set` function, discharging all six Why3 verification
   conditions (bounds safety, invariant preservation, returned previous value, updated target slot,
   size preservation, and untouched-index frame condition).
2. **Section 3 & Appendices B–D (`ListExamples.lean`)**: Higher-order CPS and defunctionalized
   list reversal (`reverseAuxCps`, `RevKont`, `applyRev`, `reverseDefun`, Appendix C stack trace
   on `[1, 2, 3]`, and accumulator invariance) and list length (`lengthCps`, `LenKont`, `postLen`,
   `applyLen`, `lengthDefun`, `lengthFin`, and Why3 `post` verification conditions).
3. **Section 4.1–4.2 (`GospelPost.lean`)**: Two-stage curried lambda defunctionalization for
   `fun (x : int) (z : int) : int -> x + y` into separate type-indexed continuations `Kont1` and
   `Kont2` with `post1`/`post2` and `apply1`/`apply2`, together with the two-argument and
   arbitrary-arity GOSPEL `post` meta-predicate translation (`curriedPost2`, `CurriedSpec.multiPost`).
4. **Section 4.1–4.2 & Appendix E (`CoreML.lean`, `CoreMLTyping.lean`, `CoreMLSemantics.lean`, `Pipeline.lean`, `PipelineProofs.lean`, `PipelineExamples.lean`)**:
   Formalization of the full Appendix E grammar and defunctionalization transformation (`Ty`,
   `BinOp` including float arithmetic, `Pattern`, `TypeDecl` for ADTs, records, and type aliases,
   `Expr` including `let rec`, `n`-tuples, record construction/projection, general `matchExpr`, and
   GOSPEL-annotated `lamAnnot`, plus top-level `VarDef`, `TopLevel`, and `Program`), stack-based
   scoped `VarTypeEnv` shadow-restoration laws (`pop_push`, `popMany_pushMany`), syntax-directed
   type checking (`HasTypeWith`, `inferTypeWith_eq_some_iff`), higher-order big-step semantics and
   type preservation (`HOEval`, `hoEval_env_congr`, `hoEval_preservation_with`), strictly first-order
   target language (`FOExpr`, `FOVal`, `FOTopLevel`, GADT-free type-indexed `ApplyTable`) with
   automated GOSPEL `post` emission (`defuncPostChain`, `defuncGospelFormula`, `defaultLamPost`),
   full compiler `defuncExprWith`/`defuncProgram`, bidirectional semantic preservation
   (`defunc_sound_with`, `defunc_complete_with`, `defuncExpr_int_iff`), and end-to-end benchmarks
   (`pipeline_nonvacuity`, `fullScheme_nonvacuity`).
5. **Section 5.1 (`TreeHeight.lean`)**: Binary tree height case study on Mathlib's canonical
   `BinaryTree` and `BinaryTree.height`, with total termination of mutually recursive
   `heightTreeDefun`/`applyHeight`, GOSPEL `postHeight` verification conditions, and equivalence
   with higher-order CPS `heightTreeCps`.
6. **Section 5.2 & Appendix F (`SmallStepInterpreter.lean`)**: Small-step arithmetic expression
   interpreter (`Exp`, `EvalCtx` with `Cslib.HasContext`, `Step` with determinism, termination,
   confluence, convergence, and exact `numSubs`-step reduction via `Cslib.Foundations.Relation`),
   defunctionalized `Kont0` (isomorphic to `EvalCtx`), `decomposeTerm`, `decompose`, `red`, the
   explicit paper lemma `post_eval`, `Cslib.LawfulCongruence` for `evalEquiv`, the generalized
   meta-lemma `post_meta_congr`, total correctness `red_eq_eval`, and a formal proof of the
   Section 5.2 / Appendix F non-context continuation limitation (`not_extended_post_eval` and
   `extended_post_eval_of_isContext`).

## Module Structure

| Module | Source section(s) (`main.tex`) | Key declarations |
| :--- | :--- | :--- |
| `Papers.arxiv_2011_14044.ArrayList` | §2 (`105-162`), App. A (`545-567`) | `ArrayList`, `ArrayList.set`, `ArrayList.set_spec`, `arrayList_set_nonvacuity` |
| `Papers.arxiv_2011_14044.ListExamples` | §3.1–3.2 (`163-259`), App. B–D (`569-640`) | `RevKont`, `reverseDefun_eq_reverse`, `reverseDefun_stack_trace`, `LenKont`, `postLen_applyLen`, `postLen_lengthDefun`, `lengthFin_eq_length`, `listExamples_nonvacuity` |
| `Papers.arxiv_2011_14044.GospelPost` | §4.1 (`278-341`), §4.2 (`345-374`) | `Kont1`, `Kont2`, `post1_apply1`, `post2_apply2`, `section4_app_example`, `curriedPost2_elim`, `curriedPost2_iff_of_functional`, `CurriedSpec.multiPost_applyChain`, `gospelPost_nonvacuity` |
| `Papers.arxiv_2011_14044.CoreML` | §4.1–4.2 (`265-374`), App. E (`644-793`) | `Ty`, `BinOp`, `Pattern`, `TypeDecl`, `Expr`, `GospelFormula`, `VarDef`, `Program`, `VarTypeEnv.pop_push`, `VarTypeEnv.popMany_pushMany`, `TypeEnv.resolveTy`, `checkPattern`, `HasTypeWith`, `inferTypeWith` |
| `Papers.arxiv_2011_14044.CoreMLTyping` | §4.1 (`265-344`), App. E (`644-793`) | `freeVarList_nodup`, `mem_freeVarList_iff`, `inferTypeWith_eq_some_iff`, `hasTypeWith_unique`, `hasTypeWith_freeVar_bound` |
| `Papers.arxiv_2011_14044.CoreMLSemantics` | §4.1 (`265-344`), App. E (`644-793`) | `HOVal`, `matchPatternHO`, `HOEval`, `hoEval_env_congr`, `hoEval_preservation_with`, `hoEval_preservation` |
| `Papers.arxiv_2011_14044.Pipeline` | §4.1–4.2 (`265-374`), App. E (`644-793`) | `FOExpr`, `FOVal`, `FOPostFormula`, `FOTopLevel`, `ApplyTable`, `FOEval`, `defuncGospelFormula`, `defuncExprWith`, `defuncProgram`, `defuncExprWith_of_hasType`, `defuncExpr_of_hasType` |
| `Papers.arxiv_2011_14044.PipelineProofs` | §4.1 (`265-344`), App. E (`644-793`) | `ValRelWith`, `EnvRelOnWith`, `defunc_sound_with`, `defunc_sound`, `defunc_complete_with`, `defunc_complete`, `defuncExpr_int_iff` |
| `Papers.arxiv_2011_14044.PipelineExamples` | §4.1–4.2 (`265-374`), App. E (`644-793`) | `evalFOPost`, `defuncGospel_one_arg_eq`, `defuncGospel_two_arg_eq`, `section4BenchmarkExpr`, `section4_emitted_posts`, `pipeline_nonvacuity`, `fullSchemeBenchmarkProgram`, `fullScheme_nonvacuity` |
| `Papers.arxiv_2011_14044.TreeHeight` | §5.1 (`378-419`) | `HeightKont`, `postHeight`, `heightTreeDefun`, `applyHeight`, `postHeight_applyHeight`, `postHeight_heightTreeDefun`, `heightTreeDefunMain_eq_height`, `heightTreeDefunMain_eq_cps`, `heightTree_nonvacuity` |
| `Papers.arxiv_2011_14044.SmallStepInterpreter` | §5.2 (`420-514`), App. F (`796-811`) | `Exp`, `EvalCtx`, `Step`, `step_convergent`, `relatesInSteps_const_eval`, `Kont0`, `kont0EquivEvalCtx`, `post_eval`, `post_meta_congr`, `decomposeTerm_spec`, `decompose_spec`, `red_eq_eval`, `red_eq_redCps`, `not_extended_post_eval`, `extended_post_eval_of_isContext`, `smallStep_nonvacuity` |

## Upstream Libraries Reused

- **Mathlib**: `BinaryTree` and `BinaryTree.height` (`Mathlib.Data.Tree.Basic`), `Finset`
  operations (`Mathlib.Data.Finset.*`), and `Equiv` (`Mathlib.Logic.Equiv.Defs`).
- **Cslib**: `Cslib.HasContext` (`Cslib.Foundations.Syntax.Context`), `Cslib.Congruence` and
  `Cslib.LawfulCongruence` (`Cslib.Foundations.Syntax.Congruence`), `Relation.Terminating`,
  `Relation.Confluent`, `Relation.Convergent`, `Relation.Normal`, and
  `Relation.RightUnique.to_confluent` (`Cslib.Foundations.Relation.Confluence`), and
  `Relation.RelatesInSteps` (`Cslib.Foundations.Relation.RelatesInSteps`).

## Scope and Modeling Choices

- **Pure state transition for `ArrayList.set` (§2)**: Mutable array updates in WhyML are modeled
  as a pure transition `(al.set i e hi : α × ArrayList α)` returning `(oldValue, updatedList)`
  using `ℕ` indices (capturing `0 ≤ i < al.size` and `0 ≤ size ≤ arr.length` without negative
  indices), matching the well-typed Section 2 postconditions (`main.tex:134-159`).
- **Full Appendix E defunctionalization and automated GOSPEL `post` emission (§4.1–4.2, App. E)**:
  `CoreML.lean` through `PipelineExamples.lean` formalize the full Appendix E grammar and rules
  (base types `unit`/`int`/`bool`/`float`, lists, pairs, `n`-tuples, ADTs, records, type aliases,
  `let`/`let rec`, general pattern matching, GOSPEL-annotated lambdas, and top-level `var_def` and
  program sequences), together with automated `post` formula emission and chaining, type safety, and
  bidirectional semantic preservation.
- **Polymorphism and total termination (§5.1–5.2)**: Whereas the paper's Why3 prototype targets
  partial correctness and monomorphic `int tree` (`main.tex:388, 525-526`), our Lean 4
  formalization proves total termination for mutually recursive `heightTreeDefun`/`applyHeight`
  and `red`, and generalizes `BinaryTree ℤ` to universe-polymorphic `BinaryTree α` alongside the
  explicit `BinaryTree ℤ` specialization (`heightTreeDefunMain_int_eq_height`).

## Formalization Notes

- **Exact rational arithmetic for `float` (App. E, `main.tex:744-765`)**: Source `float` literals
  and floating-point operators (`+.`, `-.`, `*.`, `/.`) are modeled using exact rationals `ℚ`
  (with explicit nonzero divisor guards on `/` and `/.`), ensuring kernel-reducible, axiom-clean
  arithmetic under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) without
  relying on unverified floating-point primitives.
- **Consistent parameter order for `applyRev` (§3.1 / App. B)**: The preprint defines
  `apply kont arg` (`main.tex:182, 573`) while writing `apply arg kont` at call sites and in the
  Appendix C stack trace (`main.tex:184, 192, 575, 578, 602-608`). We normalize all call sites to the
  definition's `(k : RevKont α) (arg : List α)` order, yielding the exact same reduction sequence
  to `[3, 2, 1]` as Appendix C (`main.tex:588-610`).
- **Frame postcondition in Appendix A (`main.tex:561-562` vs. `main.tex:150-151`)**:
  Section 2 specifies the untouched-index frame postcondition as `old al.arr[j] = al.arr[j]` for
  `0 <= j < al.size` with `j ≠ i` (`main.tex:150-151`), whereas the Appendix A listing writes
  `old al.arr[i] = result.arr[i]` (`main.tex:561-562`). `ArrayList.set_arr_ne` formalizes the
  intended Section 2 frame condition for all `j < al.size` with `j ≠ i`.
