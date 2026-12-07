# Flexible Correct-by-Construction Programming (`arXiv:2211.15261v2`)

Lean 4 formalization of Tobias Runge, Tabea Bordis, Alex Potanin, Thomas Thüm, and Ina Schaefer,
*Flexible Correct-by-Construction Programming* (`arXiv:2211.15261v2`;
Logical Methods in Computer Science, Vol. 19(2:16), 2023).

## Source & Attribution

- **Title**: *Flexible Correct-by-Construction Programming*
- **Author(s)**: Tobias Runge, Tabea Bordis, Alex Potanin, Thomas Thüm, Ina Schaefer
- **Copyright**: Copyright © 2022 Tobias Runge, Tabea Bordis, Alex Potanin, Thomas Thüm, Ina Schaefer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2211.15261 (`arXiv:2211.15261v2`); DOI: https://doi.org/10.46298/lmcs-19(2:16)2023; Logical Methods in Computer Science, Volume 19, Issue 2 (June 7, 2023) lmcs:10384
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` file are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Formalization Notes

- **Section 3.1, `Listing 2` (`LMCS.tex:423`, `arXiv:2211.15261v2`)**: The prose introducing `Listing 2` (`LMCS.tex:409`) states that `Listing 2` refines block `B1` and *"repeat[s] the specification of that block"* from `Listing 1` (`LMCS.tex:383`), whose precondition is `list.size() > 0 && i == list.get(0) && j == 1` (`Papers.arxiv_2211_15261.maxElementB1Pre`). However, `Listing 2` (`LMCS.tex:423`) prints only `requires list.size() > 0;` (`Papers.arxiv_2211_15261.maxElementPre`), leaving `i` and `j` unconstrained on entry to the `while (j < list.size())` loop (`LMCS.tex:428-444`).
  - **Counterexample under shortened precondition**: `Papers.arxiv_2211_15261.maxElement_b1_fails_without_init` (`Papers/arxiv_2211_15261/MaxElementCaseStudy.lean`) constructs a concrete `MaxElementState` with `list = [5]`, `i = 0`, and `j = 2` (satisfying `maxElementPre`), showing under standard Lean axioms that both `HoareValid` and `Diamond` fail for `blockB1Body.substBlock "B2" blockB2Body` against `maxElementPost`, alongside the standing-hypothesis non-vacuity witness `Papers.arxiv_2211_15261.maxElement_pre_nonvacuous`.
  - **Repaired derivation**: `Papers.arxiv_2211_15261.maxElement_b1_framed_valid` and `Papers.arxiv_2211_15261.maxElement_b1_valid` formalize the refinement of `B1` under `Listing 1`'s full contract precondition `maxElementB1Pre`, completing the end-to-end derivation (`Papers.arxiv_2211_15261.maxElement_step1_framed_valid`, `Papers.arxiv_2211_15261.maxElement_final_valid`, `Papers.arxiv_2211_15261.maxElement_final_diamond`, and `Papers.arxiv_2211_15261.maxElement_concrete_witness`).

## Scope & Verification Summary

All formal definitions, operational semantics, type systems, Hoare-style refinement calculi,
flattening rules, soundness theorems, incremental Correctness-by-Construction (CbC) process
theorems, and running case studies from `arXiv:2211.15261v2` are formalized and proved in Lean
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry`s.
Non-mathematical prose, tool-implementation, user-study, empirical evaluation, and qualitative
comparison sections (Sections 1, 3.3–3.5, 4.3 evaluation summary, 5–7, and Appendix A) contain no
mathematical theorems and are outside formal scope.

- **Reusable Hoare Logic & Guarded Command Infrastructure (`PaperLib.Logic.HoareRefinement.GuardedCommand` & `PaperLib.Logic.HoareRefinement.Refinement`)**:
  Deeply embedded Guarded Command Language (`HoareRefinement.Stmt`) with total-correctness
  weakest-precondition calculus (`HoareRefinement.Wp`), Hoare validity
  (`HoareRefinement.HoareValid`), dynamic-logic termination (`HoareRefinement.Diamond`),
  refinement derivations (`HoareRefinement.CbCDerivation.sound`,
  `HoareRefinement.CbCDerivation.diamond`), and occurrence-scoped recursive block expansion
  (`Stmt.expandBlocks_sound`, `Stmt.substBlock_sound`).
- **Classic CbC, CbC-Block, and Hygienic Block Translation (`Section 2`, `Section 3`)**:
  Formalizes the 8 classic `CbC` refinement rules (`def:refinementRules`:
  `cbc_skip_iff`--`cbc_varProcCall_iff`, with parameter/return-variable witness
  `varProcCall_inc_witness`), block introduction (`blockIntro_iff`, `blockFramedIntro_iff`,
  `blockIntro_sound`, `blockFramedIntro_sound`), block instantiation (`blockInst_sound`,
  `blockFramedInst_sound`, `blockInst_diamond_of_det`, `blockInst_iff_of_det`,
  `blockInst_expand_sound`), hygienic $\alpha$-conversion (`BlockStmt.alphaConvert`,
  `blockExec_alphaConvert`), and scoped block-to-method translation (`BlockTranslation.methodView`,
  `BlockTranslation.writeAssignable`, `BlockTranslation.Valid`, `BlockTranslation.toMethodSpec`,
  `blockTranslation_call_iff`, `swapBlock_valid`, `swapBlock_call_valid`,
  `readOnlyOffset_valid`, `readOnlyOffset_call_valid`).
- **`maxElement` Case Study (`Section 3.1`, `Listings 1--4`)**:
  Formalizes the stepwise `maxElement` derivation (`maxElement_b2_valid`, `maxElement_b1_valid`,
  `maxElement_final_framed_valid_and_diamond`, `maxElement_final_valid`,
  `maxElement_final_diamond`, `maxElement_concrete_witness`) together with the compiling
  counterexample `maxElement_b1_fails_without_init` and non-vacuity witness
  `maxElement_pre_nonvacuous` for `Listing 2`'s shortened precondition (see `## Formalization Notes`).
- **`TraitCbC` Calculus, Flattening, and Soundness (`Section 4.2`)**:
  Formalizes `TraitCbC` abstract syntax, well-formedness (`WellFormedDecls`, `WellFormedProgram`),
  parametric specification logic (`AssertionLogic` with variable-occurrence tracking and
  renaming/refinement laws), behavioral contract refinement (`RefinesMethod`, comparing parameter
  types and $\alpha$-renaming formal parameter names to arbitrary fresh tuples per `def:mplus`),
  purely nominal subtyping (`InstanceOf`), hygienic combined typing and verification
  (`ExprHasTypeWith`, `ExprHasType`, `MethodOK`, `BodyOK`, `ProgramOK`), context monotonicity and
  lookup-refinement typing transfer (`SubTypeEnv`, `RefinesLookup`, `exprHasTypeWith_rename`,
  `exprHasTypeWith_mono_env`, `methodOK_of_instanceOf`, `methodOK_of_refinesLookup`),
  call-by-value operational reduction (`ReduceStep`, `ReduceSteps`, `not_reduceStep_of_isValue`),
  deterministic big-step trait flattening (`FlattensExpr`, `FlattensProg`), composition and
  abstraction correctness (`composition_correct`, `makeAbstract_correct`), whole-program soundness
  (`general_soundness`), and incremental CbC process soundness (`sound_cbc_process`).
- **`MaxE` and `MinE` Case Studies (`Section 4.1`, `Section 4.3`)**:
  Instantiates the parametric specification logic on a concrete first-order assertion language
  (`FOLFormula`, `FOLProof`, `folProof_consistent`) and Peano/list semantic domain (`ObjVal`),
  proves modular `BodyOK` and `ProgramOK` for `maxETrait1`--`maxETrait4`, `minETrait` (`minETrait_ok`,
  `Listing 10`, without auxiliary `minTail`), `maxEClassBody` (`cMaxE`), `ComposedMax`
  (`Listings 11--12`), and `minEClassBody` (`cMinE`, reusing `MaxETrait3.accessHead` without
  re-verifying its body), and verifies worked incremental CbC chains, $\alpha$-renamed method
  composition (`alphaRenamed_composeBody_ok`), conflict resolution via `makeAbstract`, and
  small-step reduction traces for both `MaxE` and `MinEClass`.

## Section-to-Module Mapping

| Paper Section / Artifact | Formalized Content | Lean Module |
| :--- | :--- | :--- |
| Section 2 (`def:refinementRules`, Fig. 1) | Guarded Command Language (`Stmt`), total-correctness `Wp` / `HoareValid`, `CbCDerivation.sound`, 8 `CbC` refinement rules (`cbc_skip_iff`--`cbc_varProcCall_iff`, `varProcCall_inc_witness`) | `PaperLib.Logic.HoareRefinement.GuardedCommand`, `PaperLib.Logic.HoareRefinement.Refinement`, & `Papers.arxiv_2211_15261.ClassicAndBlockCbC` |
| Section 3 (`Rule 1`, `Rule 2`, Sec. 3.2) | `CbC-Block` rules (`blockIntro_sound`, `blockFramedIntro_sound`, `blockInst_sound`, `blockFramedInst_sound`, `blockInst_iff_of_det`, `blockInst_expand_sound`), $\alpha$-conversion (`blockExec_alphaConvert`), scoped `BlockTranslation` (`methodView`, `writeAssignable`, `Valid`, `toMethodSpec`, `swapBlock_call_valid`, `readOnlyOffset_call_valid`) | `Papers.arxiv_2211_15261.ClassicAndBlockCbC` |
| Section 3.1 (`Listings 1--4`) | `maxElement` derivation (`maxElement_b2_valid`, `maxElement_b1_valid`, `maxElement_final_valid`, `maxElement_final_diamond`, `maxElement_concrete_witness`) and `Listing 2` precondition counterexample (`maxElement_b1_fails_without_init`, `maxElement_pre_nonvacuous`) | `Papers.arxiv_2211_15261.MaxElementCaseStudy` |
| Sections 4.2.1--4.2.3 (`f:syntax`, `f:typing`, `f:reduction`) | `TraitCbC` syntax, `WellFormedDecls`, `AssertionLogic`, `RefinesMethod`, nominal `InstanceOf`, `ExprHasTypeWith`, `ExprHasType`, `MethodOK`, `BodyOK`, `ProgramOK`, `ReduceStep`, `ReduceSteps`, `not_reduceStep_of_isValue` | `Papers.arxiv_2211_15261.TraitSyntaxAndTyping` |
| Sections 4.2.2--4.2.5 ($\alpha$-renaming infrastructure) | Fresh variable allocation (`exists_fresh_vars`), parameter $\alpha$-renaming (`refinesMethod_refl`, `refinesMethod_trans`, `refinesBody_refl`, `refinesBody_trans`), and variable-renaming typing preservation (`exprHasTypeWith_rename`, `exprHasTypeListWith_rename`) | `Papers.arxiv_2211_15261.TraitRenamingLemmas` |
| Sections 4.2.2--4.2.5 (`lemma:flattening`, `lemma:makeAbstract` typing) | Context monotonicity (`SubTypeEnv`, `exprHasTypeWith_mono_env`, `methodOK_of_instanceOf`, `bodyOK_of_instanceOf`) and lookup-refinement typing transfer (`instanceOf_inl_inr`, `RefinesLookup`, `methodOK_of_refinesLookup`) | `Papers.arxiv_2211_15261.TraitTypingRefinement` |
| Sections 4.2.4--4.2.5 (`def:allmeth`--`def:bodyabs`, `f:flattening`, `lemma:flattening`, `lemma:makeAbstract`, `theorem:soundness`, `theorem:cbcsound`) | `ComposeBody`, `FlattensExpr`, `FlattensProg`, determinism (`flattensExpr_det`, `flattensProg_det`), `composition_correct`, `makeAbstract_correct`, `general_soundness`, `sound_cbc_process` | `Papers.arxiv_2211_15261.TraitFlatteningAndSoundness` |
| Section 4.1 (`Listings 5--10`) | Concrete `FOLFormula` / `FOLProof` specification logic, `folProof_consistent`, `ObjVal` domain, `MaxE` & `MinE` ASTs and tables | `Papers.arxiv_2211_15261.TraitSpecificationModel` |
| Section 4.1 (`Listings 5--10`) | `maxETrait1_ok`--`maxETrait4_ok`, `minETrait_ok`, `maxEProgram_wellFormed`, `maxEProgram_program_wellFormed`, `maxEProgram_flattens`, `maxEProgram_sound`, `maxEClass_bodyOK`, `minEClass_composeBody`, `minEClass_bodyOK` | `Papers.arxiv_2211_15261.TraitCaseStudyVerification` |
| Sections 4.1, 4.2.5, 4.3 | Incremental `cbcProcessDecls` well-formedness (`cbcIncremental_wellFormed`, `maxE_cbcProcess_wellFormed`), direct `sound_cbc_process` instantiation (`cbcDirectProcess_sound`), `ComposedMax` (`composedMax_composeBody`, `composedMax_bodyOK`), $\alpha$-renamed composition (`alphaRenamed_composeBody_ok`), conflict resolution via `makeAbstract` (`conflictResolved_bodyOK`), and operational reduction traces (`maxE_reduces`, `maxE_singleton_reduces`, `maxE_triple_reduces`, `minE_reduces`, `minE_singleton_reduces`, `minE_triple_reduces`) | `Papers.arxiv_2211_15261.TraitExamples` |
