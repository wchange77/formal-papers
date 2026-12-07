# Certifying C Program Correctness with Respect to CH2O with VeriFast (`arXiv:2308.15567`)

Lean 4 (`v4.36.0`) formalization of Stefan Wils and Bart Jacobs, *"Certifying C program correctness with respect to CH2O with VeriFast"* (`arXiv:2308.15567`), proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Certifying C program correctness with respect to CH2O with VeriFast*
- **Author(s)**: Stefan Wils, Bart Jacobs
- **Copyright**: Copyright © 2023 Stefan Wils, Bart Jacobs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2308.15567 (`arXiv:2308.15567`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Architecture & Module Overview

All declarations live inside `namespace Papers.arxiv_2308_15567` and are re-exported by `Papers/arxiv_2308_15567.lean`:

- `Papers/arxiv_2308_15567/CoreC.lean`: C11 integer-rank architecture model (`Arch`, `lp64`), Core C types/type environments (`CType`, `TypeEnv`, `TypeEnv.Valid`), syntax (`CExpr`, `CStmt`, `FunEnv`, `FunEnv.Valid`, `CStmtTyped`), finite-domain heap memory (`Mem`) with separation algebra and fresh-address allocation, `ρ`-extended small-step operational semantics (`RCStep`, `RCStepStar`, `rcStepLTS` via `Cslib.LTS`), and small-step correctness (`ch2oRsExecFuncCorrect`, `ch2oRsExecProgCorrect`).
- `Papers/arxiv_2308_15567/CoreCAxiomatic.lean`: de Bruijn list store (`CH2OStore`), shallowly embedded separation logic (`Assert`, `assertStack`), step-indexed and full axiomatic semantics (`SafeN`, `ContSafeN`, `AxStmtN`, `AxStmt`) with `(R, J, T, C)` non-local control environments, loop unrolling (`ax_loop_unroll_step`, `ax_loop_unroll`), and small-step adequacy (`ax_stmt_adequate`).
- `Papers/arxiv_2308_15567/Vfcx.lean`: finite VeriFast Cx stores (`VfcxStore`), expressions (`VfcxExpr`), statements (`VfcxStmt`, `simplifyVfStmt`), checked and mathematical expression evaluation, and shallow symbolic execution (`forZs`, `produce`, `consume`, `vfcxSymExecStmt`, `vfcxSymExecFuncCorrect`, `vfcxSymExecProgCorrect`).
- `Papers/arxiv_2308_15567/VfcxCBSem.lean`: inductive terminating big-step semantics (`VfcxExecStmt`), coinductive diverging big-step semantics via `OrderHom.gfp` (`VfcxExecInfStmt`), `cbsem` correctness (`vfcxCbsemExecFuncCorrect`, `vfcxCbsemExecProgCorrect`), symbolic execution soundness (`vfcx_symexec_exec_func_sound`, `vfcx_symexec_exec_prog_sound`), and `simplifyVfStmt_exec_iff`.
- `Papers/arxiv_2308_15567/CH2OCBSem.lean`: CH2O Core C big-step expression evaluation (`UnopOk`, `BinopOk`, `CH2OEval`), terminating (`CH2OExecStmt`) and coinductive diverging (`CH2OExecInfStmt`) big-step semantics, and `ch2oCbsemExecFuncCorrect` / `ch2oCbsemExecProgCorrect`.
- `Papers/arxiv_2308_15567/Soundness.lean`: store/expression/statement relations (`StoreRel`, `ExprRelInt`, `ExprRelBool`, `StmtRel`), soundness of VeriFast `cbsem` with respect to CH2O big-step semantics (`vfcx_cbsem_to_ch2o_cbsem_exec_func`, `vfcx_cbsem_to_ch2o_cbsem_exec_prog`), soundness of CH2O big-step semantics with respect to CH2O small-step semantics (`ch2o_cbsem_to_ch2o_rs_exec_func`, `ch2o_cbsem_to_ch2o_rs_exec_prog`), and the end-to-end chain `vfcx_symexec_to_ch2o_rs_exec_prog`.
- `Papers/arxiv_2308_15567/Example.lean`: Section 2 certified `test_countdown.c` example (`countdown_ch2o_rs_correct`), certified diverging loop (`diverge_ch2o_rs_correct`), 2-parameter permuted-argument witness (`minFunc_ch2o_rs_correct`), and undefined-behavior sharpness theorems (`not_ch2oRsExecProgCorrect_divZero`, `not_ch2oRsExecProgCorrect_overflow`).

## Correspondence with Source Paper (`main.tex`)

| Source item (`main.tex`) | Lean declaration (`Papers.arxiv_2308_15567.*`) |
| :--- | :--- |
| Section 2 (`test_countdown.c`, L120–400) | `countdownVfStmt`, `countdownCh2oStmt`, `countdown_stmt_rel`, `countdown_symexec_correct`, `countdown_ch2o_rs_correct` |
| `simplify_vf_stmt` (L327) | `simplifyVfStmt`, `simplifyVfStmt_exec_iff` |
| Def `def:vfcx.expr` (L412–423) | `VfcxExpr`, `VfcxUnOp`, `VfcxBinOp` |
| Def `def:vfcx.stmt` (L425–453) | `VfcxStmt` |
| Def `def:store.store` (L460–469) | `VfcxStore` |
| Def `def:vfcx_symexec.exec_func_correct` (L475–485) | `vfcxSymExecFuncCorrect` |
| Def `def:vfcx_symexec.exec_prog_correct` (L487–496) | `vfcxSymExecProgCorrect` |
| Def `def:vfcx_cbsem.exec_stmt` (L506–516) | `VfcxExecStmt`, `VfcxOutcome` |
| Def `def:vfcx_cbsem.execinf_stmt` (L518–529) | `VfcxExecInfStmt` |
| Def `def:vfcx_cbsem.exec_func_correct` (L531–551) | `vfcxCbsemExecFuncCorrect` |
| Def `def:vfcx_cbsem.exec_prog_correct` (L552–561) | `vfcxCbsemExecProgCorrect` |
| Thm `thm:vfcx_symexec__vfcx_cbsem.exec_func_sound` (L565–575) | `vfcx_symexec_exec_func_sound` |
| Thm `thm:vfcx_symexec__vfcx_cbsem.exec_prog_sound` (L577–586) | `vfcx_symexec_exec_prog_sound` |
| Def `def:ch2o_store.store` (L599–608) | `CH2OStore` |
| Def `def:ch2o_cbsem.eval` (L612–636) | `CH2OEval`, `UnopOk`, `BinopOk` |
| Def `def:ch2o_cbsem.exec_stmt` (L640–655) | `CH2OExecStmt`, `CH2OOutcome` |
| Def `def:ch2o_cbsem.execinf_stmt` (L657–666) | `CH2OExecInfStmt` |
| Def `def:ch2o_cbsem.exec_func_correct` (L668–678) | `ch2oCbsemExecFuncCorrect`, `CH2OStoreTyped` |
| Def `def:ch2o_cbsem.exec_prog_correct` (L680–689) | `ch2oCbsemExecProgCorrect` |
| Def `store_rel` (L695–704) | `StoreRel` |
| Def `def:vfcx_cbsem__ch2o_cbsem.stmt_rel` (L708–731) | `StmtRel`, `ExprRelInt`, `ExprRelBool` |
| Thm `thm:vfcx_cbsem__ch2o_cbsem.exec_func` (L734–747) | `vfcx_cbsem_to_ch2o_cbsem_exec_func` |
| Thm `thm:vfcx_cbsem__ch2o_cbsem.exec_prog` (L749–759) | `vfcx_cbsem_to_ch2o_cbsem_exec_prog` |
| Def `def:ch2o_rs.exec_func_correct` (L771–785) | `ch2oRsExecFuncCorrect`, `RCStep`, `RCStepStar` |
| Def `def:ch2o_rs.exec_prog_correct` (L786–795) | `ch2oRsExecProgCorrect` |
| Thm `thm:ch2o_cbsem__ch2o_rs.exec_func` (L797–806) | `ch2o_cbsem_to_ch2o_rs_exec_func` |
| Def `def:assert_stack` (L809–818) | `assertStack` |
| Lemma (Loop unrolling in CH2O axiomatic semantics, L820–829) | `ax_loop_unroll`, `ax_loop_unroll_step` |
| Thm `thm:ch2o_cbsem__ch2o_rs.exec_prog` (L831–840) | `ch2o_cbsem_to_ch2o_rs_exec_prog` |

## Formalization Notes

- **Self-contained CH2O Core C mechanization**: In `main.tex`, the Coq definitions and statements are included via `\lstinputlisting` references to external `.v` files from the Zenodo artifact (`10.5281/zenodo.7479859`) and Robbert Krebbers's CH2O C11 Coq development. To make this Lean 4 formalization completely self-contained and unconditionally proved under standard Lean axioms, `CoreC.lean` and `CoreCAxiomatic.lean` formalize the C11 integer-rank model (`Arch`, `lp64`), Core C expressions/statements (`CExpr`, `CStmt`), finite-domain heap memory with indeterminate local initialization (`Val.vIndet`), `ρ`-extended small-step semantics (`RCStep`), shallowly embedded separation logic (`Assert`, `assertStack`, `(R, J, T, C)` continuations), loop unrolling (`ax_loop_unroll`), and small-step adequacy (`ax_stmt_adequate`) directly.
- **Coinductive divergence via greatest fixed points**: Both diverging big-step relations (`VfcxExecInfStmt` and `CH2OExecInfStmt`) are defined as greatest fixed points (`OrderHom.gfp`) of monotone one-step generators, avoiding any extra axioms while providing standard coinduction and unfolding principles.
- **Precondition `true` on `vfcx_cbsem_to_ch2o_cbsem_exec_func`**: Because CH2O big-step and small-step function correctness (`ch2oCbsemExecFuncCorrect` / `ch2oRsExecFuncCorrect`) quantify over all well-typed initial stores without a VeriFast precondition `p`, `vfcx_cbsem_to_ch2o_cbsem_exec_func` instantiates the VeriFast precondition to `VfcxExpr.eBool true` (matching Section 2.1, `main.tex:268`).
- **Non-vacuity and sharpness**: `Example.lean` verifies the Section 2 countdown program (`countdown_ch2o_rs_correct`), a diverging loop (`diverge_ch2o_rs_correct`), a 2-parameter permuted-argument function (`minFunc_ch2o_rs_correct` with `["b", "a"] ~ ["a", "b"]` and concrete valid `TypeEnv`/`FunEnv`/`HeapStackInit`), and negative sharpness witnesses showing that division by zero (`not_ch2oRsExecProgCorrect_divZero`) and LP64 signed overflow (`not_ch2oRsExecProgCorrect_overflow`) are rejected by `ch2oRsExecProgCorrect lp64`.
