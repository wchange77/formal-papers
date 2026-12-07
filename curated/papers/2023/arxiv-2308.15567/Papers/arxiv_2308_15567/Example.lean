module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Wils, Bart Jacobs, "Certifying C
   program correctness with respect to CH2O with VeriFast", arXiv:2308.15567,
   https://arxiv.org/abs/2308.15567. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15567.Soundness
import Mathlib.Data.Finset.Insert

/-!
# Section 2 Certified Countdown Example and Joint Non-Vacuity / Sharpness Witnesses

This module formalizes Section 2 of Stefan Wils and Bart Jacobs, *"Certifying C program
correctness with respect to CH2O with VeriFast"* (`arXiv:2308.15567`), together with
non-degenerate joint-hypothesis witnesses and negative undefined-behavior sharpness theorems.

## Main definitions

- `countdownVfStmt`, `countdownCh2oStmt`, `countdownPost`: VeriFast Cx and CH2O Core C ASTs
  of `tests/coq/test_countdown.c` (`main.tex:125-400`, Fig. 1).
- `divergeVfStmt`, `divergeCh2oStmt`: non-terminating loop (`while (1) {}`) certified UB-free.
- `minFuncVfStmt`, `minFuncCh2oStmt`: 2-parameter function (`min(a, b)`) with nontrivial
  argument permutation `["b", "a"] ~ ["a", "b"]`.
- `divZeroCh2oStmt`, `overflowCh2oStmt`: well-typed C programs exhibiting division-by-zero and
  LP64 signed-overflow undefined behavior.

## Main results

- `countdown_stmt_rel`, `countdown_symexec_correct`, `countdown_ch2o_rs_correct`: full
  end-to-end certified verification of `test_countdown.c` under `lp64`.
- `diverge_ch2o_rs_correct`: UB-freedom of a diverging program via coinductive `cbsem`.
- `minFunc_ch2o_rs_correct`: joint non-vacuity of the 3 function-level soundness theorems with
  `n = 2` parameters and nontrivial `List.Perm`.
- `not_ch2oRsExecProgCorrect_divZero`, `not_ch2oRsExecProgCorrect_overflow`: sharpness proofs
  confirming that UB programs are rejected by `ch2oRsExecProgCorrect lp64`.
-/

public section

namespace Papers.arxiv_2308_15567

/-! ### Section 2 Certified Example: `tests/coq/test_countdown.c` (`main.tex:125-400`) -/

/-- Postcondition `result == 0` for `test_countdown.c` (`main.tex:194`). -/
def countdownPost : VfcxExpr :=
  .eBinOp .eq (.eVar "result") (.eInt 0)

/-- VeriFast Cx AST of `test_countdown.c` (`main.tex:159-260`, Fig. 1):
```c
int x = 32767;
//@ invariant 0 <= x;
while (0 < x) { x = x - 1; }
return x;
``` -/
def countdownVfStmt : VfcxStmt :=
  .sLet "x" (.eInt 32767)
    (.sSeq
      (.sWhile
        (.eBinOp .lt (.eInt 0) (.eVar "x"))
        (.eBinOp .le (.eInt 0) (.eVar "x"))
        (.sAssign "x" (.eBinOp .sub (.eVar "x") (.eInt 1))))
      (.sReturn (.eVar "x")))

/-- CH2O Core C AST of `test_countdown.c` (`main.tex:339-354`). -/
def countdownCh2oStmt : CStmt :=
  .sLocal .int
    (.sComp
      (.sDo (.eAssign (.eVar 0) ((CExpr.eVal (.vInt 32767)).shift 0)))
      (.sComp
        (.sCatch
          (.sLoop
            (.sIf
              (.eBinOp .lt (.eVal (.vInt 0)) (.eLoad (.eVar 0)))
              (.sDo (.eAssign (.eVar 0)
                (.eBinOp .sub (.eLoad (.eVar 0)) (.eVal (.vInt 1)))))
              (.sThrow 0))))
        (.sReturn (some (.eLoad (.eVar 0))))))

/-- Establishing `StmtRel` between the VeriFast Cx and CH2O Core C ASTs of `test_countdown.c`
(Section 2.4.4, `main.tex:346-354`). -/
theorem countdown_stmt_rel : StmtRel [] countdownVfStmt countdownCh2oStmt := by
  refine .letStmt (by simp) .int ?_
  refine .seq ?_ (.ret (.var rfl))
  refine .whileStmt (.lt .int (.var rfl)) ?_
  exact .assign rfl (.sub (.var rfl) .int)

/-- Static typing proof that `countdownCh2oStmt` is a well-typed 0-parameter Core C body
under `lp64`. -/
theorem countdown_typed : CStmtTyped lp64 0 countdownCh2oStmt := by
  unfold countdownCh2oStmt
  rw [CExpr.shift_eVal]
  refine .localInt (.comp (.doExpr (.assignVar (by omega) (.val ?_))) ?_)
  · rw [lp64_inRange_iff]; omega
  · refine .comp (.catchStmt (.loop (.ifStmt ?_ ?_ .throw))) (.ret (.loadVar (by omega)))
    · exact .binOp (.val (lp64.inRange_zero)) (.loadVar (by omega))
    · exact .doExpr (.assignVar (by omega)
        (.binOp (.loadVar (by omega)) (.val (lp64.inRange_one))))

/-- Discharging the Symbolic Execution Proposition (SEP) for `test_countdown.c` under `lp64`
(Section 2.4.5, `main.tex:387-399`, mirroring Figure 1). -/
theorem countdown_symexec_correct :
    vfcxSymExecProgCorrect lp64 countdownVfStmt countdownPost := by
  rw [vfcxSymExecProgCorrect_iff]
  unfold countdownVfStmt countdownPost
  rw [vfcxSymExecStmt_let]
  have h32767 : lp64.inRange 32767 := (lp64_inRange_iff _).mpr ⟨by omega, by omega⟩
  refine ⟨by simp, 32767, by simp [h32767], ?_⟩
  rw [vfcxSymExecStmt_seq, vfcxSymExecStmt_while]
  refine ⟨?_, ?_⟩
  · rw [vfcxEvalProp_le]
    exact ⟨0, 32767, vfcxEvalMathInt_eInt _ 0, by simp, by omega⟩
  · rw [modVars_assign, forZsInDom_cons]
    have hxdom : "x" ∈ (VfcxStore.empty.insert "x" 32767).dom := by simp
    simp only [hxdom, ↓reduceIte]
    intro ς hς
    rw [forZsInDom_nil]
    have hςb : -2147483648 ≤ ς ∧ ς ≤ 2147483647 := (lp64_inRange_iff ς).mp hς
    intro hinv
    rw [vfcxEvalProp_le] at hinv
    rcases hinv with ⟨z1, z2, hz1, hz2, hle⟩
    simp only [vfcxEvalMathInt_eInt, Option.some.injEq] at hz1
    simp only [vfcxEvalMathInt_eVar, VfcxStore.lookup_insert_self, Option.some.injEq] at hz2
    subst hz1 hz2
    refine ⟨decide (0 < ς), ?_, ?_, ?_⟩
    · simp [lp64.inRange_zero, hς]
    · intro htrue
      have hpos : 0 < ς := of_decide_eq_true htrue
      rw [vfcxSymExecStmt_assign]
      refine ⟨by simp, ς - 1, ?_, ?_⟩
      · simp only [vfcxEvalInt_eBinOp_sub, vfcxEvalInt_eVar, VfcxStore.lookup_insert_self,
          hς, ↓reduceIte, vfcxEvalInt_eInt, lp64.inRange_one]
        exact evalCBinOp_sub_of_inRange hς lp64.inRange_one
          ((lp64_inRange_iff _).mpr ⟨by omega, by omega⟩)
      · rw [vfcxEvalProp_le]
        exact ⟨0, ς - 1, vfcxEvalMathInt_eInt _ 0, by simp, by omega⟩
    · intro hfalse
      have hle0 : ¬ (0 < ς) := of_decide_eq_false hfalse
      rw [vfcxSymExecStmt_return]
      refine ⟨ς, by simp [hς], ?_⟩
      rw [vfcxEvalProp_eq]
      exact ⟨ς, 0, by simp, vfcxEvalMathInt_eInt _ 0, by omega⟩

/-- **Certified End-to-End Correctness of `test_countdown.c`** (Section 2.4.5,
`main.tex:356-399`): proved by applying the three soundness theorems in reverse. -/
theorem countdown_ch2o_rs_correct : ch2oRsExecProgCorrect lp64 countdownCh2oStmt := by
  apply ch2o_cbsem_to_ch2o_rs_exec_prog lp64 countdownCh2oStmt
  apply vfcx_cbsem_to_ch2o_cbsem_exec_prog lp64 countdownVfStmt countdownPost countdownCh2oStmt
    countdown_stmt_rel
  exact vfcx_symexec_exec_prog_sound lp64 countdownVfStmt countdownPost countdown_symexec_correct

/-! ### Non-Terminating Program Certificate (`while (1) {}`) -/

/-- Diverging VeriFast Cx loop `while (true) {}` with loop invariant `true`. -/
def divergeVfStmt : VfcxStmt :=
  .sWhile (.eBool true) (.eBool true) .sSkip

/-- Corresponding CH2O Core C loop `catch (loop (if 1 then skip else throw 0))`. -/
def divergeCh2oStmt : CStmt :=
  .sCatch (.sLoop (.sIf (.eVal (.vInt 1)) .sSkip (.sThrow 0)))

/-- `StmtRel` witness for the diverging loop. -/
theorem diverge_stmt_rel : StmtRel [] divergeVfStmt divergeCh2oStmt :=
  .whileStmt .boolTrue .skip

/-- Symbolic execution accepts the diverging loop as UB-free. -/
theorem diverge_symexec_correct :
    vfcxSymExecProgCorrect lp64 divergeVfStmt (.eBool true) := by
  rw [vfcxSymExecProgCorrect_iff]
  unfold divergeVfStmt
  rw [vfcxSymExecStmt_while]
  refine ⟨by simp, ?_⟩
  rw [modVars_skip, forZsInDom_nil]
  intro _
  refine ⟨true, vfcxEvalBool_eBool _ _ _, ?_, fun h => by cases h⟩
  intro _
  rw [vfcxSymExecStmt_skip]
  simp

/-- Certified CH2O small-step UB-freedom of the diverging loop (`while (1) {}`). -/
theorem diverge_ch2o_rs_correct : ch2oRsExecProgCorrect lp64 divergeCh2oStmt :=
  vfcx_symexec_to_ch2o_rs_exec_prog lp64 divergeVfStmt (.eBool true) divergeCh2oStmt
    diverge_stmt_rel diverge_symexec_correct

/-! ### Multi-Parameter Joint Non-Vacuity Witness (`n = 2`, Nontrivial Permutation) -/

/-- VeriFast Cx 2-parameter function body computing `min(a, b)` (`if (a < b) return a; else
return b;`). -/
def minFuncVfStmt : VfcxStmt :=
  .sIf (.eBinOp .lt (.eVar "a") (.eVar "b")) (.sReturn (.eVar "a")) (.sReturn (.eVar "b"))

/-- CH2O Core C 2-parameter function body with parameter order `["b", "a"]` (so `"b"` is index 0
and `"a"` is index 1). -/
def minFuncCh2oStmt : CStmt :=
  .sIf (.eBinOp .lt (.eLoad (.eVar 1)) (.eLoad (.eVar 0)))
    (.sReturn (some (.eLoad (.eVar 1))))
    (.sReturn (some (.eLoad (.eVar 0))))

/-- Permutational equivalence `["b", "a"] ~ ({"a", "b"} : Finset String).toList`. -/
theorem minFunc_perm : ["b", "a"].Perm (["a", "b"].toFinset.toList) := by
  have h1 : ["b", "a"].Perm ["a", "b"] := List.Perm.swap "a" "b" []
  have h2 : ["a", "b"].Nodup := by decide
  have h3 : ["a", "b"].Perm (["a", "b"].toFinset.toList) := by
    refine (List.perm_ext_iff_of_nodup h2 (Finset.nodup_toList _)).mpr ?_
    intro x
    simp
  exact h1.trans h3

/-- `StmtRel` witness for the 2-parameter `min` function under permuted stack `["b", "a"]`. -/
theorem minFunc_stmt_rel : StmtRel ["b", "a"] minFuncVfStmt minFuncCh2oStmt :=
  .ifStmt (.lt (.var rfl) (.var rfl)) (.ret (.var rfl)) (.ret (.var rfl))

/-- Symbolic execution correctness of the 2-parameter `min` function under `lp64`. -/
theorem minFunc_symexec_correct :
    vfcxSymExecFuncCorrect lp64 ["a", "b"] (.eBool true) minFuncVfStmt (.eBool true) := by
  rw [vfcxSymExecFuncCorrect_iff]
  rw [forZs_cons]
  intro a ha
  rw [forZs_cons]
  intro b hb
  rw [forZs_nil]
  intro _
  unfold minFuncVfStmt
  rw [vfcxSymExecStmt_if]
  have hab : "a" ≠ "b" := by decide
  refine ⟨decide (a < b), ?_, ?_, ?_⟩
  · simp [hab, ha, hb]
  · intro _
    rw [vfcxSymExecStmt_return]
    exact ⟨a, by simp [hab, ha], by simp⟩
  · intro _
    rw [vfcxSymExecStmt_return]
    exact ⟨b, by simp [hb], by simp⟩

/-- Joint end-to-end correctness of the 2-parameter `min` function exercising all three
function-level soundness theorems (`vfcx_symexec_exec_func_sound`,
`vfcx_cbsem_to_ch2o_cbsem_exec_func`, `ch2o_cbsem_to_ch2o_rs_exec_func`). -/
theorem minFunc_ch2o_rs_correct : ch2oRsExecFuncCorrect lp64 2 minFuncCh2oStmt := by
  have hcb : vfcxCbsemExecFuncCorrect lp64 ["a", "b"].toFinset (.eBool true) minFuncVfStmt
      (.eBool true) :=
    vfcx_symexec_exec_func_sound lp64 ["a", "b"] (.eBool true) minFuncVfStmt (.eBool true)
      minFunc_symexec_correct
  have hch2o : ch2oCbsemExecFuncCorrect lp64 ["b", "a"].length minFuncCh2oStmt :=
    vfcx_cbsem_to_ch2o_cbsem_exec_func lp64 ["a", "b"].toFinset ["b", "a"] minFuncVfStmt
      (.eBool true) minFuncCh2oStmt minFunc_perm minFunc_stmt_rel hcb
  exact ch2o_cbsem_to_ch2o_rs_exec_func lp64 2 minFuncCh2oStmt hch2o

/-- Non-empty valid type environment declaring `main` and `min`. -/
def exampleTypeEnv : TypeEnv where
  compounds := fun _ => none
  funs
    | "main" => some ⟨[], .int⟩
    | "min" => some ⟨[.int, .int], .int⟩
    | _ => none

/-- Non-empty valid function environment containing `countdownCh2oStmt` and `minFuncCh2oStmt`. -/
def exampleFunEnv : FunEnv
  | "main" => some countdownCh2oStmt
  | "min" => some minFuncCh2oStmt
  | _ => none

/-- `exampleTypeEnv` is valid (`✓ Γ`). -/
theorem exampleTypeEnv_valid : exampleTypeEnv.Valid :=
  TypeEnv.Valid.of_forall fun _ _ h => by simp [exampleTypeEnv] at h

/-- `minFuncCh2oStmt` is well-typed with 2 `int` parameters under `lp64`. -/
theorem minFunc_typed : CStmtTyped lp64 2 minFuncCh2oStmt :=
  .ifStmt (.binOp (.loadVar (by omega)) (.loadVar (by omega)))
    (.ret (.loadVar (by omega))) (.ret (.loadVar (by omega)))

/-- `exampleFunEnv` is valid under `exampleTypeEnv` (`Γ ⊢ δ`). -/
theorem exampleFunEnv_valid : exampleFunEnv.Valid lp64 exampleTypeEnv := by
  refine FunEnv.Valid.of_forall fun f s hf => ?_
  unfold exampleFunEnv at hf
  split at hf
  · cases hf
    exact ⟨⟨[], .int⟩, rfl, countdown_typed⟩
  · cases hf
    exact ⟨⟨[.int, .int], .int⟩, rfl, minFunc_typed⟩
  · cases hf

/-- Concrete 2-variable heap initialization witness for `HeapStackInit lp64 2`. -/
theorem heapStackInit_two_witness :
    HeapStackInit lp64 2 [10, 20]
      ((Mem.empty.insert 10 (.vInt 42)).insert 20 (.vInt (-7))) := by
  refine HeapStackInit.of_parts rfl (by decide) ?_
  intro a ha
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl
  · refine ⟨42, ?_, (lp64_inRange_iff 42).mpr ⟨by omega, by omega⟩⟩
    rw [Mem.cells_insert_of_ne _ (by decide), Mem.cells_insert_self]
  · refine ⟨-7, Mem.cells_insert_self _ _ _, (lp64_inRange_iff (-7)).mpr ⟨by omega, by omega⟩⟩

/-! ### Sharpness Witnesses: Undefined Behavior Programs Are Rejected -/

/-- Well-typed Core C program performing division by zero (`return 1 / 0;`). -/
def divZeroCh2oStmt : CStmt :=
  .sReturn (some (.eBinOp .div (.eVal (.vInt 1)) (.eVal (.vInt 0))))

/-- `divZeroCh2oStmt` is statically well-typed under `lp64`. -/
theorem divZero_typed : CStmtTyped lp64 0 divZeroCh2oStmt :=
  .ret (.binOp (.val lp64.inRange_one) (.val lp64.inRange_zero))

/-- Sharpness witness: division by zero gets stuck immediately in `RCStep`, so
`divZeroCh2oStmt` is **not** `ch2oRsExecProgCorrect lp64`. -/
theorem not_ch2oRsExecProgCorrect_divZero : ¬ ch2oRsExecProgCorrect lp64 divZeroCh2oStmt := by
  intro hcorr
  rw [ch2oRsExecProgCorrect_iff] at hcorr
  have hres := hcorr TypeEnv.empty FunEnv.empty Mem.empty TypeEnv.valid_empty
    (FunEnv.valid_empty lp64 TypeEnv.empty) divZero_typed
    (CState.init divZeroCh2oStmt Mem.empty) Relation.ReflTransGen.refl
  rcases hres with ⟨S', hstep⟩ | ⟨z, m, _, heq⟩
  · rw [CState.init_eq] at hstep
    cases hstep with
    | retDown heval =>
      simp only [evalRVal_eBinOp, evalRVal_eVal_vInt,
        lp64.inRange_one, lp64.inRange_zero, ↓reduceIte, evalCBinOp_div_zero] at heval
      cases heval
  · rw [CState.init_eq, CState.retVal_eq] at heq
    cases heq

/-- Well-typed Core C program exhibiting signed integer overflow (`return 2147483647 + 1;`)
under `lp64`. -/
def overflowCh2oStmt : CStmt :=
  .sReturn (some (.eBinOp .add (.eVal (.vInt 2147483647)) (.eVal (.vInt 1))))

/-- `overflowCh2oStmt` is statically well-typed under `lp64`. -/
theorem overflow_typed : CStmtTyped lp64 0 overflowCh2oStmt :=
  .ret (.binOp (.val ((lp64_inRange_iff 2147483647).mpr ⟨by omega, by omega⟩))
    (.val lp64.inRange_one))

/-- Sharpness witness: LP64 signed overflow (`2147483647 + 1`) gets stuck in `RCStep`, so
`overflowCh2oStmt` is **not** `ch2oRsExecProgCorrect lp64`. -/
theorem not_ch2oRsExecProgCorrect_overflow : ¬ ch2oRsExecProgCorrect lp64 overflowCh2oStmt := by
  intro hcorr
  rw [ch2oRsExecProgCorrect_iff] at hcorr
  have hres := hcorr TypeEnv.empty FunEnv.empty Mem.empty TypeEnv.valid_empty
    (FunEnv.valid_empty lp64 TypeEnv.empty) overflow_typed
    (CState.init overflowCh2oStmt Mem.empty) Relation.ReflTransGen.refl
  rcases hres with ⟨S', hstep⟩ | ⟨z, m, _, heq⟩
  · rw [CState.init_eq] at hstep
    cases hstep with
    | retDown heval =>
      have hmax : lp64.inRange 2147483647 := (lp64_inRange_iff _).mpr ⟨by omega, by omega⟩
      have hnot : ¬ lp64.inRange (2147483647 + 1) := by
        rw [lp64_inRange_iff]; omega
      simp only [evalRVal_eBinOp, evalRVal_eVal_vInt, hmax, lp64.inRange_one, ↓reduceIte,
        evalCBinOp_add_of_not_inRange hnot] at heval
      cases heval
  · rw [CState.init_eq, CState.retVal_eq] at heq
    cases heq

end Papers.arxiv_2308_15567
