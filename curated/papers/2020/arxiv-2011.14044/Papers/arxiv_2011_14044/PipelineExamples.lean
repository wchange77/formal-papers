module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Lopes Soares, "A Deductive
   Verification Framework For Higher Order Programs", arXiv:2011.14044,
   https://arxiv.org/abs/2011.14044. Original paper copyright (c) 2020 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2011_14044.PipelineProofs
import Mathlib.Tactic.NormNum

/-!
# Automated GOSPEL `post` Emission and End-to-End Defunctionalization Benchmarks

Provides semantic interpretation of generated GOSPEL `post` formulas (`evalFOPost`), exact
characterization of Section 4.2 curried `post` predicate chaining (`defuncGospel_one_arg_eq`,
`defuncGospel_two_arg_eq`), the Section 4.1 benchmark witness (`section4BenchmarkExpr`,
`section4_emitted_posts`, `pipeline_nonvacuity`), and an end-to-end full Appendix E benchmark
program (`fullSchemeBenchmarkProgram`, `fullScheme_nonvacuity`) exercising `TypeDecl.alias`,
`TypeDecl.record`, `TypeDecl.adt`, `let rec`, general `matchExpr`, `n`-tuples, rational `float`
arithmetic, and GOSPEL `postApp` annotations.

## Main definitions

* `Papers.arxiv_2011_14044.evalFOPost`: Semantic interpretation of `FOPostFormula`.
* `Papers.arxiv_2011_14044.section4BenchmarkExpr`: Section 4.1 curried addition benchmark.
* `Papers.arxiv_2011_14044.fullSchemeBenchmarkProgram`: Full Appendix E + GOSPEL program.

## Main results

* `Papers.arxiv_2011_14044.defuncGospel_one_arg_eq`, `defuncGospel_two_arg_eq`: Automated GOSPEL
  `post` translation laws matching Section 4.2 (`main.tex:355-374`).
* `Papers.arxiv_2011_14044.section4_emitted_posts`, `pipeline_nonvacuity`: Section 4.1
  post-emission and simulation witnesses.
* `Papers.arxiv_2011_14044.fullScheme_nonvacuity`: End-to-end full-scheme witness.
-/

public section

namespace Papers.arxiv_2011_14044

/-! ### Semantic Interpretation and Section 4.2 GOSPEL `post` Emission Laws -/

/-- Semantic interpretation of `FOPostFormula` parameterized by a type-indexed `post` predicate
family `postPred arrowTy fnVal argVal resVal`. -/
@[expose]
def evalFOPost (tbl : ApplyTable)
    (postPred : (Ty × Ty) → FOVal → FOVal → FOVal → Prop)
    (env : List (String × FOVal)) (res : FOVal) : FOPostFormula → Prop
  | .true => True
  | .eq lhs rhs => ∃ v, FOEval tbl env lhs v ∧ FOEval tbl env rhs v
  | .eqResult rhs => FOEval tbl env rhs res
  | .and p q => evalFOPost tbl postPred env res p ∧ evalFOPost tbl postPred env res q
  | .imp p q => evalFOPost tbl postPred env res p → evalFOPost tbl postPred env res q
  | .forallVar x _ body => ∀ v : FOVal, evalFOPost tbl postPred ((x, v) :: env) res body
  | .postCall arrowTy fn arg r =>
      ∃ vf va vr, FOEval tbl env fn vf ∧ FOEval tbl env arg va ∧ FOEval tbl env r vr ∧
        postPred arrowTy vf va vr

/-- Exact compilation of a single-argument GOSPEL `post (g : τ₁ -> τ₂) a r` application
(`main.tex:364`). -/
theorem defuncGospel_one_arg_eq (Δ : TypeEnv) (g a r : Expr) (τ₁ τ₂ : Ty) :
    defuncGospelFormula Δ (.postApp g (.arrow τ₁ τ₂) [a] r) =
      .postCall (Δ.resolveTy τ₁, Δ.resolveTy τ₂)
        (specExprToFO g) (specExprToFO a) (specExprToFO r) := by
  rw [defuncGospelFormula_postApp, TypeEnv.resolveTy_arrow, List.map_singleton,
    defuncPostChain_one]
  rfl

/-- Exact compilation of a two-argument curried GOSPEL `post (g : τ₁ -> τ₂ -> τ₃) a₁ a₂ r`
application into a universally quantified chain (`main.tex:370`). -/
theorem defuncGospel_two_arg_eq (Δ : TypeEnv) (g a₁ a₂ r : Expr) (τ₁ τ₂ τ₃ : Ty) :
    defuncGospelFormula Δ (.postApp g (.arrow τ₁ (.arrow τ₂ τ₃)) [a₁, a₂] r) =
      .forallVar "var0" (Δ.resolveTy (.arrow τ₂ τ₃))
        (.imp
          (.postCall (Δ.resolveTy τ₁, Δ.resolveTy (.arrow τ₂ τ₃))
            (specExprToFO g) (specExprToFO a₁) (.var "var0"))
          (.postCall (Δ.resolveTy τ₂, Δ.resolveTy τ₃)
            (.var "var0") (specExprToFO a₂) (specExprToFO r))) := by
  rw [defuncGospelFormula_postApp, TypeEnv.resolveTy_arrow, TypeEnv.resolveTy_arrow,
    List.map_cons, List.map_singleton, defuncPostChain_cons, defuncPostChain_one,
    postVarName_zero]
  rfl

/-! ### Section 4.1 Benchmark (`section4BenchmarkExpr`, `section4_emitted_posts`) -/

/-- Section 4.1 benchmark expression (`main.tex:278-296`):
`let y = 10 in (fun (x : int) (z : int) : int -> x + y) 3 4`. -/
def section4BenchmarkExpr : Expr :=
  .letIn "y" .int (.intLit 10)
    (.app (.app
      (multiLam [("x", .int), ("z", .int)] .int (.binOp .add (.var "x") (.var "y")))
      (.intLit 3))
      (.intLit 4))

private theorem section4BenchmarkExpr_compiled :
    let fvsInner := freeVarList (.lam "z" .int .int (.binOp .add (.var "x") (.var "y")))
    let fvsOuter := freeVarList (.lam "x" .int (.arrow .int .int)
      (.lam "z" .int .int (.binOp .add (.var "x") (.var "y"))))
    defuncExpr VarTypeEnv.empty section4BenchmarkExpr [] =
      some (.letIn "y" (.intLit 10)
        (.applyCall (.int, .int)
          (.applyCall (.int, .arrow .int .int)
            (.ctor (.int, .arrow .int .int) 1 (fvsOuter.map FOExpr.var))
            (.intLit 3))
          (.intLit 4)),
        [⟨(.int, .int), 0, fvsInner, none, "z", .binOp .add (.var "x") (.var "y"), .true⟩,
         ⟨(.int, .arrow .int .int), 1, fvsOuter, none, "x",
            .ctor (.int, .int) 0 (fvsInner.map FOExpr.var),
            .eqResult (.ctor (.int, .int) 0 (fvsInner.map FOExpr.var))⟩]) := by
  rfl

/-- Automated GOSPEL `post` emission on `section4BenchmarkExpr`: the inner body entry carries
`postClause = .true`, while the outer closure-returning lambda entry emits
`result = K0 (fvs...)` (`main.tex:300, 316`). -/
theorem section4_emitted_posts :
    ∃ fo tbl e0 e1,
      defuncExpr VarTypeEnv.empty section4BenchmarkExpr [] = some (fo, tbl) ∧
      tbl = [e0, e1] ∧
      e0.postClause = .true ∧
      e1.postClause = .eqResult (.ctor (.int, .int) 0 (e0.capturedVars.map FOExpr.var)) := by
  refine ⟨_, _, _, _, section4BenchmarkExpr_compiled, rfl, rfl, rfl⟩

/-- Non-degenerate ground witness showing that `section4BenchmarkExpr` is well-typed, compiles via
`defuncExpr` into a 2-entry type-indexed `ApplyTable` (`int → int` and `int → (int → int)`),
and evaluates to `13` under both higher-order `HOEval` and first-order `FOEval`. -/
theorem pipeline_nonvacuity :
    HasType VarTypeEnv.empty section4BenchmarkExpr .int ∧
    ∃ fo tbl,
      defuncExpr VarTypeEnv.empty section4BenchmarkExpr [] = some (fo, tbl) ∧
      tbl.length = 2 ∧
      HOEval [] section4BenchmarkExpr (.int 13) ∧
      FOEval tbl [] fo (.int 13) := by
  have hbodyTy :
      HasType (((VarTypeEnv.empty.push "y" .int).push "x" .int).push "z" .int)
        (.binOp .add (.var "x") (.var "y")) .int := by
    refine .binOp (.var ?_) (.var ?_)
    · rw [VarTypeEnv.top_push_ne _ _ (by decide), VarTypeEnv.top_push_self]; rfl
    · rw [VarTypeEnv.top_push_ne _ _ (by decide), VarTypeEnv.top_push_ne _ _ (by decide),
        VarTypeEnv.top_push_self]; rfl
  have hinnerTy :
      HasType ((VarTypeEnv.empty.push "y" .int).push "x" .int)
        (.lam "z" .int .int (.binOp .add (.var "x") (.var "y"))) (.arrow .int .int) := by
    simpa using .lam (by simpa using hbodyTy)
  have houterTy :
      HasType (VarTypeEnv.empty.push "y" .int)
        (multiLam [("x", .int), ("z", .int)] .int (.binOp .add (.var "x") (.var "y")))
        (.arrow .int (.arrow .int .int)) := by
    simpa [multiLam_cons, multiLam_nil, multiLamTy_cons, multiLamTy_nil] using
      .lam (by simpa using hinnerTy)
  have happ1Ty :
      HasType (VarTypeEnv.empty.push "y" .int)
        (.app (multiLam [("x", .int), ("z", .int)] .int (.binOp .add (.var "x") (.var "y")))
          (.intLit 3))
        (.arrow .int .int) :=
    .app houterTy (.intLit _ 3)
  have ht : HasType VarTypeEnv.empty section4BenchmarkExpr .int := by
    simpa using .letIn (by simpa using .intLit _ 10) (by simpa using .app happ1Ty (.intLit _ 4))
  have hcomp := section4BenchmarkExpr_compiled
  have hho : HOEval [] section4BenchmarkExpr (.int 13) := by
    unfold section4BenchmarkExpr
    rw [multiLam_cons, multiLam_cons, multiLam_nil, multiLamTy_cons, multiLamTy_nil]
    refine .letIn (.intLit [] 10) ?_
    refine .app (.app (.lam _ _ _ _ _) (.intLit _ 3) (.lam _ _ _ _ _)) (.intLit _ 4) ?_
    have hxMem : "x" ∈ freeVarList (.lam "z" .int .int (.binOp .add (.var "x") (.var "y"))) :=
      (mem_freeVarList_iff _ _).mpr (by simp)
    have hyMemInner :
        "y" ∈ freeVarList (.lam "z" .int .int (.binOp .add (.var "x") (.var "y"))) :=
      (mem_freeVarList_iff _ _).mpr (by simp)
    have hyMemOuter :
        "y" ∈ freeVarList (.lam "x" .int (.arrow .int .int)
          (.lam "z" .int .int (.binOp .add (.var "x") (.var "y")))) :=
      (mem_freeVarList_iff _ _).mpr (by simp)
    have hlkX :
        lookupEnv (("z", HOVal.int 4) ::
          restrictEnv (freeVarList (.lam "z" .int .int (.binOp .add (.var "x") (.var "y"))))
            (("x", HOVal.int 3) ::
              restrictEnv
                (freeVarList (.lam "x" .int (.arrow .int .int)
                  (.lam "z" .int .int (.binOp .add (.var "x") (.var "y")))))
                [("y", HOVal.int 10)])) "x" = some (.int 3) := by
      rw [lookupEnv_cons_ne _ _ (by decide),
        lookupEnv_restrictEnv_of_mem (freeVarList_nodup _) hxMem, lookupEnv_cons_self]
    have hlkY :
        lookupEnv (("z", HOVal.int 4) ::
          restrictEnv (freeVarList (.lam "z" .int .int (.binOp .add (.var "x") (.var "y"))))
            (("x", HOVal.int 3) ::
              restrictEnv
                (freeVarList (.lam "x" .int (.arrow .int .int)
                  (.lam "z" .int .int (.binOp .add (.var "x") (.var "y")))))
                [("y", HOVal.int 10)])) "y" = some (.int 10) := by
      rw [lookupEnv_cons_ne _ _ (by decide),
        lookupEnv_restrictEnv_of_mem (freeVarList_nodup _) hyMemInner,
        lookupEnv_cons_ne _ _ (by decide),
        lookupEnv_restrictEnv_of_mem (freeVarList_nodup _) hyMemOuter, lookupEnv_cons_self]
    exact .binOp (.var hlkX) (.var hlkY) (evalBinOpHO_add 3 10)
  have hfo : FOEval _ [] _ (.int 13) := (defuncExpr_int_iff ht hcomp 13).mp hho
  exact ⟨ht, _, _, hcomp, by simp, hho, hfo⟩

/-! ### Full Appendix E Benchmark Program (`fullSchemeBenchmarkProgram`, `fullScheme_nonvacuity`) -/

/-- Closed expression exercising all Appendix E extensions (`TypeDecl.alias`, `TypeDecl.record`,
`TypeDecl.adt`, `letRec`, `matchExpr` on ADTs and `n`-tuples, rational `float` arithmetic, and
GOSPEL `postApp` annotation on `lamAnnot`). -/
def fullSchemeExpr : Expr :=
  .letRec "sumTo" "n" .int .int
    (.matchExpr (.var "n")
      [(.intLit 0, .intLit 0),
       (.wildcard, .binOp .add (.var "n")
         (.app (.var "sumTo") (.binOp .sub (.var "n") (.intLit 1))))])
    (.letIn "bx" (.named "box" [])
      (.record "box" [] [("scale", .floatLit (3 / 2))])
      (.letIn "o" (.named "optInt" [])
        (.adtCtor "SomeInt" [] [.intLit 2])
        (.matchExpr (.var "o")
          [(.ctor "NoneInt" [] [], .floatLit 0),
           (.ctor "SomeInt" [] [.var "k" .int],
             .letIn "applyOne" (.arrow (.arrow .int .int) .int)
               (.lamAnnot "f" (.arrow .int .int) .int
                 ⟨[], [.postApp (.var "f") (.arrow .int .int) [.var "k"] (.intLit 3)]⟩
                 (.app (.var "f") (.var "k")))
               (.matchExpr (.tuple [.var "applyOne", .proj (.var "bx") "scale"])
                 [(.tuple [.var "g" (.arrow (.arrow .int .int) .int), .var "s" .float],
                   .ite (.binOp .eq (.app (.var "g") (.var "sumTo")) (.intLit 3))
                     (.binOp .fmul (.var "s") (.floatLit 4))
                     (.floatLit 0))]))])))

/-- Full Appendix E top-level program pairing `TypeDecl.alias`, `TypeDecl.record`, `TypeDecl.adt`,
a top-level `let rec` definition, and `fullSchemeExpr`. -/
def fullSchemeBenchmarkProgram : Program :=
  [.typeDecl (.alias [] "scalar" .float),
   .typeDecl (.record [] "box" [("scale", .named "scalar" [])]),
   .typeDecl (.adt [] "optInt" [("NoneInt", []), ("SomeInt", [.int])]),
   .varDef ⟨true, "idInt", [("z", .int)], .int, none, .var "z"⟩,
   .expr fullSchemeExpr]

/-- Type environment resulting from `fullSchemeBenchmarkProgram`'s top-level declarations. -/
@[expose]
def fullSchemeTypeEnv : TypeEnv :=
  ((TypeEnv.empty.addDecl (.alias [] "scalar" .float)).addDecl
    (.record [] "box" [("scale", .named "scalar" [])])).addDecl
    (.adt [] "optInt" [("NoneInt", []), ("SomeInt", [.int])])

private theorem hoEval_sumTo_two (env : List (String × HOVal)) :
    let sumEnv := (restrictEnv ((freeVarList (.lam "n" .int .int
      (.matchExpr (.var "n")
        [(.intLit 0, .intLit 0),
         (.wildcard, .binOp .add (.var "n")
           (.app (.var "sumTo") (.binOp .sub (.var "n") (.intLit 1))))]))).filter
        (fun y ↦ decide (y ≠ "sumTo"))) env)
    let rc := HOVal.recClosure sumEnv "sumTo" "n" .int .int
      (.matchExpr (.var "n")
        [(.intLit 0, .intLit 0),
         (.wildcard, .binOp .add (.var "n")
           (.app (.var "sumTo") (.binOp .sub (.var "n") (.intLit 1))))])
    HOEval (("n", .int 2) :: ("sumTo", rc) :: sumEnv)
      (.matchExpr (.var "n")
        [(.intLit 0, .intLit 0),
         (.wildcard, .binOp .add (.var "n")
           (.app (.var "sumTo") (.binOp .sub (.var "n") (.intLit 1))))]) (.int 3) := by
  intro sumEnv rc
  have hrc1 : HOEval (("n", .int 1) :: ("sumTo", rc) :: sumEnv)
      (.app (.var "sumTo") (.binOp .sub (.var "n") (.intLit 1))) (.int 0) := by
    refine .appRec (.var rfl)
      (.binOp (.var rfl) (.intLit _ 1) rfl) ?_
    exact .matchExpr (.var rfl) (.matchHit rfl (.intLit _ 0))
  have hrc2 : HOEval (("n", .int 2) :: ("sumTo", rc) :: sumEnv)
      (.app (.var "sumTo") (.binOp .sub (.var "n") (.intLit 1))) (.int 1) := by
    refine .appRec (.var rfl)
      (.binOp (.var rfl) (.intLit _ 1) rfl) ?_
    refine .matchExpr (.var rfl) (.matchMiss rfl (.matchHit rfl ?_))
    exact .binOp (.var rfl) hrc1 rfl
  refine .matchExpr (.var rfl) (.matchMiss rfl (.matchHit rfl ?_))
  exact .binOp (.var rfl) hrc2 rfl

/-- End-to-end non-vacuity witness for the full Appendix E defunctionalization scheme and GOSPEL
`post` compiler: `fullSchemeExpr` is well-typed under `fullSchemeTypeEnv`, `defuncProgram` compiles
`fullSchemeBenchmarkProgram` into a 3-entry `ApplyTable`, `defuncExprWith` compiles
`fullSchemeExpr` into a 2-entry `ApplyTable` (a `let rec` entry and a `lamAnnot` entry with
GOSPEL `postCall`), and `fullSchemeExpr` evaluates to `.float 6` (`(3/2) * 4`) under both
`HOEval` and `FOEval`. -/
theorem fullScheme_nonvacuity :
    HasTypeWith fullSchemeTypeEnv VarTypeEnv.empty fullSchemeExpr .float ∧
    ∃ foItems tblProg foExpr tblExpr,
      defuncProgram fullSchemeBenchmarkProgram = some (foItems, tblProg) ∧
      defuncExprWith fullSchemeTypeEnv VarTypeEnv.empty fullSchemeExpr [] =
        some (foExpr, tblExpr) ∧
      tblProg.length = 3 ∧
      tblExpr.length = 2 ∧
      HOEval [] fullSchemeExpr (.float 6) ∧
      FOEval tblExpr [] foExpr (.float 6) := by
  have hinf : inferTypeWith fullSchemeTypeEnv VarTypeEnv.empty fullSchemeExpr = some .float := rfl
  have ht : HasTypeWith fullSchemeTypeEnv VarTypeEnv.empty fullSchemeExpr .float :=
    (inferTypeWith_eq_some_iff _ _ _ _).mp hinf
  rcases defuncExprWith_of_hasType ht [] tableWellFormed_nil with
    ⟨foExpr, tblExpr, _, hcompExpr, hlenExpr, _, hdef⟩
  have hho : HOEval [] fullSchemeExpr (.float 6) := by
    unfold fullSchemeExpr
    refine .letRec (.letIn (.record (.cons (.floatLit _ (3 / 2)) (.nil _))) ?_)
    refine .letIn (.adtCtor (.cons (.intLit _ 2) (.nil _))) ?_
    refine .matchExpr (.var rfl) (.matchMiss rfl (.matchHit rfl ?_))
    refine .letIn (.lamAnnot _ _ _ _ _ _) ?_
    refine .matchExpr (.tuple (.cons (.var rfl) (.cons (.proj (.var rfl) rfl) (.nil _))))
      (.matchHit rfl ?_)
    refine .iteTrue (.binOp (v₁ := .int 3) ?_ (.intLit _ 3) (by rw [evalBinOpHO_eq]; rfl)) ?_
    · refine .app (.var rfl) (.var rfl) ?_
      have hkMem : "k" ∈ freeVarList (.lamAnnot "f" (.arrow .int .int) .int
          ⟨[], [.postApp (.var "f") (.arrow .int .int) [.var "k"] (.intLit 3)]⟩
          (.app (.var "f") (.var "k"))) :=
        (mem_freeVarList_iff _ _).mpr (by simp)
      refine .appRec (v₂ := .int 2) (.var rfl) (.var ?_) ?_
      · rw [lookupEnv_cons_ne _ _ (by decide),
          lookupEnv_restrictEnv_of_mem (freeVarList_nodup _) hkMem]
        rfl
      · exact hoEval_sumTo_two []
    · have hmul : evalBinOpHO .fmul (.float (3 / 2)) (.float 4) = some (.float 6) := by
        rw [evalBinOpHO_fmul]
        norm_num
      exact .binOp (.var rfl) (.floatLit _ 4) hmul
  have henv : EnvRelOnWith tblExpr fullSchemeTypeEnv (freeVars fullSchemeExpr)
      VarTypeEnv.empty [] [] := by
    intro y _ σ hσ
    rw [VarTypeEnv.top_empty] at hσ
    cases hσ
  rcases defunc_sound_with hdef ht henv hho with ⟨fv, hfo, hrel⟩
  cases hrel
  have htblExprLen : tblExpr.length = 2 := by
    have hcalc : ∃ fo' e₀ e₁,
        defuncExprWith fullSchemeTypeEnv VarTypeEnv.empty fullSchemeExpr [] =
          some (fo', [e₀, e₁]) := ⟨_, _, _, rfl⟩
    rcases hcalc with ⟨fo', e₀, e₁, hEq⟩
    rw [hcompExpr] at hEq
    injection hEq with hp
    injection hp with _ htblEq
    simp [htblEq]
  have hcompProg :
      ∃ foItems tblProg,
        defuncProgram fullSchemeBenchmarkProgram = some (foItems, tblProg) ∧
        tblProg.length = 3 :=
    ⟨_, _, rfl, rfl⟩
  rcases hcompProg with ⟨foItems, tblProg, hprog, hprogLen⟩
  exact ⟨ht, foItems, tblProg, foExpr, tblExpr, hprog, hcompExpr, hprogLen, htblExprLen, hho, hfo⟩

end Papers.arxiv_2011_14044
