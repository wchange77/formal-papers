module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Niels Mommen, Bart Jacobs, "Verifying C++
   Dynamic Binding", arXiv:2306.02073, https://arxiv.org/abs/2306.02073. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_02073.Soundness

/-!
# Counterexample 2: Unsubstituted Destructor Postcondition (`HDestruct`, `HDelete`, §3.5)

This module formalizes the second source-paper discrepancy witness documented in `README.md`
(`## Formalization Notes`): in `main.tex`, the rules `HDestruct`
(line 411), `HDelete` (line 420), and the destructor verification obligation `P_0 = Q` (line 527)
omit the receiver and dynamic-type substitution `[o/this, C/θ]` (or `[o/this, C'/θ]`) on the
destructor postcondition `Q`, whereas behavioral subtyping (lines 462, 959) applies it to both `P`
and `Q`.

On the minimal 1-class program `dtorPostProg` whose destructor `~B()` has specification
`req dyn(this, θ)` `ens (θ = "B")`:

- Under the repaired calculus (`Logic.lean`), `dtorPostProg` is well-formed, verified
  (`dtorPostProg_correct`), and terminates cleanly (`dtorPostProg_terminates`).
- Under literal `P_0 = Q` (`main.tex:527`), the body of `~B()` is unverifiable
  (`literal_dtor_post_unverifiable`).
- Combining substituted `DtorCorrect` (`main.tex:462, 959`) with literal unsubstituted `HDelete`
  (`main.tex:420`) yields `{true} dtorPostProg.main {false}` (`literal_hdelete_unsound`),
  refuting Lemma 4 (`main_soundness_lemma`) since `dtorPostProg.main` terminates.

## Main definitions

- `dtorPostClsB`, `dtorPostProg`: minimal 1-class counterexample program.
- `LiteralDeleteHoareCmd`: command Hoare judgment identical to `HoareCmd` except `delete` omits
  `substDtor o C'` on `cls.dtor.ens` (literal `HDelete`, `main.tex:420`).

## Main results

- `dtorPostProg_wellFormed`, `dtorPostProg_correct`, `dtorPostProg_terminates`.
- `literal_dtor_post_unverifiable`: literal `P_0 = Q` (`main.tex:527`) makes `~B()` unverifiable.
- `literal_hdelete_unsound`: literal `HDelete` (`main.tex:420`) derives `{true} main {false}` for
  the terminating program `dtorPostProg`.
-/

public section

namespace Papers.arxiv_2306_02073

/-! ### Minimal 1-Class Program `dtorPostProg` -/

/-- Class `B` with `~B()` postcondition `θ = "B"`. -/
@[expose] public def dtorPostClsB : ClassDecl :=
  { name := "B"
    bases := []
    fields := []
    preds := []
    ctor :=
      { params := []
        req := .true
        ens := .dyn (.var varThis) (.lit (.cls "B"))
        baseInits := []
        body := .skip }
    dtor :=
      { req := .dyn (.var varThis) (.var varTheta)
        ens := .eq (.var varTheta) (.lit (.cls "B"))
        body := .skip }
    methods := [] }

/-- Minimal 1-class program `let b := new B() in delete b`. -/
@[expose] public def dtorPostProg : Program :=
  { classes := [dtorPostClsB]
    main := .letIn "b" (.new "B" []) (.delete (.var "b")) }

private theorem dtorPostProg_no_directBase {C B : ClassName} :
    ¬ DirectBase dtorPostProg C B := by
  rintro ⟨cls, hcls, _, hB⟩
  simp only [dtorPostProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
  subst hcls
  simp [dtorPostClsB] at hB

/-- `dtorPostProg` is well-formed. -/
theorem dtorPostProg_wellFormed : dtorPostProg.WellFormed where
  classes_nodup := by decide
  bases_declared := by
    intro cls hcls B hB
    simp only [dtorPostProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
    subst hcls; simp [dtorPostClsB] at hB
  bases_nodup := by
    intro cls hcls
    simp only [dtorPostProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
    subst hcls; decide
  bases_acyclic := by
    intro C hcy
    rcases Relation.TransGen.head'_iff.mp hcy with ⟨B, hCB, _⟩
    exact dtorPostProg_no_directBase hCB
  fields_nodup := by
    intro cls hcls
    simp only [dtorPostProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
    subst hcls; decide
  preds_nodup := by
    intro cls hcls
    simp only [dtorPostProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
    subst hcls; decide
  methods_nodup := by
    intro cls hcls
    simp only [dtorPostProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
    subst hcls; decide
  ctor_inits_match := by
    intro cls hcls
    simp only [dtorPostProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
    subst hcls; decide
  overrides_all_base_methods := by
    intro cls hcls B hB
    simp only [dtorPostProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
    subst hcls; simp [dtorPostClsB] at hB
  ctor_params_nodup := by
    intro cls hcls
    simp only [dtorPostProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
    subst hcls; decide
  ctor_ens_no_result := by
    intro cls hcls
    simp only [dtorPostProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
    subst hcls
    simp [dtorPostClsB, Asn.noVar_dyn, AExpr.noVar_var, AExpr.noVar_lit, varResult_eq, varThis_eq]
  method_params_nodup := by
    intro cls hcls m hm
    simp only [dtorPostProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
    subst hcls; simp [dtorPostClsB] at hm
  pred_params_nodup := by
    intro cls hcls p hp
    simp only [dtorPostProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
    subst hcls; simp [dtorPostClsB] at hp

private theorem dtorPostProg_dtype_B (o : ObjPtr) (hst : o.staticType = "B") (C' : ClassName) :
    dtype dtorPostProg o C' = {Resource.dyn o C'} := by
  have hb : dtorPostProg.bases o.staticType = [] := by rw [hst]; rfl
  rw [dtype_eq_val, dtypeSet_eq_aux]
  change (dtypeSetAux dtorPostProg 1 o C').val = {Resource.dyn o C'}
  rw [dtypeSetAux_succ, hb]
  rfl

private theorem dtorPostProg_validPtr_staticType {o : ObjPtr}
    (hval : ValidPtr dtorPostProg o) : o.staticType = "B" := by
  cases hval with
  | alloc h =>
      rcases h with ⟨cls, hcls, hname⟩
      simp only [dtorPostProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
      subst hcls; exact hname.symm
  | sub _ hdb => exact absurd hdb dtorPostProg_no_directBase

private theorem dtorPostWeaken_id {P : Asn} : AsnWeaken dtorPostProg P P :=
  .imply fun _ _ h => h

/-- Under the repaired calculus (`Logic.lean`), `dtorPostProg` is accepted as `ProgramCorrect`. -/
theorem dtorPostProg_correct : ProgramCorrect dtorPostProg := by
  refine ⟨dtorPostProg_wellFormed, ?_, ?_⟩
  · intro cls hcls
    simp only [dtorPostProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
    subst hcls
    refine ⟨?_, ⟨fun C' hC' => by simp [dtorPostClsB] at hC', ?_⟩,
      fun md hmd => by simp [dtorPostClsB] at hmd,
      fun B hB => by simp [dtorPostClsB] at hB⟩
    · -- B() constructor
      intro o vs _ _ hlen
      cases vs with
      | cons _ _ => simp [dtorPostClsB] at hlen
      | nil =>
          refine ⟨.true, .nil, ?_⟩
          change HoareCmd dtorPostProg
            (.sep (.sep .true .true) (.dyn (.lit (.val (.obj o))) (.lit (.cls "B"))))
            .skip (.dyn (.lit (.val (.obj o))) (.lit (.cls "B")))
          refine .conseq ?_ .skip dtorPostWeaken_id
          exact .imply fun _ _ h => by
            rw [sat_sep] at h
            rcases h with ⟨h₁, h₂, rfl, _, hdyn⟩
            rw [sat_dyn] at hdyn ⊢
            rcases hdyn with ⟨o₁, C₁, o', ha, hb, hval, hdc, hle⟩
            exact ⟨o₁, C₁, o', ha, hb, hval, hdc, le_trans hle (Multiset.le_add_left h₂ h₁)⟩
    · -- ~B() destructor (with substituted `Q.substDtor o "B"` = `"B" = "B"`)
      intro o _ _
      refine ⟨.eq (.lit (.cls "B")) (.lit (.cls "B")), ?_, .nil⟩
      change HoareCmd dtorPostProg (.dyn (.lit (.val (.obj o))) (.lit (.cls "B"))) .skip
        (.sep (.sep (.eq (.lit (.cls "B")) (.lit (.cls "B"))) .true)
          (.dyn (.lit (.val (.obj o))) (.lit (.cls "B"))))
      refine .conseq ?_ .skip dtorPostWeaken_id
      exact .imply fun _ _ h => by
        rw [sat_sep]
        refine ⟨0, _, (Multiset.zero_add _).symm, ?_, h⟩
        rw [sat_sep]
        exact ⟨0, 0, (Multiset.zero_add _).symm,
          (sat_eq _ _ _ _ _).mpr ⟨.cls "B", .cls "B", rfl, rfl, rfl⟩,
          (sat_true _ _ _).mpr trivial⟩
  · -- dtorPostProg.main
    change HoareCmd dtorPostProg .true (.letIn "b" (.new "B" []) (.delete (.var "b"))) .true
    have hnew := HoareExpr.new (prog := dtorPostProg) (C := "B") (cls := dtorPostClsB) (vs := [])
      (by simp [dtorPostProg]) rfl rfl
    change HoareExpr dtorPostProg .true (.new "B" []) _ at hnew
    refine .letIn hnew fun v => ?_
    simp only [Cmd.subst_eq_substEnv, Cmd.substEnv_delete, Expr.substEnv_var]
    change HoareCmd dtorPostProg _ (.delete (.val v)) .true
    cases v with
    | null =>
        refine .conseq ?_ .false_ dtorPostWeaken_id
        exact .imply fun _ _ h => by
          change Sat dtorPostProg _ _
            (.sep (.dyn (.lit (.val .null)) (.lit (.cls "B")))
              (.cted (.lit (.val .null)) (.lit (.cls "B")))) at h
          rw [sat_sep] at h
          rcases h with ⟨_, _, _, _, hct⟩
          rw [sat_cted] at hct
          rcases hct with ⟨_, _, _, h1, _⟩
          cases h1
    | obj o =>
        by_cases hB : o.staticType = "B"
        · have hdel := HoareCmd.delete (prog := dtorPostProg) (o := o) (C := "B") (C' := "B")
            (cls := dtorPostClsB) (by simp [dtorPostProg]) rfl hB
          change HoareCmd dtorPostProg
            (.sep (.cted (.lit (.val (.obj o))) (.lit (.cls "B")))
              (.dyn (.lit (.val (.obj o))) (.lit (.cls "B"))))
            (.delete (.val (.obj o)))
            (.eq (.lit (.cls "B")) (.lit (.cls "B"))) at hdel
          refine .conseq ?_ hdel (.imply fun _ _ _ => (sat_true _ _ _).mpr trivial)
          exact .imply fun _ _ h => by
            change Sat dtorPostProg _ _
              (.sep (.dyn (.lit (.val (.obj o))) (.lit (.cls "B")))
                (.cted (.lit (.val (.obj o))) (.lit (.cls "B")))) at h
            rw [sat_sep] at h ⊢
            rcases h with ⟨h₁, h₂, rfl, h1, hct⟩
            exact ⟨h₂, h₁, Multiset.add_comm h₁ h₂, hct, h1⟩
        · refine .conseq ?_ .false_ dtorPostWeaken_id
          exact .imply fun _ _ h => by
            change Sat dtorPostProg _ _
              (.sep (.dyn (.lit (.val (.obj o))) (.lit (.cls "B")))
                (.cted (.lit (.val (.obj o))) (.lit (.cls "B")))) at h
            rw [sat_sep] at h
            rcases h with ⟨_, _, _, _, hct⟩
            rw [sat_cted] at hct
            simp only [evalAExpr_lit, Option.some.injEq, AVal.val.injEq, Val.obj.injEq] at hct
            rcases hct with ⟨_, _, _, rfl, _, hval, _, _⟩
            exact (sat_false _ _ _).mpr (hB (dtorPostProg_validPtr_staticType hval))

/-- `dtorPostProg.main` terminates cleanly from the empty heap `0` in `{Resource.alloc 0}`. -/
theorem dtorPostProg_terminates : EvalCmd dtorPostProg 0 dtorPostProg.main {Resource.alloc 0} := by
  change EvalCmd dtorPostProg 0 (.letIn "b" (.new "B" []) (.delete (.var "b"))) {Resource.alloc 0}
  refine .letIn (v := .obj (.alloc 0 "B")) (h₁ := {Resource.alloc 0} +
      dtype dtorPostProg (.alloc 0 "B") "B" + {Resource.cted (.alloc 0 "B") "B"}) ?_ ?_
  · refine .new (id := 0) (by simp) ?_
    rw [Multiset.zero_add]
    refine .construct (cls := dtorPostClsB) (vs := []) (by simp [dtorPostProg]) rfl .nil rfl
      .nil ?_
    change EvalCmd dtorPostProg
      ({Resource.alloc 0} + 0 + dtype dtorPostProg (.alloc 0 "B") "B") .skip _
    rw [Multiset.add_zero]
    exact .skip
  · simp only [Cmd.subst_eq_substEnv, Cmd.substEnv_delete, Expr.substEnv_var]
    change EvalCmd dtorPostProg _ (.delete (.val (.obj (.alloc 0 "B")))) _
    refine .deleteObj (.refl (by rfl)) .val ?_
    refine .destruct (cls := dtorPostClsB) (fvals := []) (by simp [dtorPostProg]) rfl rfl ?_ .nil
    change EvalCmd dtorPostProg _ .skip
      ({Resource.alloc 0} + dtype dtorPostProg (.alloc 0 "B") "B" + 0)
    rw [Multiset.add_zero]
    exact .skip

/-- `dtorPostProg.main` does not diverge from the empty heap `0`. -/
theorem dtorPostProg_no_div : ¬ DivCmd dtorPostProg 0 dtorPostProg.main := by
  intro hdiv
  change DivCmd dtorPostProg 0 (.letIn "b" (.new "B" []) (.delete (.var "b"))) at hdiv
  cases (divSet_iff dtorPostProg).mp hdiv with
  | letE hdivE =>
      cases (divSet_iff dtorPostProg).mp hdivE with
      | new _ hdivCtor =>
          cases (divSet_iff dtorPostProg).mp hdivCtor with
          | ctorArgs hargs => cases hargs
          | ctorBases hcls _ _ _ hbases =>
              simp only [dtorPostProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
              subst hcls; simp only [dtorPostClsB] at hbases; cases hbases
          | ctorBody hcls _ _ _ _ hbody =>
              simp only [dtorPostProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
              subst hcls
              change DivCmd dtorPostProg _ .skip at hbody
              cases (divSet_iff dtorPostProg).mp hbody
  | letC he hdivC =>
      cases he with
      | new _ hct =>
          cases hct with
          | construct hcls _ hargs _ hbases hbody =>
              simp only [dtorPostProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
              subst hcls
              cases hargs; cases hbases
              change EvalCmd dtorPostProg _ .skip _ at hbody
              cases hbody
              simp only [Cmd.subst_eq_substEnv, Cmd.substEnv_delete, Expr.substEnv_var] at hdivC
              change DivCmd dtorPostProg _ (.delete (.val (.obj _))) at hdivC
              cases (divSet_iff dtorPostProg).mp hdivC with
              | deleteE hdivV => cases (divSet_iff dtorPostProg).mp hdivV
              | deleteDtor _ _ hdivDtor =>
                  cases (divSet_iff dtorPostProg).mp hdivDtor with
                  | dtorBody hcls' _ hbody' =>
                      simp only [dtorPostProg, List.mem_cons, List.not_mem_nil, or_false] at hcls'
                      subst hcls'
                      change DivCmd dtorPostProg _ .skip at hbody'
                      cases (divSet_iff dtorPostProg).mp hbody'
                  | dtorBases hcls' _ _ _ hbases' =>
                      simp only [dtorPostProg, List.mem_cons, List.not_mem_nil, or_false] at hcls'
                      subst hcls'
                      simp only [dtorPostClsB, List.reverse_nil] at hbases'
                      cases hbases'

/-! ### Unverifiability Under Literal `P₀ = Q` (`main.tex:527`) -/

/-- Under literal `main.tex:527` (which omits `[o/this, C/θ]` on `Q`), the sound destructor `~B()`
of `dtorPostProg` cannot satisfy its verification obligation, because `θ` remains a free variable
in `Q = (θ = "B")`. -/
theorem literal_dtor_post_unverifiable :
    ¬ HoareCmd dtorPostProg
        (dtorPostClsB.dtor.req.substDtor (.alloc 0 "B") "B")
        (dtorPostClsB.dtor.body.substThis (.alloc 0 "B"))
        (.sep (.sep dtorPostClsB.dtor.ens (fieldAnyAsn (.alloc 0 "B") []))
          (.dyn (.lit (.val (.obj (.alloc 0 "B")))) (.lit (.cls "B")))) := by
  intro hhoare
  have hval0 : ValidPtr dtorPostProg (.alloc 0 "B") :=
    .alloc ⟨dtorPostClsB, by simp [dtorPostProg], rfl⟩
  have hpre : Satisfies dtorPostProg {Resource.dyn (.alloc 0 "B") "B"}
      (dtorPostClsB.dtor.req.substDtor (.alloc 0 "B") "B") := by
    change Satisfies dtorPostProg {Resource.dyn (.alloc 0 "B") "B"}
      (.dyn (.lit (.val (.obj (.alloc 0 "B")))) (.lit (.cls "B")))
    rw [satisfies_dyn]
    refine ⟨.alloc 0 "B", "B", .alloc 0 "B", rfl, rfl, hval0, .refl rfl, ?_⟩
    rw [dtorPostProg_dtype_B (.alloc 0 "B") rfl "B"]
  have hsem := hoareCmd_sound dtorPostProg_correct hhoare {Resource.dyn (.alloc 0 "B") "B"} 0 hpre
  simp only [Multiset.add_zero] at hsem
  rcases hsem with hdiv | ⟨h', _, hpost⟩
  · change DivCmd dtorPostProg _ .skip at hdiv
    cases (divSet_iff dtorPostProg).mp hdiv
  · rw [satisfies_sep] at hpost
    rcases hpost with ⟨_, _, _, h1, _⟩
    rw [satisfies_sep] at h1
    rcases h1 with ⟨_, _, _, heq, _⟩
    change Satisfies dtorPostProg _ (.eq (.var varTheta) (.lit (.cls "B"))) at heq
    rw [satisfies_eq] at heq
    rcases heq with ⟨_, _, hnone, _, _⟩
    cases hnone

/-! ### Unsoundness of Literal Unsubstituted `HDelete` (`main.tex:420`) -/

/-- Command Hoare judgment identical to `HoareCmd` except `delete` omits `[o/this, C'/θ]` on the
destructor postcondition `cls.dtor.ens` (literal `HDelete`, `main.tex:420`). -/
public inductive LiteralDeleteHoareCmd (prog : Program) : Asn → Cmd → Asn → Prop where
  | frame {P Q R : Asn} {c : Cmd} (hc : LiteralDeleteHoareCmd prog P c Q) :
      LiteralDeleteHoareCmd prog (.sep P R) c (.sep Q R)
  | conseq {P P' Q' Q : Asn} {c : Cmd}
      (hp : AsnWeaken prog P P') (hc : LiteralDeleteHoareCmd prog P' c Q')
      (hq : AsnWeaken prog Q' Q) :
      LiteralDeleteHoareCmd prog P c Q
  | letIn {P Q R : Asn} {x : VarName} {e : Expr} {c : Cmd}
      (he : HoareExpr prog P e Q)
      (hc : ∀ v : Val, LiteralDeleteHoareCmd prog (Q.subst varResult (.val v)) (c.subst x v) R) :
      LiteralDeleteHoareCmd prog P (.letIn x e c) R
  | delete {o : ObjPtr} {C C' : ClassName} {cls : ClassDecl}
      (hcls : cls ∈ prog.classes) (hname : cls.name = C) (hst : o.staticType = C) :
      LiteralDeleteHoareCmd prog
        (.sep (.cted (.lit (.val (.obj o))) (.lit (.cls C')))
          (cls.dtor.req.substDtor o C'))
        (.delete (.val (.obj o)))
        cls.dtor.ens
  | false_ {c : Cmd} {Q : Asn} : LiteralDeleteHoareCmd prog .false c Q

/-- **Counterexample 2**: Combining substituted `DtorCorrect` (`main.tex:462, 959`) with literal
unsubstituted `HDelete` (`main.tex:420`) derives `{true} dtorPostProg.main {false}` for the
sound, verified, terminating program `dtorPostProg`, refuting Lemma 4 (`main_soundness_lemma`). -/
theorem literal_hdelete_unsound :
    ProgramCorrect dtorPostProg ∧
    LiteralDeleteHoareCmd dtorPostProg .true dtorPostProg.main .false ∧
    EvalCmd dtorPostProg 0 dtorPostProg.main {Resource.alloc 0} ∧
    ¬ DivCmd dtorPostProg 0 dtorPostProg.main ∧
    ∀ h', ¬ Satisfies dtorPostProg h' .false := by
  refine ⟨dtorPostProg_correct, ?_, dtorPostProg_terminates, dtorPostProg_no_div,
    fun h' => satisfies_false dtorPostProg h'⟩
  change LiteralDeleteHoareCmd dtorPostProg .true
    (.letIn "b" (.new "B" []) (.delete (.var "b"))) .false
  have hnew := HoareExpr.new (prog := dtorPostProg) (C := "B") (cls := dtorPostClsB) (vs := [])
    (by simp [dtorPostProg]) rfl rfl
  change HoareExpr dtorPostProg .true (.new "B" []) _ at hnew
  refine .letIn hnew fun v => ?_
  simp only [Cmd.subst_eq_substEnv, Cmd.substEnv_delete, Expr.substEnv_var]
  change LiteralDeleteHoareCmd dtorPostProg _ (.delete (.val v)) .false
  cases v with
  | null =>
      refine .conseq ?_ .false_ dtorPostWeaken_id
      exact .imply fun _ _ h => by
        change Sat dtorPostProg _ _
          (.sep (.dyn (.lit (.val .null)) (.lit (.cls "B")))
            (.cted (.lit (.val .null)) (.lit (.cls "B")))) at h
        rw [sat_sep] at h
        rcases h with ⟨_, _, _, _, hct⟩
        rw [sat_cted] at hct
        rcases hct with ⟨_, _, _, h1, _⟩
        cases h1
  | obj o =>
      by_cases hB : o.staticType = "B"
      · have hdel := LiteralDeleteHoareCmd.delete (prog := dtorPostProg) (o := o) (C := "B")
          (C' := "B") (cls := dtorPostClsB) (by simp [dtorPostProg]) rfl hB
        change LiteralDeleteHoareCmd dtorPostProg
          (.sep (.cted (.lit (.val (.obj o))) (.lit (.cls "B")))
            (.dyn (.lit (.val (.obj o))) (.lit (.cls "B"))))
          (.delete (.val (.obj o)))
          (.eq (.var varTheta) (.lit (.cls "B"))) at hdel
        refine .conseq ?_ hdel (.imply fun _ _ h => by
          rw [sat_eq] at h
          rcases h with ⟨_, _, hnone, _, _⟩
          cases hnone)
        exact .imply fun _ _ h => by
          change Sat dtorPostProg _ _
            (.sep (.dyn (.lit (.val (.obj o))) (.lit (.cls "B")))
              (.cted (.lit (.val (.obj o))) (.lit (.cls "B")))) at h
          rw [sat_sep] at h ⊢
          rcases h with ⟨h₁, h₂, rfl, h1, hct⟩
          exact ⟨h₂, h₁, Multiset.add_comm h₁ h₂, hct, h1⟩
      · refine .conseq ?_ .false_ dtorPostWeaken_id
        exact .imply fun _ _ h => by
          change Sat dtorPostProg _ _
            (.sep (.dyn (.lit (.val (.obj o))) (.lit (.cls "B")))
              (.cted (.lit (.val (.obj o))) (.lit (.cls "B")))) at h
          rw [sat_sep] at h
          rcases h with ⟨_, _, _, _, hct⟩
          rw [sat_cted] at hct
          simp only [evalAExpr_lit, Option.some.injEq, AVal.val.injEq, Val.obj.injEq] at hct
          rcases hct with ⟨_, _, _, rfl, _, hval, _, _⟩
          exact (sat_false _ _ _).mpr (hB (dtorPostProg_validPtr_staticType hval))

end Papers.arxiv_2306_02073

end
