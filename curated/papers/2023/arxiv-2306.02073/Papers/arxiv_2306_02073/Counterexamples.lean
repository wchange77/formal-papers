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

import Mathlib.Data.Multiset.AddSub
import Mathlib.Logic.Relation

/-!
# Counterexample 1: Unguarded `ADyntype` and `dyn` Satisfaction (`main.tex`)

This module formalizes an unconditional, `sorry`-free counterexample on standard Lean axioms
witnessing the first source-paper discrepancy documented in `Papers/arxiv_2306_02073/README.md`
(`## Formalization Notes`) for Niels Mommen and Bart Jacobs, *Verifying C++ Dynamic Binding*
(`arXiv:2306.02073`):

- **Unguarded `ADyntype` (`main.tex:300-308`) and `dyn` satisfaction (`main.tex:292, 781`)**:
  Under the literal assertion semantics `LiteralSat` (where `dyn(o, C')` omits
  `ValidPtr prog o ∧ ∃ o', Downcast o C' o'`) and literal `ADyntype` (where the upward rule
  `dyn(o_{C_1}, C') * ... * dyn(o_{C_n}, C') ⊢ dyn(o, C')` omits the guard `C' ∉ bases(C)`),
  the 2-class well-formed program `stuckProg` (`B`, `C : B`) satisfies `LiteralProgramCorrect`,
  yet executing `stuckProg.main` from the empty heap `0` reaches a stuck dynamic dispatch and
  neither terminates (`stuckProg_no_eval`) nor diverges (`stuckProg_no_div`), refuting literal
  Theorem 1 (`literal_soundness_false`). Under the repaired calculus (`Assertions.lean`),
  `stuckProg` is rejected (`stuckProg_not_programCorrect`).

(See `Papers/arxiv_2306_02073/CounterexamplesDtor.lean` for the companion destructor-postcondition
counterexample.)

## Main definitions

- `LiteralSat`, `LiteralAsnWeaken`, `LiteralProgramCorrect`: literal calculus from
  `main.tex:292, 300-308, 781`.
- `stuckProg`: 2-class counterexample program (`B`, `C : B`).

## Main results

- `stuckProg_wellFormed`, `stuckProg_literalProgramCorrect`: `stuckProg` is well-formed and
  verifies in the literal calculus.
- `stuckProg_no_eval`, `stuckProg_no_div`: `stuckProg.main` gets stuck from empty heap `0`.
- `literal_soundness_false`: refutation of literal Theorem 1.
- `stuckProg_not_programCorrect`: the repaired calculus rejects `stuckProg`.
-/

public section

namespace Papers.arxiv_2306_02073

/-! ### Part 1: Literal Unguarded `ADyntype` & `dyn` Semantics (`main.tex:292, 300-308, 781`) -/

/-- Literal assertion satisfaction from `main.tex:292, 781`: identical to `Sat` except `Asn.dyn`
omits `ValidPtr prog o ∧ ∃ o', Downcast o C o'`. -/
public def LiteralSat (prog : Program) (I : PredInterp) (h : Heap) (P : Asn) : Prop :=
  match P with
  | .true => True
  | .false => False
  | .eq e₁ e₂ => ∃ ν₁ ν₂, evalAExpr e₁ = some ν₁ ∧ evalAExpr e₂ = some ν₂ ∧ ν₁ = ν₂
  | .and P₁ P₂ => LiteralSat prog I h P₁ ∧ LiteralSat prog I h P₂
  | .or P₁ P₂ => LiteralSat prog I h P₁ ∨ LiteralSat prog I h P₂
  | .sep P₁ P₂ => ∃ h₁ h₂, h = h₁ + h₂ ∧ LiteralSat prog I h₁ P₁ ∧ LiteralSat prog I h₂ P₂
  | .exists_ x P₁ => ∃ ν : AVal, LiteralSat prog I h (P₁.subst x ν)
  | .field e₁ f e₂ =>
      ∃ o v, evalAExpr e₁ = some (.val (.obj o)) ∧ evalAExpr e₂ = some (.val v) ∧
        Resource.field o f v ∈ h
  | .pred e p idx args =>
      ∃ o C νs o',
        evalAExpr e = some (.val (.obj o)) ∧
        evalAExpr idx = some (.cls C) ∧
        args.map evalAExpr = νs.map some ∧
        ValidPtr prog o ∧ Downcast o C o' ∧ (h, o', p, C, νs) ∈ I
  | .cted e idx =>
      ∃ o C o',
        evalAExpr e = some (.val (.obj o)) ∧ evalAExpr idx = some (.cls C) ∧
        ValidPtr prog o ∧ Downcast o C o' ∧ Resource.cted o' C ∈ h
  | .dyn e idx =>
      ∃ o C,
        evalAExpr e = some (.val (.obj o)) ∧ evalAExpr idx = some (.cls C) ∧
        dtype prog o C ≤ h
termination_by P.depth
decreasing_by
  all_goals simp only [Asn.depth_and, Asn.depth_or, Asn.depth_sep, Asn.depth_exists,
    Asn.subst_eq_substEnv, asn_depth_substEnv]
  all_goals omega

/-- Literal assertion weakening (`main.tex:299-363`): identical to `AsnWeaken`, except `imply`
uses `LiteralSat` and `dynTypeJoin` omits the `C' ∉ b :: bs` guard. -/
public inductive LiteralAsnWeaken (prog : Program) : Asn → Asn → Prop where
  | dynTypeSplit {o : ObjPtr} {C C' b : ClassName} {bs : List ClassName}
      (hst : o.staticType = C) (hbases : prog.bases C = b :: bs) :
      LiteralAsnWeaken prog
        (.dyn (.lit (.val (.obj o))) (.lit (.cls C')))
        (sepList ((b :: bs).map fun B => .dyn (.lit (.val (.obj (.sub o B)))) (.lit (.cls C'))))
  | dynTypeJoin {o : ObjPtr} {C C' b : ClassName} {bs : List ClassName}
      (hst : o.staticType = C) (hbases : prog.bases C = b :: bs) :
      LiteralAsnWeaken prog
        (sepList ((b :: bs).map fun B => .dyn (.lit (.val (.obj (.sub o B)))) (.lit (.cls C'))))
        (.dyn (.lit (.val (.obj o))) (.lit (.cls C')))
  | frame {P P' Q : Asn} (h : LiteralAsnWeaken prog P P') :
      LiteralAsnWeaken prog (.sep P Q) (.sep P' Q)
  | trans {P₁ P₂ P₃ : Asn}
      (h₁ : LiteralAsnWeaken prog P₁ P₂) (h₂ : LiteralAsnWeaken prog P₂ P₃) :
      LiteralAsnWeaken prog P₁ P₃
  | moveCtedDown {o : ObjPtr} {C C' C'' : ClassName}
      (hst : o.staticType = C) (hbase : DirectBase prog C C') (hne : C' ≠ C'') :
      LiteralAsnWeaken prog
        (.cted (.lit (.val (.obj o))) (.lit (.cls C'')))
        (.cted (.lit (.val (.obj (.sub o C')))) (.lit (.cls C'')))
  | moveCtedUp {o : ObjPtr} {C C' C'' : ClassName}
      (hst : o.staticType = C) (hbase : DirectBase prog C C') (hne : C' ≠ C'') :
      LiteralAsnWeaken prog
        (.cted (.lit (.val (.obj (.sub o C')))) (.lit (.cls C'')))
        (.cted (.lit (.val (.obj o))) (.lit (.cls C'')))
  | imply {P P' : Asn}
      (h : ∀ I h, LiteralSat prog I h P → LiteralSat prog I h P') :
      LiteralAsnWeaken prog P P'
  | movePredDown {o : ObjPtr} {C C' C'' : ClassName} {p : PredName} {νs : List AVal}
      (hst : o.staticType = C) (hbase : DirectBase prog C C') (hne : C' ≠ C'') :
      LiteralAsnWeaken prog
        (.pred (.lit (.val (.obj o))) p (.lit (.cls C'')) (νs.map .lit))
        (.pred (.lit (.val (.obj (.sub o C')))) p (.lit (.cls C'')) (νs.map .lit))
  | movePredUp {o : ObjPtr} {C C' C'' : ClassName} {p : PredName} {νs : List AVal}
      (hst : o.staticType = C) (hbase : DirectBase prog C C') (hne : C' ≠ C'') :
      LiteralAsnWeaken prog
        (.pred (.lit (.val (.obj (.sub o C')))) p (.lit (.cls C'')) (νs.map .lit))
        (.pred (.lit (.val (.obj o))) p (.lit (.cls C'')) (νs.map .lit))
  | predUnfold {o : ObjPtr} {C : ClassName} {p : PredName} {νs : List AVal}
      {cls : ClassDecl} {pd : PredDecl}
      (hval : ValidPtr prog o) (hst : o.staticType = C)
      (hcls : cls ∈ prog.classes) (hname : cls.name = C)
      (hpd : pd ∈ cls.preds) (hpname : pd.name = p) (hlen : νs.length = pd.params.length) :
      LiteralAsnWeaken prog
        (.pred (.lit (.val (.obj o))) p (.lit (.cls C)) (νs.map .lit))
        (pd.body.substThisAArgs o pd.params νs)
  | predFold {o : ObjPtr} {C : ClassName} {p : PredName} {νs : List AVal}
      {cls : ClassDecl} {pd : PredDecl}
      (hval : ValidPtr prog o) (hst : o.staticType = C)
      (hcls : cls ∈ prog.classes) (hname : cls.name = C)
      (hpd : pd ∈ cls.preds) (hpname : pd.name = p) (hlen : νs.length = pd.params.length) :
      LiteralAsnWeaken prog
        (pd.body.substThisAArgs o pd.params νs)
        (.pred (.lit (.val (.obj o))) p (.lit (.cls C)) (νs.map .lit))

mutual

/-- Expression Hoare judgment using `LiteralAsnWeaken`. -/
public inductive LiteralHoareExpr (prog : Program) : Asn → Expr → Asn → Prop where
  | frame {P Q R : Asn} {e : Expr} (he : LiteralHoareExpr prog P e Q) :
      LiteralHoareExpr prog (.sep P R) e (.sep Q R)
  | conseq {P P' Q' Q : Asn} {e : Expr}
      (hp : LiteralAsnWeaken prog P P') (he : LiteralHoareExpr prog P' e Q')
      (hq : ∀ v : Val,
        LiteralAsnWeaken prog (Q'.subst varResult (.val v)) (Q.subst varResult (.val v))) :
      LiteralHoareExpr prog P e Q
  | null : LiteralHoareExpr prog .true (.val .null) (.eq (.var varResult) (.lit (.val .null)))
  | ptr {o : ObjPtr} :
      LiteralHoareExpr prog .true (.val (.obj o)) (.eq (.var varResult) (.lit (.val (.obj o))))
  | lookup {o : ObjPtr} {f : FieldName} {v : Val} :
      LiteralHoareExpr prog
        (.field (.lit (.val (.obj o))) f (.lit (.val v))) (.field (.val (.obj o)) f)
        (.and (.field (.lit (.val (.obj o))) f (.lit (.val v)))
          (.eq (.var varResult) (.lit (.val v))))
  | context {P Q R : Asn} {e : Expr} {K : ExprCtx}
      (he : LiteralHoareExpr prog P e Q)
      (hK : ∀ v : Val, LiteralHoareExpr prog (Q.subst varResult (.val v)) (K.plug (.val v)) R) :
      LiteralHoareExpr prog P (K.plug e) R
  | new {C : ClassName} {cls : ClassDecl} {vs : List Val}
      (hcls : cls ∈ prog.classes) (hname : cls.name = C)
      (hlen : vs.length = cls.ctor.params.length) :
      LiteralHoareExpr prog (cls.ctor.req.substArgs cls.ctor.params vs) (.new C (vs.map .val))
        (.sep (cls.ctor.ens.substNewPost cls.ctor.params vs)
          (.cted (.var varResult) (.lit (.cls C))))
  | upcast {o : ObjPtr} {C' C : ClassName} {P : Asn}
      (hst : o.staticType = C') (hbase : DirectBase prog C' C) :
      LiteralHoareExpr prog (P.subst varResult (.val (.obj (.sub o C))))
        (.upcast C (.val (.obj o))) P
  | exists_ {x : VarName} {P Q : Asn} {e : Expr}
      (h : ∀ ν : AVal, LiteralHoareExpr prog (P.subst x ν) e Q) :
      LiteralHoareExpr prog (.exists_ x P) e Q
  | false_ {e : Expr} {Q : Asn} : LiteralHoareExpr prog .false e Q

/-- Command Hoare judgment using `LiteralAsnWeaken`. -/
public inductive LiteralHoareCmd (prog : Program) : Asn → Cmd → Asn → Prop where
  | frame {P Q R : Asn} {c : Cmd} (hc : LiteralHoareCmd prog P c Q) :
      LiteralHoareCmd prog (.sep P R) c (.sep Q R)
  | conseq {P P' Q' Q : Asn} {c : Cmd}
      (hp : LiteralAsnWeaken prog P P') (hc : LiteralHoareCmd prog P' c Q')
      (hq : LiteralAsnWeaken prog Q' Q) :
      LiteralHoareCmd prog P c Q
  | update {o : ObjPtr} {f : FieldName} {v : Val} :
      LiteralHoareCmd prog
        (.exists_ "_w" (.field (.lit (.val (.obj o))) f (.var "_w")))
        (.update (.val (.obj o)) f (.val v))
        (.field (.lit (.val (.obj o))) f (.lit (.val v)))
  | letIn {P Q R : Asn} {x : VarName} {e : Expr} {c : Cmd}
      (he : LiteralHoareExpr prog P e Q)
      (hc : ∀ v : Val, LiteralHoareCmd prog (Q.subst varResult (.val v)) (c.subst x v) R) :
      LiteralHoareCmd prog P (.letIn x e c) R
  | seq {P Q R : Asn} {c₁ c₂ : Cmd}
      (hc₁ : LiteralHoareCmd prog P c₁ Q) (hc₂ : LiteralHoareCmd prog Q c₂ R) :
      LiteralHoareCmd prog P (.seq c₁ c₂) R
  | skip {P : Asn} : LiteralHoareCmd prog P .skip P
  | context {P Q R : Asn} {e : Expr} {K : CmdCtx}
      (he : LiteralHoareExpr prog P e Q)
      (hK : ∀ v : Val, LiteralHoareCmd prog (Q.subst varResult (.val v)) (K.plug (.val v)) R) :
      LiteralHoareCmd prog P (K.plug e) R
  | deleteNull : LiteralHoareCmd prog .true (.delete (.val .null)) .true
  | delete {o : ObjPtr} {C C' : ClassName} {cls : ClassDecl}
      (hcls : cls ∈ prog.classes) (hname : cls.name = C) (hst : o.staticType = C) :
      LiteralHoareCmd prog
        (.sep (.cted (.lit (.val (.obj o))) (.lit (.cls C'))) (cls.dtor.req.substDtor o C'))
        (.delete (.val (.obj o))) (cls.dtor.ens.substDtor o C')
  | staticDispatch {o : ObjPtr} {C : ClassName} {m : MethodName}
      {cls : ClassDecl} {md : MethodDecl} {vs : List Val}
      (hcls : cls ∈ prog.classes) (hname : cls.name = C)
      (hmd : md ∈ cls.methods) (hmname : md.name = m)
      (hval : ValidPtr prog o) (hst : o.staticType = C) (hlen : vs.length = md.params.length) :
      LiteralHoareCmd prog (md.req.substMethod o C md.params vs)
        (.staticCall (.val (.obj o)) C m (vs.map .val)) (md.ens.substMethod o C md.params vs)
  | dynamicDispatch {o : ObjPtr} {C C' : ClassName} {m : MethodName}
      {cls : ClassDecl} {md : MethodDecl} {vs : List Val}
      (hcls : cls ∈ prog.classes) (hname : cls.name = C)
      (hmd : md ∈ cls.methods) (hmname : md.name = m)
      (hst : o.staticType = C) (hlen : vs.length = md.params.length) :
      LiteralHoareCmd prog
        (.and (.dyn (.lit (.val (.obj o))) (.lit (.cls C')))
          (md.req.substMethod o C' md.params vs))
        (.dynamicCall (.val (.obj o)) m (vs.map .val)) (md.ens.substMethod o C' md.params vs)
  | exists_ {x : VarName} {P Q : Asn} {c : Cmd}
      (h : ∀ ν : AVal, LiteralHoareCmd prog (P.subst x ν) c Q) :
      LiteralHoareCmd prog (.exists_ x P) c Q
  | false_ {c : Cmd} {Q : Asn} : LiteralHoareCmd prog .false c Q

/-- Constructor Hoare judgment using `LiteralAsnWeaken`. -/
public inductive LiteralHoareCtor (prog : Program) :
    Asn → ObjPtr → ClassName → List Expr → Asn → Prop where
  | frame {P Q R : Asn} {o : ObjPtr} {C : ClassName} {args : List Expr}
      (hc : LiteralHoareCtor prog P o C args Q) :
      LiteralHoareCtor prog (.sep P R) o C args (.sep Q R)
  | conseq {P P' Q' Q : Asn} {o : ObjPtr} {C : ClassName} {args : List Expr}
      (hp : LiteralAsnWeaken prog P P') (hc : LiteralHoareCtor prog P' o C args Q')
      (hq : LiteralAsnWeaken prog Q' Q) :
      LiteralHoareCtor prog P o C args Q
  | context {P Q R : Asn} {o : ObjPtr} {C : ClassName} {vs : List Val} {e : Expr} {es : List Expr}
      (he : LiteralHoareExpr prog P e Q)
      (hK : ∀ v : Val,
        LiteralHoareCtor prog (Q.subst varResult (.val v)) o C (vs.map .val ++ .val v :: es) R) :
      LiteralHoareCtor prog P o C (vs.map .val ++ e :: es) R
  | construct {o : ObjPtr} {C : ClassName} {cls : ClassDecl} {vs : List Val}
      (hcls : cls ∈ prog.classes) (hname : cls.name = C)
      (hval : ValidPtr prog o) (hst : o.staticType = C)
      (hlen : vs.length = cls.ctor.params.length) :
      LiteralHoareCtor prog (cls.ctor.req.substArgs cls.ctor.params vs) o C (vs.map .val)
        (cls.ctor.ens.substThisArgs o cls.ctor.params vs)
  | exists_ {x : VarName} {P Q : Asn} {o : ObjPtr} {C : ClassName} {args : List Expr}
      (h : ∀ ν : AVal, LiteralHoareCtor prog (P.subst x ν) o C args Q) :
      LiteralHoareCtor prog (.exists_ x P) o C args Q
  | false_ {o : ObjPtr} {C : ClassName} {args : List Expr} {Q : Asn} :
      LiteralHoareCtor prog .false o C args Q

/-- Destructor Hoare judgment using `LiteralAsnWeaken`. -/
public inductive LiteralHoareDtor (prog : Program) : Asn → ObjPtr → ClassName → Asn → Prop where
  | frame {P Q R : Asn} {o : ObjPtr} {C : ClassName} (hd : LiteralHoareDtor prog P o C Q) :
      LiteralHoareDtor prog (.sep P R) o C (.sep Q R)
  | conseq {P P' Q' Q : Asn} {o : ObjPtr} {C : ClassName}
      (hp : LiteralAsnWeaken prog P P') (hd : LiteralHoareDtor prog P' o C Q')
      (hq : LiteralAsnWeaken prog Q' Q) :
      LiteralHoareDtor prog P o C Q
  | destruct {o : ObjPtr} {C : ClassName} {cls : ClassDecl}
      (hcls : cls ∈ prog.classes) (hname : cls.name = C)
      (hval : ValidPtr prog o) (hst : o.staticType = C) :
      LiteralHoareDtor prog (cls.dtor.req.substDtor o C) o C (cls.dtor.ens.substDtor o C)
  | exists_ {x : VarName} {P Q : Asn} {o : ObjPtr} {C : ClassName}
      (h : ∀ ν : AVal, LiteralHoareDtor prog (P.subst x ν) o C Q) :
      LiteralHoareDtor prog (.exists_ x P) o C Q
  | false_ {o : ObjPtr} {C : ClassName} {Q : Asn} : LiteralHoareDtor prog .false o C Q

end

/-- Structural behavioral subtyping using `LiteralAsnWeaken`. -/
public inductive LiteralSpecDerives (prog : Program) (P₀ Q₀ : Asn) : Asn → Asn → Prop where
  | leaf : LiteralSpecDerives prog P₀ Q₀ P₀ Q₀
  | conseq {P P' Q' Q : Asn} (hp : LiteralAsnWeaken prog P P')
      (hd : LiteralSpecDerives prog P₀ Q₀ P' Q') (hq : LiteralAsnWeaken prog Q' Q) :
      LiteralSpecDerives prog P₀ Q₀ P Q
  | frame {P Q R : Asn} (hd : LiteralSpecDerives prog P₀ Q₀ P Q) :
      LiteralSpecDerives prog P₀ Q₀ (.sep P R) (.sep Q R)
  | exists_ {x : VarName} {P Q : Asn}
      (hd : ∀ ν : AVal, LiteralSpecDerives prog P₀ Q₀ (P.subst x ν) Q) :
      LiteralSpecDerives prog P₀ Q₀ (.exists_ x P) Q
  | false_ {Q : Asn} : LiteralSpecDerives prog P₀ Q₀ .false Q

/-- Method override check using `LiteralSpecDerives`. -/
public inductive LiteralMethodOverrideCorrect (prog : Program) (C : ClassName) :
    ClassName → MethodName → Prop where
  | mk {C' : ClassName} {m : MethodName} {clsC clsC' : ClassDecl} {mdC mdC' : MethodDecl}
      (hclsC : clsC ∈ prog.classes) (hnameC : clsC.name = C)
      (hmdC : mdC ∈ clsC.methods) (hmnameC : mdC.name = m)
      (hclsC' : clsC' ∈ prog.classes) (hnameC' : clsC'.name = C')
      (hmdC' : mdC' ∈ clsC'.methods) (hmnameC' : mdC'.name = m)
      (hlen : mdC.params.length = mdC'.params.length)
      (href : ∀ (o o' : ObjPtr) (vs : List Val),
        ValidPtr prog o → o.staticType = C' → Downcast o C o' → vs.length = mdC.params.length →
        LiteralSpecDerives prog
          (mdC.req.substMethod o' C mdC.params vs) (mdC.ens.substMethod o' C mdC.params vs)
          (mdC'.req.substMethod o C mdC'.params vs) (mdC'.ens.substMethod o C mdC'.params vs))
      (hbases : ∀ C'' ∈ clsC'.bases,
        ∀ clsC'' ∈ prog.classes, clsC''.name = C'' →
        ∀ mdC'' ∈ clsC''.methods, mdC''.name = m →
        LiteralMethodOverrideCorrect prog C C'' m) :
      LiteralMethodOverrideCorrect prog C C' m

/-- Destructor override check using `LiteralSpecDerives`. -/
public inductive LiteralDtorOverrideCorrect (prog : Program) (C : ClassName) :
    ClassName → Prop where
  | mk {C' : ClassName} {clsC clsC' : ClassDecl}
      (hclsC : clsC ∈ prog.classes) (hnameC : clsC.name = C)
      (hclsC' : clsC' ∈ prog.classes) (hnameC' : clsC'.name = C')
      (href : ∀ (o o' : ObjPtr), ValidPtr prog o → o.staticType = C' → Downcast o C o' →
        LiteralSpecDerives prog
          (clsC.dtor.req.substDtor o' C) (clsC.dtor.ens.substDtor o' C)
          (clsC'.dtor.req.substDtor o C) (clsC'.dtor.ens.substDtor o C))
      (hbases : ∀ C'' ∈ clsC'.bases, LiteralDtorOverrideCorrect prog C C'') :
      LiteralDtorOverrideCorrect prog C C'

/-- Sequential base-constructor verification using `LiteralHoareCtor`. -/
public inductive LiteralCtorBasesCorrect (prog : Program) (o : ObjPtr) (xs : List VarName)
    (vs : List Val) : Asn → List (ClassName × List Expr) → Asn → Prop where
  | nil {P : Asn} : LiteralCtorBasesCorrect prog o xs vs P [] P
  | cons {P₀ P₁ Pₙ : Asn} {B : ClassName} {es : List Expr} {rest : List (ClassName × List Expr)}
      (hhead : LiteralHoareCtor prog P₀ (.sub o B) B (es.map (Expr.substThisArgs o xs vs))
        (.sep P₁ (.dyn (.lit (.val (.obj (.sub o B)))) (.lit (.cls B)))))
      (htail : LiteralCtorBasesCorrect prog o xs vs P₁ rest Pₙ) :
      LiteralCtorBasesCorrect prog o xs vs P₀ ((B, es) :: rest) Pₙ

/-- Reverse-order base-destructor verification using `LiteralHoareDtor`. -/
public inductive LiteralDtorBasesCorrect (prog : Program) (o : ObjPtr) :
    Asn → List ClassName → Asn → Prop where
  | nil {P : Asn} : LiteralDtorBasesCorrect prog o P [] P
  | cons {Pₙ P₁ P₀ : Asn} {B : ClassName} {rest : List ClassName}
      (hhead : LiteralHoareDtor prog
        (.sep Pₙ (.dyn (.lit (.val (.obj (.sub o B)))) (.lit (.cls B)))) (.sub o B) B P₁)
      (htail : LiteralDtorBasesCorrect prog o P₁ rest P₀) :
      LiteralDtorBasesCorrect prog o Pₙ (B :: rest) P₀

/-- Literal program correctness under unguarded `ADyntype` / `dyn` (`main.tex:292, 300-308, 781`).
-/
@[expose] public def LiteralProgramCorrect (prog : Program) : Prop :=
  prog.WellFormed ∧
  (∀ cls ∈ prog.classes,
    (∀ (o : ObjPtr) (vs : List Val),
      ValidPtr prog o → o.staticType = cls.name → vs.length = cls.ctor.params.length →
      ∃ Pₙ : Asn,
        LiteralCtorBasesCorrect prog o cls.ctor.params vs
          (cls.ctor.req.substArgs cls.ctor.params vs) cls.ctor.baseInits Pₙ ∧
        LiteralHoareCmd prog
          (.sep (.sep Pₙ (fieldNullAsn o cls.fields))
            (.dyn (.lit (.val (.obj o))) (.lit (.cls cls.name))))
          (cls.ctor.body.substThisArgs o cls.ctor.params vs)
          (cls.ctor.ens.substThisArgs o cls.ctor.params vs)) ∧
    ((∀ C' ∈ cls.bases, LiteralDtorOverrideCorrect prog cls.name C') ∧
      (∀ (o : ObjPtr), ValidPtr prog o → o.staticType = cls.name →
        ∃ Pₙ : Asn,
          LiteralHoareCmd prog (cls.dtor.req.substDtor o cls.name) (cls.dtor.body.substThis o)
            (.sep (.sep Pₙ (fieldAnyAsn o cls.fields))
              (.dyn (.lit (.val (.obj o))) (.lit (.cls cls.name)))) ∧
          LiteralDtorBasesCorrect prog o Pₙ cls.bases.reverse
            (cls.dtor.ens.substDtor o cls.name))) ∧
    (∀ md ∈ cls.methods,
      (∀ C' ∈ cls.bases, ∀ cls' ∈ prog.classes, cls'.name = C' →
        ∀ md' ∈ cls'.methods, md'.name = md.name →
        LiteralMethodOverrideCorrect prog cls.name C' md.name) ∧
      (∀ (o : ObjPtr) (vs : List Val),
        ValidPtr prog o → o.staticType = cls.name → vs.length = md.params.length →
        LiteralHoareCmd prog (md.req.substMethod o cls.name md.params vs)
          (md.body.substThisArgs o md.params vs) (md.ens.substMethod o cls.name md.params vs))) ∧
    (∀ B ∈ cls.bases, ∀ clsB ∈ prog.classes, clsB.name = B →
      ∀ mdB ∈ clsB.methods,
        ∃ md ∈ cls.methods, md.name = mdB.name ∧ md.params.length = mdB.params.length)) ∧
  LiteralHoareCmd prog .true prog.main .true

/-! ### Counterexample 1: `stuckProg` Refutes Literal Theorem 1 -/

/-- Base class `B` of Counterexample 1. -/
@[expose] public def stuckClsB : ClassDecl where
  name := "B"
  bases := []
  fields := ["owner"]
  preds := [{ name := "isB", params := [], body := .true }]
  methods :=
    [ { name := "loop", params := [],
        req := .dyn (.var varThis) (.var varTheta),
        ens := .false,
        body := .dynamicCall (.var varThis) "loop" [] } ]
  ctor :=
    { params := [], baseInits := [],
      req := .true,
      ens := .sep (.field (.var varThis) "owner" (.lit (.val .null)))
        (.dyn (.var varThis) (.lit (.cls "B"))),
      body := .skip }
  dtor :=
    { req := .sep
        (.exists_ "x" (.sep (.field (.var varThis) "owner" (.var "x"))
          (.eq (.sub (.var "x") "B") (.var varThis))))
        (.dyn (.var varThis) (.var varTheta)),
      ens := .true,
      body := .letIn "y" (.field (.var varThis) "owner")
        (.dynamicCall (.var "y") "loop" []) }

/-- Derived class `C : B` of Counterexample 1. -/
@[expose] public def stuckClsC : ClassDecl where
  name := "C"
  bases := ["B"]
  fields := []
  preds := []
  methods :=
    [ { name := "loop", params := [],
        req := .dyn (.var varThis) (.var varTheta),
        ens := .false,
        body := .dynamicCall (.var varThis) "loop" [] } ]
  ctor :=
    { params := [], baseInits := [("B", [])],
      req := .true,
      ens := .sep
        (.sep (.field (.sub (.var varThis) "B") "owner" (.var varThis))
          (.pred (.sub (.var varThis) "B") "isB" (.lit (.cls "B")) []))
        (.dyn (.var varThis) (.lit (.cls "C"))),
      body := .update (.upcast "B" (.var varThis)) "owner" (.var varThis) }
  dtor :=
    { req := .sep
        (.exists_ "x" (.sep (.field (.sub (.var varThis) "B") "owner" (.var "x"))
          (.eq (.sub (.var "x") "B") (.sub (.var varThis) "B"))))
        (.dyn (.var varThis) (.var varTheta)),
      ens := .true,
      body := .skip }

/-- Two-class well-formed counterexample program (`B`, `C : B`) whose `main` allocates `new C()`
and deletes it; verifies in the literal unguarded `ADyntype` calculus but gets stuck at runtime. -/
@[expose] public def stuckProg : Program where
  classes := [stuckClsB, stuckClsC]
  main := .letIn "c" (.new "C" []) (.delete (.var "c"))

private theorem stuckProg_directBase_iff {C B : ClassName} :
    DirectBase stuckProg C B ↔ C = "C" ∧ B = "B" := by
  constructor
  · rintro ⟨cls, hcls, hname, hB⟩
    simp only [stuckProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
    rcases hcls with rfl | rfl
    · simp [stuckClsB] at hB
    · simp only [stuckClsC, List.mem_cons, List.not_mem_nil, or_false] at hname hB
      exact ⟨hname.symm, hB⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨stuckClsC, by simp [stuckProg], rfl, by simp [stuckClsC]⟩

private theorem stuckProg_mem_iff {cls : ClassDecl} :
    cls ∈ stuckProg.classes ↔ cls = stuckClsB ∨ cls = stuckClsC := by
  simp [stuckProg]

/-- `stuckProg` satisfies all standing well-formedness conditions (`Program.WellFormed`). -/
theorem stuckProg_wellFormed : stuckProg.WellFormed where
  classes_nodup := by decide
  bases_declared := by
    intro cls hcls B hB
    rcases stuckProg_mem_iff.mp hcls with rfl | rfl
    · simp [stuckClsB] at hB
    · simp only [stuckClsC, List.mem_cons, List.not_mem_nil, or_false] at hB
      subst hB; exact ⟨stuckClsB, by simp [stuckProg], rfl⟩
  bases_nodup := by
    intro cls hcls; rcases stuckProg_mem_iff.mp hcls with rfl | rfl <;> decide
  bases_acyclic := by
    intro C hcy
    rcases Relation.TransGen.head'_iff.mp hcy with ⟨B, hCB, hBC⟩
    obtain ⟨hCC, hBB⟩ := stuckProg_directBase_iff.mp hCB
    rcases Relation.ReflTransGen.cases_head hBC with rfl | ⟨D, hBD, _⟩
    · rw [hCC] at hBB; exact absurd hBB (by decide)
    · have hBC' := (stuckProg_directBase_iff.mp hBD).1
      rw [hBB] at hBC'; exact absurd hBC' (by decide)
  fields_nodup := by
    intro cls hcls; rcases stuckProg_mem_iff.mp hcls with rfl | rfl <;> decide
  preds_nodup := by
    intro cls hcls; rcases stuckProg_mem_iff.mp hcls with rfl | rfl <;> decide
  methods_nodup := by
    intro cls hcls; rcases stuckProg_mem_iff.mp hcls with rfl | rfl <;> decide
  ctor_inits_match := by
    intro cls hcls; rcases stuckProg_mem_iff.mp hcls with rfl | rfl <;> decide
  overrides_all_base_methods := by
    intro cls hcls B hB bcls hbcls hnameB bm hbm
    rcases stuckProg_mem_iff.mp hcls with rfl | rfl
    · simp [stuckClsB] at hB
    · simp only [stuckClsC, List.mem_cons, List.not_mem_nil, or_false] at hB
      subst hB
      rcases stuckProg_mem_iff.mp hbcls with rfl | rfl
      · simp only [stuckClsB, List.mem_cons, List.not_mem_nil, or_false] at hbm
        subst hbm; exact ⟨stuckClsC.methods[0], by simp [stuckClsC], rfl, rfl⟩
      · simp [stuckClsC] at hnameB
  ctor_params_nodup := by
    intro cls hcls; rcases stuckProg_mem_iff.mp hcls with rfl | rfl <;> decide
  ctor_ens_no_result := by
    intro cls hcls
    rcases stuckProg_mem_iff.mp hcls with rfl | rfl <;>
      simp [stuckClsB, stuckClsC, Asn.noVar_sep, Asn.noVar_field, Asn.noVar_pred, Asn.noVar_dyn,
        AExpr.noVar_var, AExpr.noVar_lit, AExpr.noVar_sub, varResult_eq, varThis_eq]
  method_params_nodup := by
    intro cls hcls m hm
    rcases stuckProg_mem_iff.mp hcls with rfl | rfl
    · simp only [stuckClsB, List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm; decide
    · simp only [stuckClsC, List.mem_cons, List.not_mem_nil, or_false] at hm; subst hm; decide
  pred_params_nodup := by
    intro cls hcls p hp
    rcases stuckProg_mem_iff.mp hcls with rfl | rfl
    · simp only [stuckClsB, List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; decide
    · simp [stuckClsC] at hp

private theorem stuckProg_downcast_C_of_B {o o' : ObjPtr}
    (hval : ValidPtr stuckProg o) (hst : o.staticType = "B") (hdc : Downcast o "C" o') :
    o = .sub o' "B" ∧ o'.staticType = "C" := by
  cases hdc with
  | refl h => rw [hst] at h; exact absurd h (by decide)
  | sub hdc' =>
      cases hval with
      | sub hval₁ hdb =>
          have hst₁ : _ = "C" := (stuckProg_directBase_iff.mp hdb).1
          have hstB : _ = "B" := hst
          subst hstB
          have ho' := downcast_eq_self_of_staticType stuckProg_wellFormed hval₁ hst₁ hdc'
          subst ho'
          exact ⟨rfl, hst₁⟩

private theorem litWeaken_id {prog : Program} {P : Asn} : LiteralAsnWeaken prog P P :=
  .imply fun _ _ h => h

private theorem litWeaken_sep_comm {prog : Program} {P Q : Asn} :
    LiteralAsnWeaken prog (.sep P Q) (.sep Q P) :=
  .imply fun _ _ h => by
    simp only [LiteralSat] at h ⊢
    rcases h with ⟨h₁, h₂, rfl, hp, hq⟩
    exact ⟨h₂, h₁, Multiset.add_comm h₁ h₂, hq, hp⟩

private theorem litWeaken_sep_right {prog : Program} {P Q Q' : Asn}
    (h : LiteralAsnWeaken prog Q Q') : LiteralAsnWeaken prog (.sep P Q) (.sep P Q') :=
  .trans litWeaken_sep_comm (.trans (.frame h) litWeaken_sep_comm)

private theorem litWeaken_dyn_self_and {prog : Program} {o : ObjPtr} {C : ClassName} :
    LiteralAsnWeaken prog (.dyn (.lit (.val (.obj o))) (.lit (.cls C)))
      (.and (.dyn (.lit (.val (.obj o))) (.lit (.cls C)))
        (.dyn (.lit (.val (.obj o))) (.lit (.cls C)))) :=
  .imply fun _ _ h => by rw [LiteralSat]; exact ⟨h, h⟩

/-- `stuckProg` passes `LiteralProgramCorrect` by exploiting the unguarded upward `ADyntype`
rule (`LiteralAsnWeaken.dynTypeJoin` with `C = "C"`, `bases("C") = ["B"]`, `C' = "B"`). -/
theorem stuckProg_literalProgramCorrect : LiteralProgramCorrect stuckProg := by
  refine ⟨stuckProg_wellFormed, ?_, ?_⟩
  · intro cls hcls
    simp only [stuckProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
    rcases hcls with rfl | rfl
    · -- Class B
      refine ⟨?_, ⟨fun C' hC' => by simp [stuckClsB] at hC', ?_⟩, ?_,
        fun B hB => by simp [stuckClsB] at hB⟩
      · -- B() constructor
        intro o vs _ _ hlen
        cases vs with
        | cons _ _ => simp [stuckClsB] at hlen
        | nil =>
            refine ⟨.true, .nil, ?_⟩
            change LiteralHoareCmd stuckProg
              (.sep (.sep .true (.field (.lit (.val (.obj o))) "owner" (.lit (.val .null))))
                (.dyn (.lit (.val (.obj o))) (.lit (.cls "B"))))
              .skip
              (.sep (.field (.lit (.val (.obj o))) "owner" (.lit (.val .null)))
                (.dyn (.lit (.val (.obj o))) (.lit (.cls "B"))))
            refine .conseq ?_ .skip litWeaken_id
            refine .frame (.imply fun _ _ h => ?_)
            simp only [LiteralSat] at h ⊢
            rcases h with ⟨h₁, h₂, rfl, _, o₁, v₁, h1, h2, hmem⟩
            exact ⟨o₁, v₁, h1, h2, Multiset.mem_add.mpr (.inr hmem)⟩
      · -- ~B() destructor: exploits unguarded ADyntype (`dyn(x_B, B) ⊢ dyn(x, B)`)!
        intro o hval hst
        refine ⟨.true, ?_, .nil⟩
        simp only [stuckClsB, Cmd.substThis_eq_subst, Cmd.subst_eq_substEnv, Cmd.substEnv_letIn,
          Cmd.substEnv_dynamicCall, Expr.substEnv_field, Expr.substEnv_var, List.map_nil]
        change LiteralHoareCmd stuckProg
          (.sep
            (.exists_ "x" (.sep (.field (.lit (.val (.obj o))) "owner" (.var "x"))
              (.eq (.sub (.var "x") "B") (.lit (.val (.obj o))))))
            (.dyn (.lit (.val (.obj o))) (.lit (.cls "B"))))
          (.letIn "y" (.field (.val (.obj o)) "owner") (.dynamicCall (.var "y") "loop" []))
          (.sep (.sep .true (.exists_ "_w" (.field (.lit (.val (.obj o))) "owner" (.var "_w"))))
            (.dyn (.lit (.val (.obj o))) (.lit (.cls "B"))))
        -- Pull `∃ x` outside `* dyn(o, B)`
        refine .conseq (P' := .exists_ "x" (.sep
            (.sep (.field (.lit (.val (.obj o))) "owner" (.var "x"))
              (.eq (.sub (.var "x") "B") (.lit (.val (.obj o)))))
            (.dyn (.lit (.val (.obj o))) (.lit (.cls "B"))))) ?_ (.exists_ fun ν => ?_) litWeaken_id
        · exact .imply fun _ _ h => by
            simp only [LiteralSat] at h ⊢
            rcases h with ⟨h₁, h₂, rfl, ⟨ν, h1⟩, hdyn⟩
            refine ⟨ν, ?_⟩
            rw [Asn.subst_sep, Asn.subst_dyn, AExpr.subst_lit, AExpr.subst_lit, LiteralSat]
            exact ⟨h₁, h₂, rfl, h1, by rw [LiteralSat]; exact hdyn⟩
        · cases ν with
          | cls c =>
              refine .conseq ?_ .false_ litWeaken_id
              exact .imply fun _ _ h => by
                change LiteralSat stuckProg _ _
                  (.sep (.sep (.field (.lit (.val (.obj o))) "owner" (.lit (.cls c)))
                      (.eq (.sub (.lit (.cls c)) "B") (.lit (.val (.obj o)))))
                    (.dyn (.lit (.val (.obj o))) (.lit (.cls "B")))) at h
                simp only [LiteralSat, evalAExpr_sub, evalAExpr_lit] at h
                rcases h with ⟨_, _, _, ⟨_, _, _, _, ⟨_, _, h1, _⟩⟩, _⟩
                cases h1
          | val v =>
              cases v with
              | null =>
                  refine .conseq ?_ .false_ litWeaken_id
                  exact .imply fun _ _ h => by
                    change LiteralSat stuckProg _ _
                      (.sep (.sep (.field (.lit (.val (.obj o))) "owner" (.lit (.val .null)))
                          (.eq (.sub (.lit (.val .null)) "B") (.lit (.val (.obj o)))))
                        (.dyn (.lit (.val (.obj o))) (.lit (.cls "B")))) at h
                    simp only [LiteralSat, evalAExpr_sub, evalAExpr_lit] at h
                    rcases h with ⟨_, _, _, ⟨_, _, _, _, ⟨_, _, h1, _⟩⟩, _⟩
                    cases h1
              | obj x =>
                  by_cases hxo : ObjPtr.sub x "B" = o
                  · subst hxo
                    cases hval with
                    | sub _ hdb =>
                        have hstx : x.staticType = "C" := (stuckProg_directBase_iff.mp hdb).1
                        -- UNGUARDED ADyntype: `dyn(x_B, B) ⊢ dyn(x, B)` (`C' = "B" ∈ bases("C")`)!
                        have hbad : LiteralAsnWeaken stuckProg
                            (.dyn (.lit (.val (.obj (.sub x "B")))) (.lit (.cls "B")))
                            (.dyn (.lit (.val (.obj x))) (.lit (.cls "B"))) :=
                          LiteralAsnWeaken.dynTypeJoin (prog := stuckProg) (o := x)
                            (C := "C") (C' := "B") (b := "B") (bs := []) hstx rfl
                        have hpre : LiteralAsnWeaken stuckProg
                            ((Asn.sep
                              (.sep (.field (.lit (.val (.obj (.sub x "B")))) "owner" (.var "x"))
                                (.eq (.sub (.var "x") "B") (.lit (.val (.obj (.sub x "B"))))))
                              (.dyn (.lit (.val (.obj (.sub x "B")))) (.lit (.cls "B")))).subst
                                "x" (.val (.obj x)))
                            (.sep (.field (.lit (.val (.obj (.sub x "B")))) "owner"
                                (.lit (.val (.obj x))))
                              (.dyn (.lit (.val (.obj x))) (.lit (.cls "B")))) := by
                          refine .trans ?_ (litWeaken_sep_right hbad)
                          exact .imply fun _ _ h => by
                            change LiteralSat stuckProg _ _
                              (.sep
                                (.sep
                                  (.field (.lit (.val (.obj (.sub x "B")))) "owner"
                                    (.lit (.val (.obj x))))
                                  (.eq (.sub (.lit (.val (.obj x))) "B")
                                    (.lit (.val (.obj (.sub x "B"))))))
                                (.dyn (.lit (.val (.obj (.sub x "B")))) (.lit (.cls "B")))) at h
                            simp only [LiteralSat] at h ⊢
                            rcases h with ⟨h₁, h₂, rfl, ⟨h11, h12, rfl, hf, _⟩, hdyn⟩
                            rcases hf with ⟨o₁, v₁, ha, hb, hmem⟩
                            exact ⟨h11 + h12, h₂, rfl,
                              ⟨o₁, v₁, ha, hb, Multiset.mem_add.mpr (.inl hmem)⟩, hdyn⟩
                        refine .conseq (Q' := .false) hpre (.letIn (.frame .lookup) fun y => ?_)
                          (.imply fun _ _ h => by rw [LiteralSat] at h; exact h.elim)
                        simp only [Cmd.subst_eq_substEnv, Cmd.substEnv_dynamicCall,
                          Expr.substEnv_var, List.map_nil]
                        change LiteralHoareCmd stuckProg _ (.dynamicCall (.val y) "loop" []) .false
                        by_cases hy : y = .obj x
                        · subst hy
                          have hd := LiteralHoareCmd.dynamicDispatch (prog := stuckProg)
                            (o := x) (C := "C") (C' := "B") (m := "loop") (cls := stuckClsC)
                            (md := stuckClsC.methods[0]) (vs := []) (by simp [stuckProg]) rfl
                            (by simp [stuckClsC]) rfl hstx rfl
                          change LiteralHoareCmd stuckProg
                            (.and (.dyn (.lit (.val (.obj x))) (.lit (.cls "B")))
                              (.dyn (.lit (.val (.obj x))) (.lit (.cls "B"))))
                            (.dynamicCall (.val (.obj x)) "loop" []) .false at hd
                          refine .conseq ?_ hd litWeaken_id
                          exact .imply fun _ _ h => by
                            change LiteralSat stuckProg _ _
                              (.sep
                                (.and
                                  (.field (.lit (.val (.obj (.sub x "B")))) "owner"
                                    (.lit (.val (.obj x))))
                                  (.eq (.lit (.val (.obj x))) (.lit (.val (.obj x)))))
                                (.dyn (.lit (.val (.obj x))) (.lit (.cls "B")))) at h
                            simp only [LiteralSat] at h ⊢
                            rcases h with ⟨h₁, h₂, rfl, _, o₁, C₁, ha, hb, hle⟩
                            exact ⟨⟨o₁, C₁, ha, hb, le_trans hle (Multiset.le_add_left h₂ h₁)⟩,
                              ⟨o₁, C₁, ha, hb, le_trans hle (Multiset.le_add_left h₂ h₁)⟩⟩
                        · refine .conseq ?_ .false_ litWeaken_id
                          exact .imply fun _ _ h => by
                            change LiteralSat stuckProg _ _
                              (.sep
                                (.and
                                  (.field (.lit (.val (.obj (.sub x "B")))) "owner"
                                    (.lit (.val (.obj x))))
                                  (.eq (.lit (.val y)) (.lit (.val (.obj x)))))
                                (.dyn (.lit (.val (.obj x))) (.lit (.cls "B")))) at h
                            simp only [LiteralSat, evalAExpr_lit, Option.some.injEq] at h ⊢
                            rcases h with ⟨_, _, _, ⟨_, _, _, rfl, rfl, heq⟩, _⟩
                            exact hy (AVal.val.inj heq)
                  · refine .conseq ?_ .false_ litWeaken_id
                    exact .imply fun _ _ h => by
                      change LiteralSat stuckProg _ _
                        (.sep (.sep (.field (.lit (.val (.obj o))) "owner" (.lit (.val (.obj x))))
                            (.eq (.sub (.lit (.val (.obj x))) "B") (.lit (.val (.obj o)))))
                          (.dyn (.lit (.val (.obj o))) (.lit (.cls "B")))) at h
                      simp only [LiteralSat, evalAExpr_sub, evalAExpr_lit, Option.some.injEq] at h ⊢
                      rcases h with ⟨_, _, _, ⟨_, _, _, _, _, _, rfl, rfl, heq⟩, _⟩
                      exact hxo (Val.obj.inj (AVal.val.inj heq))
      · -- B::loop
        intro md hmd
        simp only [stuckClsB, List.mem_cons, List.not_mem_nil, or_false] at hmd
        subst hmd
        refine ⟨fun C' hC' => by simp [stuckClsB] at hC', fun o vs _ hst hlen => ?_⟩
        cases vs with
        | cons _ _ => simp at hlen
        | nil =>
            have hd := LiteralHoareCmd.dynamicDispatch (prog := stuckProg) (o := o) (C := "B")
              (C' := "B") (m := "loop") (cls := stuckClsB) (md := stuckClsB.methods[0]) (vs := [])
              (by simp [stuckProg]) rfl (by simp [stuckClsB]) rfl hst rfl
            change LiteralHoareCmd stuckProg
              (.and (.dyn (.lit (.val (.obj o))) (.lit (.cls "B")))
                (.dyn (.lit (.val (.obj o))) (.lit (.cls "B"))))
              (.dynamicCall (.val (.obj o)) "loop" []) .false at hd
            simp only [stuckClsB, Cmd.substThisArgs_eq_substEnv, Cmd.substEnv_dynamicCall,
              Expr.substEnv_var, List.map_nil]
            change LiteralHoareCmd stuckProg (.dyn (.lit (.val (.obj o))) (.lit (.cls "B")))
              (.dynamicCall (.val (.obj o)) "loop" []) .false
            exact .conseq litWeaken_dyn_self_and hd litWeaken_id
    · -- Class C : B
      refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
      · -- C() constructor
        intro o vs hval hst hlen
        cases vs with
        | cons _ _ => simp [stuckClsC] at hlen
        | nil =>
            have hB : DirectBase stuckProg o.staticType "B" :=
              stuckProg_directBase_iff.mpr ⟨hst, rfl⟩
            have hvalB : ValidPtr stuckProg (.sub o "B") := .sub hval hB
            let P1 : Asn := .field (.lit (.val (.obj (.sub o "B")))) "owner" (.lit (.val .null))
            refine ⟨P1, .cons (P₁ := P1) ?_ .nil, ?_⟩
            · exact LiteralHoareCtor.construct (prog := stuckProg) (o := .sub o "B")
                (C := "B") (cls := stuckClsB) (vs := []) (by simp [stuckProg]) rfl hvalB rfl rfl
            · simp only [stuckClsC, Cmd.substThisArgs_eq_substEnv, Cmd.substEnv_update,
                Expr.substEnv_upcast, Expr.substEnv_var]
              change LiteralHoareCmd stuckProg
                (.sep (.sep P1 .true) (.dyn (.lit (.val (.obj o))) (.lit (.cls "C"))))
                (.update (.upcast "B" (.val (.obj o))) "owner" (.val (.obj o)))
                (.sep
                  (.sep (.field (.sub (.lit (.val (.obj o))) "B") "owner" (.lit (.val (.obj o))))
                    (.pred (.sub (.lit (.val (.obj o))) "B") "isB" (.lit (.cls "B")) []))
                  (.dyn (.lit (.val (.obj o))) (.lit (.cls "C"))))
              have hctx : Cmd.update (.upcast "B" (.val (.obj o))) "owner" (.val (.obj o)) =
                  (CmdCtx.updateL .hole "owner" (.val (.obj o))).plug
                    (.upcast "B" (.val (.obj o))) := rfl
              rw [hctx]
              refine .conseq ?_ (.frame (R := .dyn (.lit (.val (.obj o))) (.lit (.cls "C")))
                (.context
                  (P := .exists_ "_w"
                    (.field (.lit (.val (.obj (.sub o "B")))) "owner" (.var "_w")))
                  (Q := .and (.exists_ "_w"
                    (.field (.lit (.val (.obj (.sub o "B")))) "owner" (.var "_w")))
                    (.eq (.var varResult) (.lit (.val (.obj (.sub o "B"))))))
                  (R := .field (.lit (.val (.obj (.sub o "B")))) "owner" (.lit (.val (.obj o))))
                  ?_ ?_)) ?_
              · refine .frame (.imply fun _ _ h => ?_)
                simp only [P1, LiteralSat] at h ⊢
                rcases h with ⟨h₁, h₂, rfl, ⟨o₁, v₁, ha, hb, hmem⟩, _⟩
                refine ⟨.val .null, ?_⟩
                change LiteralSat stuckProg _ _
                  (.field (.lit (.val (.obj (.sub o "B")))) "owner" (.lit (.val .null)))
                simp only [LiteralSat]
                exact ⟨o₁, v₁, ha, hb, Multiset.mem_add.mpr (.inl hmem)⟩
              · refine .conseq ?_ (.upcast hst (stuckProg_directBase_iff.mpr ⟨rfl, rfl⟩))
                  (fun _ => litWeaken_id)
                exact .imply fun _ _ h => by
                  change LiteralSat stuckProg _ _
                    (.and (.exists_ "_w"
                        (.field (.lit (.val (.obj (.sub o "B")))) "owner" (.var "_w")))
                      (.eq (.lit (.val (.obj (.sub o "B")))) (.lit (.val (.obj (.sub o "B"))))))
                  rw [LiteralSat]
                  exact ⟨h, by
                    rw [LiteralSat]
                    exact ⟨.val (.obj (.sub o "B")), .val (.obj (.sub o "B")), rfl, rfl, rfl⟩⟩
              · intro w
                by_cases hw : w = .obj (.sub o "B")
                · subst hw
                  refine .conseq ?_ .update litWeaken_id
                  exact .imply fun _ _ h => by
                    change LiteralSat stuckProg _ _
                      (.and (.exists_ "_w"
                          (.field (.lit (.val (.obj (.sub o "B")))) "owner" (.var "_w")))
                        (.eq (.lit (.val (.obj (.sub o "B")))) (.lit (.val (.obj (.sub o "B"))))))
                      at h
                    rw [LiteralSat] at h
                    exact h.1
                · refine .conseq ?_ .false_ litWeaken_id
                  exact .imply fun _ _ h => by
                    change LiteralSat stuckProg _ _
                      (.and _ (.eq (.lit (.val w)) (.lit (.val (.obj (.sub o "B")))))) at h
                    simp only [LiteralSat, evalAExpr_lit, Option.some.injEq] at h ⊢
                    rcases h with ⟨_, _, _, rfl, rfl, heq⟩
                    exact hw (AVal.val.inj heq)
              · refine .frame ?_
                have hfold : LiteralAsnWeaken stuckProg .true
                    (.pred (.lit (.val (.obj (.sub o "B")))) "isB" (.lit (.cls "B")) []) :=
                  LiteralAsnWeaken.predFold (prog := stuckProg) (o := .sub o "B")
                    (C := "B") (p := "isB") (νs := []) (cls := stuckClsB)
                    (pd := stuckClsB.preds[0]) hvalB rfl (by simp [stuckProg]) rfl
                    (by simp [stuckClsB]) rfl rfl
                refine .trans
                  (P₂ := .sep
                    (.field (.lit (.val (.obj (.sub o "B")))) "owner" (.lit (.val (.obj o))))
                    .true)
                  (.imply fun _ _ h => by
                    simp only [LiteralSat] at h ⊢
                    exact ⟨_, 0, (Multiset.add_zero _).symm, h, trivial⟩) ?_
                refine .trans (litWeaken_sep_right hfold) ?_
                exact .imply fun _ _ h => by
                  simp only [LiteralSat, evalAExpr_sub, evalAExpr_lit] at h ⊢
                  exact h
      · -- ~C overrides ~B
        intro C' hC'
        simp only [stuckClsC, List.mem_cons, List.not_mem_nil, or_false] at hC'
        subst hC'
        refine .mk (clsC := stuckClsC) (clsC' := stuckClsB) (by simp [stuckProg]) rfl
          (by simp [stuckProg]) rfl ?_ (fun C'' hC'' => by simp [stuckClsB] at hC'')
        intro o o' hval hst hdc
        obtain ⟨rfl, hst'⟩ := stuckProg_downcast_C_of_B hval hst hdc
        change LiteralSpecDerives stuckProg
          (.sep
            (.exists_ "x" (.sep (.field (.sub (.lit (.val (.obj o'))) "B") "owner" (.var "x"))
              (.eq (.sub (.var "x") "B") (.sub (.lit (.val (.obj o'))) "B"))))
            (.dyn (.lit (.val (.obj o'))) (.lit (.cls "C")))) .true
          (.sep
            (.exists_ "x" (.sep (.field (.lit (.val (.obj (.sub o' "B")))) "owner" (.var "x"))
              (.eq (.sub (.var "x") "B") (.lit (.val (.obj (.sub o' "B")))))))
            (.dyn (.lit (.val (.obj (.sub o' "B")))) (.lit (.cls "C")))) .true
        refine .conseq ?_ .leaf litWeaken_id
        have hjoin : LiteralAsnWeaken stuckProg
            (.dyn (.lit (.val (.obj (.sub o' "B")))) (.lit (.cls "C")))
            (.dyn (.lit (.val (.obj o'))) (.lit (.cls "C"))) :=
          LiteralAsnWeaken.dynTypeJoin (prog := stuckProg) (o := o') (C := "C")
            (C' := "C") (b := "B") (bs := []) hst' rfl
        refine .trans (.frame (.imply fun _ _ h => by
            simp only [LiteralSat] at h ⊢
            rcases h with ⟨ν, h1⟩
            refine ⟨ν, ?_⟩
            simp only [Asn.subst_sep, Asn.subst_field, Asn.subst_eq, AExpr.subst_lit,
              AExpr.subst_sub, LiteralSat, evalAExpr_sub, evalAExpr_lit] at h1 ⊢
            exact h1))
          (litWeaken_sep_right hjoin)
      · -- ~C() destructor body + base ~B()
        intro o hval hst
        have hB : DirectBase stuckProg o.staticType "B" :=
          stuckProg_directBase_iff.mpr ⟨hst, rfl⟩
        have hvalB : ValidPtr stuckProg (.sub o "B") := .sub hval hB
        let Pn : Asn := .exists_ "x" (.sep (.field (.lit (.val (.obj (.sub o "B")))) "owner"
          (.var "x")) (.eq (.sub (.var "x") "B") (.lit (.val (.obj (.sub o "B"))))))
        refine ⟨Pn, ?_, ?_⟩
        · change LiteralHoareCmd stuckProg
            (.sep
              (.exists_ "x" (.sep (.field (.sub (.lit (.val (.obj o))) "B") "owner" (.var "x"))
                (.eq (.sub (.var "x") "B") (.sub (.lit (.val (.obj o))) "B"))))
              (.dyn (.lit (.val (.obj o))) (.lit (.cls "C"))))
            .skip
            (.sep (.sep Pn .true) (.dyn (.lit (.val (.obj o))) (.lit (.cls "C"))))
          refine .conseq (.frame (.imply fun _ _ h => ?_)) .skip litWeaken_id
          simp only [Pn, LiteralSat] at h ⊢
          refine ⟨_, 0, (Multiset.add_zero _).symm, ?_, trivial⟩
          rcases h with ⟨ν, h1⟩
          refine ⟨ν, ?_⟩
          simp only [Asn.subst_sep, Asn.subst_field, Asn.subst_eq, AExpr.subst_lit,
            AExpr.subst_sub, LiteralSat, evalAExpr_sub, evalAExpr_lit] at h1 ⊢
          exact h1
        · change LiteralDtorBasesCorrect stuckProg o Pn ["B"] .true
          refine .cons (P₁ := .true) ?_ .nil
          exact LiteralHoareDtor.destruct (prog := stuckProg) (o := .sub o "B") (C := "B")
            (cls := stuckClsB) (by simp [stuckProg]) rfl hvalB rfl
      · -- C::loop
        intro md hmd
        simp only [stuckClsC, List.mem_cons, List.not_mem_nil, or_false] at hmd
        subst hmd
        refine ⟨?_, ?_⟩
        · intro C' hC' cls' hcls' hname' md' hmd' hmname'
          simp only [stuckClsC, List.mem_cons, List.not_mem_nil, or_false] at hC'
          subst hC'
          simp only [stuckProg, List.mem_cons, List.not_mem_nil, or_false] at hcls'
          rcases hcls' with rfl | rfl
          · simp only [stuckClsB, List.mem_cons, List.not_mem_nil, or_false] at hmd'
            subst hmd'
            refine .mk (clsC := stuckClsC) (clsC' := stuckClsB) (mdC := stuckClsC.methods[0])
              (mdC' := stuckClsB.methods[0]) (by simp [stuckProg]) rfl (by simp [stuckClsC]) rfl
              (by simp [stuckProg]) rfl (by simp [stuckClsB]) rfl rfl ?_
              (fun C'' hC'' => by simp [stuckClsB] at hC'')
            intro o o' vs hval hst hdc _
            obtain ⟨rfl, hst'⟩ := stuckProg_downcast_C_of_B hval hst hdc
            change LiteralSpecDerives stuckProg
              (.dyn (.lit (.val (.obj o'))) (.lit (.cls "C"))) .false
              (.dyn (.lit (.val (.obj (.sub o' "B")))) (.lit (.cls "C"))) .false
            refine .conseq ?_ .leaf litWeaken_id
            exact LiteralAsnWeaken.dynTypeJoin (prog := stuckProg) (o := o') (C := "C")
              (C' := "C") (b := "B") (bs := []) hst' rfl
          · simp [stuckClsC] at hname'
        · intro o vs _ hst hlen
          cases vs with
          | cons _ _ => simp at hlen
          | nil =>
              have hd := LiteralHoareCmd.dynamicDispatch (prog := stuckProg) (o := o) (C := "C")
                (C' := "C") (m := "loop") (cls := stuckClsC) (md := stuckClsC.methods[0])
                (vs := []) (by simp [stuckProg]) rfl (by simp [stuckClsC]) rfl hst rfl
              change LiteralHoareCmd stuckProg
                (.and (.dyn (.lit (.val (.obj o))) (.lit (.cls "C")))
                  (.dyn (.lit (.val (.obj o))) (.lit (.cls "C"))))
                (.dynamicCall (.val (.obj o)) "loop" []) .false at hd
              simp only [stuckClsC, Cmd.substThisArgs_eq_substEnv, Cmd.substEnv_dynamicCall,
                Expr.substEnv_var, List.map_nil]
              change LiteralHoareCmd stuckProg (.dyn (.lit (.val (.obj o))) (.lit (.cls "C")))
                (.dynamicCall (.val (.obj o)) "loop" []) .false
              exact .conseq litWeaken_dyn_self_and hd litWeaken_id
      · -- C overrides all base methods
        intro B hB clsB hclsB hnameB mdB hmdB
        simp only [stuckClsC, List.mem_cons, List.not_mem_nil, or_false] at hB
        subst hB
        simp only [stuckProg, List.mem_cons, List.not_mem_nil, or_false] at hclsB
        rcases hclsB with rfl | rfl
        · simp only [stuckClsB, List.mem_cons, List.not_mem_nil, or_false] at hmdB
          subst hmdB; exact ⟨stuckClsC.methods[0], by simp [stuckClsC], rfl, rfl⟩
        · simp [stuckClsC] at hnameB
  · -- stuckProg.main
    change LiteralHoareCmd stuckProg .true
      (.letIn "c" (.new "C" []) (.delete (.var "c"))) .true
    have hnew := LiteralHoareExpr.new (prog := stuckProg) (C := "C") (cls := stuckClsC) (vs := [])
      (by simp [stuckProg]) rfl rfl
    change LiteralHoareExpr stuckProg .true (.new "C" []) _ at hnew
    refine .letIn hnew fun v => ?_
    simp only [Cmd.subst_eq_substEnv, Cmd.substEnv_delete, Expr.substEnv_var]
    change LiteralHoareCmd stuckProg _ (.delete (.val v)) .true
    cases v with
    | null =>
        refine .conseq ?_ .false_ litWeaken_id
        exact .imply fun _ _ h => by
          change LiteralSat stuckProg _ _ (.sep _ (.cted (.lit (.val .null)) (.lit (.cls "C"))))
            at h
          simp only [LiteralSat, evalAExpr_lit] at h
          rcases h with ⟨_, _, _, _, _, _, _, h1, _⟩
          cases h1
    | obj o =>
        by_cases hC : o.staticType = "C"
        · have hdel := LiteralHoareCmd.delete (prog := stuckProg) (o := o) (C := "C") (C' := "C")
            (cls := stuckClsC) (by simp [stuckProg]) rfl hC
          change LiteralHoareCmd stuckProg
            (.sep (.cted (.lit (.val (.obj o))) (.lit (.cls "C")))
              (.sep
                (.exists_ "x" (.sep (.field (.sub (.lit (.val (.obj o))) "B") "owner" (.var "x"))
                  (.eq (.sub (.var "x") "B") (.sub (.lit (.val (.obj o))) "B"))))
                (.dyn (.lit (.val (.obj o))) (.lit (.cls "C")))))
            (.delete (.val (.obj o))) .true at hdel
          refine .conseq ?_ hdel litWeaken_id
          exact .imply fun _ _ h => by
            change LiteralSat stuckProg _ _
              (.sep
                (.sep
                  (.sep (.field (.sub (.lit (.val (.obj o))) "B") "owner" (.lit (.val (.obj o))))
                    (.pred (.sub (.lit (.val (.obj o))) "B") "isB" (.lit (.cls "B")) []))
                  (.dyn (.lit (.val (.obj o))) (.lit (.cls "C"))))
                (.cted (.lit (.val (.obj o))) (.lit (.cls "C")))) at h
            simp only [LiteralSat] at h ⊢
            rcases h with ⟨h₁, h₂, rfl, ⟨h11, h12, rfl, ⟨h111, h112, rfl, hf, _⟩, hdyn⟩, hct⟩
            refine ⟨h₂, (h111 + h112) + h12, Multiset.add_comm _ h₂, hct,
              ⟨h111 + h112, h12, rfl, ⟨.val (.obj o), ?_⟩, hdyn⟩⟩
            change LiteralSat stuckProg _ _
              (.sep (.field (.sub (.lit (.val (.obj o))) "B") "owner" (.lit (.val (.obj o))))
                (.eq (.sub (.lit (.val (.obj o))) "B") (.sub (.lit (.val (.obj o))) "B")))
            simp only [LiteralSat]
            rcases hf with ⟨o₁, v₁, ha, hb, hmem⟩
            exact ⟨h111 + h112, 0, (Multiset.add_zero _).symm,
              ⟨o₁, v₁, ha, hb, Multiset.mem_add.mpr (.inl hmem)⟩,
              ⟨.val (.obj (.sub o "B")), .val (.obj (.sub o "B")), rfl, rfl, rfl⟩⟩
        · refine .conseq ?_ .false_ litWeaken_id
          exact .imply fun _ _ h => by
            change LiteralSat stuckProg _ _
              (.sep
                (.sep
                  (.sep (.field (.sub (.lit (.val (.obj o))) "B") "owner" (.lit (.val (.obj o))))
                    (.pred (.sub (.lit (.val (.obj o))) "B") "isB" (.lit (.cls "B")) []))
                  (.dyn (.lit (.val (.obj o))) (.lit (.cls "C"))))
                (.cted (.lit (.val (.obj o))) (.lit (.cls "C")))) at h
            simp only [LiteralSat, evalAExpr_sub, evalAExpr_lit, Option.some.injEq,
              AVal.val.injEq, Val.obj.injEq] at h ⊢
            rcases h with ⟨_, _, _, ⟨_, _, _, ⟨_, _, _, _, ⟨_, _, _, _, rfl, _, _, hvalB, _, _⟩⟩,
              _⟩, _⟩
            cases hvalB with
            | sub _ hdb => exact hC (stuckProg_directBase_iff.mp hdb).1

/-! ### Runtime Stuckness of `stuckProg.main` from Empty Heap `0` -/

private theorem stuckProg_dtype_B (o : ObjPtr) (hst : o.staticType = "B") (C' : ClassName) :
    dtype stuckProg o C' = {Resource.dyn o C'} := by
  have hb : stuckProg.bases o.staticType = [] := by rw [hst]; rfl
  rw [dtype_eq_val, dtypeSet_eq_aux]
  change (dtypeSetAux stuckProg 2 o C').val = {Resource.dyn o C'}
  rw [dtypeSetAux_succ, hb]
  rfl

private theorem stuckProg_dtype_C (o : ObjPtr) (hst : o.staticType = "C") (C' : ClassName) :
    dtype stuckProg o C' = {Resource.dyn (.sub o "B") C'} := by
  have hbC : stuckProg.bases o.staticType = ["B"] := by rw [hst]; rfl
  rw [dtype_eq_sum_bases stuckProg_wellFormed hbC C']
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  exact stuckProg_dtype_B (.sub o "B") rfl C'

private theorem stuckProg_loop_stuck_eval (id : ℕ) :
    ∀ h', ¬ EvalCmd stuckProg
      ({Resource.alloc id,
        Resource.field (.sub (.alloc id "C") "B") "owner" (.obj (.alloc id "C")),
        Resource.dyn (.sub (.alloc id "C") "B") "B"} : Heap)
      (.dynamicCall (.val (.obj (.alloc id "C"))) "loop" []) h' := by
  intro h' hev
  cases hev with
  | dynamicDispatch hcls _ _ he hargs _ hdyn hdc _ =>
      obtain ⟨rfl, heqo⟩ := evalExpr_val_inv he
      injection heqo with ho₁; subst ho₁
      cases hargs
      simp only [stuckProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
      rcases hcls with rfl | rfl
      · -- cls = B: Downcast (.alloc id "C") "B" o' is impossible!
        cases hdc with
        | refl hst =>
            simp only [ObjPtr.staticType_alloc, stuckClsB] at hst
            exact absurd hst (by decide)
      · -- cls = C: dtype stuckProg (.alloc id "C") "C" = {dyn oB "C"} ≤ h is impossible!
        simp only [stuckClsC] at hdyn
        rw [stuckProg_dtype_C (.alloc id "C") rfl "C"] at hdyn
        have hmem : Resource.dyn (.sub (.alloc id "C") "B") "C" ∈
            ({Resource.alloc id,
              Resource.field (.sub (.alloc id "C") "B") "owner" (.obj (.alloc id "C")),
              Resource.dyn (.sub (.alloc id "C") "B") "B"} : Heap) :=
          Multiset.subset_of_le hdyn (Multiset.mem_singleton_self _)
        simp at hmem

private theorem divExpr_val_false {prog : Program} {h : Heap} {v : Val} :
    ¬ DivExpr prog h (.val v) := fun hd => by
  cases (divSet_iff prog).mp hd

private theorem divCmd_skip_false {prog : Program} {h : Heap} :
    ¬ DivCmd prog h .skip := fun hd => by
  cases (divSet_iff prog).mp hd

private theorem evalCmd_skip_inv {prog : Program} {h h' : Heap}
    (hev : EvalCmd prog h .skip h') : h' = h := by
  cases hev; rfl

private theorem stuckProg_loop_stuck_div (id : ℕ) :
    ¬ DivCmd stuckProg
      ({Resource.alloc id,
        Resource.field (.sub (.alloc id "C") "B") "owner" (.obj (.alloc id "C")),
        Resource.dyn (.sub (.alloc id "C") "B") "B"} : Heap)
      (.dynamicCall (.val (.obj (.alloc id "C"))) "loop" []) := by
  intro hdiv
  cases (divSet_iff stuckProg).mp hdiv with
  | dynamicE hd => exact divExpr_val_false hd
  | dynamicArgs _ hargs => cases hargs
  | dynamicBody hcls _ _ he hargs _ hdyn hdc _ =>
      obtain ⟨rfl, heqo⟩ := evalExpr_val_inv he
      injection heqo with ho₁; subst ho₁
      cases hargs
      simp only [stuckProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
      rcases hcls with rfl | rfl
      · cases hdc with
        | refl hst =>
            simp only [ObjPtr.staticType_alloc, stuckClsB] at hst
            exact absurd hst (by decide)
      · simp only [stuckClsC] at hdyn
        rw [stuckProg_dtype_C (.alloc id "C") rfl "C"] at hdyn
        have hmem : Resource.dyn (.sub (.alloc id "C") "B") "C" ∈
            ({Resource.alloc id,
              Resource.field (.sub (.alloc id "C") "B") "owner" (.obj (.alloc id "C")),
              Resource.dyn (.sub (.alloc id "C") "B") "B"} : Heap) :=
          Multiset.subset_of_le hdyn (Multiset.mem_singleton_self _)
        simp at hmem

private theorem stuckProg_newC_det {id : ℕ} {h' : Heap}
    (hct : EvalCtor stuckProg {Resource.alloc id} (.alloc id "C") "C" [] h') :
    h' = {Resource.alloc id,
      Resource.field (.sub (.alloc id "C") "B") "owner" (.obj (.alloc id "C")),
      Resource.dyn (.sub (.alloc id "C") "B") "C"} := by
  cases hct with
  | construct hcls hname hargs _ hbases hbody =>
      simp only [stuckProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
      rcases hcls with rfl | rfl
      · simp [stuckClsB] at hname
      · cases hargs
        simp only [stuckClsC] at hbases hbody
        cases hbases with
        | cons hctB hrest =>
            cases hrest
            cases hctB with
            | construct hclsB hnameB hargsB _ hbasesB hbodyB =>
                simp only [stuckProg, List.mem_cons, List.not_mem_nil, or_false] at hclsB
                rcases hclsB with rfl | rfl
                · cases hargsB
                  simp only [stuckClsB] at hbasesB hbodyB
                  cases hbasesB
                  change EvalCmd stuckProg
                    ({Resource.alloc id} +
                      {Resource.field (.sub (.alloc id "C") "B") "owner" .null} +
                      dtype stuckProg (.sub (.alloc id "C") "B") "B") .skip _ at hbodyB
                  have h1eq : _ = ({Resource.alloc id} : Heap) +
                      {Resource.field (.sub (.alloc id "C") "B") "owner" .null} :=
                    add_right_cancel (evalCmd_skip_inv hbodyB)
                  rw [h1eq] at hbody
                  rw [stuckProg_dtype_C (.alloc id "C") rfl "C"] at hbody
                  simp only [Cmd.substThisArgs_eq_substEnv, Cmd.substEnv_update,
                    Expr.substEnv_upcast, Expr.substEnv_var] at hbody
                  change EvalCmd stuckProg
                    ({Resource.alloc id} +
                      {Resource.field (.sub (.alloc id "C") "B") "owner" .null} + 0 +
                      {Resource.dyn (.sub (.alloc id "C") "B") "C"})
                    (.update (.upcast "B" (.val (.obj (.alloc id "C")))) "owner"
                      (.val (.obj (.alloc id "C")))) _ at hbody
                  rw [Multiset.add_zero] at hbody
                  cases hbody with
                  | @update _ _ h₂ _ _ _ _ v _ he1 he2 =>
                      cases he1 with
                      | upcast he1' _ _ =>
                          obtain ⟨rfl, heqo⟩ := evalExpr_val_inv he1'
                          injection heqo with ho1; subst ho1
                          obtain ⟨heq2, rfl⟩ := evalExpr_val_inv he2
                          have hmem : Resource.field (.sub (.alloc id "C") "B") "owner" v ∈
                              (({Resource.alloc id} : Heap) +
                                {Resource.field (.sub (.alloc id "C") "B") "owner" .null} +
                                {Resource.dyn (.sub (.alloc id "C") "B") "C"}) := by
                            rw [← heq2]
                            exact Multiset.mem_add.mpr (.inr (Multiset.mem_singleton_self _))
                          have hv : v = .null := by
                            simp only [Multiset.mem_add, Multiset.mem_singleton,
                              reduceCtorEq, false_or, or_false] at hmem
                            injection hmem
                          subst hv
                          have hrearr : (({Resource.alloc id} : Heap) +
                              {Resource.field (.sub (.alloc id "C") "B") "owner" .null} +
                              {Resource.dyn (.sub (.alloc id "C") "B") "C"}) =
                              ({Resource.alloc id,
                                Resource.dyn (.sub (.alloc id "C") "B") "C"} : Heap) +
                              {Resource.field (.sub (.alloc id "C") "B") "owner" .null} := by
                            simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add,
                              add_comm, add_left_comm, add_assoc]
                          rw [hrearr] at heq2
                          have h2eq : h₂ = {Resource.alloc id,
                              Resource.dyn (.sub (.alloc id "C") "B") "C"} :=
                            add_right_cancel heq2
                          rw [h2eq]
                          simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add,
                            add_comm, add_assoc]
                · simp [stuckClsC] at hnameB

/-- `stuckProg.main` never terminates when executed from the empty heap `0`. -/
theorem stuckProg_no_eval (h' : Heap) : ¬ EvalCmd stuckProg 0 stuckProg.main h' := by
  intro hev
  change EvalCmd stuckProg 0 (.letIn "c" (.new "C" []) (.delete (.var "c"))) h' at hev
  cases hev with
  | letIn he hc =>
      cases he with
      | @new _ _ _ _ id _ hct =>
          rw [Multiset.zero_add] at hct
          have hctEq := stuckProg_newC_det hct
          rw [hctEq] at hc
          simp only [Cmd.subst_eq_substEnv, Cmd.substEnv_delete, Expr.substEnv_var] at hc
          change EvalCmd stuckProg _ (.delete (.val (.obj (.alloc id "C")))) h' at hc
          cases hc with
          | deleteNull he' =>
              obtain ⟨_, hbot⟩ := evalExpr_val_inv he'
              cases hbot
          | deleteObj hdc he' hdtor =>
              obtain ⟨heq, heqo⟩ := evalExpr_val_inv he'
              injection heqo with ho1; subst ho1
              cases hdc with
              | refl hst =>
                  simp only [ObjPtr.staticType_alloc] at hst
                  subst hst
                  have hdelEq : _ = ({Resource.alloc id,
                      Resource.field (.sub (.alloc id "C") "B") "owner" (.obj (.alloc id "C")),
                      Resource.dyn (.sub (.alloc id "C") "B") "C"} : Heap) :=
                    add_right_cancel heq
                  rw [hdelEq] at hdtor
                  cases hdtor with
                  | @destruct _ hₙ _ _ _ _ fvals hcls hname hflen hbody hbases =>
                      simp only [stuckProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
                      rcases hcls with rfl | rfl
                      · simp [stuckClsB] at hname
                      · cases fvals with
                        | cons _ _ => simp [stuckClsC] at hflen
                        | nil =>
                            change EvalCmd stuckProg _ .skip
                              (hₙ + dtype stuckProg (.alloc id "C") "C" + 0) at hbody
                            rw [stuckProg_dtype_C (.alloc id "C") rfl "C",
                              Multiset.add_zero] at hbody
                            have hbodyEq := evalCmd_skip_inv hbody
                            have hrearr : ({Resource.alloc id,
                                Resource.field (.sub (.alloc id "C") "B") "owner"
                                  (.obj (.alloc id "C")),
                                Resource.dyn (.sub (.alloc id "C") "B") "C"} : Heap) =
                                ({Resource.alloc id,
                                  Resource.field (.sub (.alloc id "C") "B") "owner"
                                    (.obj (.alloc id "C"))} : Heap) +
                                {Resource.dyn (.sub (.alloc id "C") "B") "C"} := by
                              simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add,
                                add_comm, add_left_comm]
                            rw [hrearr] at hbodyEq
                            have hneq : hₙ = {Resource.alloc id,
                                Resource.field (.sub (.alloc id "C") "B") "owner"
                                  (.obj (.alloc id "C"))} :=
                              add_right_cancel hbodyEq
                            rw [hneq] at hbases
                            simp only [stuckClsC, List.reverse_cons, List.reverse_nil,
                              List.nil_append] at hbases
                            cases hbases with
                            | cons hdtorB _ =>
                                rw [stuckProg_dtype_B (.sub (.alloc id "C") "B") rfl "B"] at hdtorB
                                cases hdtorB with
                                | destruct hclsB hnameB _ hbodyB _ =>
                                    simp only [stuckProg, List.mem_cons, List.not_mem_nil,
                                      or_false] at hclsB
                                    rcases hclsB with rfl | rfl
                                    · simp only [stuckClsB, Cmd.substThis_eq_subst,
                                        Cmd.subst_eq_substEnv, Cmd.substEnv_letIn,
                                        Cmd.substEnv_dynamicCall, Expr.substEnv_field,
                                        Expr.substEnv_var, List.map_nil] at hbodyB
                                      change EvalCmd stuckProg _
                                        (.letIn "y"
                                          (.field (.val (.obj (.sub (.alloc id "C") "B"))) "owner")
                                          (.dynamicCall (.var "y") "loop" [])) _ at hbodyB
                                      have hheapB : ({Resource.alloc id,
                                          Resource.field (.sub (.alloc id "C") "B") "owner"
                                            (.obj (.alloc id "C"))} : Heap) +
                                          {Resource.dyn (.sub (.alloc id "C") "B") "B"} =
                                          {Resource.alloc id,
                                            Resource.field (.sub (.alloc id "C") "B") "owner"
                                              (.obj (.alloc id "C")),
                                            Resource.dyn (.sub (.alloc id "C") "B") "B"} := by
                                        simp only [Multiset.insert_eq_cons,
                                          ← Multiset.singleton_add,
                                          add_comm, add_left_comm]
                                      rw [hheapB] at hbodyB
                                      cases hbodyB with
                                      | @letIn _ _ _ _ _ _ vY heY hcY =>
                                          cases heY with
                                          | lookup heY' =>
                                              obtain ⟨heqY, heqoY⟩ := evalExpr_val_inv heY'
                                              injection heqoY with hoB; subst hoB
                                              have hmemY :
                                                  Resource.field (.sub (.alloc id "C") "B")
                                                    "owner" vY ∈
                                                  ({Resource.alloc id,
                                                    Resource.field (.sub (.alloc id "C") "B")
                                                      "owner" (.obj (.alloc id "C")),
                                                    Resource.dyn (.sub (.alloc id "C") "B")
                                                      "B"} : Heap) := by
                                                rw [← heqY]
                                                exact Multiset.mem_add.mpr
                                                  (.inr (Multiset.mem_singleton_self _))
                                              have hvY : vY = .obj (.alloc id "C") := by
                                                simp only [Multiset.insert_eq_cons,
                                                  Multiset.mem_cons, Multiset.mem_singleton,
                                                  reduceCtorEq, false_or, or_false] at hmemY
                                                injection hmemY
                                              subst hvY
                                              rw [heqY] at hcY
                                              simp only [Cmd.subst_eq_substEnv,
                                                Cmd.substEnv_dynamicCall, Expr.substEnv_var,
                                                List.map_nil] at hcY
                                              change EvalCmd stuckProg _
                                                (.dynamicCall (.val (.obj (.alloc id "C")))
                                                  "loop" []) _ at hcY
                                              exact stuckProg_loop_stuck_eval id _ hcY
                                    · simp [stuckClsC] at hnameB

/-- `stuckProg.main` never diverges when executed from the empty heap `0`. -/
theorem stuckProg_no_div : ¬ DivCmd stuckProg 0 stuckProg.main := by
  intro hdiv
  change DivCmd stuckProg 0 (.letIn "c" (.new "C" []) (.delete (.var "c"))) at hdiv
  cases (divSet_iff stuckProg).mp hdiv with
  | letE hdivE =>
      cases (divSet_iff stuckProg).mp hdivE with
      | @new _ _ _ id _ hdivCtor =>
          rw [Multiset.zero_add] at hdivCtor
          cases (divSet_iff stuckProg).mp hdivCtor with
          | ctorArgs hargs => cases hargs
          | ctorBases hcls hname hargs _ hbases =>
              simp only [stuckProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
              rcases hcls with rfl | rfl
              · simp [stuckClsB] at hname
              · cases hargs
                simp only [stuckClsC] at hbases
                cases hbases with
                | head hdivB =>
                    cases (divSet_iff stuckProg).mp hdivB with
                    | ctorArgs hargsB => cases hargsB
                    | ctorBases hclsB hnameB _ _ hbasesB =>
                        simp only [stuckProg, List.mem_cons, List.not_mem_nil, or_false] at hclsB
                        rcases hclsB with rfl | rfl
                        · simp only [stuckClsB] at hbasesB; cases hbasesB
                        · simp [stuckClsC] at hnameB
                    | ctorBody hclsB hnameB _ _ _ hbodyB =>
                        simp only [stuckProg, List.mem_cons, List.not_mem_nil, or_false] at hclsB
                        rcases hclsB with rfl | rfl
                        · change DivCmd stuckProg _ .skip at hbodyB
                          exact divCmd_skip_false hbodyB
                        · simp [stuckClsC] at hnameB
                | tail _ hrest => cases hrest
          | ctorBody hcls hname hargs _ _ hbody =>
              simp only [stuckProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
              rcases hcls with rfl | rfl
              · simp [stuckClsB] at hname
              · cases hargs
                simp only [stuckClsC, Cmd.substThisArgs_eq_substEnv, Cmd.substEnv_update,
                  Expr.substEnv_upcast, Expr.substEnv_var] at hbody
                change DivCmd stuckProg _
                  (.update (.upcast "B" (.val (.obj (.alloc id "C")))) "owner"
                    (.val (.obj (.alloc id "C")))) at hbody
                cases (divSet_iff stuckProg).mp hbody with
                | updateL hdivU =>
                    cases (divSet_iff stuckProg).mp hdivU with
                    | upcast hdivV => exact divExpr_val_false hdivV
                | updateR _ hdivV => exact divExpr_val_false hdivV
  | letC he hdivC =>
      cases he with
      | @new _ _ _ _ id _ hct =>
          rw [Multiset.zero_add] at hct
          have hctEq := stuckProg_newC_det hct
          rw [hctEq] at hdivC
          simp only [Cmd.subst_eq_substEnv, Cmd.substEnv_delete, Expr.substEnv_var] at hdivC
          change DivCmd stuckProg _ (.delete (.val (.obj (.alloc id "C")))) at hdivC
          cases (divSet_iff stuckProg).mp hdivC with
          | deleteE hdivV => exact divExpr_val_false hdivV
          | deleteDtor hdc he' hdivDtor =>
              obtain ⟨heq, heqo⟩ := evalExpr_val_inv he'
              injection heqo with ho1; subst ho1
              cases hdc with
              | refl hst =>
                  simp only [ObjPtr.staticType_alloc] at hst
                  subst hst
                  have hdelEq : _ = ({Resource.alloc id,
                      Resource.field (.sub (.alloc id "C") "B") "owner" (.obj (.alloc id "C")),
                      Resource.dyn (.sub (.alloc id "C") "B") "C"} : Heap) :=
                    add_right_cancel heq
                  rw [hdelEq] at hdivDtor
                  cases (divSet_iff stuckProg).mp hdivDtor with
                  | dtorBody hcls hname hbody =>
                      simp only [stuckProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
                      rcases hcls with rfl | rfl
                      · simp [stuckClsB] at hname
                      · change DivCmd stuckProg _ .skip at hbody
                        exact divCmd_skip_false hbody
                  | @dtorBases _ hₙ _ _ _ fvals hcls hname hflen hbody hbases =>
                      simp only [stuckProg, List.mem_cons, List.not_mem_nil, or_false] at hcls
                      rcases hcls with rfl | rfl
                      · simp [stuckClsB] at hname
                      · cases fvals with
                        | cons _ _ => simp [stuckClsC] at hflen
                        | nil =>
                            change EvalCmd stuckProg _ .skip
                              (hₙ + dtype stuckProg (.alloc id "C") "C" + 0) at hbody
                            rw [stuckProg_dtype_C (.alloc id "C") rfl "C",
                              Multiset.add_zero] at hbody
                            have hbodyEq := evalCmd_skip_inv hbody
                            have hrearr : ({Resource.alloc id,
                                Resource.field (.sub (.alloc id "C") "B") "owner"
                                  (.obj (.alloc id "C")),
                                Resource.dyn (.sub (.alloc id "C") "B") "C"} : Heap) =
                                ({Resource.alloc id,
                                  Resource.field (.sub (.alloc id "C") "B") "owner"
                                    (.obj (.alloc id "C"))} : Heap) +
                                {Resource.dyn (.sub (.alloc id "C") "B") "C"} := by
                              simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add,
                                add_comm, add_left_comm]
                            rw [hrearr] at hbodyEq
                            have hneq : hₙ = {Resource.alloc id,
                                Resource.field (.sub (.alloc id "C") "B") "owner"
                                  (.obj (.alloc id "C"))} :=
                              add_right_cancel hbodyEq
                            rw [hneq] at hbases
                            simp only [stuckClsC, List.reverse_cons, List.reverse_nil,
                              List.nil_append] at hbases
                            cases hbases with
                            | tail _ hrest => cases hrest
                            | head hdivDtorB =>
                                have hdtB := stuckProg_dtype_B (.sub (.alloc id "C") "B") rfl "B"
                                rw [hdtB] at hdivDtorB
                                have hheapB : ({Resource.alloc id,
                                    Resource.field (.sub (.alloc id "C") "B") "owner"
                                      (.obj (.alloc id "C"))} : Heap) +
                                    {Resource.dyn (.sub (.alloc id "C") "B") "B"} =
                                    {Resource.alloc id,
                                      Resource.field (.sub (.alloc id "C") "B") "owner"
                                        (.obj (.alloc id "C")),
                                      Resource.dyn (.sub (.alloc id "C") "B") "B"} := by
                                  simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add,
                                    add_comm, add_left_comm]
                                rw [hheapB] at hdivDtorB
                                cases (divSet_iff stuckProg).mp hdivDtorB with
                                | dtorBases hclsB hnameB _ _ hbasesB =>
                                    simp only [stuckProg, List.mem_cons, List.not_mem_nil,
                                      or_false] at hclsB
                                    rcases hclsB with rfl | rfl
                                    · simp only [stuckClsB] at hbasesB; cases hbasesB
                                    · simp [stuckClsC] at hnameB
                                | dtorBody hclsB hnameB hbodyB =>
                                    simp only [stuckProg, List.mem_cons, List.not_mem_nil,
                                      or_false] at hclsB
                                    rcases hclsB with rfl | rfl
                                    · simp only [stuckClsB, Cmd.substThis_eq_subst,
                                        Cmd.subst_eq_substEnv, Cmd.substEnv_letIn,
                                        Cmd.substEnv_dynamicCall, Expr.substEnv_field,
                                        Expr.substEnv_var, List.map_nil] at hbodyB
                                      change DivCmd stuckProg _
                                        (.letIn "y"
                                          (.field (.val (.obj (.sub (.alloc id "C") "B"))) "owner")
                                          (.dynamicCall (.var "y") "loop" [])) at hbodyB
                                      cases (divSet_iff stuckProg).mp hbodyB with
                                      | letE hdivL =>
                                          cases (divSet_iff stuckProg).mp hdivL with
                                          | lookup hdivV => exact divExpr_val_false hdivV
                                      | @letC _ _ _ _ _ vY heY hdivCall =>
                                          cases heY with
                                          | lookup heY' =>
                                              obtain ⟨heqY, heqoY⟩ := evalExpr_val_inv heY'
                                              injection heqoY with hoB; subst hoB
                                              have hmemY :
                                                  Resource.field (.sub (.alloc id "C") "B")
                                                    "owner" vY ∈
                                                  ({Resource.alloc id,
                                                    Resource.field (.sub (.alloc id "C") "B")
                                                      "owner" (.obj (.alloc id "C")),
                                                    Resource.dyn (.sub (.alloc id "C") "B")
                                                      "B"} : Heap) := by
                                                rw [← heqY]
                                                exact Multiset.mem_add.mpr
                                                  (.inr (Multiset.mem_singleton_self _))
                                              have hvY : vY = .obj (.alloc id "C") := by
                                                simp only [Multiset.insert_eq_cons,
                                                  Multiset.mem_cons, Multiset.mem_singleton,
                                                  reduceCtorEq, false_or, or_false] at hmemY
                                                injection hmemY
                                              subst hvY
                                              rw [heqY] at hdivCall
                                              simp only [Cmd.subst_eq_substEnv,
                                                Cmd.substEnv_dynamicCall, Expr.substEnv_var,
                                                List.map_nil] at hdivCall
                                              change DivCmd stuckProg _
                                                (.dynamicCall (.val (.obj (.alloc id "C")))
                                                  "loop" []) at hdivCall
                                              exact stuckProg_loop_stuck_div id hdivCall
                                    · simp [stuckClsC] at hnameB

/-- **Counterexample 1**: Literal Theorem 1 (`main.tex:554-557`) fails under literal unguarded
`ADyntype` (`main.tex:300-308`) and literal `dyn` satisfaction (`main.tex:292, 781`). -/
theorem literal_soundness_false :
    ¬ ∀ prog : Program, LiteralProgramCorrect prog →
        (∃ h', EvalCmd prog 0 prog.main h') ∨ DivCmd prog 0 prog.main := by
  intro hsound
  rcases hsound stuckProg stuckProg_literalProgramCorrect with ⟨h', hev⟩ | hdiv
  · exact stuckProg_no_eval h' hev
  · exact stuckProg_no_div hdiv

/-- Under the repaired calculus (`Assertions.lean`, `Logic.lean`), `stuckProg` is rejected. -/
theorem stuckProg_not_programCorrect : ¬ ProgramCorrect stuckProg := fun h =>
  (soundness h).elim (fun ⟨h', hev⟩ => stuckProg_no_eval h' hev) stuckProg_no_div

end Papers.arxiv_2306_02073

end
