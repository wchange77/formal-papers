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

public import Papers.arxiv_2306_02073.Assertions
public import Papers.arxiv_2306_02073.HContext

import Mathlib.Logic.Relation

/-!
# Program Logic, Behavioral Subtyping, Class Verification, and Equivariance

This module formalizes the separation-logic verification rules (Figure 3 and Appendix C),
behavioral subtyping (`SpecDerives`, `MethodRefines`, `DtorRefines`, Section 3.3), method/
destructor/constructor/class/program verification (Sections 3.2–3.6), transitive override
propagation along `SubClass`, and allocation-ID equivariance of all four Hoare judgments for
Niels Mommen and Bart Jacobs, *Verifying C++ Dynamic Binding* (`arXiv:2306.02073`).

## Main definitions

- `HoareExpr`, `HoareCmd`, `HoareCtor`, `HoareDtor`: mutually inductive separation-logic
  judgments $\Gamma \vdash \{P\}\ \_\ \{Q\}$ (with the sharp repair substituting
  `[o/this, C/θ]` / `[o/this, C'/θ]` into destructor postconditions in `HDestruct`, `HDelete`,
  and destructor verification, aligning them with behavioral subtyping at `main.tex:462`).
- `SpecDerives`, `MethodRefines`, `DtorRefines`: Parkinson–Bierman behavioral subtyping.
- `MethodOverrideCorrect`, `MethodCorrect`, `DtorOverrideCorrect`, `DtorCorrect`,
  `CtorCorrect`, `ClassCorrect`, `ProgramCorrect`: modular class and program verification.

## Main results

- `specDerives_hoareCmd`, `specDerives_hoareDtor`: transfer of behavioral subtyping proofs to
  command and destructor triples.
- `methodOverride_of_subClass`, `dtorOverride_of_subClass`: transitive override refinement
  along `SubClass prog D B`.
- `hoareExpr_renameId`, `hoareCmd_renameId`, `hoareCtor_renameId`, `hoareDtor_renameId`:
  equivariance of the Hoare calculus under bijections fixing `prog`.
-/

public section

namespace Papers.arxiv_2306_02073

/-! ### Mutually Inductive Separation-Logic Judgments (Figure 3 & Appendix C) -/

mutual

/-- Expression Hoare judgment $\Gamma \vdash \{P\}\ e\ \{Q\}$ (Appendix C). -/
public inductive HoareExpr (prog : Program) : Asn → Expr → Asn → Prop where
  | frame {P Q R : Asn} {e : Expr}
      (he : HoareExpr prog P e Q) :
      HoareExpr prog (.sep P R) e (.sep Q R)
  | conseq {P P' Q' Q : Asn} {e : Expr}
      (hp : AsnWeaken prog P P')
      (he : HoareExpr prog P' e Q')
      (hq : ∀ v : Val, AsnWeaken prog (Q'.subst varResult (.val v)) (Q.subst varResult (.val v))) :
      HoareExpr prog P e Q
  | null :
      HoareExpr prog .true (.val .null) (.eq (.var varResult) (.lit (.val .null)))
  | ptr {o : ObjPtr} :
      HoareExpr prog .true (.val (.obj o)) (.eq (.var varResult) (.lit (.val (.obj o))))
  | lookup {o : ObjPtr} {f : FieldName} {v : Val} :
      HoareExpr prog
        (.field (.lit (.val (.obj o))) f (.lit (.val v)))
        (.field (.val (.obj o)) f)
        (.and (.field (.lit (.val (.obj o))) f (.lit (.val v)))
          (.eq (.var varResult) (.lit (.val v))))
  | context {P Q R : Asn} {e : Expr} {K : ExprCtx}
      (he : HoareExpr prog P e Q)
      (hK : ∀ v : Val, HoareExpr prog (Q.subst varResult (.val v)) (K.plug (.val v)) R) :
      HoareExpr prog P (K.plug e) R
  | new {C : ClassName} {cls : ClassDecl} {vs : List Val}
      (hcls : cls ∈ prog.classes)
      (hname : cls.name = C)
      (hlen : vs.length = cls.ctor.params.length) :
      HoareExpr prog
        (cls.ctor.req.substArgs cls.ctor.params vs)
        (.new C (vs.map .val))
        (.sep (cls.ctor.ens.substNewPost cls.ctor.params vs)
          (.cted (.var varResult) (.lit (.cls C))))
  | upcast {o : ObjPtr} {C' C : ClassName} {P : Asn}
      (hst : o.staticType = C')
      (hbase : DirectBase prog C' C) :
      HoareExpr prog (P.subst varResult (.val (.obj (.sub o C)))) (.upcast C (.val (.obj o))) P
  | exists_ {x : VarName} {P Q : Asn} {e : Expr}
      (h : ∀ ν : AVal, HoareExpr prog (P.subst x ν) e Q) :
      HoareExpr prog (.exists_ x P) e Q
  | false_ {e : Expr} {Q : Asn} :
      HoareExpr prog .false e Q

/-- Command Hoare judgment $\Gamma \vdash \{P\}\ c\ \{Q\}$ (Figure 3 & Appendix C). -/
public inductive HoareCmd (prog : Program) : Asn → Cmd → Asn → Prop where
  | frame {P Q R : Asn} {c : Cmd}
      (hc : HoareCmd prog P c Q) :
      HoareCmd prog (.sep P R) c (.sep Q R)
  | conseq {P P' Q' Q : Asn} {c : Cmd}
      (hp : AsnWeaken prog P P')
      (hc : HoareCmd prog P' c Q')
      (hq : AsnWeaken prog Q' Q) :
      HoareCmd prog P c Q
  | update {o : ObjPtr} {f : FieldName} {v : Val} :
      HoareCmd prog
        (.exists_ "_w" (.field (.lit (.val (.obj o))) f (.var "_w")))
        (.update (.val (.obj o)) f (.val v))
        (.field (.lit (.val (.obj o))) f (.lit (.val v)))
  | letIn {P Q R : Asn} {x : VarName} {e : Expr} {c : Cmd}
      (he : HoareExpr prog P e Q)
      (hc : ∀ v : Val, HoareCmd prog (Q.subst varResult (.val v)) (c.subst x v) R) :
      HoareCmd prog P (.letIn x e c) R
  | seq {P Q R : Asn} {c₁ c₂ : Cmd}
      (hc₁ : HoareCmd prog P c₁ Q)
      (hc₂ : HoareCmd prog Q c₂ R) :
      HoareCmd prog P (.seq c₁ c₂) R
  | skip {P : Asn} :
      HoareCmd prog P .skip P
  | context {P Q R : Asn} {e : Expr} {K : CmdCtx}
      (he : HoareExpr prog P e Q)
      (hK : ∀ v : Val, HoareCmd prog (Q.subst varResult (.val v)) (K.plug (.val v)) R) :
      HoareCmd prog P (K.plug e) R
  | deleteNull :
      HoareCmd prog .true (.delete (.val .null)) .true
  | delete {o : ObjPtr} {C C' : ClassName} {cls : ClassDecl}
      (hcls : cls ∈ prog.classes)
      (hname : cls.name = C)
      (hst : o.staticType = C) :
      HoareCmd prog
        (.sep (.cted (.lit (.val (.obj o))) (.lit (.cls C'))) (cls.dtor.req.substDtor o C'))
        (.delete (.val (.obj o)))
        (cls.dtor.ens.substDtor o C')
  | staticDispatch {o : ObjPtr} {C : ClassName} {m : MethodName}
      {cls : ClassDecl} {md : MethodDecl} {vs : List Val}
      (hcls : cls ∈ prog.classes)
      (hname : cls.name = C)
      (hmd : md ∈ cls.methods)
      (hmname : md.name = m)
      (hval : ValidPtr prog o)
      (hst : o.staticType = C)
      (hlen : vs.length = md.params.length) :
      HoareCmd prog
        (md.req.substMethod o C md.params vs)
        (.staticCall (.val (.obj o)) C m (vs.map .val))
        (md.ens.substMethod o C md.params vs)
  | dynamicDispatch {o : ObjPtr} {C C' : ClassName} {m : MethodName}
      {cls : ClassDecl} {md : MethodDecl} {vs : List Val}
      (hcls : cls ∈ prog.classes)
      (hname : cls.name = C)
      (hmd : md ∈ cls.methods)
      (hmname : md.name = m)
      (hst : o.staticType = C)
      (hlen : vs.length = md.params.length) :
      HoareCmd prog
        (.and (.dyn (.lit (.val (.obj o))) (.lit (.cls C')))
          (md.req.substMethod o C' md.params vs))
        (.dynamicCall (.val (.obj o)) m (vs.map .val))
        (md.ens.substMethod o C' md.params vs)
  | exists_ {x : VarName} {P Q : Asn} {c : Cmd}
      (h : ∀ ν : AVal, HoareCmd prog (P.subst x ν) c Q) :
      HoareCmd prog (.exists_ x P) c Q
  | false_ {c : Cmd} {Q : Asn} :
      HoareCmd prog .false c Q

/-- Constructor Hoare judgment $\Gamma \vdash \{P\}\ o \deref C(\overline{e})\ \{Q\}$. -/
public inductive HoareCtor (prog : Program) : Asn → ObjPtr → ClassName → List Expr → Asn → Prop
  where
  | frame {P Q R : Asn} {o : ObjPtr} {C : ClassName} {args : List Expr}
      (hc : HoareCtor prog P o C args Q) :
      HoareCtor prog (.sep P R) o C args (.sep Q R)
  | conseq {P P' Q' Q : Asn} {o : ObjPtr} {C : ClassName} {args : List Expr}
      (hp : AsnWeaken prog P P')
      (hc : HoareCtor prog P' o C args Q')
      (hq : AsnWeaken prog Q' Q) :
      HoareCtor prog P o C args Q
  | context {P Q R : Asn} {o : ObjPtr} {C : ClassName} {vs : List Val} {e : Expr} {es : List Expr}
      (he : HoareExpr prog P e Q)
      (hK : ∀ v : Val,
        HoareCtor prog (Q.subst varResult (.val v)) o C (vs.map .val ++ .val v :: es) R) :
      HoareCtor prog P o C (vs.map .val ++ e :: es) R
  | construct {o : ObjPtr} {C : ClassName} {cls : ClassDecl} {vs : List Val}
      (hcls : cls ∈ prog.classes)
      (hname : cls.name = C)
      (hval : ValidPtr prog o)
      (hst : o.staticType = C)
      (hlen : vs.length = cls.ctor.params.length) :
      HoareCtor prog
        (cls.ctor.req.substArgs cls.ctor.params vs)
        o C (vs.map .val)
        (cls.ctor.ens.substThisArgs o cls.ctor.params vs)
  | exists_ {x : VarName} {P Q : Asn} {o : ObjPtr} {C : ClassName} {args : List Expr}
      (h : ∀ ν : AVal, HoareCtor prog (P.subst x ν) o C args Q) :
      HoareCtor prog (.exists_ x P) o C args Q
  | false_ {o : ObjPtr} {C : ClassName} {args : List Expr} {Q : Asn} :
      HoareCtor prog .false o C args Q

/-- Destructor Hoare judgment $\Gamma \vdash \{P\}\ o \deref \texttt{\textasciitilde}C()\ \{Q\}$. -/
public inductive HoareDtor (prog : Program) : Asn → ObjPtr → ClassName → Asn → Prop where
  | frame {P Q R : Asn} {o : ObjPtr} {C : ClassName}
      (hd : HoareDtor prog P o C Q) :
      HoareDtor prog (.sep P R) o C (.sep Q R)
  | conseq {P P' Q' Q : Asn} {o : ObjPtr} {C : ClassName}
      (hp : AsnWeaken prog P P')
      (hd : HoareDtor prog P' o C Q')
      (hq : AsnWeaken prog Q' Q) :
      HoareDtor prog P o C Q
  | destruct {o : ObjPtr} {C : ClassName} {cls : ClassDecl}
      (hcls : cls ∈ prog.classes)
      (hname : cls.name = C)
      (hval : ValidPtr prog o)
      (hst : o.staticType = C) :
      HoareDtor prog (cls.dtor.req.substDtor o C) o C (cls.dtor.ens.substDtor o C)
  | exists_ {x : VarName} {P Q : Asn} {o : ObjPtr} {C : ClassName}
      (h : ∀ ν : AVal, HoareDtor prog (P.subst x ν) o C Q) :
      HoareDtor prog (.exists_ x P) o C Q
  | false_ {o : ObjPtr} {C : ClassName} {Q : Asn} :
      HoareDtor prog .false o C Q

end

/-! ### Behavioral Subtyping (Section 3.3, Parkinson–Bierman Structural Proof Trees) -/

/-- Structural separation-logic derivation of $\{P\}\,\_\,\{Q\}$ from leaf $\{P_0\}\,\_\,\{Q_0\}$
using `HConseq`, `HFrame`, `HExists`, and `HFalse` (`main.tex:461-478`). -/
public inductive SpecDerives (prog : Program) (P₀ Q₀ : Asn) : Asn → Asn → Prop where
  | leaf : SpecDerives prog P₀ Q₀ P₀ Q₀
  | conseq {P P' Q' Q : Asn}
      (hp : AsnWeaken prog P P')
      (hd : SpecDerives prog P₀ Q₀ P' Q')
      (hq : AsnWeaken prog Q' Q) :
      SpecDerives prog P₀ Q₀ P Q
  | frame {P Q R : Asn}
      (hd : SpecDerives prog P₀ Q₀ P Q) :
      SpecDerives prog P₀ Q₀ (.sep P R) (.sep Q R)
  | exists_ {x : VarName} {P Q : Asn}
      (hd : ∀ ν : AVal, SpecDerives prog P₀ Q₀ (P.subst x ν) Q) :
      SpecDerives prog P₀ Q₀ (.exists_ x P) Q
  | false_ {Q : Asn} :
      SpecDerives prog P₀ Q₀ .false Q

/-- Behavioral subtyping for an overriding method specification (`main.tex:462-478`):
$\Gamma \vdash \{P_D\}\,\_\,\{Q_D\} \Rightarrow_{D,B} \{P_B\}\,\_\,\{Q_B\}$. -/
@[expose] public def MethodRefines (prog : Program) (D B : ClassName) (xs : List VarName)
    (P_D Q_D P_B Q_B : Asn) : Prop :=
  ∀ (o o' : ObjPtr) (vs : List Val),
    ValidPtr prog o → o.staticType = B → Downcast o D o' → vs.length = xs.length →
    SpecDerives prog
      (P_D.substMethod o' D xs vs) (Q_D.substMethod o' D xs vs)
      (P_B.substMethod o D xs vs) (Q_B.substMethod o D xs vs)

/-- Behavioral subtyping for an overriding destructor specification (`main.tex:959`). -/
@[expose] public def DtorRefines (prog : Program) (D B : ClassName)
    (P_D Q_D P_B Q_B : Asn) : Prop :=
  ∀ (o o' : ObjPtr),
    ValidPtr prog o → o.staticType = B → Downcast o D o' →
    SpecDerives prog
      (P_D.substDtor o' D) (Q_D.substDtor o' D)
      (P_B.substDtor o D) (Q_B.substDtor o D)

/-- Applying a structural `SpecDerives` tree to any `HoareCmd` derivation. -/
theorem specDerives_hoareCmd {prog : Program} {P₀ Q₀ P Q : Asn} {c : Cmd}
    (hd : SpecDerives prog P₀ Q₀ P Q) (hc : HoareCmd prog P₀ c Q₀) :
    HoareCmd prog P c Q := by
  induction hd with
  | leaf => exact hc
  | conseq hp _ hq ih => exact .conseq hp ih hq
  | frame _ ih => exact .frame ih
  | exists_ _ ih => exact .exists_ ih
  | false_ => exact .false_

/-- Applying a structural `SpecDerives` tree to any `HoareDtor` derivation. -/
theorem specDerives_hoareDtor {prog : Program} {P₀ Q₀ P Q : Asn} {o : ObjPtr} {C : ClassName}
    (hd : SpecDerives prog P₀ Q₀ P Q) (ht : HoareDtor prog P₀ o C Q₀) :
    HoareDtor prog P o C Q := by
  induction hd with
  | leaf => exact ht
  | conseq hp _ hq ih => exact .conseq hp ih hq
  | frame _ ih => exact .frame ih
  | exists_ _ ih => exact .exists_ ih
  | false_ => exact .false_

/-! ### Method, Destructor, Constructor, Class, and Program Verification (Sections 3.2–3.6) -/

/-- Recursive method-override correctness check (`main.tex:483-497`). -/
public inductive MethodOverrideCorrect (prog : Program) (C : ClassName) :
    ClassName → MethodName → Prop where
  | mk {C' : ClassName} {m : MethodName}
      {clsC clsC' : ClassDecl} {mdC mdC' : MethodDecl}
      (hclsC : clsC ∈ prog.classes) (hnameC : clsC.name = C)
      (hmdC : mdC ∈ clsC.methods) (hmnameC : mdC.name = m)
      (hclsC' : clsC' ∈ prog.classes) (hnameC' : clsC'.name = C')
      (hmdC' : mdC' ∈ clsC'.methods) (hmnameC' : mdC'.name = m)
      (hlen : mdC.params.length = mdC'.params.length)
      (href : ∀ (o o' : ObjPtr) (vs : List Val),
        ValidPtr prog o → o.staticType = C' → Downcast o C o' → vs.length = mdC.params.length →
        SpecDerives prog
          (mdC.req.substMethod o' C mdC.params vs) (mdC.ens.substMethod o' C mdC.params vs)
          (mdC'.req.substMethod o C mdC'.params vs) (mdC'.ens.substMethod o C mdC'.params vs))
      (hbases : ∀ C'' ∈ clsC'.bases,
        ∀ clsC'' ∈ prog.classes, clsC''.name = C'' →
        ∀ mdC'' ∈ clsC''.methods, mdC''.name = m →
        MethodOverrideCorrect prog C C'' m) :
      MethodOverrideCorrect prog C C' m

/-- Method correctness in class `C` (`main.tex:501-513`). -/
@[expose] public def MethodCorrect (prog : Program) (cls : ClassDecl) (md : MethodDecl) : Prop :=
  (∀ C' ∈ cls.bases, ∀ cls' ∈ prog.classes, cls'.name = C' →
    ∀ md' ∈ cls'.methods, md'.name = md.name →
    MethodOverrideCorrect prog cls.name C' md.name) ∧
  (∀ (o : ObjPtr) (vs : List Val),
    ValidPtr prog o → o.staticType = cls.name → vs.length = md.params.length →
    HoareCmd prog
      (md.req.substMethod o cls.name md.params vs)
      (md.body.substThisArgs o md.params vs)
      (md.ens.substMethod o cls.name md.params vs))

/-- Recursive destructor-override correctness check (`main.tex:955-968`). -/
public inductive DtorOverrideCorrect (prog : Program) (C : ClassName) : ClassName → Prop where
  | mk {C' : ClassName} {clsC clsC' : ClassDecl}
      (hclsC : clsC ∈ prog.classes) (hnameC : clsC.name = C)
      (hclsC' : clsC' ∈ prog.classes) (hnameC' : clsC'.name = C')
      (href : DtorRefines prog C C' clsC.dtor.req clsC.dtor.ens clsC'.dtor.req clsC'.dtor.ens)
      (hbases : ∀ C'' ∈ clsC'.bases, DtorOverrideCorrect prog C C'') :
      DtorOverrideCorrect prog C C'

/-- Sequential verification of direct base constructor initializers (`main.tex:449-453`). -/
public inductive CtorBasesCorrect (prog : Program) (o : ObjPtr) (xs : List VarName)
    (vs : List Val) : Asn → List (ClassName × List Expr) → Asn → Prop where
  | nil {P : Asn} : CtorBasesCorrect prog o xs vs P [] P
  | cons {P₀ P₁ Pₙ : Asn} {B : ClassName} {es : List Expr} {rest : List (ClassName × List Expr)}
      (hhead : HoareCtor prog P₀ (.sub o B) B (es.map (Expr.substThisArgs o xs vs))
        (.sep P₁ (.dyn (.lit (.val (.obj (.sub o B)))) (.lit (.cls B)))))
      (htail : CtorBasesCorrect prog o xs vs P₁ rest Pₙ) :
      CtorBasesCorrect prog o xs vs P₀ ((B, es) :: rest) Pₙ

/-- Constructor correctness in class `cls` (`main.tex:446-457`). -/
@[expose] public def CtorCorrect (prog : Program) (cls : ClassDecl) : Prop :=
  ∀ (o : ObjPtr) (vs : List Val),
    ValidPtr prog o → o.staticType = cls.name → vs.length = cls.ctor.params.length →
    ∃ Pₙ : Asn,
      CtorBasesCorrect prog o cls.ctor.params vs
        (cls.ctor.req.substArgs cls.ctor.params vs) cls.ctor.baseInits Pₙ ∧
      HoareCmd prog
        (.sep (.sep Pₙ (fieldNullAsn o cls.fields))
          (.dyn (.lit (.val (.obj o))) (.lit (.cls cls.name))))
        (cls.ctor.body.substThisArgs o cls.ctor.params vs)
        (cls.ctor.ens.substThisArgs o cls.ctor.params vs)

/-- Reverse-order verification of direct base destructor calls (`main.tex:529-531`). -/
public inductive DtorBasesCorrect (prog : Program) (o : ObjPtr) :
    Asn → List ClassName → Asn → Prop where
  | nil {P : Asn} : DtorBasesCorrect prog o P [] P
  | cons {Pₙ P₁ P₀ : Asn} {B : ClassName} {rest : List ClassName}
      (hhead : HoareDtor prog
        (.sep Pₙ (.dyn (.lit (.val (.obj (.sub o B)))) (.lit (.cls B))))
        (.sub o B) B P₁)
      (htail : DtorBasesCorrect prog o P₁ rest P₀) :
      DtorBasesCorrect prog o Pₙ (B :: rest) P₀

/-- Destructor correctness in class `cls` (`main.tex:521-535`, with the sharp repair substituting
`[o/this, C/θ]` into `cls.dtor.ens`). -/
@[expose] public def DtorCorrect (prog : Program) (cls : ClassDecl) : Prop :=
  (∀ C' ∈ cls.bases, DtorOverrideCorrect prog cls.name C') ∧
  (∀ (o : ObjPtr), ValidPtr prog o → o.staticType = cls.name →
    ∃ Pₙ : Asn,
      HoareCmd prog
        (cls.dtor.req.substDtor o cls.name)
        (cls.dtor.body.substThis o)
        (.sep (.sep Pₙ (fieldAnyAsn o cls.fields))
          (.dyn (.lit (.val (.obj o))) (.lit (.cls cls.name)))) ∧
      DtorBasesCorrect prog o Pₙ cls.bases.reverse (cls.dtor.ens.substDtor o cls.name))

/-- Class correctness (`main.tex:539, 973-979`), including the standing requirement that every
derived class overrides all methods declared in its direct bases. -/
@[expose] public def ClassCorrect (prog : Program) (cls : ClassDecl) : Prop :=
  CtorCorrect prog cls ∧
  DtorCorrect prog cls ∧
  (∀ md ∈ cls.methods, MethodCorrect prog cls md) ∧
  (∀ B ∈ cls.bases, ∀ clsB ∈ prog.classes, clsB.name = B →
    ∀ mdB ∈ clsB.methods,
      ∃ md ∈ cls.methods, md.name = mdB.name ∧ md.params.length = mdB.params.length)

/-- Program correctness $\vdash \text{program correct}$ (`main.tex:543-551, 1059-1062`). -/
@[expose] public def ProgramCorrect (prog : Program) : Prop :=
  prog.WellFormed ∧
  (∀ cls ∈ prog.classes, ClassCorrect prog cls) ∧
  HoareCmd prog .true prog.main .true

/-! ### Transitive Override Propagation Along `SubClass` -/

private theorem class_unique {prog : Program} (hwf : prog.WellFormed)
    {c₁ c₂ : ClassDecl} (h1 : c₁ ∈ prog.classes) (h2 : c₂ ∈ prog.classes)
    (heq : c₁.name = c₂.name) : c₁ = c₂ := by
  have hf1 := (findClass_eq_some_iff hwf).mpr ⟨h1, rfl⟩
  have hf2 := (findClass_eq_some_iff hwf).mpr ⟨h2, heq.symm⟩
  rw [hf1] at hf2
  exact Option.some.inj hf2

private theorem method_unique {prog : Program} (hwf : prog.WellFormed)
    {cls : ClassDecl} (hcls : cls ∈ prog.classes)
    {m₁ m₂ : MethodDecl} (h1 : m₁ ∈ cls.methods) (h2 : m₂ ∈ cls.methods)
    (heq : m₁.name = m₂.name) : m₁ = m₂ := by
  have hf1 := (findMethod_eq_some_iff hwf hcls).mpr ⟨h1, rfl⟩
  have hf2 := (findMethod_eq_some_iff hwf hcls).mpr ⟨h2, heq.symm⟩
  rw [hf1] at hf2
  exact Option.some.inj hf2

/-- If `SubClass prog D B` and `B` declares method `m`, then every class along the path (in
particular `D`) also declares `m` with the same arity. -/
theorem subClass_has_method {prog : Program} (hprog : ProgramCorrect prog)
    {D B : ClassName} {m : MethodName} (hsub : SubClass prog D B)
    {clsB : ClassDecl} (hclsB : clsB ∈ prog.classes) (hnameB : clsB.name = B)
    {mdB : MethodDecl} (hmdB : mdB ∈ clsB.methods) (hmname : mdB.name = m) :
    ∃ clsD ∈ prog.classes, clsD.name = D ∧
      ∃ mdD ∈ clsD.methods, mdD.name = m ∧ mdD.params.length = mdB.params.length := by
  induction hsub generalizing clsB mdB with
  | refl => exact ⟨clsB, hclsB, hnameB, mdB, hmdB, hmname, rfl⟩
  | @tail X Y hDX hXY ih =>
      obtain ⟨clsX, hclsX, hnameX, hYmem⟩ := hXY
      have hccX := hprog.2.1 clsX hclsX
      obtain ⟨mdX, hmdX, hmnX, hlenX⟩ := hccX.2.2.2 Y hYmem clsB hclsB hnameB mdB hmdB
      obtain ⟨clsD, hclsD, hnameD, mdD, hmdD, hmnD, hlenD⟩ :=
        ih hclsX hnameX hmdX (hmnX.trans hmname)
      exact ⟨clsD, hclsD, hnameD, mdD, hmdD, hmnD, hlenD.trans hlenX⟩

/-- Transitive method override refinement along `SubClass prog D B`: when `D` is a subclass of `B`
and `B` declares `m`, `D` declares `m` with matching arity and refines `B`'s specification. -/
theorem methodOverride_of_subClass {prog : Program} (hprog : ProgramCorrect prog)
    {D B : ClassName} {m : MethodName} (hsub : SubClass prog D B)
    {clsD clsB : ClassDecl}
    (hclsD : clsD ∈ prog.classes) (hnameD : clsD.name = D)
    (hclsB : clsB ∈ prog.classes) (hnameB : clsB.name = B)
    {mdB : MethodDecl} (hmdB : mdB ∈ clsB.methods) (hmname : mdB.name = m) :
    ∃ mdD ∈ clsD.methods, mdD.name = m ∧ mdD.params.length = mdB.params.length ∧
      ∀ (o o' : ObjPtr) (vs : List Val),
        ValidPtr prog o → o.staticType = B → Downcast o D o' → vs.length = mdB.params.length →
        SpecDerives prog
          (mdD.req.substMethod o' D mdD.params vs) (mdD.ens.substMethod o' D mdD.params vs)
          (mdB.req.substMethod o D mdB.params vs) (mdB.ens.substMethod o D mdB.params vs) := by
  have hwf := hprog.1
  obtain ⟨clsD', hclsD', hnameD', mdD, hmdD, hmnD, hlenD⟩ :=
    subClass_has_method hprog hsub hclsB hnameB hmdB hmname
  have hDeq : clsD' = clsD := class_unique hwf hclsD' hclsD (hnameD'.trans hnameD.symm)
  subst clsD'
  refine ⟨mdD, hmdD, hmnD, hlenD, ?_⟩
  rcases Relation.ReflTransGen.cases_head hsub with rfl | ⟨B₁, hDB₁, hB₁B⟩
  · have hBeq : clsB = clsD := class_unique hwf hclsB hclsD (hnameB.trans hnameD.symm)
    subst hBeq
    have hmeq : mdB = mdD := method_unique hwf hclsB hmdB hmdD (hmname.trans hmnD.symm)
    subst hmeq
    intro o o' vs hval hst hdc _
    have ho' : o' = o :=
      downcast_eq_self_of_staticType hwf hval (hst.trans hnameB.symm ▸ hnameD) hdc
    subst ho'
    exact .leaf
  · obtain ⟨clsB₁, hclsB₁, hnameB₁, mdB₁, hmdB₁, hmnB₁, _⟩ :=
      subClass_has_method hprog hB₁B hclsB hnameB hmdB hmname
    have hB₁mem : B₁ ∈ clsD.bases := by
      rcases hDB₁ with ⟨c, hc, hnc, hmem⟩
      have := class_unique hwf hc hclsD (hnc.trans hnameD.symm)
      subst this; exact hmem
    have hmcD := (hprog.2.1 clsD hclsD).2.2.1 mdD hmdD
    have hov₁ : MethodOverrideCorrect prog D B₁ m := by
      rw [← hnameD, ← hmnD]
      exact hmcD.1 B₁ hB₁mem clsB₁ hclsB₁ hnameB₁ mdB₁ hmdB₁ (hmnB₁.trans hmnD.symm)
    have hprop : ∀ {X Y : ClassName}, SubClass prog X Y →
        MethodOverrideCorrect prog D X m →
        ∀ {clsY : ClassDecl}, clsY ∈ prog.classes → clsY.name = Y →
        ∀ {mdY : MethodDecl}, mdY ∈ clsY.methods → mdY.name = m →
        MethodOverrideCorrect prog D Y m := by
      intro X Y hXY
      induction hXY with
      | refl => intro hov _ _ _ _ _ _; exact hov
      | @tail Z W hXZ hZW ih =>
          intro hov clsW hclsW hnameW mdW hmdW hmnW
          rcases hZW with ⟨clsZ, hclsZ, hnameZ, hWmem⟩
          have hccZ := hprog.2.1 clsZ hclsZ
          obtain ⟨mdZ, hmdZ, hmnZ, _⟩ := hccZ.2.2.2 W hWmem clsW hclsW hnameW mdW hmdW
          have hovZ := ih hov hclsZ hnameZ hmdZ (hmnZ.trans hmnW)
          cases hovZ with
          | mk _ _ _ _ hclsZ' hnameZ' _ _ _ _ hbases =>
              have hZeq := class_unique hwf hclsZ' hclsZ (hnameZ'.trans hnameZ.symm)
              subst hZeq
              exact hbases W hWmem clsW hclsW hnameW mdW hmdW hmnW
    have hovB := hprop hB₁B hov₁ hclsB hnameB hmdB hmname
    cases hovB with
    | mk hclsD1 hnameD1 hmdD1 hmnD1 hclsB1 hnameB1 hmdB1 hmnB1 _ href _ =>
        have hDeq1 := class_unique hwf hclsD1 hclsD (hnameD1.trans hnameD.symm)
        subst hDeq1
        have hmeqD := method_unique hwf hclsD hmdD1 hmdD (hmnD1.trans hmnD.symm)
        subst hmeqD
        have hBeq1 := class_unique hwf hclsB1 hclsB (hnameB1.trans hnameB.symm)
        subst hBeq1
        have hmeqB := method_unique hwf hclsB hmdB1 hmdB (hmnB1.trans hmname.symm)
        subst hmeqB
        intro o o' vs hval hst hdc hlen
        exact href o o' vs hval hst hdc (hlen.trans hlenD.symm)

/-- Transitive destructor override refinement along `SubClass prog D B`. -/
theorem dtorOverride_of_subClass {prog : Program} (hprog : ProgramCorrect prog)
    {D B : ClassName} (hsub : SubClass prog D B)
    {clsD clsB : ClassDecl}
    (hclsD : clsD ∈ prog.classes) (hnameD : clsD.name = D)
    (hclsB : clsB ∈ prog.classes) (hnameB : clsB.name = B) :
    DtorRefines prog D B clsD.dtor.req clsD.dtor.ens clsB.dtor.req clsB.dtor.ens := by
  have hwf := hprog.1
  rcases Relation.ReflTransGen.cases_head hsub with rfl | ⟨B₁, hDB₁, hB₁B⟩
  · have hBeq : clsB = clsD := class_unique hwf hclsB hclsD (hnameB.trans hnameD.symm)
    subst hBeq
    intro o o' hval hst hdc
    have ho' : o' = o := downcast_eq_self_of_staticType hwf hval hst hdc
    subst ho'
    exact .leaf
  · have hB₁mem : B₁ ∈ clsD.bases := by
      rcases hDB₁ with ⟨c, hc, hnc, hmem⟩
      have := class_unique hwf hc hclsD (hnc.trans hnameD.symm)
      subst this; exact hmem
    have hov₁ : DtorOverrideCorrect prog D B₁ := by
      rw [← hnameD]
      exact (hprog.2.1 clsD hclsD).2.1.1 B₁ hB₁mem
    have hprop : ∀ {X Y : ClassName}, SubClass prog X Y →
        DtorOverrideCorrect prog D X → DtorOverrideCorrect prog D Y := by
      intro X Y hXY
      induction hXY with
      | refl => intro hov; exact hov
      | @tail Z W hXZ hZW ih =>
          intro hov
          have hovZ := ih hov
          rcases hZW with ⟨clsZ, hclsZ, hnameZ, hWmem⟩
          cases hovZ with
          | mk _ _ hclsZ' hnameZ' _ hbases =>
              have hZeq := class_unique hwf hclsZ' hclsZ (hnameZ'.trans hnameZ.symm)
              subst hZeq
              exact hbases W hWmem
    have hovB := hprop hB₁B hov₁
    cases hovB with
    | mk hclsD1 hnameD1 hclsB1 hnameB1 href _ =>
        have hDeq1 := class_unique hwf hclsD1 hclsD (hnameD1.trans hnameD.symm)
        subst hDeq1
        have hBeq1 := class_unique hwf hclsB1 hclsB (hnameB1.trans hnameB.symm)
        subst hBeq1
        exact href

/-! ### Equivariance of the Hoare Calculus Under `FixesProg prog π` -/

private theorem zip_val_map_renameId (π : ℕ ≃ ℕ) (xs : List VarName) (vs : List Val) :
    (xs.zip (vs.map AVal.val)).map (fun p => (p.1, p.2.renameId π)) =
      xs.zip ((vs.map (Val.renameId π)).map AVal.val) := by
  induction xs generalizing vs with
  | nil => simp
  | cons x xs ih =>
      cases vs with
      | nil => simp
      | cons v vs =>
          simp only [List.map_cons, List.zip_cons_cons, AVal.renameId_val]
          exact congrArg (List.cons _) (ih vs)

private theorem subst_asn_renameId (π : ℕ ≃ ℕ) (x : VarName) (ν : AVal) (P : Asn) :
    (P.subst x ν).renameId π = (P.renameId π).subst x (ν.renameId π) := by
  simp only [Asn.subst_eq_substEnv]
  rw [asn_renameId_substEnv]
  apply asn_substEnv_congr
  intro y; by_cases hy : y = x <;> simp [hy]

private theorem subst_cmd_renameId' (π : ℕ ≃ ℕ) (x : VarName) (v : Val) (c : Cmd) :
    (c.subst x v).renameId π = (c.renameId π).subst x (v.renameId π) := by
  simp only [Cmd.subst_eq_substEnv]
  rw [cmd_renameId_substEnv]
  apply cmd_substEnv_congr
  intro y; by_cases hy : y = x <;> simp [hy]

private theorem substArgs_asn_renameId (π : ℕ ≃ ℕ) {P : Asn} (hP : P.renameId π = P)
    (xs : List VarName) (vs : List Val) :
    (P.substArgs xs vs).renameId π = P.substArgs xs (vs.map (Val.renameId π)) := by
  simp only [Asn.substArgs_eq_substEnv]
  rw [asn_renameId_substEnv, hP]
  apply asn_substEnv_congr
  intro y
  rw [envOfList_map, zip_val_map_renameId]

private theorem substThisArgs_asn_renameId (π : ℕ ≃ ℕ) {P : Asn} (hP : P.renameId π = P)
    (o : ObjPtr) (xs : List VarName) (vs : List Val) :
    (P.substThisArgs o xs vs).renameId π =
      P.substThisArgs (o.renameId π) xs (vs.map (Val.renameId π)) := by
  simp only [Asn.substThisArgs_eq_substEnv]
  rw [asn_renameId_substEnv, hP]
  apply asn_substEnv_congr
  intro y
  rw [envOfList_map]
  simp only [List.map_cons, AVal.renameId_val, Val.renameId_obj]
  congr 1
  exact congrArg (List.cons _) (zip_val_map_renameId π xs vs)

private theorem substMethod_asn_renameId (π : ℕ ≃ ℕ) {P : Asn} (hP : P.renameId π = P)
    (o : ObjPtr) (C : ClassName) (xs : List VarName) (vs : List Val) :
    (P.substMethod o C xs vs).renameId π =
      P.substMethod (o.renameId π) C xs (vs.map (Val.renameId π)) := by
  simp only [Asn.substMethod_eq_substEnv]
  rw [asn_renameId_substEnv, hP]
  apply asn_substEnv_congr
  intro y
  rw [envOfList_map]
  simp only [List.map_cons, AVal.renameId_val, AVal.renameId_cls, Val.renameId_obj]
  congr 1
  exact congrArg (List.cons _) (congrArg (List.cons _) (zip_val_map_renameId π xs vs))

private theorem substDtor_asn_renameId (π : ℕ ≃ ℕ) {P : Asn} (hP : P.renameId π = P)
    (o : ObjPtr) (C : ClassName) :
    (P.substDtor o C).renameId π = P.substDtor (o.renameId π) C := by
  simp only [Asn.substDtor_eq_substEnv]
  rw [asn_renameId_substEnv, hP]
  apply asn_substEnv_congr
  intro y
  rw [envOfList_map]
  simp

private theorem substNewPostAExpr_renameId (π : ℕ ≃ ℕ) (τ : VarName → Option AVal)
    (subThis : Bool) (e : AExpr) :
    (substNewPostAExpr τ subThis e).renameId π =
      substNewPostAExpr (fun y => (τ y).map (AVal.renameId π)) subThis (e.renameId π) := by
  induction e with
  | var x =>
      simp only [substNewPostAExpr_var, AExpr.renameId_var]
      split
      · rfl
      · cases τ x <;> rfl
  | lit _ => rfl
  | sub _ _ ih => simp [ih]

private theorem substNewPostAsn_congr (P : Asn) :
    ∀ {τ₁ τ₂ : VarName → Option AVal}, (∀ y, τ₁ y = τ₂ y) →
    ∀ (subThis : Bool), substNewPostAsn τ₁ subThis P = substNewPostAsn τ₂ subThis P := by
  have hA : ∀ {τ₁ τ₂ : VarName → Option AVal}, (∀ y, τ₁ y = τ₂ y) →
      ∀ (subThis : Bool) (e : AExpr),
        substNewPostAExpr τ₁ subThis e = substNewPostAExpr τ₂ subThis e := by
    intro τ₁ τ₂ h subThis e
    induction e with
    | var x => simp [h x]
    | lit _ => rfl
    | sub _ _ ih => simp [ih]
  induction P with
  | true | false => intro _ _ _ _; rfl
  | eq _ _ | field _ _ _ | cted _ _ | dyn _ _ =>
      intro _ _ h subThis; simp [hA h subThis]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | sep _ _ ih1 ih2 =>
      intro _ _ h subThis; simp [ih1 h subThis, ih2 h subThis]
  | exists_ x P ih =>
      intro _ _ h subThis
      simp only [substNewPostAsn_exists]
      exact congrArg (Asn.exists_ x)
        (ih (fun y => by by_cases hy : y = x <;> simp [hy, h y]) _)
  | pred _ _ _ args =>
      intro _ _ h subThis
      simp only [substNewPostAsn_pred, hA h subThis]
      congr 1
      exact List.map_congr_left (fun a _ => hA h subThis a)

private theorem substNewPostAsn_renameId (π : ℕ ≃ ℕ) (τ : VarName → Option AVal)
    (subThis : Bool) (P : Asn) :
    (substNewPostAsn τ subThis P).renameId π =
      substNewPostAsn (fun y => (τ y).map (AVal.renameId π)) subThis (P.renameId π) := by
  induction P generalizing τ subThis with
  | true | false => rfl
  | eq _ _ | field _ _ _ | cted _ _ | dyn _ _ =>
      simp [substNewPostAExpr_renameId]
  | and _ _ ih1 ih2 | or _ _ ih1 ih2 | sep _ _ ih1 ih2 =>
      simp [ih1, ih2]
  | exists_ x P ih =>
      simp only [substNewPostAsn_exists, Asn.renameId_exists]
      rw [ih]
      congr 1
      apply substNewPostAsn_congr
      intro y; by_cases hy : y = x <;> simp [hy]
  | pred _ _ _ args =>
      simp only [substNewPostAsn_pred, Asn.renameId_pred, substNewPostAExpr_renameId, List.map_map]
      congr 1
      exact List.map_congr_left (fun a _ => substNewPostAExpr_renameId π τ subThis a)

private theorem substNewPost_asn_renameId (π : ℕ ≃ ℕ) {P : Asn} (hP : P.renameId π = P)
    (xs : List VarName) (vs : List Val) :
    (P.substNewPost xs vs).renameId π = P.substNewPost xs (vs.map (Val.renameId π)) := by
  simp only [Asn.substNewPost_eq]
  rw [substNewPostAsn_renameId, hP]
  apply substNewPostAsn_congr
  intro y
  rw [envOfList_map, zip_val_map_renameId]

private theorem list_map_expr_val_renameId (π : ℕ ≃ ℕ) (vs : List Val) :
    (vs.map Expr.val).map (Expr.renameId π) = (vs.map (Val.renameId π)).map Expr.val := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [ih]

private theorem val_renameId_inv (π : ℕ ≃ ℕ) (v : Val) :
    (v.renameId π.symm).renameId π = v := by
  simpa using Val.renameId_symm π.symm v

private theorem aval_renameId_inv' (π : ℕ ≃ ℕ) (ν : AVal) :
    (ν.renameId π.symm).renameId π = ν := by
  simpa using AVal.renameId_symm π.symm ν

/- Simultaneous 4-way equivariance of `HoareExpr`, `HoareCmd`, `HoareCtor`, `HoareDtor`. -/
mutual

/-- Equivariance of `HoareExpr` under allocation-ID bijections fixing `prog`. -/
theorem hoareExpr_renameId {prog : Program} {π : ℕ ≃ ℕ} (hfix : FixesProg prog π) :
    ∀ {P Q : Asn} {e : Expr}, HoareExpr prog P e Q →
      HoareExpr prog (P.renameId π) (e.renameId π) (Q.renameId π)
  | _, _, _, .frame he => .frame (hoareExpr_renameId hfix he)
  | _, _, _, .conseq hp he hq =>
      .conseq (asnWeaken_renameId hfix hp) (hoareExpr_renameId hfix he) fun v => by
        have hw := asnWeaken_renameId hfix (hq (v.renameId π.symm))
        simp only [subst_asn_renameId, AVal.renameId_val, val_renameId_inv] at hw
        exact hw
  | _, _, _, .null => by simpa using HoareExpr.null
  | _, _, _, .ptr => by simpa using HoareExpr.ptr
  | _, _, _, .lookup => by simpa using HoareExpr.lookup
  | _, _, _, @HoareExpr.context _ _ _ _ _ K he hK => by
      rw [ExprCtx.renameId_plug]
      refine .context (hoareExpr_renameId hfix he) fun v => ?_
      have ih := hoareExpr_renameId hfix (hK (v.renameId π.symm))
      rw [subst_asn_renameId, ExprCtx.renameId_plug] at ih
      simp only [AVal.renameId_val, Expr.renameId_val, val_renameId_inv] at ih
      exact ih
  | _, _, _, @HoareExpr.new _ _ cls vs hcls hname hlen => by
      have h1 := HoareExpr.new (prog := prog) (vs := vs.map (Val.renameId π))
        hcls hname (by simpa using hlen)
      rw [← substArgs_asn_renameId π (fixesProg_ctor_req hfix hcls),
        ← substNewPost_asn_renameId π (fixesProg_ctor_ens hfix hcls),
        ← list_map_expr_val_renameId] at h1
      simpa using h1
  | _, _, _, .upcast hst hbase => by
      simpa [subst_asn_renameId] using HoareExpr.upcast (by simpa using hst) hbase
  | _, _, _, .exists_ h =>
      .exists_ fun ν => by
        have ih := hoareExpr_renameId hfix (h (ν.renameId π.symm))
        rw [subst_asn_renameId, aval_renameId_inv'] at ih
        exact ih
  | _, _, _, .false_ => .false_

/-- Equivariance of `HoareCmd` under allocation-ID bijections fixing `prog`. -/
theorem hoareCmd_renameId {prog : Program} {π : ℕ ≃ ℕ} (hfix : FixesProg prog π) :
    ∀ {P Q : Asn} {c : Cmd}, HoareCmd prog P c Q →
      HoareCmd prog (P.renameId π) (c.renameId π) (Q.renameId π)
  | _, _, _, .frame hc => .frame (hoareCmd_renameId hfix hc)
  | _, _, _, .conseq hp hc hq =>
      .conseq (asnWeaken_renameId hfix hp) (hoareCmd_renameId hfix hc) (asnWeaken_renameId hfix hq)
  | _, _, _, .update => by simpa using HoareCmd.update
  | _, _, _, .letIn he hc =>
      .letIn (hoareExpr_renameId hfix he) fun v => by
        have ih := hoareCmd_renameId hfix (hc (v.renameId π.symm))
        rw [subst_asn_renameId, subst_cmd_renameId'] at ih
        simp only [AVal.renameId_val, val_renameId_inv] at ih
        exact ih
  | _, _, _, .seq hc₁ hc₂ => .seq (hoareCmd_renameId hfix hc₁) (hoareCmd_renameId hfix hc₂)
  | _, _, _, .skip => .skip
  | _, _, _, @HoareCmd.context _ _ _ _ _ K he hK => by
      rw [CmdCtx.renameId_plug]
      refine .context (hoareExpr_renameId hfix he) fun v => ?_
      have ih := hoareCmd_renameId hfix (hK (v.renameId π.symm))
      rw [subst_asn_renameId, CmdCtx.renameId_plug] at ih
      simp only [AVal.renameId_val, Expr.renameId_val, val_renameId_inv] at ih
      exact ih
  | _, _, _, .deleteNull => by simpa using HoareCmd.deleteNull
  | _, _, _, @HoareCmd.delete _ o _ C' cls hcls hname hst => by
      have h1 := HoareCmd.delete (prog := prog) (o := o.renameId π) (C' := C')
        hcls hname (by simpa using hst)
      rw [← substDtor_asn_renameId π (fixesProg_dtor_req hfix hcls),
        ← substDtor_asn_renameId π (fixesProg_dtor_ens hfix hcls)] at h1
      simpa using h1
  | _, _, _, @HoareCmd.staticDispatch _ o C _ cls md vs
      hcls hname hmd hmname hval hst hlen => by
      have h1 := HoareCmd.staticDispatch (prog := prog) (o := o.renameId π)
        (vs := vs.map (Val.renameId π)) hcls hname hmd hmname
        ((validPtr_renameId_iff prog π).mpr hval) (by simpa using hst) (by simpa using hlen)
      rw [← substMethod_asn_renameId π (fixesProg_method_req hfix hcls hmd),
        ← substMethod_asn_renameId π (fixesProg_method_ens hfix hcls hmd),
        ← list_map_expr_val_renameId] at h1
      simpa using h1
  | _, _, _, @HoareCmd.dynamicDispatch _ o _ C' _ cls md vs
      hcls hname hmd hmname hst hlen => by
      have h1 := HoareCmd.dynamicDispatch (prog := prog) (o := o.renameId π) (C' := C')
        (vs := vs.map (Val.renameId π)) hcls hname hmd hmname
        (by simpa using hst) (by simpa using hlen)
      rw [← substMethod_asn_renameId π (fixesProg_method_req hfix hcls hmd),
        ← substMethod_asn_renameId π (fixesProg_method_ens hfix hcls hmd),
        ← list_map_expr_val_renameId] at h1
      simpa using h1
  | _, _, _, .exists_ h =>
      .exists_ fun ν => by
        have ih := hoareCmd_renameId hfix (h (ν.renameId π.symm))
        rw [subst_asn_renameId, aval_renameId_inv'] at ih
        exact ih
  | _, _, _, .false_ => .false_

/-- Equivariance of `HoareCtor` under allocation-ID bijections fixing `prog`. -/
theorem hoareCtor_renameId {prog : Program} {π : ℕ ≃ ℕ} (hfix : FixesProg prog π) :
    ∀ {P Q : Asn} {o : ObjPtr} {C : ClassName} {args : List Expr},
      HoareCtor prog P o C args Q →
      HoareCtor prog (P.renameId π) (o.renameId π) C (args.map (Expr.renameId π)) (Q.renameId π)
  | _, _, _, _, _, .frame hc => .frame (hoareCtor_renameId hfix hc)
  | _, _, _, _, _, .conseq hp hc hq =>
      .conseq (asnWeaken_renameId hfix hp) (hoareCtor_renameId hfix hc) (asnWeaken_renameId hfix hq)
  | _, _, _, _, _, @HoareCtor.context _ _ _ _ _ _ vs _ _ he hK => by
      simp only [List.map_append, List.map_cons, list_map_expr_val_renameId]
      refine .context (hoareExpr_renameId hfix he) fun v => ?_
      have ih := hoareCtor_renameId hfix (hK (v.renameId π.symm))
      rw [subst_asn_renameId] at ih
      simp only [AVal.renameId_val, List.map_append, List.map_cons, list_map_expr_val_renameId,
        Expr.renameId_val, val_renameId_inv] at ih
      exact ih
  | _, _, _, _, _, @HoareCtor.construct _ o _ cls vs hcls hname hval hst hlen => by
      have h1 := HoareCtor.construct (prog := prog) (o := o.renameId π)
        (vs := vs.map (Val.renameId π)) hcls hname
        ((validPtr_renameId_iff prog π).mpr hval) (by simpa using hst) (by simpa using hlen)
      rw [← substArgs_asn_renameId π (fixesProg_ctor_req hfix hcls),
        ← substThisArgs_asn_renameId π (fixesProg_ctor_ens hfix hcls),
        ← list_map_expr_val_renameId] at h1
      exact h1
  | _, _, _, _, _, .exists_ h =>
      .exists_ fun ν => by
        have ih := hoareCtor_renameId hfix (h (ν.renameId π.symm))
        rw [subst_asn_renameId, aval_renameId_inv'] at ih
        exact ih
  | _, _, _, _, _, .false_ => .false_

/-- Equivariance of `HoareDtor` under allocation-ID bijections fixing `prog`. -/
theorem hoareDtor_renameId {prog : Program} {π : ℕ ≃ ℕ} (hfix : FixesProg prog π) :
    ∀ {P Q : Asn} {o : ObjPtr} {C : ClassName},
      HoareDtor prog P o C Q →
      HoareDtor prog (P.renameId π) (o.renameId π) C (Q.renameId π)
  | _, _, _, _, .frame hd => .frame (hoareDtor_renameId hfix hd)
  | _, _, _, _, .conseq hp hd hq =>
      .conseq (asnWeaken_renameId hfix hp) (hoareDtor_renameId hfix hd) (asnWeaken_renameId hfix hq)
  | _, _, _, _, @HoareDtor.destruct _ o _ cls hcls hname hval hst => by
      have h1 := HoareDtor.destruct (prog := prog) (o := o.renameId π)
        hcls hname ((validPtr_renameId_iff prog π).mpr hval) (by simpa using hst)
      rw [← substDtor_asn_renameId π (fixesProg_dtor_req hfix hcls),
        ← substDtor_asn_renameId π (fixesProg_dtor_ens hfix hcls)] at h1
      exact h1
  | _, _, _, _, .exists_ h =>
      .exists_ fun ν => by
        have ih := hoareDtor_renameId hfix (h (ν.renameId π.symm))
        rw [subst_asn_renameId, aval_renameId_inv'] at ih
        exact ih
  | _, _, _, _, .false_ => .false_

end

end Papers.arxiv_2306_02073

end
