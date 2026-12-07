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

public import Mathlib.Order.FixedPoints
public import Papers.arxiv_2306_02073.Equivariance

import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Count
import Mathlib.Order.CompleteLattice.Basic

/-!
# Operational Semantics: Big-Step Termination and Coinductive Divergence

This module formalizes the operational semantics of the minimal C++-like language of Niels Mommen
and Bart Jacobs, *Verifying C++ Dynamic Binding* (`arXiv:2306.02073`, Section 2 and Appendix A),
including both the mutually inductive big-step termination judgments ($\Downarrow$) and the
mechanically derived mutually coinductive divergence judgments ($\texttt{div}$), defined as the
greatest fixpoint `OrderHom.gfp` of the one-step divergence operator `divStepHom`.

## Main definitions

- `EvalExpr`, `EvalExprs`, `EvalCmd`, `EvalCtor`, `EvalCtorBases`, `EvalDtor`, `EvalDtorBases`:
  mutually inductive big-step termination semantics covering all 14 rules of Appendix A
  (`OLookup`, `ODeleteNull`, `OVal`, `OUpdate`, `OLet`, `OSeq`, `OSkip`, `OUpcast`,
  `OStaticDispatch`, `ODynamicDispatch`, `OConstruct`, `ONew`, `ODestruct`, `ODelete`).
- `DivGoal`, `DivStep`, `divStepHom`, `DivSet`: coinductive divergence via `OrderHom.gfp`.
- `DivExpr`, `DivCmd`, `DivCtor`, `DivDtor`: typed divergence judgments $h, e\ \texttt{div}$,
  $h, c\ \texttt{div}$, $h, o \deref C(\overline{e})\ \texttt{div}$, and
  $h, o \deref \texttt{\textasciitilde}C()\ \texttt{div}$.
- `DivPlus`, `DivGuarded`: finite-step coinductive closure and call-guarded divergence used to
  compose evaluation contexts $K_e, K_c$ cleanly inside the mutual coinduction.

## Main results

- `le_gfp_of_le_divPlus` and `divGuarded_subset_divPlus`: coinduction up to finite structural
  steps.
- `divSet_eq_divGuarded`: equivalence of `DivSet prog` and `DivGuarded prog (DivSet prog)`.
- `evalExpr_renameId`, `evalCmd_renameId`, `divSet_renameId`, `divGuarded_renameId`:
  allocation-ID equivariance.
- `evalExpr_stripAlloc`, `evalCmd_stripAlloc`, `divSet_stripAlloc`, `divGuarded_stripAlloc`:
  invariance under removing unused `Resource.alloc` tokens from the heap.
-/

public section

namespace Papers.arxiv_2306_02073

/-! ### Mutually Inductive Big-Step Termination Semantics (Appendix A) -/

mutual

/-- Big-step expression evaluation $h, e \Downarrow h', v$ (Appendix A). -/
public inductive EvalExpr (prog : Program) : Heap → Expr → Heap → Val → Prop where
  /-- `OVal`: $h, v \Downarrow h, v$. -/
  | val {h : Heap} {v : Val} : EvalExpr prog h (.val v) h v
  /-- `OLookup`: field lookup $e \deref f$. -/
  | lookup {h h' : Heap} {e : Expr} {o : ObjPtr} {f : FieldName} {v : Val}
      (he : EvalExpr prog h e (h' + {Resource.field o f v}) (.obj o)) :
      EvalExpr prog h (.field e f) (h' + {Resource.field o f v}) v
  /-- `OUpcast`: direct base upcast $(C'*)\ e$. -/
  | upcast {h h' : Heap} {e : Expr} {o : ObjPtr} {C C' : ClassName}
      (he : EvalExpr prog h e h' (.obj o))
      (hst : o.staticType = C)
      (hbase : DirectBase prog C C') :
      EvalExpr prog h (.upcast C' e) h' (.obj (.sub o C'))
  /-- `ONew`: object allocation $\texttt{new}\ C(\overline{e})$ (Appendix A). -/
  | new {h h' : Heap} {C : ClassName} {args : List Expr} {id : ℕ}
      (hfresh : Resource.alloc id ∉ h)
      (hctor : EvalCtor prog (h + {Resource.alloc id}) (.alloc id C) C args h') :
      EvalExpr prog h (.new C args)
        (h' + {Resource.cted (.alloc id C) C}) (.obj (.alloc id C))

/-- Left-to-right big-step evaluation of an expression list
$h, \overline{e} \Downarrow h', \overline{v}$. -/
public inductive EvalExprs (prog : Program) : Heap → List Expr → Heap → List Val → Prop where
  | nil {h : Heap} : EvalExprs prog h [] h []
  | cons {h h₁ h₂ : Heap} {e : Expr} {es : List Expr} {v : Val} {vs : List Val}
      (he : EvalExpr prog h e h₁ v)
      (hes : EvalExprs prog h₁ es h₂ vs) :
      EvalExprs prog h (e :: es) h₂ (v :: vs)

/-- Big-step command execution $h, c \Downarrow h'$ (Appendix A). -/
public inductive EvalCmd (prog : Program) : Heap → Cmd → Heap → Prop where
  /-- `OSkip`: $h, \texttt{skip} \Downarrow h$. -/
  | skip {h : Heap} : EvalCmd prog h .skip h
  /-- `OSeq`: sequential composition $c_1; c_2$. -/
  | seq {h h₁ h₂ : Heap} {c₁ c₂ : Cmd}
      (h₁_eval : EvalCmd prog h c₁ h₁)
      (h₂_eval : EvalCmd prog h₁ c₂ h₂) :
      EvalCmd prog h (.seq c₁ c₂) h₂
  /-- `OLet`: local variable binding $\texttt{let}\ x := e\ \texttt{in}\ c$. -/
  | letIn {h h₁ h₂ : Heap} {x : VarName} {e : Expr} {c : Cmd} {v : Val}
      (he : EvalExpr prog h e h₁ v)
      (hc : EvalCmd prog h₁ (c.subst x v) h₂) :
      EvalCmd prog h (.letIn x e c) h₂
  /-- `OUpdate`: field update $e_1 \deref f := e_2$. -/
  | update {h h₁ h₂ : Heap} {e₁ e₂ : Expr} {o : ObjPtr} {f : FieldName} {v v' : Val}
      (he₁ : EvalExpr prog h e₁ h₁ (.obj o))
      (he₂ : EvalExpr prog h₁ e₂ (h₂ + {Resource.field o f v}) v') :
      EvalCmd prog h (.update e₁ f e₂) (h₂ + {Resource.field o f v'})
  /-- `ODeleteNull`: deleting `null` is a no-op. -/
  | deleteNull {h h' : Heap} {e : Expr}
      (he : EvalExpr prog h e h' .null) :
      EvalCmd prog h (.delete e) h'
  /-- `ODelete`: polymorphic deletion $\texttt{delete}(e)$. -/
  | deleteObj {h h' h'' : Heap} {e : Expr} {o o' : ObjPtr} {C : ClassName}
      (hdc : Downcast o C o')
      (he : EvalExpr prog h e (h' + {Resource.cted o' C}) (.obj o))
      (hdtor : EvalDtor prog h' o' C h'') :
      EvalCmd prog h (.delete e) h''
  /-- `OStaticDispatch`: statically dispatched call $e \deref C{::}m(\overline{e})$. -/
  | staticDispatch {h h₁ h₂ h₃ : Heap} {e : Expr} {C : ClassName} {m : MethodName}
      {args : List Expr} {cls : ClassDecl} {md : MethodDecl} {o : ObjPtr} {vs : List Val}
      (hcls : cls ∈ prog.classes)
      (hname : cls.name = C)
      (hmd : md ∈ cls.methods)
      (hmname : md.name = m)
      (he : EvalExpr prog h e h₁ (.obj o))
      (hst : o.staticType = C)
      (hargs : EvalExprs prog h₁ args h₂ vs)
      (hlen : vs.length = md.params.length)
      (hbody : EvalCmd prog h₂ (md.body.substThisArgs o md.params vs) h₃) :
      EvalCmd prog h (.staticCall e C m args) h₃
  /-- `ODynamicDispatch`: dynamically dispatched call $e \deref m(\overline{e})$. -/
  | dynamicDispatch {h h₁ h₂ h₃ : Heap} {e : Expr} {m : MethodName}
      {args : List Expr} {cls : ClassDecl} {md : MethodDecl} {o o' : ObjPtr} {vs : List Val}
      (hcls : cls ∈ prog.classes)
      (hmd : md ∈ cls.methods)
      (hmname : md.name = m)
      (he : EvalExpr prog h e h₁ (.obj o))
      (hargs : EvalExprs prog h₁ args h₂ vs)
      (hlen : vs.length = md.params.length)
      (hdyn : dtype prog o cls.name ≤ h₂)
      (hdc : Downcast o cls.name o')
      (hbody : EvalCmd prog h₂ (md.body.substThisArgs o' md.params vs) h₃) :
      EvalCmd prog h (.dynamicCall e m args) h₃

/-- Big-step constructor call $h, o \deref C(\overline{e}) \Downarrow h'$ (`OConstruct`). -/
public inductive EvalCtor (prog : Program) :
    Heap → ObjPtr → ClassName → List Expr → Heap → Prop where
  | construct {h h₀ hₙ h' : Heap} {o : ObjPtr} {C : ClassName} {args : List Expr}
      {cls : ClassDecl} {vs : List Val}
      (hcls : cls ∈ prog.classes)
      (hname : cls.name = C)
      (hargs : EvalExprs prog h args h₀ vs)
      (hlen : vs.length = cls.ctor.params.length)
      (hbases : EvalCtorBases prog o cls.ctor.params vs h₀ cls.ctor.baseInits hₙ)
      (hbody : EvalCmd prog
        (hₙ + fieldNullRes o cls.fields + dtype prog o C)
        (cls.ctor.body.substThisArgs o cls.ctor.params vs) h') :
      EvalCtor prog h o C args h'

/-- Sequential construction of direct base subobjects in `OConstruct`. -/
public inductive EvalCtorBases (prog : Program) :
    ObjPtr → List VarName → List Val → Heap → List (ClassName × List Expr) → Heap → Prop where
  | nil {o : ObjPtr} {xs : List VarName} {vs : List Val} {h : Heap} :
      EvalCtorBases prog o xs vs h [] h
  | cons {o : ObjPtr} {xs : List VarName} {vs : List Val} {h h₁ h₂ : Heap}
      {B : ClassName} {es : List Expr} {rest : List (ClassName × List Expr)}
      (hhead : EvalCtor prog h (.sub o B) B (es.map (Expr.substThisArgs o xs vs))
        (h₁ + dtype prog (.sub o B) B))
      (htail : EvalCtorBases prog o xs vs h₁ rest h₂) :
      EvalCtorBases prog o xs vs h ((B, es) :: rest) h₂

/-- Big-step destructor call $h, o \deref \texttt{\textasciitilde}C() \Downarrow h'$
(`ODestruct`). -/
public inductive EvalDtor (prog : Program) : Heap → ObjPtr → ClassName → Heap → Prop where
  | destruct {h hₙ h₀ : Heap} {o : ObjPtr} {C : ClassName}
      {cls : ClassDecl} {fvals : List Val}
      (hcls : cls ∈ prog.classes)
      (hname : cls.name = C)
      (hflen : fvals.length = cls.fields.length)
      (hbody : EvalCmd prog h (cls.dtor.body.substThis o)
        (hₙ + dtype prog o C + fieldRes o cls.fields fvals))
      (hbases : EvalDtorBases prog o hₙ cls.bases.reverse h₀) :
      EvalDtor prog h o C h₀

/-- Reverse-order destruction of direct base subobjects in `ODestruct`. -/
public inductive EvalDtorBases (prog : Program) :
    ObjPtr → Heap → List ClassName → Heap → Prop where
  | nil {o : ObjPtr} {h : Heap} : EvalDtorBases prog o h [] h
  | cons {o : ObjPtr} {h h₁ h₂ : Heap} {B : ClassName} {rest : List ClassName}
      (hhead : EvalDtor prog (h + dtype prog (.sub o B) B) (.sub o B) B h₁)
      (htail : EvalDtorBases prog o h₁ rest h₂) :
      EvalDtorBases prog o h (B :: rest) h₂

end

/-! ### Mechanically Derived Coinductive Divergence (Section 2 & Appendix D) -/

/-- Sum domain of the four mutually coinductive divergence judgments. -/
public inductive DivGoal where
  /-- Expression divergence $h, e\ \texttt{div}$. -/
  | expr (h : Heap) (e : Expr)
  /-- Command divergence $h, c\ \texttt{div}$. -/
  | cmd (h : Heap) (c : Cmd)
  /-- Constructor-call divergence $h, o \deref C(\overline{e})\ \texttt{div}$. -/
  | ctor (h : Heap) (o : ObjPtr) (C : ClassName) (args : List Expr)
  /-- Destructor-call divergence $h, o \deref \texttt{\textasciitilde}C()\ \texttt{div}$. -/
  | dtor (h : Heap) (o : ObjPtr) (C : ClassName)

/-- Rename allocation IDs inside a `DivGoal`. -/
@[expose] public def DivGoal.renameId (π : ℕ ≃ ℕ) : DivGoal → DivGoal
  | .expr h e => .expr (h.renameId π) (e.renameId π)
  | .cmd h c => .cmd (h.renameId π) (c.renameId π)
  | .ctor h o C args => .ctor (h.renameId π) (o.renameId π) C (args.map (Expr.renameId π))
  | .dtor h o C => .dtor (h.renameId π) (o.renameId π) C

/-- Left-to-right divergence of a finite expression list parameterized by `X : Set DivGoal`. -/
public inductive DivExprs (prog : Program) (X : Set DivGoal) : Heap → List Expr → Prop where
  | head {h : Heap} {e : Expr} {es : List Expr}
      (hdiv : DivGoal.expr h e ∈ X) :
      DivExprs prog X h (e :: es)
  | tail {h h' : Heap} {e : Expr} {es : List Expr} {v : Val}
      (he : EvalExpr prog h e h' v)
      (hdiv : DivExprs prog X h' es) :
      DivExprs prog X h (e :: es)

/-- Divergence during the base-constructor initializer sequence of `OConstruct`. -/
public inductive DivCtorBases (prog : Program) (X : Set DivGoal)
    (o : ObjPtr) (xs : List VarName) (vs : List Val) :
    Heap → List (ClassName × List Expr) → Prop where
  | head {h : Heap} {B : ClassName} {es : List Expr} {rest : List (ClassName × List Expr)}
      (hdiv : DivGoal.ctor h (.sub o B) B (es.map (Expr.substThisArgs o xs vs)) ∈ X) :
      DivCtorBases prog X o xs vs h ((B, es) :: rest)
  | tail {h h₁ : Heap} {B : ClassName} {es : List Expr} {rest : List (ClassName × List Expr)}
      (hhead : EvalCtor prog h (.sub o B) B (es.map (Expr.substThisArgs o xs vs))
        (h₁ + dtype prog (.sub o B) B))
      (hdiv : DivCtorBases prog X o xs vs h₁ rest) :
      DivCtorBases prog X o xs vs h ((B, es) :: rest)

/-- Divergence during the reverse base-destructor sequence of `ODestruct`. -/
public inductive DivDtorBases (prog : Program) (X : Set DivGoal) (o : ObjPtr) :
    Heap → List ClassName → Prop where
  | head {h : Heap} {B : ClassName} {rest : List ClassName}
      (hdiv : DivGoal.dtor (h + dtype prog (.sub o B) B) (.sub o B) B ∈ X) :
      DivDtorBases prog X o h (B :: rest)
  | tail {h h₁ : Heap} {B : ClassName} {rest : List ClassName}
      (hhead : EvalDtor prog (h + dtype prog (.sub o B) B) (.sub o B) B h₁)
      (hdiv : DivDtorBases prog X o h₁ rest) :
      DivDtorBases prog X o h (B :: rest)

/-- One-step coinductive divergence operator mechanically derived from Appendix A
(matching `ODynamicDispatchDiv3` in Appendix D). -/
public inductive DivStep (prog : Program) (X : Set DivGoal) : DivGoal → Prop where
  | lookup {h : Heap} {e : Expr} {f : FieldName}
      (hdiv : DivGoal.expr h e ∈ X) :
      DivStep prog X (.expr h (.field e f))
  | upcast {h : Heap} {C : ClassName} {e : Expr}
      (hdiv : DivGoal.expr h e ∈ X) :
      DivStep prog X (.expr h (.upcast C e))
  | new {h : Heap} {C : ClassName} {args : List Expr} {id : ℕ}
      (hfresh : Resource.alloc id ∉ h)
      (hdiv : DivGoal.ctor (h + {Resource.alloc id}) (.alloc id C) C args ∈ X) :
      DivStep prog X (.expr h (.new C args))
  | seqL {h : Heap} {c₁ c₂ : Cmd}
      (hdiv : DivGoal.cmd h c₁ ∈ X) :
      DivStep prog X (.cmd h (.seq c₁ c₂))
  | seqR {h h₁ : Heap} {c₁ c₂ : Cmd}
      (hc₁ : EvalCmd prog h c₁ h₁)
      (hdiv : DivGoal.cmd h₁ c₂ ∈ X) :
      DivStep prog X (.cmd h (.seq c₁ c₂))
  | letE {h : Heap} {x : VarName} {e : Expr} {c : Cmd}
      (hdiv : DivGoal.expr h e ∈ X) :
      DivStep prog X (.cmd h (.letIn x e c))
  | letC {h h₁ : Heap} {x : VarName} {e : Expr} {c : Cmd} {v : Val}
      (he : EvalExpr prog h e h₁ v)
      (hdiv : DivGoal.cmd h₁ (c.subst x v) ∈ X) :
      DivStep prog X (.cmd h (.letIn x e c))
  | updateL {h : Heap} {e₁ e₂ : Expr} {f : FieldName}
      (hdiv : DivGoal.expr h e₁ ∈ X) :
      DivStep prog X (.cmd h (.update e₁ f e₂))
  | updateR {h h₁ : Heap} {e₁ e₂ : Expr} {f : FieldName} {o : ObjPtr}
      (he₁ : EvalExpr prog h e₁ h₁ (.obj o))
      (hdiv : DivGoal.expr h₁ e₂ ∈ X) :
      DivStep prog X (.cmd h (.update e₁ f e₂))
  | deleteE {h : Heap} {e : Expr}
      (hdiv : DivGoal.expr h e ∈ X) :
      DivStep prog X (.cmd h (.delete e))
  | deleteDtor {h h' : Heap} {e : Expr} {o o' : ObjPtr} {C : ClassName}
      (hdc : Downcast o C o')
      (he : EvalExpr prog h e (h' + {Resource.cted o' C}) (.obj o))
      (hdiv : DivGoal.dtor h' o' C ∈ X) :
      DivStep prog X (.cmd h (.delete e))
  | staticE {h : Heap} {e : Expr} {C : ClassName} {m : MethodName} {args : List Expr}
      (hdiv : DivGoal.expr h e ∈ X) :
      DivStep prog X (.cmd h (.staticCall e C m args))
  | staticArgs {h h₁ : Heap} {e : Expr} {C : ClassName} {m : MethodName}
      {args : List Expr} {o : ObjPtr}
      (he : EvalExpr prog h e h₁ (.obj o))
      (hdiv : DivExprs prog X h₁ args) :
      DivStep prog X (.cmd h (.staticCall e C m args))
  | staticBody {h h₁ h₂ : Heap} {e : Expr} {C : ClassName} {m : MethodName}
      {args : List Expr} {cls : ClassDecl} {md : MethodDecl} {o : ObjPtr} {vs : List Val}
      (hcls : cls ∈ prog.classes)
      (hname : cls.name = C)
      (hmd : md ∈ cls.methods)
      (hmname : md.name = m)
      (he : EvalExpr prog h e h₁ (.obj o))
      (hst : o.staticType = C)
      (hargs : EvalExprs prog h₁ args h₂ vs)
      (hlen : vs.length = md.params.length)
      (hdiv : DivGoal.cmd h₂ (md.body.substThisArgs o md.params vs) ∈ X) :
      DivStep prog X (.cmd h (.staticCall e C m args))
  | dynamicE {h : Heap} {e : Expr} {m : MethodName} {args : List Expr}
      (hdiv : DivGoal.expr h e ∈ X) :
      DivStep prog X (.cmd h (.dynamicCall e m args))
  | dynamicArgs {h h₁ : Heap} {e : Expr} {m : MethodName}
      {args : List Expr} {o : ObjPtr}
      (he : EvalExpr prog h e h₁ (.obj o))
      (hdiv : DivExprs prog X h₁ args) :
      DivStep prog X (.cmd h (.dynamicCall e m args))
  | dynamicBody {h h₁ h₂ : Heap} {e : Expr} {m : MethodName}
      {args : List Expr} {cls : ClassDecl} {md : MethodDecl} {o o' : ObjPtr} {vs : List Val}
      (hcls : cls ∈ prog.classes)
      (hmd : md ∈ cls.methods)
      (hmname : md.name = m)
      (he : EvalExpr prog h e h₁ (.obj o))
      (hargs : EvalExprs prog h₁ args h₂ vs)
      (hlen : vs.length = md.params.length)
      (hdyn : dtype prog o cls.name ≤ h₂)
      (hdc : Downcast o cls.name o')
      (hdiv : DivGoal.cmd h₂ (md.body.substThisArgs o' md.params vs) ∈ X) :
      DivStep prog X (.cmd h (.dynamicCall e m args))
  | ctorArgs {h : Heap} {o : ObjPtr} {C : ClassName} {args : List Expr}
      (hdiv : DivExprs prog X h args) :
      DivStep prog X (.ctor h o C args)
  | ctorBases {h h₀ : Heap} {o : ObjPtr} {C : ClassName} {args : List Expr}
      {cls : ClassDecl} {vs : List Val}
      (hcls : cls ∈ prog.classes)
      (hname : cls.name = C)
      (hargs : EvalExprs prog h args h₀ vs)
      (hlen : vs.length = cls.ctor.params.length)
      (hdiv : DivCtorBases prog X o cls.ctor.params vs h₀ cls.ctor.baseInits) :
      DivStep prog X (.ctor h o C args)
  | ctorBody {h h₀ hₙ : Heap} {o : ObjPtr} {C : ClassName} {args : List Expr}
      {cls : ClassDecl} {vs : List Val}
      (hcls : cls ∈ prog.classes)
      (hname : cls.name = C)
      (hargs : EvalExprs prog h args h₀ vs)
      (hlen : vs.length = cls.ctor.params.length)
      (hbases : EvalCtorBases prog o cls.ctor.params vs h₀ cls.ctor.baseInits hₙ)
      (hdiv : DivGoal.cmd (hₙ + fieldNullRes o cls.fields + dtype prog o C)
        (cls.ctor.body.substThisArgs o cls.ctor.params vs) ∈ X) :
      DivStep prog X (.ctor h o C args)
  | dtorBody {h : Heap} {o : ObjPtr} {C : ClassName} {cls : ClassDecl}
      (hcls : cls ∈ prog.classes)
      (hname : cls.name = C)
      (hdiv : DivGoal.cmd h (cls.dtor.body.substThis o) ∈ X) :
      DivStep prog X (.dtor h o C)
  | dtorBases {h hₙ : Heap} {o : ObjPtr} {C : ClassName}
      {cls : ClassDecl} {fvals : List Val}
      (hcls : cls ∈ prog.classes)
      (hname : cls.name = C)
      (hflen : fvals.length = cls.fields.length)
      (hbody : EvalCmd prog h (cls.dtor.body.substThis o)
        (hₙ + dtype prog o C + fieldRes o cls.fields fvals))
      (hdiv : DivDtorBases prog X o hₙ cls.bases.reverse) :
      DivStep prog X (.dtor h o C)

theorem divExprs_mono {prog : Program} {X Y : Set DivGoal} (hXY : X ⊆ Y) {h : Heap}
    {es : List Expr} (hd : DivExprs prog X h es) : DivExprs prog Y h es := by
  induction hd with
  | head hdiv => exact .head (hXY hdiv)
  | tail he _ ih => exact .tail he ih

theorem divCtorBases_mono {prog : Program} {X Y : Set DivGoal} (hXY : X ⊆ Y)
    {o : ObjPtr} {xs : List VarName} {vs : List Val} {h : Heap}
    {inits : List (ClassName × List Expr)} (hd : DivCtorBases prog X o xs vs h inits) :
    DivCtorBases prog Y o xs vs h inits := by
  induction hd with
  | head hdiv => exact .head (hXY hdiv)
  | tail hh _ ih => exact .tail hh ih

theorem divDtorBases_mono {prog : Program} {X Y : Set DivGoal} (hXY : X ⊆ Y)
    {o : ObjPtr} {h : Heap} {bs : List ClassName} (hd : DivDtorBases prog X o h bs) :
    DivDtorBases prog Y o h bs := by
  induction hd with
  | head hdiv => exact .head (hXY hdiv)
  | tail hh _ ih => exact .tail hh ih

/-- Monotonicity of the one-step divergence operator `DivStep prog`. -/
theorem divStep_mono (prog : Program) :
    Monotone (fun X : Set DivGoal => {g | DivStep prog X g}) := by
  intro X Y hXY g hg
  cases hg with
  | lookup h => exact .lookup (hXY h)
  | upcast h => exact .upcast (hXY h)
  | new hf h => exact .new hf (hXY h)
  | seqL h => exact .seqL (hXY h)
  | seqR h1 h2 => exact .seqR h1 (hXY h2)
  | letE h => exact .letE (hXY h)
  | letC h1 h2 => exact .letC h1 (hXY h2)
  | updateL h => exact .updateL (hXY h)
  | updateR h1 h2 => exact .updateR h1 (hXY h2)
  | deleteE h => exact .deleteE (hXY h)
  | deleteDtor hdc he h => exact .deleteDtor hdc he (hXY h)
  | staticE h => exact .staticE (hXY h)
  | staticArgs he h => exact .staticArgs he (divExprs_mono hXY h)
  | staticBody h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      exact .staticBody h1 h2 h3 h4 h5 h6 h7 h8 (hXY h9)
  | dynamicE h => exact .dynamicE (hXY h)
  | dynamicArgs he h => exact .dynamicArgs he (divExprs_mono hXY h)
  | dynamicBody h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      exact .dynamicBody h1 h2 h3 h4 h5 h6 h7 h8 (hXY h9)
  | ctorArgs h3 => exact .ctorArgs (divExprs_mono hXY h3)
  | ctorBases h1 h2 h3 h4 h5 => exact .ctorBases h1 h2 h3 h4 (divCtorBases_mono hXY h5)
  | ctorBody h1 h2 h3 h4 h5 h6 => exact .ctorBody h1 h2 h3 h4 h5 (hXY h6)
  | dtorBody h1 h2 h3 => exact .dtorBody h1 h2 (hXY h3)
  | dtorBases h1 h2 h3 h4 h5 => exact .dtorBases h1 h2 h3 h4 (divDtorBases_mono hXY h5)

/-- `OrderHom` packaging of `DivStep prog`. -/
public def divStepHom (prog : Program) : Set DivGoal →o Set DivGoal :=
  ⟨fun X => {g | DivStep prog X g}, divStep_mono prog⟩

/-- Coinductive divergence set defined as the greatest fixpoint of `divStepHom prog`. -/
public def DivSet (prog : Program) : Set DivGoal :=
  OrderHom.gfp (divStepHom prog)

/-- Expression divergence $h, e\ \texttt{div}$. -/
@[expose] public def DivExpr (prog : Program) (h : Heap) (e : Expr) : Prop :=
  DivGoal.expr h e ∈ DivSet prog

/-- Command divergence $h, c\ \texttt{div}$. -/
@[expose] public def DivCmd (prog : Program) (h : Heap) (c : Cmd) : Prop :=
  DivGoal.cmd h c ∈ DivSet prog

/-- Constructor-call divergence $h, o \deref C(\overline{e})\ \texttt{div}$. -/
@[expose] public def DivCtor (prog : Program) (h : Heap) (o : ObjPtr) (C : ClassName)
    (args : List Expr) : Prop :=
  DivGoal.ctor h o C args ∈ DivSet prog

/-- Destructor-call divergence $h, o \deref \texttt{\textasciitilde}C()\ \texttt{div}$. -/
@[expose] public def DivDtor (prog : Program) (h : Heap) (o : ObjPtr) (C : ClassName) : Prop :=
  DivGoal.dtor h o C ∈ DivSet prog

/-- Fixed-point unfolding of `DivSet prog`. -/
theorem divSet_iff (prog : Program) {g : DivGoal} :
    g ∈ DivSet prog ↔ DivStep prog (DivSet prog) g := by
  have hfp : divStepHom prog (DivSet prog) = DivSet prog := OrderHom.map_gfp (divStepHom prog)
  constructor
  · intro hg; rw [← hfp] at hg; exact hg
  · intro hg; rw [← hfp]; exact hg

/-! ### Coinduction Up To Finite Structural Steps (`DivPlus` and `DivGuarded`) -/

/-- Characterization of `DivExprs` by splitting off the evaluated prefix. -/
theorem divExprs_iff_split {prog : Program} {X : Set DivGoal} {h : Heap} {es : List Expr} :
    DivExprs prog X h es ↔
      ∃ es₁ e es₂ h' vs, es = es₁ ++ e :: es₂ ∧ EvalExprs prog h es₁ h' vs ∧
        DivGoal.expr h' e ∈ X := by
  constructor
  · intro hd
    induction hd with
    | @head h' e es' hdiv => exact ⟨[], e, es', h', [], rfl, .nil, hdiv⟩
    | @tail h' h₁ e es' v he _ ih =>
        obtain ⟨es₁, e₀, es₂, h₂, vs, rfl, hevs, hdiv⟩ := ih
        exact ⟨e :: es₁, e₀, es₂, h₂, v :: vs, rfl, .cons he hevs, hdiv⟩
  · rintro ⟨es₁, e, es₂, h', vs, rfl, hevs, hdiv⟩
    induction es₁ generalizing h vs with
    | nil =>
        cases hevs
        exact .head hdiv
    | cons e₁ es₁ ih =>
        cases hevs with
        | cons he hevs' => exact .tail he (ih _ hevs')

/-- Inductive closure of `≥ 1` applications of `DivStep prog` reaching `X`,
defined impredicatively to avoid nested inductive types. -/
public def DivPlus (prog : Program) (X : Set DivGoal) : Set DivGoal :=
  {g | ∀ Y : Set DivGoal, (∀ g', DivStep prog (X ∪ Y) g' → g' ∈ Y) → g ∈ Y}

theorem divPlus_of_step {prog : Program} {X : Set DivGoal} {g : DivGoal}
    (h : DivStep prog X g) : g ∈ DivPlus prog X :=
  fun _ hY => hY g (divStep_mono prog Set.subset_union_left h)

theorem divPlus_of_lift {prog : Program} {X : Set DivGoal} {g : DivGoal}
    (h : DivStep prog (DivPlus prog X) g) : g ∈ DivPlus prog X := by
  intro Y hY
  have hsub : DivPlus prog X ⊆ X ∪ Y := fun _ hx => Or.inr (hx Y hY)
  exact hY g (divStep_mono prog hsub h)

/-- Coinduction up to finite `DivStep` chains: if `S ⊆ DivPlus prog S`, then `S ⊆ DivSet prog`. -/
theorem le_divSet_of_le_divPlus {prog : Program} {S : Set DivGoal}
    (hS : ∀ g ∈ S, g ∈ DivPlus prog S) : S ⊆ DivSet prog := by
  have hsub : S ⊆ DivPlus prog S := hS
  have hpost : DivPlus prog S ≤ divStepHom prog (DivPlus prog S) := by
    intro g hg
    apply hg (divStepHom prog (DivPlus prog S))
    intro g' hg'
    refine divStep_mono prog ?_ hg'
    intro x hx
    rcases hx with hxS | hxY
    · exact hsub hxS
    · exact divPlus_of_lift hxY
  exact Set.Subset.trans hsub (OrderHom.le_gfp (divStepHom prog) hpost)

/-- Call-guarded divergence: guards coinductive references `∈ X` strictly at call/constructor/
destructor boundaries and closes all structural expression/command rules inductively. -/
public inductive DivGuarded (prog : Program) (X : Set DivGoal) : DivGoal → Prop where
  | lookup {h : Heap} {e : Expr} {f : FieldName}
      (hdiv : DivGuarded prog X (.expr h e)) :
      DivGuarded prog X (.expr h (.field e f))
  | upcast {h : Heap} {C : ClassName} {e : Expr}
      (hdiv : DivGuarded prog X (.expr h e)) :
      DivGuarded prog X (.expr h (.upcast C e))
  | new {h : Heap} {C : ClassName} {args : List Expr} {id : ℕ}
      (hfresh : Resource.alloc id ∉ h)
      (hdiv : DivGuarded prog X (.ctor (h + {Resource.alloc id}) (.alloc id C) C args)) :
      DivGuarded prog X (.expr h (.new C args))
  | seqL {h : Heap} {c₁ c₂ : Cmd}
      (hdiv : DivGuarded prog X (.cmd h c₁)) :
      DivGuarded prog X (.cmd h (.seq c₁ c₂))
  | seqR {h h₁ : Heap} {c₁ c₂ : Cmd}
      (hc₁ : EvalCmd prog h c₁ h₁)
      (hdiv : DivGuarded prog X (.cmd h₁ c₂)) :
      DivGuarded prog X (.cmd h (.seq c₁ c₂))
  | letE {h : Heap} {x : VarName} {e : Expr} {c : Cmd}
      (hdiv : DivGuarded prog X (.expr h e)) :
      DivGuarded prog X (.cmd h (.letIn x e c))
  | letC {h h₁ : Heap} {x : VarName} {e : Expr} {c : Cmd} {v : Val}
      (he : EvalExpr prog h e h₁ v)
      (hdiv : DivGuarded prog X (.cmd h₁ (c.subst x v))) :
      DivGuarded prog X (.cmd h (.letIn x e c))
  | updateL {h : Heap} {e₁ e₂ : Expr} {f : FieldName}
      (hdiv : DivGuarded prog X (.expr h e₁)) :
      DivGuarded prog X (.cmd h (.update e₁ f e₂))
  | updateR {h h₁ : Heap} {e₁ e₂ : Expr} {f : FieldName} {o : ObjPtr}
      (he₁ : EvalExpr prog h e₁ h₁ (.obj o))
      (hdiv : DivGuarded prog X (.expr h₁ e₂)) :
      DivGuarded prog X (.cmd h (.update e₁ f e₂))
  | deleteE {h : Heap} {e : Expr}
      (hdiv : DivGuarded prog X (.expr h e)) :
      DivGuarded prog X (.cmd h (.delete e))
  | deleteDtor {h h' : Heap} {e : Expr} {o o' : ObjPtr} {C : ClassName}
      (hdc : Downcast o C o')
      (he : EvalExpr prog h e (h' + {Resource.cted o' C}) (.obj o))
      (hdiv : DivGoal.dtor h' o' C ∈ X) :
      DivGuarded prog X (.cmd h (.delete e))
  | staticE {h : Heap} {e : Expr} {C : ClassName} {m : MethodName} {args : List Expr}
      (hdiv : DivGuarded prog X (.expr h e)) :
      DivGuarded prog X (.cmd h (.staticCall e C m args))
  | staticArgs {h h₁ h₂ : Heap} {e e₀ : Expr} {C : ClassName} {m : MethodName}
      {args es₁ es₂ : List Expr} {o : ObjPtr} {vs : List Val}
      (he : EvalExpr prog h e h₁ (.obj o))
      (hargs : args = es₁ ++ e₀ :: es₂)
      (hevs : EvalExprs prog h₁ es₁ h₂ vs)
      (hdiv : DivGuarded prog X (.expr h₂ e₀)) :
      DivGuarded prog X (.cmd h (.staticCall e C m args))
  | staticBody {h h₁ h₂ : Heap} {e : Expr} {C : ClassName} {m : MethodName}
      {args : List Expr} {cls : ClassDecl} {md : MethodDecl} {o : ObjPtr} {vs : List Val}
      (hcls : cls ∈ prog.classes)
      (hname : cls.name = C)
      (hmd : md ∈ cls.methods)
      (hmname : md.name = m)
      (he : EvalExpr prog h e h₁ (.obj o))
      (hst : o.staticType = C)
      (hargs : EvalExprs prog h₁ args h₂ vs)
      (hlen : vs.length = md.params.length)
      (hdiv : DivGoal.cmd h₂ (md.body.substThisArgs o md.params vs) ∈ X) :
      DivGuarded prog X (.cmd h (.staticCall e C m args))
  | dynamicE {h : Heap} {e : Expr} {m : MethodName} {args : List Expr}
      (hdiv : DivGuarded prog X (.expr h e)) :
      DivGuarded prog X (.cmd h (.dynamicCall e m args))
  | dynamicArgs {h h₁ h₂ : Heap} {e e₀ : Expr} {m : MethodName}
      {args es₁ es₂ : List Expr} {o : ObjPtr} {vs : List Val}
      (he : EvalExpr prog h e h₁ (.obj o))
      (hargs : args = es₁ ++ e₀ :: es₂)
      (hevs : EvalExprs prog h₁ es₁ h₂ vs)
      (hdiv : DivGuarded prog X (.expr h₂ e₀)) :
      DivGuarded prog X (.cmd h (.dynamicCall e m args))
  | dynamicBody {h h₁ h₂ : Heap} {e : Expr} {m : MethodName}
      {args : List Expr} {cls : ClassDecl} {md : MethodDecl} {o o' : ObjPtr} {vs : List Val}
      (hcls : cls ∈ prog.classes)
      (hmd : md ∈ cls.methods)
      (hmname : md.name = m)
      (he : EvalExpr prog h e h₁ (.obj o))
      (hargs : EvalExprs prog h₁ args h₂ vs)
      (hlen : vs.length = md.params.length)
      (hdyn : dtype prog o cls.name ≤ h₂)
      (hdc : Downcast o cls.name o')
      (hdiv : DivGoal.cmd h₂ (md.body.substThisArgs o' md.params vs) ∈ X) :
      DivGuarded prog X (.cmd h (.dynamicCall e m args))
  | ctorArgs {h h₂ : Heap} {o : ObjPtr} {C : ClassName} {e₀ : Expr}
      {args es₁ es₂ : List Expr} {vs : List Val}
      (hargs : args = es₁ ++ e₀ :: es₂)
      (hevs : EvalExprs prog h es₁ h₂ vs)
      (hdiv : DivGuarded prog X (.expr h₂ e₀)) :
      DivGuarded prog X (.ctor h o C args)
  | ctorBases {h h₀ : Heap} {o : ObjPtr} {C : ClassName} {args : List Expr}
      {cls : ClassDecl} {vs : List Val}
      (hcls : cls ∈ prog.classes)
      (hname : cls.name = C)
      (hargs : EvalExprs prog h args h₀ vs)
      (hlen : vs.length = cls.ctor.params.length)
      (hdiv : DivCtorBases prog X o cls.ctor.params vs h₀ cls.ctor.baseInits) :
      DivGuarded prog X (.ctor h o C args)
  | ctorBody {h h₀ hₙ : Heap} {o : ObjPtr} {C : ClassName} {args : List Expr}
      {cls : ClassDecl} {vs : List Val}
      (hcls : cls ∈ prog.classes)
      (hname : cls.name = C)
      (hargs : EvalExprs prog h args h₀ vs)
      (hlen : vs.length = cls.ctor.params.length)
      (hbases : EvalCtorBases prog o cls.ctor.params vs h₀ cls.ctor.baseInits hₙ)
      (hdiv : DivGoal.cmd (hₙ + fieldNullRes o cls.fields + dtype prog o C)
        (cls.ctor.body.substThisArgs o cls.ctor.params vs) ∈ X) :
      DivGuarded prog X (.ctor h o C args)
  | dtorBody {h : Heap} {o : ObjPtr} {C : ClassName} {cls : ClassDecl}
      (hcls : cls ∈ prog.classes)
      (hname : cls.name = C)
      (hdiv : DivGoal.cmd h (cls.dtor.body.substThis o) ∈ X) :
      DivGuarded prog X (.dtor h o C)
  | dtorBases {h hₙ : Heap} {o : ObjPtr} {C : ClassName}
      {cls : ClassDecl} {fvals : List Val}
      (hcls : cls ∈ prog.classes)
      (hname : cls.name = C)
      (hflen : fvals.length = cls.fields.length)
      (hbody : EvalCmd prog h (cls.dtor.body.substThis o)
        (hₙ + dtype prog o C + fieldRes o cls.fields fvals))
      (hdiv : DivDtorBases prog X o hₙ cls.bases.reverse) :
      DivGuarded prog X (.dtor h o C)

/-- Every `DivGuarded prog X` derivation is in `DivPlus prog X`. -/
theorem divGuarded_subset_divPlus {prog : Program} {X : Set DivGoal} {g : DivGoal}
    (hg : DivGuarded prog X g) : g ∈ DivPlus prog X := by
  induction hg with
  | lookup _ ih => exact divPlus_of_lift (.lookup ih)
  | upcast _ ih => exact divPlus_of_lift (.upcast ih)
  | new hf _ ih => exact divPlus_of_lift (.new hf ih)
  | seqL _ ih => exact divPlus_of_lift (.seqL ih)
  | seqR h1 _ ih => exact divPlus_of_lift (.seqR h1 ih)
  | letE _ ih => exact divPlus_of_lift (.letE ih)
  | letC h1 _ ih => exact divPlus_of_lift (.letC h1 ih)
  | updateL _ ih => exact divPlus_of_lift (.updateL ih)
  | updateR h1 _ ih => exact divPlus_of_lift (.updateR h1 ih)
  | deleteE _ ih => exact divPlus_of_lift (.deleteE ih)
  | deleteDtor hdc he h => exact divPlus_of_step (.deleteDtor hdc he h)
  | staticE _ ih => exact divPlus_of_lift (.staticE ih)
  | staticArgs he hargs hevs _ ih =>
      exact divPlus_of_lift (.staticArgs he
        (divExprs_iff_split.mpr ⟨_, _, _, _, _, hargs, hevs, ih⟩))
  | staticBody h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      exact divPlus_of_step (.staticBody h1 h2 h3 h4 h5 h6 h7 h8 h9)
  | dynamicE _ ih => exact divPlus_of_lift (.dynamicE ih)
  | dynamicArgs he hargs hevs _ ih =>
      exact divPlus_of_lift (.dynamicArgs he
        (divExprs_iff_split.mpr ⟨_, _, _, _, _, hargs, hevs, ih⟩))
  | dynamicBody h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
      exact divPlus_of_step (.dynamicBody h1 h2 h3 h4 h5 h6 h7 h8 h9)
  | ctorArgs hargs hevs _ ih =>
      exact divPlus_of_lift (.ctorArgs
        (divExprs_iff_split.mpr ⟨_, _, _, _, _, hargs, hevs, ih⟩))
  | ctorBases h1 h2 h3 h4 h5 => exact divPlus_of_step (.ctorBases h1 h2 h3 h4 h5)
  | ctorBody h1 h2 h3 h4 h5 h6 => exact divPlus_of_step (.ctorBody h1 h2 h3 h4 h5 h6)
  | dtorBody h1 h2 h3 => exact divPlus_of_step (.dtorBody h1 h2 h3)
  | dtorBases h1 h2 h3 h4 h5 => exact divPlus_of_step (.dtorBases h1 h2 h3 h4 h5)

/-- Coinduction principle using `DivGuarded`: if `S ⊆ DivGuarded prog S`, then `S ⊆ DivSet prog`. -/
theorem le_divSet_of_le_divGuarded {prog : Program} {S : Set DivGoal}
    (hS : ∀ g ∈ S, DivGuarded prog S g) : S ⊆ DivSet prog :=
  le_divSet_of_le_divPlus (fun g hg => divGuarded_subset_divPlus (hS g hg))

/-- AST size measures showing every unguarded structural rule strictly decreases syntax size. -/
private def Expr.astSize : Expr → ℕ
  | .val _ => 1
  | .var _ => 1
  | .field e _ => e.astSize + 1
  | .new _ args => args.foldr (fun e acc => e.astSize + acc) 0 + 2
  | .upcast _ e => e.astSize + 1

private def Exprs.astSize (es : List Expr) : ℕ :=
  es.foldr (fun e acc => e.astSize + acc) 0

private def Cmd.astSize : Cmd → ℕ
  | .letIn _ e c => e.astSize + c.astSize + 1
  | .delete e => e.astSize + 1
  | .update e₁ _ e₂ => e₁.astSize + e₂.astSize + 1
  | .staticCall e _ _ args => e.astSize + Exprs.astSize args + 1
  | .dynamicCall e _ args => e.astSize + Exprs.astSize args + 1
  | .seq c₁ c₂ => c₁.astSize + c₂.astSize + 1
  | .skip => 1

private def DivGoal.astSize : DivGoal → ℕ
  | .expr _ e => e.astSize
  | .cmd _ c => c.astSize
  | .ctor _ _ _ args => Exprs.astSize args + 1
  | .dtor _ _ _ => 0

private theorem expr_astSize_substEnv (σ : VarName → Option Val) :
    ∀ e : Expr, (e.substEnv σ).astSize = e.astSize
  | .val _ => by simp [Expr.astSize]
  | .var x => by simp only [Expr.substEnv_var]; cases σ x <;> simp [Expr.astSize]
  | .field e _ => by simp [Expr.astSize, expr_astSize_substEnv σ e]
  | .new _ args => by
      simp only [Expr.substEnv_new, Expr.astSize]
      congr 1
      have hfold : ∀ l : List Expr, (∀ a ∈ l, (a.substEnv σ).astSize = a.astSize) →
          (l.map (Expr.substEnv σ)).foldr (fun e acc => e.astSize + acc) 0 =
          l.foldr (fun e acc => e.astSize + acc) 0 := by
        intro l hl
        induction l with
        | nil => rfl
        | cons a as ih =>
            simp [hl a List.mem_cons_self, ih (fun b hb => hl b (List.mem_cons_of_mem a hb))]
      exact hfold args fun a ha => by
        have : sizeOf a < sizeOf args := List.sizeOf_lt_of_mem ha
        exact expr_astSize_substEnv σ a
  | .upcast _ e => by simp [Expr.astSize, expr_astSize_substEnv σ e]
termination_by e => sizeOf e

private theorem cmd_astSize_substEnv (σ : VarName → Option Val) (c : Cmd) :
    (c.substEnv σ).astSize = c.astSize := by
  induction c generalizing σ with
  | letIn x e c ih => simp [Cmd.astSize, expr_astSize_substEnv, ih]
  | delete e => simp [Cmd.astSize, expr_astSize_substEnv]
  | update e₁ _ e₂ => simp [Cmd.astSize, expr_astSize_substEnv]
  | staticCall e _ _ args | dynamicCall e _ args =>
      simp only [Cmd.substEnv_staticCall, Cmd.substEnv_dynamicCall, Cmd.astSize,
        expr_astSize_substEnv, Exprs.astSize]
      congr 2
      induction args with
      | nil => rfl
      | cons a as ih => simp [expr_astSize_substEnv σ a, ih]
  | seq c₁ c₂ ih₁ ih₂ => simp [Cmd.astSize, ih₁, ih₂]
  | skip => rfl

/-- Exact equivalence `DivSet prog = DivGuarded prog (DivSet prog)`: every diverging execution
reaches a call/constructor/destructor step in finitely many structural steps. -/
theorem divSet_iff_divGuarded (prog : Program) {g : DivGoal} :
    g ∈ DivSet prog ↔ DivGuarded prog (DivSet prog) g := by
  have hast_lt : ∀ {es₁ es₂ : List Expr} {e : Expr} {n : ℕ},
      Exprs.astSize (es₁ ++ e :: es₂) < n → e.astSize < n := by
    intro es₁ es₂ e n hlt
    induction es₁ with
    | nil =>
        simp only [List.nil_append, Exprs.astSize, List.foldr_cons] at hlt
        omega
    | cons a as ih =>
        simp only [List.cons_append, Exprs.astSize, List.foldr_cons] at hlt
        exact ih (by simp only [Exprs.astSize]; omega)
  constructor
  · intro hg
    have hwf : ∀ n : ℕ, ∀ g : DivGoal, g.astSize = n →
        g ∈ DivSet prog → DivGuarded prog (DivSet prog) g := by
      intro n
      induction n using Nat.strong_induction_on with
      | _ n ih =>
          intro g hsz hg'
          have hstep : DivStep prog (DivSet prog) g := (divSet_iff prog).mp hg'
          cases hstep with
          | lookup hdiv =>
              exact .lookup
                (ih _ (by simp [DivGoal.astSize, Expr.astSize] at hsz ⊢; omega) _ rfl hdiv)
          | upcast hdiv =>
              exact .upcast
                (ih _ (by simp [DivGoal.astSize, Expr.astSize] at hsz ⊢; omega) _ rfl hdiv)
          | new hf hdiv =>
              exact .new hf (ih _ (by
                simp [DivGoal.astSize, Expr.astSize, Exprs.astSize] at hsz ⊢; omega) _ rfl hdiv)
          | seqL hdiv =>
              exact .seqL
                (ih _ (by simp [DivGoal.astSize, Cmd.astSize] at hsz ⊢; omega) _ rfl hdiv)
          | seqR hc₁ hdiv =>
              exact .seqR hc₁
                (ih _ (by simp [DivGoal.astSize, Cmd.astSize] at hsz ⊢; omega) _ rfl hdiv)
          | letE hdiv =>
              exact .letE
                (ih _ (by simp [DivGoal.astSize, Cmd.astSize] at hsz ⊢; omega) _ rfl hdiv)
          | letC he hdiv =>
              exact .letC he (ih _ (by
                simp [DivGoal.astSize, Cmd.astSize, Cmd.subst_eq_substEnv,
                  cmd_astSize_substEnv] at hsz ⊢
                omega) _ rfl hdiv)
          | updateL hdiv =>
              exact .updateL
                (ih _ (by simp [DivGoal.astSize, Cmd.astSize] at hsz ⊢; omega) _ rfl hdiv)
          | updateR he₁ hdiv =>
              exact .updateR he₁
                (ih _ (by simp [DivGoal.astSize, Cmd.astSize] at hsz ⊢; omega) _ rfl hdiv)
          | deleteE hdiv =>
              exact .deleteE
                (ih _ (by simp [DivGoal.astSize, Cmd.astSize] at hsz ⊢; omega) _ rfl hdiv)
          | deleteDtor hdc he hdiv => exact .deleteDtor hdc he hdiv
          | staticE hdiv =>
              exact .staticE
                (ih _ (by simp [DivGoal.astSize, Cmd.astSize] at hsz ⊢; omega) _ rfl hdiv)
          | staticArgs he hdiv =>
              obtain ⟨es₁, e₀, es₂, h₂, vs, hargs, hevs, hd0⟩ := divExprs_iff_split.mp hdiv
              have hlt : Exprs.astSize (es₁ ++ e₀ :: es₂) < n := by
                rw [← hargs]; simp [DivGoal.astSize, Cmd.astSize] at hsz ⊢; omega
              exact .staticArgs he hargs hevs (ih _ (hast_lt hlt) _ rfl hd0)
          | staticBody h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
              exact .staticBody h1 h2 h3 h4 h5 h6 h7 h8 h9
          | dynamicE hdiv =>
              exact .dynamicE
                (ih _ (by simp [DivGoal.astSize, Cmd.astSize] at hsz ⊢; omega) _ rfl hdiv)
          | dynamicArgs he hdiv =>
              obtain ⟨es₁, e₀, es₂, h₂, vs, hargs, hevs, hd0⟩ := divExprs_iff_split.mp hdiv
              have hlt : Exprs.astSize (es₁ ++ e₀ :: es₂) < n := by
                rw [← hargs]; simp [DivGoal.astSize, Cmd.astSize] at hsz ⊢; omega
              exact .dynamicArgs he hargs hevs (ih _ (hast_lt hlt) _ rfl hd0)
          | dynamicBody h1 h2 h3 h4 h5 h6 h7 h8 h9 =>
              exact .dynamicBody h1 h2 h3 h4 h5 h6 h7 h8 h9
          | ctorArgs hdiv =>
              obtain ⟨es₁, e₀, es₂, h₂, vs, hargs, hevs, hd0⟩ := divExprs_iff_split.mp hdiv
              have hlt : Exprs.astSize (es₁ ++ e₀ :: es₂) < n := by
                rw [← hargs]; simp [DivGoal.astSize] at hsz ⊢; omega
              exact .ctorArgs hargs hevs (ih _ (hast_lt hlt) _ rfl hd0)
          | ctorBases h1 h2 h3 h4 h5 => exact .ctorBases h1 h2 h3 h4 h5
          | ctorBody h1 h2 h3 h4 h5 h6 => exact .ctorBody h1 h2 h3 h4 h5 h6
          | dtorBody h1 h2 h3 => exact .dtorBody h1 h2 h3
          | dtorBases h1 h2 h3 h4 h5 => exact .dtorBases h1 h2 h3 h4 h5
    exact hwf g.astSize g rfl hg
  · intro hg
    exact divGuarded_subset_divPlus hg (DivSet prog) fun g' hg' =>
      (divSet_iff prog).mpr (divStep_mono prog (Set.union_subset le_rfl le_rfl) hg')

/-! ### Expression-List Splitting Lemmas -/

theorem evalExpr_val_inv {prog : Program} {h h' : Heap} {v w : Val}
    (he : EvalExpr prog h (.val v) h' w) : h' = h ∧ w = v := by
  cases he; exact ⟨rfl, rfl⟩

theorem evalExprs_vals {prog : Program} {h : Heap} (vs : List Val) :
    EvalExprs prog h (vs.map .val) h vs := by
  induction vs with
  | nil => exact .nil
  | cons v vs ih => exact .cons .val ih

theorem evalExprs_vals_inv {prog : Program} {h h' : Heap} {vs ws : List Val}
    (he : EvalExprs prog h (vs.map .val) h' ws) : h' = h ∧ ws = vs := by
  induction vs generalizing h ws with
  | nil => cases he; exact ⟨rfl, rfl⟩
  | cons v vs ih =>
      cases he with
      | cons h1 h2 =>
          obtain ⟨rfl, rfl⟩ := evalExpr_val_inv h1
          obtain ⟨rfl, rfl⟩ := ih h2
          exact ⟨rfl, rfl⟩

theorem evalExprs_append {prog : Program} {h h₂ : Heap} {es₁ es₂ : List Expr} {vs : List Val} :
    EvalExprs prog h (es₁ ++ es₂) h₂ vs ↔
      ∃ h₁ vs₁ vs₂, vs = vs₁ ++ vs₂ ∧
        EvalExprs prog h es₁ h₁ vs₁ ∧ EvalExprs prog h₁ es₂ h₂ vs₂ := by
  induction es₁ generalizing h vs with
  | nil =>
      simp only [List.nil_append]
      constructor
      · intro he; exact ⟨h, [], vs, rfl, .nil, he⟩
      · rintro ⟨h₁, vs₁, vs₂, rfl, h1, h2⟩
        cases h1; exact h2
  | cons e es₁ ih =>
      simp only [List.cons_append]
      constructor
      · intro he
        cases he with
        | cons h1 h2 =>
            obtain ⟨hmid, vs₁, vs₂, rfl, he1, he2⟩ := ih.mp h2
            exact ⟨hmid, _ :: vs₁, vs₂, rfl, .cons h1 he1, he2⟩
      · rintro ⟨hmid, vs₁, vs₂, rfl, h1, h2⟩
        cases h1 with
        | cons he1 hes1 =>
            exact .cons he1 (ih.mpr ⟨hmid, _, vs₂, rfl, hes1, h2⟩)

theorem divExprs_append_vals_of_head {prog : Program} {X : Set DivGoal} {h : Heap}
    (vs : List Val) {e : Expr} {es : List Expr} (hd : DivGoal.expr h e ∈ X) :
    DivExprs prog X h (vs.map .val ++ e :: es) := by
  induction vs with
  | nil => exact .head hd
  | cons v vs ih => exact .tail .val ih

theorem divExprs_append_vals_of_tail {prog : Program} {X : Set DivGoal} {h h₁ : Heap}
    (vs : List Val) {e : Expr} {es : List Expr} {v : Val}
    (he : EvalExpr prog h e h₁ v) (hd : DivExprs prog X h₁ es) :
    DivExprs prog X h (vs.map .val ++ e :: es) := by
  induction vs with
  | nil => exact .tail he hd
  | cons w ws ih => exact .tail .val ih

theorem divExprs_val_not_mem {prog : Program} {X : Set DivGoal} {h : Heap} {v : Val} :
    ¬ DivGuarded prog X (.expr h (.val v)) := by
  intro h; cases h

theorem divExprs_append_vals_inv {prog : Program} {X : Set DivGoal} {h : Heap}
    {vs : List Val} {e : Expr} {es : List Expr}
    (hnoVal : ∀ h' v', DivGoal.expr h' (.val v') ∉ X)
    (hd : DivExprs prog X h (vs.map .val ++ e :: es)) :
    DivGoal.expr h e ∈ X ∨ ∃ h₁ v, EvalExpr prog h e h₁ v ∧ DivExprs prog X h₁ es := by
  induction vs with
  | nil =>
      cases hd with
      | head hdiv => exact .inl hdiv
      | tail he hdiv => exact .inr ⟨_, _, he, hdiv⟩
  | cons w ws ih =>
      cases hd with
      | head hdiv => exact absurd hdiv (hnoVal _ _)
      | tail he hdiv =>
          obtain ⟨rfl, rfl⟩ := evalExpr_val_inv he
          exact ih hdiv

theorem divStep_val_not_mem {prog : Program} {X : Set DivGoal} {h : Heap} {v : Val} :
    ¬ DivStep prog X (.expr h (.val v)) := by
  intro h; cases h

theorem divSet_val_not_mem {prog : Program} {h : Heap} {v : Val} :
    DivGoal.expr h (.val v) ∉ DivSet prog := by
  intro h; exact divStep_val_not_mem ((divSet_iff prog).mp h)

/-! ### Constructor Equation API for `DivGoal.renameId` and Divergence Judgments -/

/-- Renaming an expression `DivGoal`. -/
@[simp] theorem DivGoal.renameId_expr (π : ℕ ≃ ℕ) (h : Heap) (e : Expr) :
    (DivGoal.expr h e).renameId π = .expr (h.renameId π) (e.renameId π) := rfl

/-- Renaming a command `DivGoal`. -/
@[simp] theorem DivGoal.renameId_cmd (π : ℕ ≃ ℕ) (h : Heap) (c : Cmd) :
    (DivGoal.cmd h c).renameId π = .cmd (h.renameId π) (c.renameId π) := rfl

/-- Renaming a constructor `DivGoal`. -/
@[simp] theorem DivGoal.renameId_ctor (π : ℕ ≃ ℕ) (h : Heap) (o : ObjPtr) (C : ClassName)
    (args : List Expr) :
    (DivGoal.ctor h o C args).renameId π =
      .ctor (h.renameId π) (o.renameId π) C (args.map (Expr.renameId π)) := rfl

/-- Renaming a destructor `DivGoal`. -/
@[simp] theorem DivGoal.renameId_dtor (π : ℕ ≃ ℕ) (h : Heap) (o : ObjPtr) (C : ClassName) :
    (DivGoal.dtor h o C).renameId π = .dtor (h.renameId π) (o.renameId π) C := rfl

/-- Characterization of `DivExpr` as membership in `DivSet`. -/
theorem divExpr_iff_mem (prog : Program) (h : Heap) (e : Expr) :
    DivExpr prog h e ↔ DivGoal.expr h e ∈ DivSet prog := Iff.rfl

/-- Characterization of `DivCmd` as membership in `DivSet`. -/
theorem divCmd_iff_mem (prog : Program) (h : Heap) (c : Cmd) :
    DivCmd prog h c ↔ DivGoal.cmd h c ∈ DivSet prog := Iff.rfl

end Papers.arxiv_2306_02073

end
