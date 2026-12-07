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

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Multiset.AddSub
public import Mathlib.Logic.Relation

/-!
# Syntax, Object Model, Substitution, and Heap Resources

This module formalizes the syntax, object pointers, static types, downcast relation, heap
resources, dynamic-type resource sets `dtype(o, C)`, capture-free simultaneous substitution,
program well-formedness, and constructor equation lemmas for the minimal C++-like language of
Niels Mommen and Bart Jacobs, *Verifying C++ Dynamic Binding* (`arXiv:2306.02073`, Section 2
and Appendix A–C).

## Main definitions

- `ObjPtr`, `Val`, `AVal`, `AExpr`, `Asn`, `Expr`, `Cmd`: syntax of values, assertions,
  expressions, and commands (Figure 1 and Section 3.1).
- `ExprCtx`, `CmdCtx`: evaluation contexts $K_e$ and $K_c$ (Appendix C).
- `ClassDecl`, `Program`, `Program.WellFormed`: class and program declarations and standing
  hierarchy well-formedness (distinct names, acyclic inheritance, full method overriding).
- `ObjPtr.staticType`, `Downcast`, `ValidPtr`: static typing $\st{o}{C}$, downcast $o \downarrow C$,
  and structurally valid subobject pointers.
- `Resource`, `Heap`, `dtypeSet`, `dtype`: multiset heaps and leaf dynamic-type resource sets.

## Main results

- Constructor simplification and characterization API for substitution, evaluation contexts,
  `evalAExpr`, `sepList`, field resource/assertion builders, and `dtypeSetAux`.
-/

public section

namespace Papers.arxiv_2306_02073

/-- Class identifiers $\mathcal{C}$. -/
public abbrev ClassName := String

/-- Method identifiers $\mathcal{M}$. -/
public abbrev MethodName := String

/-- Field identifiers $\mathcal{F}$. -/
public abbrev FieldName := String

/-- Abstract predicate identifiers $p$. -/
public abbrev PredName := String

/-- Variable identifiers $\mathcal{X}$. -/
public abbrev VarName := String

/-- Distinguished receiver variable `this`. -/
@[expose] public def varThis : VarName := "this"

/-- Distinguished expression-result variable `result`. -/
@[expose] public def varResult : VarName := "result"

/-- Distinguished target dynamic-class specification variable $\theta$. -/
@[expose] public def varTheta : VarName := "theta"

/-- Object pointers $o \in \mathcal{O} ::= (id : C*) \mid o_C$ (Section 2). -/
public inductive ObjPtr where
  /-- Allocation pointer $(id : C*)$. -/
  | alloc (id : ℕ) (cls : ClassName)
  /-- Base subobject pointer $o_C$. -/
  | sub (parent : ObjPtr) (cls : ClassName)
  deriving DecidableEq, Repr

/-- Static type $\st{o}{C}$ of an object pointer (Section 2). -/
@[expose] public def ObjPtr.staticType : ObjPtr → ClassName
  | .alloc _ C => C
  | .sub _ C => C

/-- Depth (number of `.sub` projections) of an object pointer. -/
public def ObjPtr.depth : ObjPtr → ℕ
  | .alloc _ _ => 0
  | .sub o _ => o.depth + 1

/-- Downcast relation $o \downarrow C = o'$ (Section 2). -/
public inductive Downcast : ObjPtr → ClassName → ObjPtr → Prop where
  /-- If $\st{o}{C}$ then $o \downarrow C = o$. -/
  | refl {o : ObjPtr} {C : ClassName} (h : o.staticType = C) : Downcast o C o
  /-- If $o \downarrow C = o'$ then $o_{C'} \downarrow C = o'$. -/
  | sub {o o' : ObjPtr} {C C' : ClassName} (h : Downcast o C o') :
      Downcast (.sub o C') C o'

/-- Runtime values $v ::= \texttt{null} \mid o$ (Figure 1). -/
public inductive Val where
  /-- Null pointer value. -/
  | null
  /-- Non-null object pointer value. -/
  | obj (o : ObjPtr)
  deriving DecidableEq, Repr

/-- Assertion values $\nu ::= v \mid C$ (Section 3.1). -/
public inductive AVal where
  /-- Runtime value $v$. -/
  | val (v : Val)
  /-- Class name $C$. -/
  | cls (C : ClassName)
  deriving DecidableEq, Repr

/-- Assertion terms $\varepsilon ::= x \mid \nu \mid \varepsilon_C$ (Section 3.1 and Section 4). -/
public inductive AExpr where
  /-- Variable $x$. -/
  | var (x : VarName)
  /-- Constant value or class name $\nu$. -/
  | lit (ν : AVal)
  /-- Subobject projection $\varepsilon_C$ (e.g. $\texttt{this}_S$ in Section 4). -/
  | sub (e : AExpr) (C : ClassName)
  deriving DecidableEq, Repr

/-- Assertions $P, Q \in \mathcal{A}$ of the separation logic (Section 3.1 and Appendix B). -/
public inductive Asn where
  /-- Boolean truth $\texttt{true}$. -/
  | true
  /-- Boolean falsehood $\texttt{false}$. -/
  | false
  /-- Equality assertion $\varepsilon_1 = \varepsilon_2$. -/
  | eq (e₁ e₂ : AExpr)
  /-- Ordinary conjunction $P \wedge Q$. -/
  | and (P Q : Asn)
  /-- Disjunction $P \vee Q$. -/
  | or (P Q : Asn)
  /-- Separating conjunction $P \ast Q$. -/
  | sep (P Q : Asn)
  /-- Existential quantification $\exists x.\, P$. -/
  | exists_ (x : VarName) (P : Asn)
  /-- Field points-to assertion $\varepsilon_1 \deref f \mapsto \varepsilon_2$. -/
  | field (e₁ : AExpr) (f : FieldName) (e₂ : AExpr)
  /-- Abstract predicate assertion $\varepsilon \deref p_{\varepsilon'}(\overline{\varepsilon})$. -/
  | pred (e : AExpr) (p : PredName) (idx : AExpr) (args : List AExpr)
  /-- Constructed-allocation assertion $\texttt{cted}(\varepsilon, \varepsilon')$. -/
  | cted (e : AExpr) (idx : AExpr)
  /-- Dynamic-type assertion $\dyn{\varepsilon}{\varepsilon'}$. -/
  | dyn (e : AExpr) (idx : AExpr)

/-- Expressions $e$ of the minimal language (Figure 1). -/
public inductive Expr where
  /-- Value literal $v$. -/
  | val (v : Val)
  /-- Program variable $x$. -/
  | var (x : VarName)
  /-- Field lookup $e \deref f$. -/
  | field (e : Expr) (f : FieldName)
  /-- Object allocation $\texttt{new}\ C(\overline{e})$. -/
  | new (C : ClassName) (args : List Expr)
  /-- Upcast $(C*)\ e$. -/
  | upcast (C : ClassName) (e : Expr)

/-- Commands $c$ of the minimal language (Figure 1). -/
public inductive Cmd where
  /-- Local variable binding $\texttt{let}\ x := e\ \texttt{in}\ c$. -/
  | letIn (x : VarName) (e : Expr) (c : Cmd)
  /-- Polymorphic deletion $\texttt{delete}\ e$. -/
  | delete (e : Expr)
  /-- Field mutation $e_1 \deref f := e_2$. -/
  | update (e₁ : Expr) (f : FieldName) (e₂ : Expr)
  /-- Statically dispatched method call $e \deref C{::}m(\overline{e})$. -/
  | staticCall (e : Expr) (C : ClassName) (m : MethodName) (args : List Expr)
  /-- Dynamically dispatched method call $e \deref m(\overline{e})$. -/
  | dynamicCall (e : Expr) (m : MethodName) (args : List Expr)
  /-- Sequential composition $c_1; c_2$. -/
  | seq (c₁ c₂ : Cmd)
  /-- No-op command $\texttt{skip}$. -/
  | skip

/-- Expression evaluation contexts $K_e$ (Appendix C). -/
public inductive ExprCtx where
  /-- Hole $\bullet$. -/
  | hole
  /-- Field lookup context $K_e \deref f$. -/
  | field (K : ExprCtx) (f : FieldName)
  /-- Allocation argument context $\texttt{new}\ C(\overline{v}\ K_e\ \overline{e})$. -/
  | new (C : ClassName) (vs : List Val) (K : ExprCtx) (es : List Expr)
  /-- Upcast context $(C*)\ K_e$. -/
  | upcast (C : ClassName) (K : ExprCtx)

/-- Command evaluation contexts $K_c$ (Appendix C). -/
public inductive CmdCtx where
  /-- Deletion context $\texttt{delete}\ K_e$. -/
  | delete (K : ExprCtx)
  /-- Left-hand field update context $K_e \deref f := e$. -/
  | updateL (K : ExprCtx) (f : FieldName) (e : Expr)
  /-- Right-hand field update context $o \deref f := K_e$. -/
  | updateR (o : ObjPtr) (f : FieldName) (K : ExprCtx)
  /-- Static-call receiver context $K_e \deref C{::}m(\overline{e})$. -/
  | staticRecv (K : ExprCtx) (C : ClassName) (m : MethodName) (es : List Expr)
  /-- Static-call argument context $o \deref C{::}m(\overline{v}\ K_e\ \overline{e})$. -/
  | staticArg (o : ObjPtr) (C : ClassName) (m : MethodName)
      (vs : List Val) (K : ExprCtx) (es : List Expr)
  /-- Dynamic-call receiver context $K_e \deref m(\overline{e})$. -/
  | dynamicRecv (K : ExprCtx) (m : MethodName) (es : List Expr)
  /-- Dynamic-call argument context $o \deref m(\overline{v}\ K_e\ \overline{e})$. -/
  | dynamicArg (o : ObjPtr) (m : MethodName)
      (vs : List Val) (K : ExprCtx) (es : List Expr)

/-- Plugging an expression into an expression context $K_e[e]$. -/
@[expose] public def ExprCtx.plug : ExprCtx → Expr → Expr
  | .hole, e => e
  | .field K f, e => .field (K.plug e) f
  | .new C vs K es, e => .new C (vs.map .val ++ K.plug e :: es)
  | .upcast C K, e => .upcast C (K.plug e)

/-- Plugging an expression into a command context $K_c[e]$. -/
@[expose] public def CmdCtx.plug : CmdCtx → Expr → Cmd
  | .delete K, e => .delete (K.plug e)
  | .updateL K f e₂, e => .update (K.plug e) f e₂
  | .updateR o f K, e => .update (.val (.obj o)) f (K.plug e)
  | .staticRecv K C m es, e => .staticCall (K.plug e) C m es
  | .staticArg o C m vs K es, e =>
      .staticCall (.val (.obj o)) C m (vs.map .val ++ K.plug e :: es)
  | .dynamicRecv K m es, e => .dynamicCall (K.plug e) m es
  | .dynamicArg o m vs K es, e =>
      .dynamicCall (.val (.obj o)) m (vs.map .val ++ K.plug e :: es)

/-- Abstract predicate declaration `pred p(x̄) = P;` (Figure 1). -/
@[ext] public structure PredDecl where
  /-- Predicate name $p$. -/
  name : PredName
  /-- Formal parameters $\overline{x}$. -/
  params : List VarName
  /-- Predicate body assertion $P$. -/
  body : Asn

/-- Virtual method declaration `virtual m(x̄) req P ens Q { c }` (Figure 1). -/
@[ext] public structure MethodDecl where
  /-- Method name $m$. -/
  name : MethodName
  /-- Formal parameters $\overline{x}$. -/
  params : List VarName
  /-- Precondition $P$. -/
  req : Asn
  /-- Postcondition $Q$. -/
  ens : Asn
  /-- Method body command $c$. -/
  body : Cmd

/-- Constructor declaration `C(x̄) req P ens Q : C₁(ē₁) ... Cₙ(ēₙ) { c }` (Figure 1). -/
@[ext] public structure CtorDecl where
  /-- Formal parameters $\overline{x}$. -/
  params : List VarName
  /-- Precondition $P$. -/
  req : Asn
  /-- Postcondition $Q$. -/
  ens : Asn
  /-- Direct base constructor initializers `(C_i, ē_i)`. -/
  baseInits : List (ClassName × List Expr)
  /-- Constructor body command $c$. -/
  body : Cmd

/-- Virtual destructor declaration `virtual ~C() req P ens Q { c }` (Figure 1). -/
@[ext] public structure DtorDecl where
  /-- Precondition $P$. -/
  req : Asn
  /-- Postcondition $Q$. -/
  ens : Asn
  /-- Destructor body command $c$. -/
  body : Cmd

/-- Class declaration `class C : C̄ { field̄ pred̄ ctor dtor meth̄ };` (Figure 1). -/
@[ext] public structure ClassDecl where
  /-- Class name $C$. -/
  name : ClassName
  /-- Direct base classes $\overline{C}$. -/
  bases : List ClassName
  /-- Declared field names $\overline{f}$ (all initialized to `null`). -/
  fields : List FieldName
  /-- Declared abstract predicates $\overline{pred}$. -/
  preds : List PredDecl
  /-- Class constructor. -/
  ctor : CtorDecl
  /-- Virtual destructor. -/
  dtor : DtorDecl
  /-- Declared virtual methods $\overline{meth}$. -/
  methods : List MethodDecl

/-- Complete program `class̄ c` (Figure 1). -/
@[ext] public structure Program where
  /-- Sequence of class declarations. -/
  classes : List ClassDecl
  /-- Main entry command $c$. -/
  main : Cmd

/-! ### Heap Resources and Substitution -/

/-- Heap resources $\alpha ::= \texttt{alloc}(id) \mid \texttt{cted}(o, C) \mid
o \deref f \mapsto v \mid \dyn{o}{C}$ (Section 2 and Appendix A). -/
public inductive Resource where
  /-- Allocation token $\texttt{alloc}(id)$. -/
  | alloc (id : ℕ)
  /-- Fully constructed allocation token $\texttt{cted}(o, C)$. -/
  | cted (o : ObjPtr) (C : ClassName)
  /-- Field points-to resource $o \deref f \mapsto v$. -/
  | field (o : ObjPtr) (f : FieldName) (v : Val)
  /-- Leaf dynamic-type resource $\dyn{o}{C}$. -/
  | dyn (o : ObjPtr) (C : ClassName)
  deriving DecidableEq, Repr

/-- A heap is a finite multiset of resources (supporting $\uplus$ and bag literals
$\lbbar \dots \rbbar$ throughout Section 2 and Appendix A–B). -/
public abbrev Heap := Multiset Resource

/-- Lookup a class declaration by name in a program. -/
@[expose] public def Program.findClass (prog : Program) (C : ClassName) : Option ClassDecl :=
  prog.classes.find? (fun cls => cls.name == C)

/-- Direct base class list `bases(C)` of a class in `prog`. -/
@[expose] public def Program.bases (prog : Program) (C : ClassName) : List ClassName :=
  match prog.findClass C with
  | some cls => cls.bases
  | none => []

/-- Lookup a predicate declaration in a class. -/
@[expose] public def ClassDecl.findPred (cls : ClassDecl) (p : PredName) : Option PredDecl :=
  cls.preds.find? (fun d => d.name == p)

/-- Lookup a method declaration in a class. -/
@[expose] public def ClassDecl.findMethod (cls : ClassDecl) (m : MethodName) : Option MethodDecl :=
  cls.methods.find? (fun d => d.name == m)

/-- Direct inheritance edge `DirectBase prog C B` meaning `B ∈ bases(C)`. -/
@[expose] public def DirectBase (prog : Program) (C B : ClassName) : Prop :=
  ∃ cls ∈ prog.classes, cls.name = C ∧ B ∈ cls.bases

/-- Reflexive-transitive subclass relation `SubClass prog D B` ($D$ derives from $B$). -/
public abbrev SubClass (prog : Program) (D B : ClassName) : Prop :=
  Relation.ReflTransGen (DirectBase prog) D B

/-- Structurally valid object pointers in `prog`: allocation pointers refer to declared classes,
and each subobject step follows a declared direct base edge. -/
public inductive ValidPtr (prog : Program) : ObjPtr → Prop where
  /-- Allocation pointer `(id : C*)` for a declared class `C`. -/
  | alloc {id : ℕ} {C : ClassName} (hC : ∃ cls ∈ prog.classes, cls.name = C) :
      ValidPtr prog (.alloc id C)
  /-- Subobject pointer `o_B` where `B` is a direct base of `o.staticType`. -/
  | sub {o : ObjPtr} {B : ClassName} (ho : ValidPtr prog o)
      (hB : DirectBase prog o.staticType B) :
      ValidPtr prog (.sub o B)

/-- Structurally valid runtime values in `prog`. -/
@[expose] public def ValidVal (prog : Program) : Val → Prop
  | .null => True
  | .obj o => ValidPtr prog o

/-- Variable `x` occurs nowhere (neither free nor bound) in assertion term `e`. -/
@[expose] public def AExpr.noVar (x : VarName) : AExpr → Prop
  | .var y => y ≠ x
  | .lit _ => True
  | .sub e _ => e.noVar x

/-- Variable `x` occurs nowhere (neither free nor bound) in assertion `P`. -/
@[expose] public def Asn.noVar (x : VarName) : Asn → Prop
  | .true | .false => True
  | .eq e₁ e₂ => e₁.noVar x ∧ e₂.noVar x
  | .and P Q | .or P Q | .sep P Q => P.noVar x ∧ Q.noVar x
  | .exists_ y P => y ≠ x ∧ P.noVar x
  | .field e₁ _ e₂ => e₁.noVar x ∧ e₂.noVar x
  | .pred e _ idx args => e.noVar x ∧ idx.noVar x ∧ ∀ a ∈ args, a.noVar x
  | .cted e idx | .dyn e idx => e.noVar x ∧ idx.noVar x

/-- Standing well-formedness conditions on a program (Section 2 and Section 3.7). -/
public structure Program.WellFormed (prog : Program) : Prop where
  /-- Class names are pairwise distinct. -/
  classes_nodup : (prog.classes.map ClassDecl.name).Nodup
  /-- Every listed direct base class is declared in `prog`. -/
  bases_declared :
    ∀ cls ∈ prog.classes, ∀ B ∈ cls.bases, ∃ bcls ∈ prog.classes, bcls.name = B
  /-- Direct base lists contain no duplicates (`bases(C)` is a set). -/
  bases_nodup : ∀ cls ∈ prog.classes, cls.bases.Nodup
  /-- The class inheritance graph is acyclic. -/
  bases_acyclic : ∀ C, ¬ Relation.TransGen (DirectBase prog) C C
  /-- Declared field names within a class are pairwise distinct. -/
  fields_nodup : ∀ cls ∈ prog.classes, cls.fields.Nodup
  /-- Declared predicate names within a class are pairwise distinct. -/
  preds_nodup : ∀ cls ∈ prog.classes, (cls.preds.map PredDecl.name).Nodup
  /-- Declared method names within a class are pairwise distinct. -/
  methods_nodup : ∀ cls ∈ prog.classes, (cls.methods.map MethodDecl.name).Nodup
  /-- Constructor base initializers match the declared direct bases in order. -/
  ctor_inits_match : ∀ cls ∈ prog.classes, cls.ctor.baseInits.map Prod.fst = cls.bases
  /-- Every derived class overrides all methods declared in its direct bases (Section 3.7). -/
  overrides_all_base_methods :
    ∀ cls ∈ prog.classes, ∀ B ∈ cls.bases, ∀ bcls ∈ prog.classes, bcls.name = B →
      ∀ bm ∈ bcls.methods,
        ∃ m ∈ cls.methods, m.name = bm.name ∧ m.params.length = bm.params.length
  /-- Constructor parameter names are distinct and disjoint from `this`. -/
  ctor_params_nodup : ∀ cls ∈ prog.classes, cls.ctor.params.Nodup ∧ varThis ∉ cls.ctor.params
  /-- Constructor postconditions do not mention the expression-result meta-variable `result`. -/
  ctor_ens_no_result : ∀ cls ∈ prog.classes, cls.ctor.ens.noVar varResult
  /-- Method parameter names are distinct and disjoint from `this` and `theta`. -/
  method_params_nodup : ∀ cls ∈ prog.classes, ∀ m ∈ cls.methods,
    m.params.Nodup ∧ varThis ∉ m.params ∧ varTheta ∉ m.params
  /-- Predicate parameter names are distinct and disjoint from `this`. -/
  pred_params_nodup : ∀ cls ∈ prog.classes, ∀ p ∈ cls.preds,
    p.params.Nodup ∧ varThis ∉ p.params

/-- Simultaneous substitution environment lookup helper on a `List (VarName × α)`. -/
@[expose] public def envOfList {α : Type*} : List (VarName × α) → VarName → Option α
  | [], _ => none
  | (x, v) :: rest, y => if y = x then some v else envOfList rest y

/-- Remove a bound variable from a substitution environment. -/
@[expose] public def envRemove {α : Type*} (σ : VarName → Option α) (x : VarName) :
    VarName → Option α :=
  fun y => if y = x then none else σ y

/-- Simultaneous substitution on assertion terms `AExpr`. -/
@[expose] public def AExpr.substEnv (σ : VarName → Option AVal) : AExpr → AExpr
  | .var x => match σ x with | some ν => .lit ν | none => .var x
  | .lit ν => .lit ν
  | .sub e C => .sub (e.substEnv σ) C

/-- Single-variable substitution on assertion terms. -/
@[expose] public def AExpr.subst (x : VarName) (ν : AVal) (e : AExpr) : AExpr :=
  e.substEnv (fun y => if y = x then some ν else none)

/-- Simultaneous capture-free substitution on assertions `Asn`. -/
@[expose] public def Asn.substEnv (σ : VarName → Option AVal) : Asn → Asn
  | .true => .true
  | .false => .false
  | .eq e₁ e₂ => .eq (e₁.substEnv σ) (e₂.substEnv σ)
  | .and P Q => .and (P.substEnv σ) (Q.substEnv σ)
  | .or P Q => .or (P.substEnv σ) (Q.substEnv σ)
  | .sep P Q => .sep (P.substEnv σ) (Q.substEnv σ)
  | .exists_ x P => .exists_ x (P.substEnv (envRemove σ x))
  | .field e₁ f e₂ => .field (e₁.substEnv σ) f (e₂.substEnv σ)
  | .pred e p idx args =>
      .pred (e.substEnv σ) p (idx.substEnv σ) (args.map (AExpr.substEnv σ))
  | .cted e idx => .cted (e.substEnv σ) (idx.substEnv σ)
  | .dyn e idx => .dyn (e.substEnv σ) (idx.substEnv σ)

/-- Single-variable substitution `P[ν/x]` on assertions. -/
@[expose] public def Asn.subst (x : VarName) (ν : AVal) (P : Asn) : Asn :=
  P.substEnv (fun y => if y = x then some ν else none)

/-- Simultaneous substitution on expressions `Expr`. -/
@[expose] public def Expr.substEnv (σ : VarName → Option Val) : Expr → Expr
  | .val v => .val v
  | .var x => match σ x with | some v => .val v | none => .var x
  | .field e f => .field (e.substEnv σ) f
  | .new C args => .new C (args.map (Expr.substEnv σ))
  | .upcast C e => .upcast C (e.substEnv σ)

/-- Single-variable substitution `e[v/x]` on expressions. -/
@[expose] public def Expr.subst (x : VarName) (v : Val) (e : Expr) : Expr :=
  e.substEnv (fun y => if y = x then some v else none)

/-- Simultaneous capture-free substitution on commands `Cmd`. -/
@[expose] public def Cmd.substEnv (σ : VarName → Option Val) : Cmd → Cmd
  | .letIn x e c => .letIn x (e.substEnv σ) (c.substEnv (envRemove σ x))
  | .delete e => .delete (e.substEnv σ)
  | .update e₁ f e₂ => .update (e₁.substEnv σ) f (e₂.substEnv σ)
  | .staticCall e C m args => .staticCall (e.substEnv σ) C m (args.map (Expr.substEnv σ))
  | .dynamicCall e m args => .dynamicCall (e.substEnv σ) m (args.map (Expr.substEnv σ))
  | .seq c₁ c₂ => .seq (c₁.substEnv σ) (c₂.substEnv σ)
  | .skip => .skip

/-- Single-variable substitution `c[v/x]` on commands. -/
@[expose] public def Cmd.subst (x : VarName) (v : Val) (c : Cmd) : Cmd :=
  c.substEnv (fun y => if y = x then some v else none)

/-- Substitution `[o/this, v̄/x̄]` on commands. -/
@[expose] public def Cmd.substThisArgs (o : ObjPtr) (xs : List VarName) (vs : List Val)
    (c : Cmd) : Cmd :=
  c.substEnv (envOfList ((varThis, Val.obj o) :: xs.zip vs))

/-- Substitution `[o/this, v̄/x̄]` on expressions. -/
@[expose] public def Expr.substThisArgs (o : ObjPtr) (xs : List VarName) (vs : List Val)
    (e : Expr) : Expr :=
  e.substEnv (envOfList ((varThis, Val.obj o) :: xs.zip vs))

/-- Substitution `[o/this]` on commands. -/
@[expose] public def Cmd.substThis (o : ObjPtr) (c : Cmd) : Cmd :=
  c.subst varThis (.obj o)

/-- Substitution `[v̄/x̄]` on assertions. -/
@[expose] public def Asn.substArgs (xs : List VarName) (vs : List Val) (P : Asn) : Asn :=
  P.substEnv (envOfList (xs.zip (vs.map AVal.val)))

/-- Substitution `[o/this, ν̄/x̄]` on assertions (used in `APredDef`). -/
@[expose] public def Asn.substThisAArgs (o : ObjPtr) (xs : List VarName) (νs : List AVal)
    (P : Asn) : Asn :=
  P.substEnv (envOfList ((varThis, AVal.val (.obj o)) :: xs.zip νs))

/-- Substitution `[o/this, v̄/x̄]` on assertions (used in constructors). -/
@[expose] public def Asn.substThisArgs (o : ObjPtr) (xs : List VarName) (vs : List Val)
    (P : Asn) : Asn :=
  P.substEnv (envOfList ((varThis, AVal.val (.obj o)) :: xs.zip (vs.map AVal.val)))

/-- Substitution `[o/this, C/θ, v̄/x̄]` on assertions (used in methods). -/
@[expose] public def Asn.substMethod (o : ObjPtr) (C : ClassName) (xs : List VarName)
    (vs : List Val) (P : Asn) : Asn :=
  P.substEnv (envOfList ((varThis, AVal.val (.obj o)) :: (varTheta, AVal.cls C) ::
    xs.zip (vs.map AVal.val)))

/-- Substitution `[o/this, C/θ]` on assertions (used in destructors). -/
@[expose] public def Asn.substDtor (o : ObjPtr) (C : ClassName) (P : Asn) : Asn :=
  P.substEnv (envOfList [(varThis, AVal.val (.obj o)), (varTheta, AVal.cls C)])

/-- Auxiliary substitution helper for `Asn.substNewPost` on assertion terms. -/
@[expose] public def substNewPostAExpr (τ : VarName → Option AVal) (subThis : Bool) :
    AExpr → AExpr
  | .var x =>
      if subThis ∧ x = varThis then .var varResult
      else match τ x with | some ν => .lit ν | none => .var x
  | .lit ν => .lit ν
  | .sub e C => .sub (substNewPostAExpr τ subThis e) C

/-- Auxiliary substitution helper for `Asn.substNewPost` on assertions. -/
@[expose] public def substNewPostAsn (τ : VarName → Option AVal) (subThis : Bool) : Asn → Asn
  | .true => .true
  | .false => .false
  | .eq e₁ e₂ => .eq (substNewPostAExpr τ subThis e₁) (substNewPostAExpr τ subThis e₂)
  | .and P₁ P₂ => .and (substNewPostAsn τ subThis P₁) (substNewPostAsn τ subThis P₂)
  | .or P₁ P₂ => .or (substNewPostAsn τ subThis P₁) (substNewPostAsn τ subThis P₂)
  | .sep P₁ P₂ => .sep (substNewPostAsn τ subThis P₁) (substNewPostAsn τ subThis P₂)
  | .exists_ x Q =>
      .exists_ x (substNewPostAsn (envRemove τ x) (subThis && (x != varThis)) Q)
  | .field e₁ f e₂ => .field (substNewPostAExpr τ subThis e₁) f (substNewPostAExpr τ subThis e₂)
  | .pred e p idx args =>
      .pred (substNewPostAExpr τ subThis e) p (substNewPostAExpr τ subThis idx)
        (args.map (substNewPostAExpr τ subThis))
  | .cted e idx => .cted (substNewPostAExpr τ subThis e) (substNewPostAExpr τ subThis idx)
  | .dyn e idx => .dyn (substNewPostAExpr τ subThis e) (substNewPostAExpr τ subThis idx)

/-- Substitution `[v̄/x̄, result/this]` on assertions (used in `HNew`), replacing `this` by the
variable `result` after substituting formal arguments `v̄/x̄`. -/
@[expose] public def Asn.substNewPost (xs : List VarName) (vs : List Val) (P : Asn) : Asn :=
  substNewPostAsn (envOfList (xs.zip (vs.map AVal.val))) Bool.true P

/-- Closed evaluation of an assertion term `AExpr`. -/
@[expose] public def evalAExpr : AExpr → Option AVal
  | .var _ => none
  | .lit ν => some ν
  | .sub e C =>
      match evalAExpr e with
      | some (.val (.obj o)) => some (.val (.obj (.sub o C)))
      | _ => none

/-- Separating conjunction of a list of assertions (empty list yields `Asn.true`). -/
@[expose] public def sepList : List Asn → Asn
  | [] => .true
  | [P] => P
  | P :: Ps => .sep P (sepList Ps)

/-- Field-initialization resources $\lbbar \overline{o \deref f \mapsto v} \rbbar$. -/
@[expose] public def fieldRes (o : ObjPtr) (fs : List FieldName) (vs : List Val) : Heap :=
  ((fs.zip vs).map fun p => Resource.field o p.1 p.2 : List Resource)

/-- Null-initialized field resources $\lbbar \overline{o \deref f \mapsto \texttt{null}} \rbbar$. -/
@[expose] public def fieldNullRes (o : ObjPtr) (fs : List FieldName) : Heap :=
  (fs.map fun f => Resource.field o f .null : List Resource)

/-- Null-initialized field assertions $\overline{o \deref f \mapsto \texttt{null}}$. -/
@[expose] public def fieldNullAsn (o : ObjPtr) (fs : List FieldName) : Asn :=
  sepList (fs.map fun f => .field (.lit (.val (.obj o))) f (.lit (.val .null)))

/-- Existential field assertions $\overline{o \deref f \mapsto \_}$ (using a fresh variable name
per field via `∃ "_w". o -> f |-> "_w"`). -/
@[expose] public def fieldAnyAsn (o : ObjPtr) (fs : List FieldName) : Asn :=
  sepList (fs.map fun f =>
    .exists_ "_w" (.field (.lit (.val (.obj o))) f (.var "_w")))

/-! ### Fuel-Bounded Definition and Properties of `dtype(o, C)` -/

/-- Fuel-bounded computation of the leaf dynamic-type resource set `dtype(o, C)`. -/
@[expose] public def dtypeSetAux (prog : Program) : ℕ → ObjPtr → ClassName → Finset Resource
  | 0, o, C => {Resource.dyn o C}
  | n + 1, o, C =>
      match prog.bases o.staticType with
      | [] => {Resource.dyn o C}
      | bs => bs.foldr (fun B acc => dtypeSetAux prog n (.sub o B) C ∪ acc) ∅

/-- Finite set of leaf dynamic-type resources `dtype(o, C)` (Section 2). -/
@[expose] public def dtypeSet (prog : Program) (o : ObjPtr) (C : ClassName) : Finset Resource :=
  dtypeSetAux prog prog.classes.length o C

/-- Multiset view of `dtype(o, C)` (with multiplicity 1 per leaf resource). -/
@[expose] public def dtype (prog : Program) (o : ObjPtr) (C : ClassName) : Heap :=
  (dtypeSet prog o C).val

/-! ### Public Equation and Characterization API -/

/-- String literal value of `varThis`. -/
theorem varThis_eq : varThis = "this" := rfl

/-- String literal value of `varResult`. -/
theorem varResult_eq : varResult = "result" := rfl

/-- String literal value of `varTheta`. -/
theorem varTheta_eq : varTheta = "theta" := rfl

/-- Static type of an allocation pointer. -/
@[simp] theorem ObjPtr.staticType_alloc (id : ℕ) (C : ClassName) :
    (ObjPtr.alloc id C).staticType = C := rfl

/-- Static type of a base subobject pointer. -/
@[simp] theorem ObjPtr.staticType_sub (o : ObjPtr) (C : ClassName) :
    (ObjPtr.sub o C).staticType = C := rfl

/-- Depth of an allocation pointer. -/
@[simp] theorem ObjPtr.depth_alloc (id : ℕ) (C : ClassName) :
    (ObjPtr.alloc id C).depth = 0 := by simp [ObjPtr.depth]

/-- Depth of a base subobject pointer. -/
@[simp] theorem ObjPtr.depth_sub (o : ObjPtr) (C : ClassName) :
    (ObjPtr.sub o C).depth = o.depth + 1 := by simp [ObjPtr.depth]

/-- Plugging into the hole expression context. -/
@[simp] theorem ExprCtx.plug_hole (e : Expr) : ExprCtx.hole.plug e = e := rfl

/-- Plugging into a field-lookup expression context. -/
@[simp] theorem ExprCtx.plug_field (K : ExprCtx) (f : FieldName) (e : Expr) :
    (ExprCtx.field K f).plug e = .field (K.plug e) f := rfl

/-- Plugging into an allocation-argument expression context. -/
@[simp] theorem ExprCtx.plug_new (C : ClassName) (vs : List Val) (K : ExprCtx)
    (es : List Expr) (e : Expr) :
    (ExprCtx.new C vs K es).plug e = .new C (vs.map .val ++ K.plug e :: es) := rfl

/-- Plugging into an upcast expression context. -/
@[simp] theorem ExprCtx.plug_upcast (C : ClassName) (K : ExprCtx) (e : Expr) :
    (ExprCtx.upcast C K).plug e = .upcast C (K.plug e) := rfl

/-- Plugging into a delete command context. -/
@[simp] theorem CmdCtx.plug_delete (K : ExprCtx) (e : Expr) :
    (CmdCtx.delete K).plug e = .delete (K.plug e) := rfl

/-- Plugging into a left-hand field-update command context. -/
@[simp] theorem CmdCtx.plug_updateL (K : ExprCtx) (f : FieldName) (e₂ e : Expr) :
    (CmdCtx.updateL K f e₂).plug e = .update (K.plug e) f e₂ := rfl

/-- Plugging into a right-hand field-update command context. -/
@[simp] theorem CmdCtx.plug_updateR (o : ObjPtr) (f : FieldName) (K : ExprCtx) (e : Expr) :
    (CmdCtx.updateR o f K).plug e = .update (.val (.obj o)) f (K.plug e) := rfl

/-- Plugging into a static-call receiver command context. -/
@[simp] theorem CmdCtx.plug_staticRecv (K : ExprCtx) (C : ClassName) (m : MethodName)
    (es : List Expr) (e : Expr) :
    (CmdCtx.staticRecv K C m es).plug e = .staticCall (K.plug e) C m es := rfl

/-- Plugging into a static-call argument command context. -/
@[simp] theorem CmdCtx.plug_staticArg (o : ObjPtr) (C : ClassName) (m : MethodName)
    (vs : List Val) (K : ExprCtx) (es : List Expr) (e : Expr) :
    (CmdCtx.staticArg o C m vs K es).plug e =
      .staticCall (.val (.obj o)) C m (vs.map .val ++ K.plug e :: es) := rfl

/-- Plugging into a dynamic-call receiver command context. -/
@[simp] theorem CmdCtx.plug_dynamicRecv (K : ExprCtx) (m : MethodName) (es : List Expr)
    (e : Expr) :
    (CmdCtx.dynamicRecv K m es).plug e = .dynamicCall (K.plug e) m es := rfl

/-- Plugging into a dynamic-call argument command context. -/
@[simp] theorem CmdCtx.plug_dynamicArg (o : ObjPtr) (m : MethodName)
    (vs : List Val) (K : ExprCtx) (es : List Expr) (e : Expr) :
    (CmdCtx.dynamicArg o m vs K es).plug e =
      .dynamicCall (.val (.obj o)) m (vs.map .val ++ K.plug e :: es) := rfl

/-- Characterization of `Program.findClass` via `List.find?`. -/
theorem Program.findClass_eq (prog : Program) (C : ClassName) :
    prog.findClass C = prog.classes.find? (fun cls => cls.name == C) := rfl

/-- Characterization of `Program.bases` via `Program.findClass`. -/
theorem Program.bases_eq (prog : Program) (C : ClassName) :
    prog.bases C = match prog.findClass C with | some cls => cls.bases | none => [] := rfl

/-- Characterization of `ClassDecl.findPred` via `List.find?`. -/
theorem ClassDecl.findPred_eq (cls : ClassDecl) (p : PredName) :
    cls.findPred p = cls.preds.find? (fun d => d.name == p) := rfl

/-- Characterization of `ClassDecl.findMethod` via `List.find?`. -/
theorem ClassDecl.findMethod_eq (cls : ClassDecl) (m : MethodName) :
    cls.findMethod m = cls.methods.find? (fun d => d.name == m) := rfl

/-- Characterization of `DirectBase`. -/
theorem directBase_iff (prog : Program) (C B : ClassName) :
    DirectBase prog C B ↔ ∃ cls ∈ prog.classes, cls.name = C ∧ B ∈ cls.bases := Iff.rfl

/-- `null` is always a valid runtime value. -/
@[simp] theorem validVal_null (prog : Program) : ValidVal prog .null ↔ True := Iff.rfl

/-- An object value is valid iff its pointer is valid. -/
@[simp] theorem validVal_obj (prog : Program) (o : ObjPtr) :
    ValidVal prog (.obj o) ↔ ValidPtr prog o := Iff.rfl

/-- Variable non-occurrence in a variable term. -/
theorem AExpr.noVar_var (x y : VarName) : (AExpr.var y).noVar x ↔ y ≠ x := Iff.rfl

/-- Variable non-occurrence in a literal term. -/
theorem AExpr.noVar_lit (x : VarName) (ν : AVal) : (AExpr.lit ν).noVar x ↔ True := Iff.rfl

/-- Variable non-occurrence in a subobject projection term. -/
theorem AExpr.noVar_sub (x : VarName) (e : AExpr) (C : ClassName) :
    (AExpr.sub e C).noVar x ↔ e.noVar x := Iff.rfl

/-- Variable non-occurrence in `Asn.true`. -/
theorem Asn.noVar_true (x : VarName) : Asn.true.noVar x ↔ True := Iff.rfl

/-- Variable non-occurrence in `Asn.false`. -/
theorem Asn.noVar_false (x : VarName) : Asn.false.noVar x ↔ True := Iff.rfl

/-- Variable non-occurrence in `Asn.eq`. -/
theorem Asn.noVar_eq (x : VarName) (e₁ e₂ : AExpr) :
    (Asn.eq e₁ e₂).noVar x ↔ e₁.noVar x ∧ e₂.noVar x := Iff.rfl

/-- Variable non-occurrence in `Asn.and`. -/
theorem Asn.noVar_and (x : VarName) (P Q : Asn) :
    (Asn.and P Q).noVar x ↔ P.noVar x ∧ Q.noVar x := Iff.rfl

/-- Variable non-occurrence in `Asn.or`. -/
theorem Asn.noVar_or (x : VarName) (P Q : Asn) :
    (Asn.or P Q).noVar x ↔ P.noVar x ∧ Q.noVar x := Iff.rfl

/-- Variable non-occurrence in `Asn.sep`. -/
theorem Asn.noVar_sep (x : VarName) (P Q : Asn) :
    (Asn.sep P Q).noVar x ↔ P.noVar x ∧ Q.noVar x := Iff.rfl

/-- Variable non-occurrence in `Asn.exists_`. -/
theorem Asn.noVar_exists (x y : VarName) (P : Asn) :
    (Asn.exists_ y P).noVar x ↔ y ≠ x ∧ P.noVar x := Iff.rfl

/-- Variable non-occurrence in `Asn.field`. -/
theorem Asn.noVar_field (x : VarName) (e₁ : AExpr) (f : FieldName) (e₂ : AExpr) :
    (Asn.field e₁ f e₂).noVar x ↔ e₁.noVar x ∧ e₂.noVar x := Iff.rfl

/-- Variable non-occurrence in `Asn.pred`. -/
theorem Asn.noVar_pred (x : VarName) (e : AExpr) (p : PredName) (idx : AExpr)
    (args : List AExpr) :
    (Asn.pred e p idx args).noVar x ↔ e.noVar x ∧ idx.noVar x ∧ ∀ a ∈ args, a.noVar x := Iff.rfl

/-- Variable non-occurrence in `Asn.cted`. -/
theorem Asn.noVar_cted (x : VarName) (e idx : AExpr) :
    (Asn.cted e idx).noVar x ↔ e.noVar x ∧ idx.noVar x := Iff.rfl

/-- Variable non-occurrence in `Asn.dyn`. -/
theorem Asn.noVar_dyn (x : VarName) (e idx : AExpr) :
    (Asn.dyn e idx).noVar x ↔ e.noVar x ∧ idx.noVar x := Iff.rfl

/-- Empty substitution environment lookup. -/
@[simp] theorem envOfList_nil {α : Type*} (y : VarName) :
    envOfList ([] : List (VarName × α)) y = none := rfl

/-- Cons substitution environment lookup. -/
@[simp] theorem envOfList_cons {α : Type*} (x : VarName) (v : α)
    (rest : List (VarName × α)) (y : VarName) :
    envOfList ((x, v) :: rest) y = if y = x then some v else envOfList rest y := rfl

/-- Evaluation of `envRemove`. -/
theorem envRemove_apply {α : Type*} (σ : VarName → Option α) (x y : VarName) :
    envRemove σ x y = if y = x then none else σ y := rfl

/-- `envRemove` removes the bound variable `x`. -/
@[simp] theorem envRemove_self {α : Type*} (σ : VarName → Option α) (x : VarName) :
    envRemove σ x x = none := by simp [envRemove]

/-- `envRemove` preserves variables distinct from `x`. -/
@[simp] theorem envRemove_ne {α : Type*} (σ : VarName → Option α) {x y : VarName}
    (h : y ≠ x) : envRemove σ x y = σ y := by simp [envRemove, h]

/-- Simultaneous substitution on a variable `AExpr`. -/
@[simp] theorem AExpr.substEnv_var (σ : VarName → Option AVal) (x : VarName) :
    (AExpr.var x).substEnv σ = match σ x with | some ν => .lit ν | none => .var x := rfl

/-- Simultaneous substitution on a literal `AExpr`. -/
@[simp] theorem AExpr.substEnv_lit (σ : VarName → Option AVal) (ν : AVal) :
    (AExpr.lit ν).substEnv σ = .lit ν := rfl

/-- Simultaneous substitution on a subobject `AExpr`. -/
@[simp] theorem AExpr.substEnv_sub (σ : VarName → Option AVal) (e : AExpr) (C : ClassName) :
    (AExpr.sub e C).substEnv σ = .sub (e.substEnv σ) C := rfl

/-- Characterization of single-variable `AExpr.subst` via `AExpr.substEnv`. -/
theorem AExpr.subst_eq_substEnv (x : VarName) (ν : AVal) (e : AExpr) :
    e.subst x ν = e.substEnv (fun y => if y = x then some ν else none) := rfl

/-- Single-variable substitution on a literal `AExpr`. -/
@[simp] theorem AExpr.subst_lit (x : VarName) (ν ν' : AVal) :
    (AExpr.lit ν').subst x ν = .lit ν' := rfl

/-- Single-variable substitution on a subobject `AExpr`. -/
@[simp] theorem AExpr.subst_sub (x : VarName) (ν : AVal) (e : AExpr) (C : ClassName) :
    (AExpr.sub e C).subst x ν = .sub (e.subst x ν) C := rfl

/-- Simultaneous substitution on `Asn.true`. -/
@[simp] theorem Asn.substEnv_true (σ : VarName → Option AVal) :
    Asn.true.substEnv σ = .true := rfl

/-- Simultaneous substitution on `Asn.false`. -/
@[simp] theorem Asn.substEnv_false (σ : VarName → Option AVal) :
    Asn.false.substEnv σ = .false := rfl

/-- Simultaneous substitution on `Asn.eq`. -/
@[simp] theorem Asn.substEnv_eq (σ : VarName → Option AVal) (e₁ e₂ : AExpr) :
    (Asn.eq e₁ e₂).substEnv σ = .eq (e₁.substEnv σ) (e₂.substEnv σ) := rfl

/-- Simultaneous substitution on `Asn.and`. -/
@[simp] theorem Asn.substEnv_and (σ : VarName → Option AVal) (P Q : Asn) :
    (Asn.and P Q).substEnv σ = .and (P.substEnv σ) (Q.substEnv σ) := rfl

/-- Simultaneous substitution on `Asn.or`. -/
@[simp] theorem Asn.substEnv_or (σ : VarName → Option AVal) (P Q : Asn) :
    (Asn.or P Q).substEnv σ = .or (P.substEnv σ) (Q.substEnv σ) := rfl

/-- Simultaneous substitution on `Asn.sep`. -/
@[simp] theorem Asn.substEnv_sep (σ : VarName → Option AVal) (P Q : Asn) :
    (Asn.sep P Q).substEnv σ = .sep (P.substEnv σ) (Q.substEnv σ) := rfl

/-- Simultaneous substitution on `Asn.exists_`. -/
@[simp] theorem Asn.substEnv_exists (σ : VarName → Option AVal) (x : VarName) (P : Asn) :
    (Asn.exists_ x P).substEnv σ = .exists_ x (P.substEnv (envRemove σ x)) := rfl

/-- Simultaneous substitution on `Asn.field`. -/
@[simp] theorem Asn.substEnv_field (σ : VarName → Option AVal) (e₁ : AExpr)
    (f : FieldName) (e₂ : AExpr) :
    (Asn.field e₁ f e₂).substEnv σ = .field (e₁.substEnv σ) f (e₂.substEnv σ) := rfl

/-- Simultaneous substitution on `Asn.pred`. -/
@[simp] theorem Asn.substEnv_pred (σ : VarName → Option AVal) (e : AExpr)
    (p : PredName) (idx : AExpr) (args : List AExpr) :
    (Asn.pred e p idx args).substEnv σ =
      .pred (e.substEnv σ) p (idx.substEnv σ) (args.map (AExpr.substEnv σ)) := rfl

/-- Simultaneous substitution on `Asn.cted`. -/
@[simp] theorem Asn.substEnv_cted (σ : VarName → Option AVal) (e idx : AExpr) :
    (Asn.cted e idx).substEnv σ = .cted (e.substEnv σ) (idx.substEnv σ) := rfl

/-- Simultaneous substitution on `Asn.dyn`. -/
@[simp] theorem Asn.substEnv_dyn (σ : VarName → Option AVal) (e idx : AExpr) :
    (Asn.dyn e idx).substEnv σ = .dyn (e.substEnv σ) (idx.substEnv σ) := rfl

/-- Characterization of single-variable `Asn.subst` via `Asn.substEnv`. -/
theorem Asn.subst_eq_substEnv (x : VarName) (ν : AVal) (P : Asn) :
    P.subst x ν = P.substEnv (fun y => if y = x then some ν else none) := rfl

/-- Single-variable substitution on `Asn.true`. -/
@[simp] theorem Asn.subst_true (x : VarName) (ν : AVal) : Asn.true.subst x ν = .true := rfl

/-- Single-variable substitution on `Asn.false`. -/
@[simp] theorem Asn.subst_false (x : VarName) (ν : AVal) : Asn.false.subst x ν = .false := rfl

/-- Single-variable substitution on `Asn.eq`. -/
@[simp] theorem Asn.subst_eq (x : VarName) (ν : AVal) (e₁ e₂ : AExpr) :
    (Asn.eq e₁ e₂).subst x ν = .eq (e₁.subst x ν) (e₂.subst x ν) := rfl

/-- Single-variable substitution on `Asn.and`. -/
@[simp] theorem Asn.subst_and (x : VarName) (ν : AVal) (P Q : Asn) :
    (Asn.and P Q).subst x ν = .and (P.subst x ν) (Q.subst x ν) := rfl

/-- Single-variable substitution on `Asn.or`. -/
@[simp] theorem Asn.subst_or (x : VarName) (ν : AVal) (P Q : Asn) :
    (Asn.or P Q).subst x ν = .or (P.subst x ν) (Q.subst x ν) := rfl

/-- Single-variable substitution on `Asn.sep`. -/
@[simp] theorem Asn.subst_sep (x : VarName) (ν : AVal) (P Q : Asn) :
    (Asn.sep P Q).subst x ν = .sep (P.subst x ν) (Q.subst x ν) := rfl

/-- Single-variable substitution on `Asn.field`. -/
@[simp] theorem Asn.subst_field (x : VarName) (ν : AVal) (e₁ : AExpr)
    (f : FieldName) (e₂ : AExpr) :
    (Asn.field e₁ f e₂).subst x ν = .field (e₁.subst x ν) f (e₂.subst x ν) := rfl

/-- Single-variable substitution on `Asn.pred`. -/
@[simp] theorem Asn.subst_pred (x : VarName) (ν : AVal) (e : AExpr)
    (p : PredName) (idx : AExpr) (args : List AExpr) :
    (Asn.pred e p idx args).subst x ν =
      .pred (e.subst x ν) p (idx.subst x ν) (args.map (AExpr.subst x ν)) := rfl

/-- Single-variable substitution on `Asn.cted`. -/
@[simp] theorem Asn.subst_cted (x : VarName) (ν : AVal) (e idx : AExpr) :
    (Asn.cted e idx).subst x ν = .cted (e.subst x ν) (idx.subst x ν) := rfl

/-- Single-variable substitution on `Asn.dyn`. -/
@[simp] theorem Asn.subst_dyn (x : VarName) (ν : AVal) (e idx : AExpr) :
    (Asn.dyn e idx).subst x ν = .dyn (e.subst x ν) (idx.subst x ν) := rfl

/-- Simultaneous substitution on a value `Expr`. -/
@[simp] theorem Expr.substEnv_val (σ : VarName → Option Val) (v : Val) :
    (Expr.val v).substEnv σ = .val v := by rw [Expr.substEnv]

/-- Simultaneous substitution on a variable `Expr`. -/
@[simp] theorem Expr.substEnv_var (σ : VarName → Option Val) (x : VarName) :
    (Expr.var x).substEnv σ = match σ x with | some v => .val v | none => .var x := by
  rw [Expr.substEnv]

/-- Simultaneous substitution on a field-lookup `Expr`. -/
@[simp] theorem Expr.substEnv_field (σ : VarName → Option Val) (e : Expr) (f : FieldName) :
    (Expr.field e f).substEnv σ = .field (e.substEnv σ) f := by rw [Expr.substEnv]

/-- Simultaneous substitution on an allocation `Expr`. -/
@[simp] theorem Expr.substEnv_new (σ : VarName → Option Val) (C : ClassName)
    (args : List Expr) :
    (Expr.new C args).substEnv σ = .new C (args.map (Expr.substEnv σ)) := by rw [Expr.substEnv]

/-- Simultaneous substitution on an upcast `Expr`. -/
@[simp] theorem Expr.substEnv_upcast (σ : VarName → Option Val) (C : ClassName) (e : Expr) :
    (Expr.upcast C e).substEnv σ = .upcast C (e.substEnv σ) := by rw [Expr.substEnv]

/-- Characterization of single-variable `Expr.subst` via `Expr.substEnv`. -/
theorem Expr.subst_eq_substEnv (x : VarName) (v : Val) (e : Expr) :
    e.subst x v = e.substEnv (fun y => if y = x then some v else none) := rfl

/-- Characterization of `Expr.substThisArgs` via `Expr.substEnv`. -/
theorem Expr.substThisArgs_eq_substEnv (o : ObjPtr) (xs : List VarName) (vs : List Val)
    (e : Expr) :
    e.substThisArgs o xs vs = e.substEnv (envOfList ((varThis, Val.obj o) :: xs.zip vs)) := rfl

/-- Simultaneous substitution on `Cmd.letIn`. -/
@[simp] theorem Cmd.substEnv_letIn (σ : VarName → Option Val) (x : VarName)
    (e : Expr) (c : Cmd) :
    (Cmd.letIn x e c).substEnv σ = .letIn x (e.substEnv σ) (c.substEnv (envRemove σ x)) := rfl

/-- Simultaneous substitution on `Cmd.delete`. -/
@[simp] theorem Cmd.substEnv_delete (σ : VarName → Option Val) (e : Expr) :
    (Cmd.delete e).substEnv σ = .delete (e.substEnv σ) := rfl

/-- Simultaneous substitution on `Cmd.update`. -/
@[simp] theorem Cmd.substEnv_update (σ : VarName → Option Val) (e₁ : Expr)
    (f : FieldName) (e₂ : Expr) :
    (Cmd.update e₁ f e₂).substEnv σ = .update (e₁.substEnv σ) f (e₂.substEnv σ) := rfl

/-- Simultaneous substitution on `Cmd.staticCall`. -/
@[simp] theorem Cmd.substEnv_staticCall (σ : VarName → Option Val) (e : Expr)
    (C : ClassName) (m : MethodName) (args : List Expr) :
    (Cmd.staticCall e C m args).substEnv σ =
      .staticCall (e.substEnv σ) C m (args.map (Expr.substEnv σ)) := rfl

/-- Simultaneous substitution on `Cmd.dynamicCall`. -/
@[simp] theorem Cmd.substEnv_dynamicCall (σ : VarName → Option Val) (e : Expr)
    (m : MethodName) (args : List Expr) :
    (Cmd.dynamicCall e m args).substEnv σ =
      .dynamicCall (e.substEnv σ) m (args.map (Expr.substEnv σ)) := rfl

/-- Simultaneous substitution on `Cmd.seq`. -/
@[simp] theorem Cmd.substEnv_seq (σ : VarName → Option Val) (c₁ c₂ : Cmd) :
    (Cmd.seq c₁ c₂).substEnv σ = .seq (c₁.substEnv σ) (c₂.substEnv σ) := rfl

/-- Simultaneous substitution on `Cmd.skip`. -/
@[simp] theorem Cmd.substEnv_skip (σ : VarName → Option Val) :
    Cmd.skip.substEnv σ = .skip := rfl

/-- Characterization of single-variable `Cmd.subst` via `Cmd.substEnv`. -/
theorem Cmd.subst_eq_substEnv (x : VarName) (v : Val) (c : Cmd) :
    c.subst x v = c.substEnv (fun y => if y = x then some v else none) := rfl

/-- Characterization of `Cmd.substThisArgs` via `Cmd.substEnv`. -/
theorem Cmd.substThisArgs_eq_substEnv (o : ObjPtr) (xs : List VarName) (vs : List Val)
    (c : Cmd) :
    c.substThisArgs o xs vs = c.substEnv (envOfList ((varThis, Val.obj o) :: xs.zip vs)) := rfl

/-- Characterization of `Cmd.substThis` via `Cmd.subst`. -/
theorem Cmd.substThis_eq_subst (o : ObjPtr) (c : Cmd) :
    c.substThis o = c.subst varThis (.obj o) := rfl

/-- Characterization of `Asn.substArgs` via `Asn.substEnv`. -/
theorem Asn.substArgs_eq_substEnv (xs : List VarName) (vs : List Val) (P : Asn) :
    P.substArgs xs vs = P.substEnv (envOfList (xs.zip (vs.map AVal.val))) := rfl

/-- Characterization of `Asn.substThisAArgs` via `Asn.substEnv`. -/
theorem Asn.substThisAArgs_eq_substEnv (o : ObjPtr) (xs : List VarName) (νs : List AVal)
    (P : Asn) :
    P.substThisAArgs o xs νs = P.substEnv (envOfList ((varThis, AVal.val (.obj o)) :: xs.zip νs)) :=
  rfl

/-- Characterization of `Asn.substThisArgs` via `Asn.substEnv`. -/
theorem Asn.substThisArgs_eq_substEnv (o : ObjPtr) (xs : List VarName) (vs : List Val)
    (P : Asn) :
    P.substThisArgs o xs vs =
      P.substEnv (envOfList ((varThis, AVal.val (.obj o)) :: xs.zip (vs.map AVal.val))) := rfl

/-- Characterization of `Asn.substMethod` via `Asn.substEnv`. -/
theorem Asn.substMethod_eq_substEnv (o : ObjPtr) (C : ClassName) (xs : List VarName)
    (vs : List Val) (P : Asn) :
    P.substMethod o C xs vs =
      P.substEnv (envOfList ((varThis, AVal.val (.obj o)) :: (varTheta, AVal.cls C) ::
        xs.zip (vs.map AVal.val))) := rfl

/-- Characterization of `Asn.substDtor` via `Asn.substEnv`. -/
theorem Asn.substDtor_eq_substEnv (o : ObjPtr) (C : ClassName) (P : Asn) :
    P.substDtor o C =
      P.substEnv (envOfList [(varThis, AVal.val (.obj o)), (varTheta, AVal.cls C)]) := rfl

/-- `substNewPostAExpr` on a variable. -/
@[simp] theorem substNewPostAExpr_var (τ : VarName → Option AVal) (subThis : Bool) (x : VarName) :
    substNewPostAExpr τ subThis (.var x) =
      if subThis ∧ x = varThis then .var varResult
      else match τ x with | some ν => .lit ν | none => .var x := rfl

/-- `substNewPostAExpr` on a literal. -/
@[simp] theorem substNewPostAExpr_lit (τ : VarName → Option AVal) (subThis : Bool) (ν : AVal) :
    substNewPostAExpr τ subThis (.lit ν) = .lit ν := rfl

/-- `substNewPostAExpr` on a subobject projection. -/
@[simp] theorem substNewPostAExpr_sub (τ : VarName → Option AVal) (subThis : Bool)
    (e : AExpr) (C : ClassName) :
    substNewPostAExpr τ subThis (.sub e C) = .sub (substNewPostAExpr τ subThis e) C := rfl

/-- `substNewPostAsn` on `Asn.true`. -/
@[simp] theorem substNewPostAsn_true (τ : VarName → Option AVal) (subThis : Bool) :
    substNewPostAsn τ subThis .true = .true := rfl

/-- `substNewPostAsn` on `Asn.false`. -/
@[simp] theorem substNewPostAsn_false (τ : VarName → Option AVal) (subThis : Bool) :
    substNewPostAsn τ subThis .false = .false := rfl

/-- `substNewPostAsn` on `Asn.eq`. -/
@[simp] theorem substNewPostAsn_eq (τ : VarName → Option AVal) (subThis : Bool)
    (e₁ e₂ : AExpr) :
    substNewPostAsn τ subThis (.eq e₁ e₂) =
      .eq (substNewPostAExpr τ subThis e₁) (substNewPostAExpr τ subThis e₂) := rfl

/-- `substNewPostAsn` on `Asn.and`. -/
@[simp] theorem substNewPostAsn_and (τ : VarName → Option AVal) (subThis : Bool) (P Q : Asn) :
    substNewPostAsn τ subThis (.and P Q) =
      .and (substNewPostAsn τ subThis P) (substNewPostAsn τ subThis Q) := rfl

/-- `substNewPostAsn` on `Asn.or`. -/
@[simp] theorem substNewPostAsn_or (τ : VarName → Option AVal) (subThis : Bool) (P Q : Asn) :
    substNewPostAsn τ subThis (.or P Q) =
      .or (substNewPostAsn τ subThis P) (substNewPostAsn τ subThis Q) := rfl

/-- `substNewPostAsn` on `Asn.sep`. -/
@[simp] theorem substNewPostAsn_sep (τ : VarName → Option AVal) (subThis : Bool) (P Q : Asn) :
    substNewPostAsn τ subThis (.sep P Q) =
      .sep (substNewPostAsn τ subThis P) (substNewPostAsn τ subThis Q) := rfl

/-- `substNewPostAsn` on `Asn.exists_`. -/
@[simp] theorem substNewPostAsn_exists (τ : VarName → Option AVal) (subThis : Bool)
    (x : VarName) (Q : Asn) :
    substNewPostAsn τ subThis (.exists_ x Q) =
      .exists_ x (substNewPostAsn (envRemove τ x) (subThis && (x != varThis)) Q) := rfl

/-- `substNewPostAsn` on `Asn.field`. -/
@[simp] theorem substNewPostAsn_field (τ : VarName → Option AVal) (subThis : Bool)
    (e₁ : AExpr) (f : FieldName) (e₂ : AExpr) :
    substNewPostAsn τ subThis (.field e₁ f e₂) =
      .field (substNewPostAExpr τ subThis e₁) f (substNewPostAExpr τ subThis e₂) := rfl

/-- `substNewPostAsn` on `Asn.pred`. -/
@[simp] theorem substNewPostAsn_pred (τ : VarName → Option AVal) (subThis : Bool)
    (e : AExpr) (p : PredName) (idx : AExpr) (args : List AExpr) :
    substNewPostAsn τ subThis (.pred e p idx args) =
      .pred (substNewPostAExpr τ subThis e) p (substNewPostAExpr τ subThis idx)
        (args.map (substNewPostAExpr τ subThis)) := rfl

/-- `substNewPostAsn` on `Asn.cted`. -/
@[simp] theorem substNewPostAsn_cted (τ : VarName → Option AVal) (subThis : Bool)
    (e idx : AExpr) :
    substNewPostAsn τ subThis (.cted e idx) =
      .cted (substNewPostAExpr τ subThis e) (substNewPostAExpr τ subThis idx) := rfl

/-- `substNewPostAsn` on `Asn.dyn`. -/
@[simp] theorem substNewPostAsn_dyn (τ : VarName → Option AVal) (subThis : Bool)
    (e idx : AExpr) :
    substNewPostAsn τ subThis (.dyn e idx) =
      .dyn (substNewPostAExpr τ subThis e) (substNewPostAExpr τ subThis idx) := rfl

/-- Characterization of `Asn.substNewPost` via `substNewPostAsn`. -/
theorem Asn.substNewPost_eq (xs : List VarName) (vs : List Val) (P : Asn) :
    P.substNewPost xs vs = substNewPostAsn (envOfList (xs.zip (vs.map AVal.val))) Bool.true P :=
  rfl

/-- Evaluation of a variable `AExpr` yields `none`. -/
@[simp] theorem evalAExpr_var (x : VarName) : evalAExpr (.var x) = none := rfl

/-- Evaluation of a literal `AExpr`. -/
@[simp] theorem evalAExpr_lit (ν : AVal) : evalAExpr (.lit ν) = some ν := rfl

/-- Evaluation of a subobject projection `AExpr`. -/
@[simp] theorem evalAExpr_sub (e : AExpr) (C : ClassName) :
    evalAExpr (.sub e C) =
      match evalAExpr e with
      | some (.val (.obj o)) => some (.val (.obj (.sub o C)))
      | _ => none := rfl

/-- Empty `sepList`. -/
@[simp] theorem sepList_nil : sepList [] = .true := rfl

/-- Singleton `sepList`. -/
@[simp] theorem sepList_singleton (P : Asn) : sepList [P] = P := rfl

/-- Multi-element `sepList`. -/
@[simp] theorem sepList_cons_cons (P Q : Asn) (Ps : List Asn) :
    sepList (P :: Q :: Ps) = .sep P (sepList (Q :: Ps)) := rfl

/-- Characterization of `fieldRes`. -/
theorem fieldRes_eq (o : ObjPtr) (fs : List FieldName) (vs : List Val) :
    fieldRes o fs vs = ((fs.zip vs).map fun p => Resource.field o p.1 p.2 : List Resource) := rfl

/-- Empty `fieldRes` on empty field list. -/
@[simp] theorem fieldRes_nil_left (o : ObjPtr) (vs : List Val) : fieldRes o [] vs = 0 := rfl

/-- Empty `fieldRes` on empty value list. -/
@[simp] theorem fieldRes_nil_right (o : ObjPtr) (fs : List FieldName) : fieldRes o fs [] = 0 := by
  simp [fieldRes]

/-- Cons step for `fieldRes`. -/
@[simp] theorem fieldRes_cons (o : ObjPtr) (f : FieldName) (fs : List FieldName)
    (v : Val) (vs : List Val) :
    fieldRes o (f :: fs) (v :: vs) = Resource.field o f v ::ₘ fieldRes o fs vs := rfl

/-- Characterization of `fieldNullRes`. -/
theorem fieldNullRes_eq (o : ObjPtr) (fs : List FieldName) :
    fieldNullRes o fs = (fs.map fun f => Resource.field o f .null : List Resource) := rfl

/-- Empty `fieldNullRes`. -/
@[simp] theorem fieldNullRes_nil (o : ObjPtr) : fieldNullRes o [] = 0 := rfl

/-- Cons step for `fieldNullRes`. -/
@[simp] theorem fieldNullRes_cons (o : ObjPtr) (f : FieldName) (fs : List FieldName) :
    fieldNullRes o (f :: fs) = Resource.field o f .null ::ₘ fieldNullRes o fs := rfl

/-- Characterization of `fieldNullAsn`. -/
theorem fieldNullAsn_eq (o : ObjPtr) (fs : List FieldName) :
    fieldNullAsn o fs =
      sepList (fs.map fun f => .field (.lit (.val (.obj o))) f (.lit (.val .null))) := rfl

/-- Empty `fieldNullAsn`. -/
@[simp] theorem fieldNullAsn_nil (o : ObjPtr) : fieldNullAsn o [] = .true := rfl

/-- Singleton `fieldNullAsn`. -/
@[simp] theorem fieldNullAsn_singleton (o : ObjPtr) (f : FieldName) :
    fieldNullAsn o [f] = .field (.lit (.val (.obj o))) f (.lit (.val .null)) := rfl

/-- Characterization of `fieldAnyAsn`. -/
theorem fieldAnyAsn_eq (o : ObjPtr) (fs : List FieldName) :
    fieldAnyAsn o fs =
      sepList (fs.map fun f => .exists_ "_w" (.field (.lit (.val (.obj o))) f (.var "_w"))) := rfl

/-- Empty `fieldAnyAsn`. -/
@[simp] theorem fieldAnyAsn_nil (o : ObjPtr) : fieldAnyAsn o [] = .true := rfl

/-- Singleton `fieldAnyAsn`. -/
@[simp] theorem fieldAnyAsn_singleton (o : ObjPtr) (f : FieldName) :
    fieldAnyAsn o [f] = .exists_ "_w" (.field (.lit (.val (.obj o))) f (.var "_w")) := rfl

/-- Base case (`n = 0`) of `dtypeSetAux`. -/
@[simp] theorem dtypeSetAux_zero (prog : Program) (o : ObjPtr) (C : ClassName) :
    dtypeSetAux prog 0 o C = {Resource.dyn o C} := rfl

/-- Successor step of `dtypeSetAux`. -/
theorem dtypeSetAux_succ (prog : Program) (n : ℕ) (o : ObjPtr) (C : ClassName) :
    dtypeSetAux prog (n + 1) o C =
      match prog.bases o.staticType with
      | [] => {Resource.dyn o C}
      | bs => bs.foldr (fun B acc => dtypeSetAux prog n (.sub o B) C ∪ acc) ∅ := rfl

/-- Characterization of `dtypeSet` via `dtypeSetAux`. -/
theorem dtypeSet_eq_aux (prog : Program) (o : ObjPtr) (C : ClassName) :
    dtypeSet prog o C = dtypeSetAux prog prog.classes.length o C := rfl

/-- Characterization of `dtype` as the underlying multiset of `dtypeSet`. -/
theorem dtype_eq_val (prog : Program) (o : ObjPtr) (C : ClassName) :
    dtype prog o C = (dtypeSet prog o C).val := rfl

end Papers.arxiv_2306_02073

end
