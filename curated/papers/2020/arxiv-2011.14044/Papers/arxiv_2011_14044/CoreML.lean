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

public import Mathlib.Data.Finset.Erase
public import Mathlib.Data.Finset.Insert
public import Mathlib.Data.Finset.Lattice.Basic
public import Mathlib.Data.Int.Notation
public import Mathlib.Data.Nat.Notation
public import Mathlib.Data.Rat.Init

/-!
# Core ML Syntax, Type Declarations, Scoped `VarTypeEnv`, and Type Checking

Formalizes the complete source-language front end of Section 4.1–4.2 (`main.tex:265-374`) and
Appendix E (`main.tex:644-793`) of `arXiv:2011.14044v1`:

* Full Appendix E type grammar `Ty` (unit, `int`, `bool`, `float`, `'a list`, pairs, general
  `n`-tuples, named ADTs/records/aliases, type variables, and arrows).
* Full Appendix E operator set `BinOp` (`+(.)?`, `-(.)?`, `*(.)?`, `/(.)?`, `&&`, `||`, `=`).
* Full Appendix E pattern grammar `Pattern` (`c`), type declarations `TypeDecl` (`t`: ADTs,
  records, type aliases), GOSPEL specifications `GospelFormula` / `GospelSpec` (including the
  `post (g : τ) a₁ ... aₙ r` meta-predicate), expressions `Expr` (including `let rec`, general
  constructors, `n`-tuples, records/projections, pattern matching, floats, and GOSPEL-annotated
  lambdas), variable definitions `VarDef`, and top-level items `TopLevel`.
* Scoped stack dictionary `VarTypeEnv` (`varType[s].push/pop/top`) with shadow-restoration laws
  (`pop_push`, `popMany_pushMany`) and type declaration environment `TypeEnv`.
* Free-variable analysis (`freeVars` and computable deduplicated `freeVarList`).
* Monomorphic typing relation `HasTypeWith` / `HasType` and computable syntax-directed type
  checker `inferTypeWith` / `inferType`.

## Main definitions

* `Papers.arxiv_2011_14044.Ty`, `BinOp`, `Pattern`, `GospelFormula`, `GospelSpec`, `TypeDecl`,
  `Expr`, `VarDef`, `TopLevel`, `Program`: Full Appendix E syntax.
* `Papers.arxiv_2011_14044.VarTypeEnv`, `TypeEnv`: Scoped variable-type stack and type registry.
* `Papers.arxiv_2011_14044.freeVars`, `freeVarList`: Free-variable sets and ordered lists.
* `Papers.arxiv_2011_14044.HasTypeWith`, `HasType`, `inferTypeWith`, `inferType`: Typing relation
  and computable type checker.

## Main results

* `Papers.arxiv_2011_14044.VarTypeEnv.pop_push`, `popMany_pushMany`: Shadow-restoration laws.
* `Papers.arxiv_2011_14044.freeVarList_nodup`, `mem_freeVarList_iff`: Free-variable correctness.
-/

public section

namespace Papers.arxiv_2011_14044

/-! ### Core Types, Operators, Patterns, Declarations, and Expressions (Appendix E) -/

/-- Types from Appendix E (`main.tex:759-765`) and Section 4–5: base types (`unit`, `int`,
`bool`, `float`), lists, pairs, `n`-tuples, named ADTs/records/aliases, type variables, and
function arrows. -/
inductive Ty : Type where
  /-- Unit type `()`. -/
  | unit : Ty
  /-- Integer type `int`. -/
  | int : Ty
  /-- Boolean type `bool`. -/
  | bool : Ty
  /-- Floating-point type `float` (modeled via exact rationals `ℚ` for kernel reducibility). -/
  | float : Ty
  /-- Homogeneous list type `'a list`. -/
  | list (elem : Ty) : Ty
  /-- Binary product/pair type `τ₁ * τ₂`. -/
  | prod (fst snd : Ty) : Ty
  /-- General `n`-tuple type `τ₁ * ... * τₙ`. -/
  | tuple (elems : List Ty) : Ty
  /-- Named ADT, record, or type alias `('a₁, ..., 'aₖ) name`. -/
  | named (name : String) (args : List Ty) : Ty
  /-- Type variable `'a` in polymorphic type declarations. -/
  | tvar (name : String) : Ty
  /-- Function arrow type `τ₁ -> τ₂`. -/
  | arrow (dom cod : Ty) : Ty
  deriving Repr

instance instInhabitedTy : Inhabited Ty := ⟨.unit⟩

mutual
  /-- Boolean structural equality on `Ty`. -/
  @[expose]
  def Ty.beq : Ty → Ty → Bool
    | .unit, .unit => true
    | .int, .int => true
    | .bool, .bool => true
    | .float, .float => true
    | .list a, .list b => Ty.beq a b
    | .prod a₁ a₂, .prod b₁ b₂ => Ty.beq a₁ b₁ && Ty.beq a₂ b₂
    | .tuple a, .tuple b => Ty.beqList a b
    | .named n₁ a₁, .named n₂ a₂ => n₁ == n₂ && Ty.beqList a₁ a₂
    | .tvar n₁, .tvar n₂ => n₁ == n₂
    | .arrow a₁ a₂, .arrow b₁ b₂ => Ty.beq a₁ b₁ && Ty.beq a₂ b₂
    | _, _ => false

  /-- Pointwise boolean equality on `List Ty`. -/
  @[expose]
  def Ty.beqList : List Ty → List Ty → Bool
    | [], [] => true
    | a :: as, b :: bs => Ty.beq a b && Ty.beqList as bs
    | _, _ => false
end

private theorem Ty.beq_eq_true_iff_aux :
    ∀ n : ℕ,
      (∀ a b : Ty, sizeOf a ≤ n → (Ty.beq a b = true ↔ a = b)) ∧
      (∀ as bs : List Ty, sizeOf as ≤ n → (Ty.beqList as bs = true ↔ as = bs)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have ihT : ∀ a b : Ty, sizeOf a < n → (Ty.beq a b = true ↔ a = b) :=
      fun a b ha ↦ (ih (sizeOf a) ha).1 a b (Nat.le_refl _)
    have ihL : ∀ as bs : List Ty, sizeOf as < n → (Ty.beqList as bs = true ↔ as = bs) :=
      fun as bs has ↦ (ih (sizeOf as) has).2 as bs (Nat.le_refl _)
    refine ⟨?_, ?_⟩
    · intro a b ha
      cases a with
      | unit => cases b <;> simp [Ty.beq]
      | int => cases b <;> simp [Ty.beq]
      | bool => cases b <;> simp [Ty.beq]
      | float => cases b <;> simp [Ty.beq]
      | list a' =>
        cases b with
        | list b' =>
          have h := ihT a' b' (by simp at ha; omega)
          simpa [Ty.beq] using h
        | _ => simp [Ty.beq]
      | prod a₁ a₂ =>
        cases b with
        | prod b₁ b₂ =>
          have h₁ := ihT a₁ b₁ (by simp at ha; omega)
          have h₂ := ihT a₂ b₂ (by simp at ha; omega)
          simpa [Ty.beq] using and_congr h₁ h₂
        | _ => simp [Ty.beq]
      | tuple as =>
        cases b with
        | tuple bs =>
          have h := ihL as bs (by simp at ha; omega)
          simpa [Ty.beq] using h
        | _ => simp [Ty.beq]
      | named n₁ as =>
        cases b with
        | named n₂ bs =>
          have h := ihL as bs (by simp at ha; omega)
          simp [Ty.beq, h]
        | _ => simp [Ty.beq]
      | tvar n₁ => cases b <;> simp [Ty.beq]
      | arrow a₁ a₂ =>
        cases b with
        | arrow b₁ b₂ =>
          have h₁ := ihT a₁ b₁ (by simp at ha; omega)
          have h₂ := ihT a₂ b₂ (by simp at ha; omega)
          simpa [Ty.beq] using and_congr h₁ h₂
        | _ => simp [Ty.beq]
    · intro as bs has
      cases as with
      | nil => cases bs <;> simp [Ty.beqList]
      | cons a as' =>
        cases bs with
        | nil => simp [Ty.beqList]
        | cons b bs' =>
          have h₁ := ihT a b (by simp at has; omega)
          have h₂ := ihL as' bs' (by simp at has; omega)
          simpa [Ty.beqList] using and_congr h₁ h₂

/-- Soundness and completeness of `Ty.beq`. -/
theorem Ty.beq_eq_true_iff (a b : Ty) : Ty.beq a b = true ↔ a = b :=
  (Ty.beq_eq_true_iff_aux (sizeOf a)).1 a b (Nat.le_refl _)

instance instDecidableEqTy : DecidableEq Ty :=
  fun a b ↦ decidable_of_iff (Ty.beq a b = true) (Ty.beq_eq_true_iff a b)

/-- Binary operators from Appendix E (`main.tex:744-757`), covering both integer operators
(`+`, `-`, `*`, `/`) and floating-point operators (`+.`, `-.`, `*.`, `/.`), boolean logic, and
equality. -/
inductive BinOp : Type where
  /-- Integer addition `+`. -/
  | add : BinOp
  /-- Integer subtraction `-`. -/
  | sub : BinOp
  /-- Integer multiplication `*`. -/
  | mul : BinOp
  /-- Integer division `/`. -/
  | div : BinOp
  /-- Floating-point addition `+.`. -/
  | fadd : BinOp
  /-- Floating-point subtraction `-.`. -/
  | fsub : BinOp
  /-- Floating-point multiplication `*.`. -/
  | fmul : BinOp
  /-- Floating-point division `/.`. -/
  | fdiv : BinOp
  /-- Boolean conjunction `&&`. -/
  | and : BinOp
  /-- Boolean disjunction `||`. -/
  | or : BinOp
  /-- Integer equality `=`. -/
  | eq : BinOp
  deriving DecidableEq, Repr

/-- Patterns `c` from Appendix E (`main.tex:728-743`): literals, variables `(s : τ)`, wildcards,
unit, empty/cons lists, `n`-tuples, and ADT constructors. -/
inductive Pattern : Type where
  /-- Unit pattern `()`. -/
  | unit : Pattern
  /-- Wildcard pattern `_`. -/
  | wildcard : Pattern
  /-- Typed variable binding pattern `(s : τ)`. -/
  | var (name : String) (ty : Ty) : Pattern
  /-- Integer literal pattern `n`. -/
  | intLit (n : ℤ) : Pattern
  /-- Boolean literal pattern `b`. -/
  | boolLit (b : Bool) : Pattern
  /-- Floating-point literal pattern `q`. -/
  | floatLit (q : ℚ) : Pattern
  /-- Empty list pattern `[]`. -/
  | nil : Pattern
  /-- List cons pattern `c₁ :: c₂`. -/
  | cons (hd tl : Pattern) : Pattern
  /-- Tuple pattern `(c₁, ..., cₙ)`. -/
  | tuple (elems : List Pattern) : Pattern
  /-- Constructor pattern `C (c₁, ..., cₙ)`. -/
  | ctor (name : String) (tyArgs : List Ty) (args : List Pattern) : Pattern
  deriving Repr

instance instInhabitedPattern : Inhabited Pattern := ⟨.wildcard⟩

mutual
  /-- Variables bound by a pattern together with their declared types (`c.vars`,
  `main.tex:736, 738, 742`). -/
  @[expose]
  def Pattern.boundVars : Pattern → List (String × Ty)
    | .var x τ => [(x, τ)]
    | .cons hd tl => hd.boundVars ++ tl.boundVars
    | .tuple elems => Pattern.boundVarsList elems
    | .ctor _ _ args => Pattern.boundVarsList args
    | _ => []

  /-- Variables bound by a list of patterns in traversal order. -/
  @[expose]
  def Pattern.boundVarsList : List Pattern → List (String × Ty)
    | [] => []
    | p :: ps => p.boundVars ++ Pattern.boundVarsList ps
end

private theorem Pattern.boundVarsList_eq_flatMap (ps : List Pattern) :
    Pattern.boundVarsList ps = ps.flatMap Pattern.boundVars := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp only [Pattern.boundVarsList, List.flatMap_cons, ih]

/-- List of variable names bound by a pattern. -/
@[expose]
def Pattern.boundVarNames (p : Pattern) : List String :=
  p.boundVars.map Prod.fst

/-- Type declarations `t` from Appendix E (`main.tex:718-727`): ADTs, records, and aliases. -/
inductive TypeDecl : Type where
  /-- Algebraic data type `type ('s₁, ...) name = | C₁ of τ₁₁ * ... | ...`. -/
  | adt (params : List String) (name : String) (ctors : List (String × List Ty)) : TypeDecl
  /-- Record type `type ('s₁, ...) name = { f₁ : τ₁; ... }`. -/
  | record (params : List String) (name : String) (fields : List (String × Ty)) : TypeDecl
  /-- Type alias `type ('s₁, ...) name = τ`. -/
  | alias (params : List String) (name : String) (rhs : Ty) : TypeDecl
  deriving Repr

mutual
  /-- Higher-order ML expressions covering all expression forms of Appendix E
  (`main.tex:658-716`) plus GOSPEL-annotated lambdas (`main.tex:350`) and `let rec`
  (`main.tex:774`). -/
  inductive Expr : Type where
    /-- Unit literal `()`. -/
    | unit : Expr
    /-- Variable reference `s`. -/
    | var (name : String) : Expr
    /-- Typed empty list `([] : τ list)`. -/
    | nil (elemTy : Ty) : Expr
    /-- Integer literal `n`. -/
    | intLit (n : ℤ) : Expr
    /-- Boolean literal `b`. -/
    | boolLit (b : Bool) : Expr
    /-- Floating-point literal `q`. -/
    | floatLit (q : ℚ) : Expr
    /-- Pair construction `(e₁, e₂)`. -/
    | pair (e₁ e₂ : Expr) : Expr
    /-- General `n`-tuple construction `(e₁, ..., eₙ)`. -/
    | tuple (elems : List Expr) : Expr
    /-- General ADT constructor application `C (e₁, ..., eₙ)`. -/
    | adtCtor (name : String) (tyArgs : List Ty) (args : List Expr) : Expr
    /-- Record construction `{ f₁ = e₁; ... }`. -/
    | record (tyName : String) (tyArgs : List Ty) (fields : List (String × Expr)) : Expr
    /-- Record field projection `e.field`. -/
    | proj (e : Expr) (field : String) : Expr
    /-- Binary operator application `e₁ o e₂`. -/
    | binOp (op : BinOp) (e₁ e₂ : Expr) : Expr
    /-- List cons `e₁ :: e₂`. -/
    | cons (e₁ e₂ : Expr) : Expr
    /-- Sequencing `e₁ ; e₂`. -/
    | seq (e₁ e₂ : Expr) : Expr
    /-- Monomorphic `let x : τ = e₁ in e₂`. -/
    | letIn (x : String) (τ : Ty) (e₁ e₂ : Expr) : Expr
    /-- Recursive function binding `let rec fn (x : argTy) : retTy = fnBody in rest`. -/
    | letRec (fn x : String) (argTy retTy : Ty) (fnBody rest : Expr) : Expr
    /-- List pattern match `match scrut with | [] -> nilBranch | hx :: hxs -> consBranch`. -/
    | matchList (scrut nilBranch : Expr) (hx hxs : String) (consBranch : Expr) : Expr
    /-- General pattern match `match scrut with | p₁ -> e₁ | ...` (`main.tex:691-696`). -/
    | matchExpr (scrut : Expr) (arms : List (Pattern × Expr)) : Expr
    /-- Conditional `if cond then thenBranch else elseBranch`. -/
    | ite (cond thenBranch elseBranch : Expr) : Expr
    /-- Single-argument typed lambda `fun (x : argTy) : retTy -> body`. -/
    | lam (x : String) (argTy retTy : Ty) (body : Expr) : Expr
    /-- GOSPEL-annotated lambda `fun [@gospel {| ensures Q |}] (x : argTy) : retTy -> body`. -/
    | lamAnnot (x : String) (argTy retTy : Ty) (spec : GospelSpec) (body : Expr) : Expr
    /-- Function application `fn arg`. -/
    | app (fn arg : Expr) : Expr
    deriving Repr

  /-- GOSPEL specification formulas (`main.tex:350-374`), including the `post` meta-predicate
  `post (g : τ) a₁ ... aₙ r`. -/
  inductive GospelFormula : Type where
    /-- Trivially satisfied postcondition `true` (`main.tex:300, 308`). -/
    | true : GospelFormula
    /-- Equality between two expressions `e₁ = e₂`. -/
    | eq (lhs rhs : Expr) : GospelFormula
    /-- Result equality `result = e` (`main.tex:316, 413`). -/
    | eqResult (rhs : Expr) : GospelFormula
    /-- Conjunction `P ∧ Q`. -/
    | and (p q : GospelFormula) : GospelFormula
    /-- Implication `P → Q`. -/
    | imp (p q : GospelFormula) : GospelFormula
    /-- Universal quantifier `∀ x : τ. P`. -/
    | forallVar (name : String) (ty : Ty) (body : GospelFormula) : GospelFormula
    /-- GOSPEL `post` meta-predicate application `post (fn : fnTy) arg₁ ... argₙ res`
    (`main.tex:357, 367`). -/
    | postApp (fn : Expr) (fnTy : Ty) (args : List Expr) (res : Expr) : GospelFormula
    deriving Repr

  /-- GOSPEL specification block attached to a lambda or `let` definition (`main.tex:350`). -/
  inductive GospelSpec : Type where
    /-- Specification carrying `requires` and `ensures` clauses. -/
    | mk (req ens : List GospelFormula) : GospelSpec
    deriving Repr
end

instance instInhabitedExpr : Inhabited Expr := ⟨.unit⟩
instance instInhabitedGospelFormula : Inhabited GospelFormula := ⟨.true⟩
instance instInhabitedGospelSpec : Inhabited GospelSpec := ⟨.mk [] []⟩

/-- Curried function type associated with a multi-argument parameter list (`main.tex:289-293`). -/
@[expose]
def multiLamTy : List (String × Ty) → Ty → Ty
  | [], retTy => retTy
  | (_, argTy) :: rest, retTy => .arrow argTy (multiLamTy rest retTy)

/-- Equation lemma for `multiLamTy` on `[]`. -/
@[simp]
theorem multiLamTy_nil (retTy : Ty) : multiLamTy [] retTy = retTy := by
  simp [multiLamTy]

/-- Equation lemma for `multiLamTy` on a cons list. -/
@[simp]
theorem multiLamTy_cons (x : String) (argTy : Ty) (rest : List (String × Ty)) (retTy : Ty) :
    multiLamTy ((x, argTy) :: rest) retTy = .arrow argTy (multiLamTy rest retTy) := by
  simp [multiLamTy]

/-- Currying desugaring of `fun (x₁ : τ₁) ... (xₙ : τₙ) : retTy -> body` into nested
single-argument lambdas (`main.tex:289-293, 705-712`). -/
@[expose]
def multiLam : List (String × Ty) → Ty → Expr → Expr
  | [], _, body => body
  | (x, argTy) :: rest, retTy, body =>
      .lam x argTy (multiLamTy rest retTy) (multiLam rest retTy body)

/-- Equation lemma for `multiLam` on `[]`. -/
@[simp]
theorem multiLam_nil (retTy : Ty) (body : Expr) : multiLam [] retTy body = body := by
  simp [multiLam]

/-- Equation lemma for `multiLam` on a cons list. -/
@[simp]
theorem multiLam_cons (x : String) (argTy : Ty) (rest : List (String × Ty))
    (retTy : Ty) (body : Expr) :
    multiLam ((x, argTy) :: rest) retTy body =
      .lam x argTy (multiLamTy rest retTy) (multiLam rest retTy body) := by
  simp [multiLam]

/-- Variable definition `var_def` from Appendix E (`main.tex:773-783`):
`let (rec)? name (x₁ : τ₁) ... (xₖ : τₖ) : retTy = body` with optional GOSPEL specification. -/
structure VarDef : Type where
  /-- Whether the definition is recursive (`let rec`). -/
  isRec : Bool
  /-- Bound identifier name. -/
  name : String
  /-- Parameter list `(x₁ : τ₁) ... (xₖ : τₖ)`. -/
  params : List (String × Ty)
  /-- Declared return type `retTy`. -/
  retTy : Ty
  /-- Optional GOSPEL specification. -/
  spec : Option GospelSpec := none
  /-- Definition body. -/
  body : Expr
  deriving Repr

/-- Top-level program items `top_level` from Appendix E (`main.tex:785-790`). -/
inductive TopLevel : Type where
  /-- Type declaration `t;;`. -/
  | typeDecl (decl : TypeDecl) : TopLevel
  /-- Top-level `let (rec)?` definition `var_def;;`. -/
  | varDef (vd : VarDef) : TopLevel
  /-- Top-level expression `e;;`. -/
  | expr (e : Expr) : TopLevel
  deriving Repr

/-- A full source program is a sequence of top-level declarations and expressions. -/
abbrev Program := List TopLevel

/-- Desugars `var_def in rest` (`main.tex:685-689, 773-783`) into `Expr.letIn` or
`Expr.letRec`. -/
@[expose]
def VarDef.toExpr (vd : VarDef) (rest : Expr) : Expr :=
  match vd.isRec, vd.params with
  | false, _ =>
      let rhs :=
        match vd.params, vd.spec with
        | [(x, τ₁)], some sp => .lamAnnot x τ₁ vd.retTy sp vd.body
        | _, _ => multiLam vd.params vd.retTy vd.body
      .letIn vd.name (multiLamTy vd.params vd.retTy) rhs rest
  | true, [] => .letIn vd.name vd.retTy vd.body rest
  | true, (x, τ₁) :: more =>
      let fnBody :=
        match more, vd.spec with
        | [(y, τ₂)], some sp => .lamAnnot y τ₂ vd.retTy sp vd.body
        | _, _ => multiLam more vd.retTy vd.body
      .letRec vd.name x τ₁ (multiLamTy more vd.retTy) fnBody rest

/-! ### Scoped `VarTypeEnv` Stack Dictionary and `TypeEnv` (`main.tex:269, 323, 662-727`) -/

/-- Scoped dictionary `varType` mapping each identifier to its stack of shadowed types
(`main.tex:269, 323`). -/
@[ext]
structure VarTypeEnv : Type where
  /-- Type stack per variable name (head is the innermost active binding). -/
  bindings : String → List Ty

namespace VarTypeEnv

/-- Empty `varType` environment with no active bindings. -/
@[expose]
def empty : VarTypeEnv := ⟨fun _ ↦ []⟩

instance instInhabitedVarTypeEnv : Inhabited VarTypeEnv := ⟨empty⟩

/-- Innermost bound type of `x`, or `none` if unbound (`varType[s].top()`, `main.tex:662`). -/
@[expose]
def top (Γ : VarTypeEnv) (x : String) : Option Ty :=
  (Γ.bindings x).head?

/-- Push a new binding `(x, τ)` onto `varType[x]` (`main.tex:706`). -/
@[expose]
def push (Γ : VarTypeEnv) (x : String) (τ : Ty) : VarTypeEnv :=
  ⟨fun y ↦ if y = x then τ :: Γ.bindings y else Γ.bindings y⟩

/-- Pop the innermost binding of `x` from `varType[x]` (`main.tex:689, 711`). -/
@[expose]
def pop (Γ : VarTypeEnv) (x : String) : VarTypeEnv :=
  ⟨fun y ↦ if y = x then (Γ.bindings y).tail else Γ.bindings y⟩

/-- Push a list of parameter bindings left-to-right (`main.tex:706`). -/
@[expose]
def pushMany (Γ : VarTypeEnv) : List (String × Ty) → VarTypeEnv
  | [] => Γ
  | (x, τ) :: rest => (Γ.push x τ).pushMany rest

/-- Pop a list of parameter bindings in reverse order (`main.tex:711`). -/
@[expose]
def popMany (Γ : VarTypeEnv) : List (String × Ty) → VarTypeEnv
  | [] => Γ
  | (x, _) :: rest => (Γ.popMany rest).pop x

/-- Lookup on the empty environment is always `none`. -/
@[simp]
theorem top_empty (x : String) : empty.top x = none := by
  simp [empty, top]

/-- Pushing `(x, τ)` binds `x` to `some τ`. -/
@[simp]
theorem top_push_self (Γ : VarTypeEnv) (x : String) (τ : Ty) :
    (Γ.push x τ).top x = some τ := by
  simp [top, push]

/-- Pushing `(x, τ)` leaves distinct variables unchanged. -/
theorem top_push_ne (Γ : VarTypeEnv) {x y : String} (τ : Ty) (hne : y ≠ x) :
    (Γ.push x τ).top y = Γ.top y := by
  simp [top, push, hne]

/-- Shadow restoration law (`main.tex:323`): popping a pushed binding restores any prior shadowed
type or leaves the variable unbound. -/
@[simp]
theorem pop_push (Γ : VarTypeEnv) (x : String) (τ : Ty) :
    (Γ.push x τ).pop x = Γ := by
  ext y
  by_cases hy : y = x <;> simp [push, pop, hy]

/-- Multi-argument shadow restoration law (`main.tex:323, 706, 711`). -/
theorem popMany_pushMany (Γ : VarTypeEnv) (args : List (String × Ty)) :
    (Γ.pushMany args).popMany args = Γ := by
  induction args generalizing Γ with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨x, τ⟩
    simp only [pushMany, popMany]
    rw [ih (Γ.push x τ), pop_push]

end VarTypeEnv

/-- Association-list lookup by key. -/
@[expose]
def assocLookup {α : Type*} : List (String × α) → String → Option α
  | [], _ => none
  | (k, v) :: rest, key => if k = key then some v else assocLookup rest key

mutual
  /-- Type substitution replacing type variables `'a` according to `sub`. -/
  @[expose]
  def substTy (sub : List (String × Ty)) : Ty → Ty
    | .unit => .unit
    | .int => .int
    | .bool => .bool
    | .float => .float
    | .list t => .list (substTy sub t)
    | .prod a b => .prod (substTy sub a) (substTy sub b)
    | .tuple ts => .tuple (substTyList sub ts)
    | .named name args => .named name (substTyList sub args)
    | .tvar name => (assocLookup sub name).getD (.tvar name)
    | .arrow a b => .arrow (substTy sub a) (substTy sub b)

  /-- Pointwise type substitution on a list of types. -/
  @[expose]
  def substTyList (sub : List (String × Ty)) : List Ty → List Ty
    | [] => []
    | t :: ts => substTy sub t :: substTyList sub ts
end

/-- Type declaration environment storing user-defined ADT constructors, record fields, and
type aliases (`main.tex:718-727`). -/
structure TypeEnv : Type where
  /-- ADT constructors: `(ctorName, (typeParams, adtName, fieldTypes))`. -/
  ctors : List (String × (List String × String × List Ty))
  /-- Record types: `(recordName, (typeParams, fields))`. -/
  records : List (String × (List String × List (String × Ty)))
  /-- Type aliases: `(aliasName, (typeParams, rhs))`. -/
  aliases : List (String × (List String × Ty))
  deriving Repr

namespace TypeEnv

/-- Empty type declaration environment. -/
@[expose]
def empty : TypeEnv := ⟨[], [], []⟩

instance instInhabitedTypeEnv : Inhabited TypeEnv := ⟨empty⟩

mutual
  /-- Expand top-level type aliases in `τ` using `Δ.aliases`. -/
  @[expose]
  def resolveTy (Δ : TypeEnv) : Ty → Ty
    | .unit => .unit
    | .int => .int
    | .bool => .bool
    | .float => .float
    | .list t => .list (resolveTy Δ t)
    | .prod a b => .prod (resolveTy Δ a) (resolveTy Δ b)
    | .tuple ts => .tuple (resolveTyList Δ ts)
    | .named name args =>
        let args' := resolveTyList Δ args
        match assocLookup Δ.aliases name with
        | some (params, rhs) =>
            if params.length = args'.length then substTy (params.zip args') rhs
            else .named name args'
        | none => .named name args'
    | .tvar name => .tvar name
    | .arrow a b => .arrow (resolveTy Δ a) (resolveTy Δ b)

  /-- Pointwise alias expansion on a list of types. -/
  @[expose]
  def resolveTyList (Δ : TypeEnv) : List Ty → List Ty
    | [] => []
    | t :: ts => resolveTy Δ t :: resolveTyList Δ ts
end

private theorem resolveTyList_eq_map (Δ : TypeEnv) (ts : List Ty) :
    resolveTyList Δ ts = ts.map Δ.resolveTy := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp only [resolveTyList, List.map_cons, ih]

private theorem resolveTy_empty_aux :
    ∀ n : ℕ,
      (∀ τ : Ty, sizeOf τ ≤ n → TypeEnv.empty.resolveTy τ = τ) ∧
      (∀ τs : List Ty, sizeOf τs ≤ n → τs.map TypeEnv.empty.resolveTy = τs) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine ⟨?_, ?_⟩
    · intro τ hτ
      cases τ with
      | unit | int | bool | float | tvar _ => simp [resolveTy]
      | list t =>
        simp only [resolveTy]
        congr 1; exact (ih (sizeOf t) (by simp at hτ; omega)).1 t (Nat.le_refl _)
      | prod a b =>
        simp only [resolveTy]
        congr 1
        · exact (ih (sizeOf a) (by simp at hτ; omega)).1 a (Nat.le_refl _)
        · exact (ih (sizeOf b) (by simp at hτ; omega)).1 b (Nat.le_refl _)
      | tuple ts =>
        simp only [resolveTy, resolveTyList_eq_map]
        congr 1; exact (ih (sizeOf ts) (by simp at hτ; omega)).2 ts (Nat.le_refl _)
      | named name args =>
        simp only [resolveTy, resolveTyList_eq_map, empty, assocLookup]
        congr 1; exact (ih (sizeOf args) (by simp at hτ; omega)).2 args (Nat.le_refl _)
      | arrow a b =>
        simp only [resolveTy]
        congr 1
        · exact (ih (sizeOf a) (by simp at hτ; omega)).1 a (Nat.le_refl _)
        · exact (ih (sizeOf b) (by simp at hτ; omega)).1 b (Nat.le_refl _)
    · intro τs hτs
      cases τs with
      | nil => rfl
      | cons t ts =>
        simp only [List.map_cons]
        congr 1
        · exact (ih (sizeOf t) (by simp at hτs; omega)).1 t (Nat.le_refl _)
        · exact (ih (sizeOf ts) (by simp at hτs; omega)).2 ts (Nat.le_refl _)

/-- Resolving any type in `TypeEnv.empty` is the identity. -/
@[simp]
theorem resolveTy_empty (τ : Ty) : TypeEnv.empty.resolveTy τ = τ :=
  (resolveTy_empty_aux (sizeOf τ)).1 τ (Nat.le_refl _)

/-- Register a `TypeDecl` (`t;;` in Appendix E) in `Δ`, pre-expanding prior aliases. -/
@[expose]
def addDecl (Δ : TypeEnv) : TypeDecl → TypeEnv
  | .adt params name ctors =>
      let newCtors := ctors.map fun (c, ts) ↦ (c, (params, name, ts.map Δ.resolveTy))
      { Δ with ctors := newCtors ++ Δ.ctors }
  | .record params name fields =>
      let newFields := fields.map fun (f, t) ↦ (f, Δ.resolveTy t)
      { Δ with records := (name, (params, newFields)) :: Δ.records }
  | .alias params name rhs =>
      { Δ with aliases := (name, (params, Δ.resolveTy rhs)) :: Δ.aliases }

end TypeEnv

/-! ### Free-Variable Analysis (`main.tex:269-280, 663-715`) -/

mutual
  /-- Free variable set of a core expression (`e.freeVar` in Appendix E). -/
  @[expose]
  def freeVars : Expr → Finset String
    | .unit => ∅
    | .var x => {x}
    | .nil _ => ∅
    | .intLit _ => ∅
    | .boolLit _ => ∅
    | .floatLit _ => ∅
    | .pair e₁ e₂ => freeVars e₁ ∪ freeVars e₂
    | .tuple es => freeVarsList es
    | .adtCtor _ _ es => freeVarsList es
    | .record _ _ fs => freeVarsFields fs
    | .proj e _ => freeVars e
    | .binOp _ e₁ e₂ => freeVars e₁ ∪ freeVars e₂
    | .cons e₁ e₂ => freeVars e₁ ∪ freeVars e₂
    | .seq e₁ e₂ => freeVars e₁ ∪ freeVars e₂
    | .letIn x _ e₁ e₂ => freeVars e₁ ∪ (freeVars e₂).erase x
    | .letRec fn x _ _ body rest =>
        ((freeVars body).erase x).erase fn ∪ (freeVars rest).erase fn
    | .matchList s nb hx hxs cb =>
        freeVars s ∪ freeVars nb ∪ ((freeVars cb).erase hxs).erase hx
    | .matchExpr scrut arms => freeVars scrut ∪ freeVarsArms arms
    | .ite c t f => freeVars c ∪ freeVars t ∪ freeVars f
    | .lam x _ _ body => (freeVars body).erase x
    | .lamAnnot x _ _ _ body => (freeVars body).erase x
    | .app e₁ e₂ => freeVars e₁ ∪ freeVars e₂

  /-- Union of free variable sets across a list of expressions. -/
  @[expose]
  def freeVarsList : List Expr → Finset String
    | [] => ∅
    | e :: es => freeVars e ∪ freeVarsList es

  /-- Union of free variable sets across a list of record field expressions. -/
  @[expose]
  def freeVarsFields : List (String × Expr) → Finset String
    | [] => ∅
    | (_, e) :: fs => freeVars e ∪ freeVarsFields fs

  /-- Union of free variable sets across pattern-match arms. -/
  @[expose]
  def freeVarsArms : List (Pattern × Expr) → Finset String
    | [] => ∅
    | (p, rhs) :: arms =>
        p.boundVarNames.foldr (fun k s ↦ s.erase k) (freeVars rhs) ∪ freeVarsArms arms
end

/-- Equation lemma for `freeVars` on `Expr.unit`. -/
@[simp] theorem freeVars_unit : freeVars .unit = ∅ := by simp [freeVars]
/-- Equation lemma for `freeVars` on `Expr.var`. -/
@[simp] theorem freeVars_var (x : String) : freeVars (.var x) = {x} := by simp [freeVars]
/-- Equation lemma for `freeVars` on `Expr.nil`. -/
@[simp] theorem freeVars_nil (τ : Ty) : freeVars (.nil τ) = ∅ := by simp [freeVars]
/-- Equation lemma for `freeVars` on `Expr.intLit`. -/
@[simp] theorem freeVars_intLit (n : ℤ) : freeVars (.intLit n) = ∅ := by simp [freeVars]
/-- Equation lemma for `freeVars` on `Expr.boolLit`. -/
@[simp] theorem freeVars_boolLit (b : Bool) : freeVars (.boolLit b) = ∅ := by simp [freeVars]
/-- Equation lemma for `freeVars` on `Expr.floatLit`. -/
@[simp] theorem freeVars_floatLit (q : ℚ) : freeVars (.floatLit q) = ∅ := by simp [freeVars]
/-- Equation lemma for `freeVars` on `Expr.pair`. -/
@[simp] theorem freeVars_pair (e₁ e₂ : Expr) :
    freeVars (.pair e₁ e₂) = freeVars e₁ ∪ freeVars e₂ := by simp [freeVars]
/-- Equation lemma for `freeVars` on `Expr.tuple`. -/
@[simp] theorem freeVars_tuple (es : List Expr) :
    freeVars (.tuple es) = freeVarsList es := by simp [freeVars]
/-- Equation lemma for `freeVars` on `Expr.adtCtor`. -/
@[simp] theorem freeVars_adtCtor (c : String) (tyArgs : List Ty) (es : List Expr) :
    freeVars (.adtCtor c tyArgs es) = freeVarsList es := by simp [freeVars]
/-- Equation lemma for `freeVars` on `Expr.record`. -/
@[simp] theorem freeVars_record (tn : String) (tyArgs : List Ty) (fs : List (String × Expr)) :
    freeVars (.record tn tyArgs fs) = freeVarsFields fs := by simp [freeVars]
/-- Equation lemma for `freeVars` on `Expr.proj`. -/
@[simp] theorem freeVars_proj (e : Expr) (f : String) :
    freeVars (.proj e f) = freeVars e := by simp [freeVars]
/-- Equation lemma for `freeVars` on `Expr.binOp`. -/
@[simp] theorem freeVars_binOp (op : BinOp) (e₁ e₂ : Expr) :
    freeVars (.binOp op e₁ e₂) = freeVars e₁ ∪ freeVars e₂ := by simp [freeVars]
/-- Equation lemma for `freeVars` on `Expr.cons`. -/
@[simp] theorem freeVars_cons (e₁ e₂ : Expr) :
    freeVars (.cons e₁ e₂) = freeVars e₁ ∪ freeVars e₂ := by simp [freeVars]
/-- Equation lemma for `freeVars` on `Expr.seq`. -/
@[simp] theorem freeVars_seq (e₁ e₂ : Expr) :
    freeVars (.seq e₁ e₂) = freeVars e₁ ∪ freeVars e₂ := by simp [freeVars]
/-- Equation lemma for `freeVars` on `Expr.letIn`. -/
@[simp] theorem freeVars_letIn (x : String) (τ : Ty) (e₁ e₂ : Expr) :
    freeVars (.letIn x τ e₁ e₂) = freeVars e₁ ∪ (freeVars e₂).erase x := by simp [freeVars]
/-- Equation lemma for `freeVars` on `Expr.letRec`. -/
@[simp] theorem freeVars_letRec (fn x : String) (τ₁ τ₂ : Ty) (body rest : Expr) :
    freeVars (.letRec fn x τ₁ τ₂ body rest) =
      ((freeVars body).erase x).erase fn ∪ (freeVars rest).erase fn := by simp [freeVars]
/-- Equation lemma for `freeVars` on `Expr.matchList`. -/
@[simp] theorem freeVars_matchList (s nb : Expr) (hx hxs : String) (cb : Expr) :
    freeVars (.matchList s nb hx hxs cb) =
      freeVars s ∪ freeVars nb ∪ ((freeVars cb).erase hxs).erase hx := by simp [freeVars]
/-- Equation lemma for `freeVars` on `Expr.matchExpr`. -/
@[simp] theorem freeVars_matchExpr (scrut : Expr) (arms : List (Pattern × Expr)) :
    freeVars (.matchExpr scrut arms) = freeVars scrut ∪ freeVarsArms arms := by simp [freeVars]
/-- Equation lemma for `freeVars` on `Expr.ite`. -/
@[simp] theorem freeVars_ite (c t f : Expr) :
    freeVars (.ite c t f) = freeVars c ∪ freeVars t ∪ freeVars f := by simp [freeVars]
/-- Equation lemma for `freeVars` on `Expr.lam`. -/
@[simp] theorem freeVars_lam (x : String) (τ₁ τ₂ : Ty) (body : Expr) :
    freeVars (.lam x τ₁ τ₂ body) = (freeVars body).erase x := by simp [freeVars]
/-- Equation lemma for `freeVars` on `Expr.lamAnnot`. -/
@[simp] theorem freeVars_lamAnnot (x : String) (τ₁ τ₂ : Ty) (sp : GospelSpec) (body : Expr) :
    freeVars (.lamAnnot x τ₁ τ₂ sp body) = (freeVars body).erase x := by simp [freeVars]
/-- Equation lemma for `freeVars` on `Expr.app`. -/
@[simp] theorem freeVars_app (e₁ e₂ : Expr) :
    freeVars (.app e₁ e₂) = freeVars e₁ ∪ freeVars e₂ := by simp [freeVars]
/-- Equation lemma for `freeVarsList` on `[]`. -/
@[simp] theorem freeVarsList_nil : freeVarsList [] = ∅ := by simp [freeVarsList]
/-- Equation lemma for `freeVarsList` on cons. -/
@[simp] theorem freeVarsList_cons (e : Expr) (es : List Expr) :
    freeVarsList (e :: es) = freeVars e ∪ freeVarsList es := by simp [freeVarsList]
/-- Equation lemma for `freeVarsFields` on `[]`. -/
@[simp] theorem freeVarsFields_nil : freeVarsFields [] = ∅ := by simp [freeVarsFields]
/-- Equation lemma for `freeVarsFields` on cons. -/
@[simp] theorem freeVarsFields_cons (f : String) (e : Expr) (fs : List (String × Expr)) :
    freeVarsFields ((f, e) :: fs) = freeVars e ∪ freeVarsFields fs := by simp [freeVarsFields]
/-- Equation lemma for `freeVarsArms` on `[]`. -/
@[simp] theorem freeVarsArms_nil : freeVarsArms [] = ∅ := by simp [freeVarsArms]
/-- Equation lemma for `freeVarsArms` on cons. -/
@[simp] theorem freeVarsArms_cons (p : Pattern) (rhs : Expr) (arms : List (Pattern × Expr)) :
    freeVarsArms ((p, rhs) :: arms) =
      p.boundVarNames.foldr (fun k s ↦ s.erase k) (freeVars rhs) ∪ freeVarsArms arms := by
  simp [freeVarsArms]

/-- Section 4.1 example (`main.tex:268-272`): free variables of `x + y` are `{"x", "y"}`. -/
theorem freeVars_section4_add :
    freeVars (.binOp .add (.var "x") (.var "y")) = {"x", "y"} := by
  ext v; simp [Finset.mem_insert, Finset.mem_singleton]

/-- Section 4.1 example (`main.tex:278-280`): free variables of
`fun (x : int) (z : int) : int -> x + y` are `{"y"}`. -/
theorem freeVars_section4_lam :
    freeVars (multiLam [("x", .int), ("z", .int)] .int (.binOp .add (.var "x") (.var "y"))) =
      {"y"} := by
  ext v
  simp only [multiLam, freeVars_lam, freeVars_binOp, freeVars_var, Finset.mem_erase,
    Finset.mem_union, Finset.mem_singleton]
  constructor
  · rintro ⟨hx, hz, (rfl | rfl)⟩
    · exact absurd rfl hx
    · rfl
  · intro hv; subst hv; exact ⟨by decide, by decide, Or.inr rfl⟩

/-- Insert `x` into `xs` if not already present (helper for `freeVarList`). -/
@[expose]
def listInsertUnique (x : String) (xs : List String) : List String :=
  if x ∈ xs then xs else x :: xs

/-- Deduplicated union of two string lists (helper for `freeVarList`). -/
@[expose]
def listUnionUnique (xs ys : List String) : List String :=
  xs.foldr listInsertUnique ys

/-- Remove all occurrences of `x` from `xs` (helper for `freeVarList`). -/
@[expose]
def listEraseAll (x : String) (xs : List String) : List String :=
  xs.filter (fun y ↦ decide (y ≠ x))

mutual
  /-- Computable deduplicated list of free variables of an expression, used by `defuncExprWith`
  to populate captured closure fields in deterministic order. -/
  @[expose]
  def freeVarList : Expr → List String
    | .unit => []
    | .var x => [x]
    | .nil _ => []
    | .intLit _ => []
    | .boolLit _ => []
    | .floatLit _ => []
    | .pair e₁ e₂ => listUnionUnique (freeVarList e₁) (freeVarList e₂)
    | .tuple es => freeVarListExprs es
    | .adtCtor _ _ es => freeVarListExprs es
    | .record _ _ fs => freeVarListFields fs
    | .proj e _ => freeVarList e
    | .binOp _ e₁ e₂ => listUnionUnique (freeVarList e₁) (freeVarList e₂)
    | .cons e₁ e₂ => listUnionUnique (freeVarList e₁) (freeVarList e₂)
    | .seq e₁ e₂ => listUnionUnique (freeVarList e₁) (freeVarList e₂)
    | .letIn x _ e₁ e₂ => listUnionUnique (freeVarList e₁) (listEraseAll x (freeVarList e₂))
    | .letRec fn x _ _ body rest =>
        listUnionUnique (listEraseAll fn (listEraseAll x (freeVarList body)))
          (listEraseAll fn (freeVarList rest))
    | .matchList s nb hx hxs cb =>
        listUnionUnique (listUnionUnique (freeVarList s) (freeVarList nb))
          (listEraseAll hx (listEraseAll hxs (freeVarList cb)))
    | .matchExpr scrut arms => listUnionUnique (freeVarList scrut) (freeVarListArms arms)
    | .ite c t f =>
        listUnionUnique (listUnionUnique (freeVarList c) (freeVarList t)) (freeVarList f)
    | .lam x _ _ body => listEraseAll x (freeVarList body)
    | .lamAnnot x _ _ _ body => listEraseAll x (freeVarList body)
    | .app e₁ e₂ => listUnionUnique (freeVarList e₁) (freeVarList e₂)

  /-- Deduplicated free variables of an expression list. -/
  @[expose]
  def freeVarListExprs : List Expr → List String
    | [] => []
    | e :: es => listUnionUnique (freeVarList e) (freeVarListExprs es)

  /-- Deduplicated free variables of record field expressions. -/
  @[expose]
  def freeVarListFields : List (String × Expr) → List String
    | [] => []
    | (_, e) :: fs => listUnionUnique (freeVarList e) (freeVarListFields fs)

  /-- Deduplicated free variables of pattern-match arms. -/
  @[expose]
  def freeVarListArms : List (Pattern × Expr) → List String
    | [] => []
    | (p, rhs) :: arms =>
        listUnionUnique (p.boundVarNames.foldr listEraseAll (freeVarList rhs))
          (freeVarListArms arms)
end

/-! ### Monomorphic Type System and `inferType` -/

/-- Expected argument and return types of each binary operator (`main.tex:744-757`). -/
@[expose]
def BinOp.sig : BinOp → Ty × Ty × Ty
  | .add | .sub | .mul | .div => (.int, .int, .int)
  | .fadd | .fsub | .fmul | .fdiv => (.float, .float, .float)
  | .and | .or => (.bool, .bool, .bool)
  | .eq => (.int, .int, .bool)

mutual
  /-- Syntax-directed pattern type checker returning the resolved bound-variable types in
  pattern traversal order (`c.vars`, `main.tex:728-743`). -/
  @[expose]
  def checkPattern (Δ : TypeEnv) : Pattern → Ty → Option (List (String × Ty))
    | .unit, .unit => some []
    | .wildcard, _ => some []
    | .var x τ', τ =>
        let τr := Δ.resolveTy τ'
        if τr = τ then some [(x, τr)] else none
    | .intLit _, .int => some []
    | .boolLit _, .bool => some []
    | .floatLit _, .float => some []
    | .nil, .list _ => some []
    | .cons p₁ p₂, .list τElem =>
        match checkPattern Δ p₁ τElem, checkPattern Δ p₂ (.list τElem) with
        | some b₁, some b₂ => some (b₁ ++ b₂)
        | _, _ => none
    | .tuple ps, .tuple τs => checkPatternList Δ ps τs
    | .tuple [p₁, p₂], .prod τ₁ τ₂ =>
        match checkPattern Δ p₁ τ₁, checkPattern Δ p₂ τ₂ with
        | some b₁, some b₂ => some (b₁ ++ b₂)
        | _, _ => none
    | .ctor name tyArgs ps, .named tyName argTys =>
        let tyArgs' := tyArgs.map Δ.resolveTy
        if tyArgs' = argTys then
          match assocLookup Δ.ctors name with
          | some (params, declTyName, fieldTys) =>
              if declTyName = tyName ∧ params.length = tyArgs'.length then
                let instTys :=
                  fieldTys.map (fun t ↦ Δ.resolveTy (substTy (params.zip tyArgs') t))
                checkPatternList Δ ps instTys
              else none
          | none => none
        else none
    | _, _ => none

  /-- Pointwise pattern type checker against a list of expected types. -/
  @[expose]
  def checkPatternList (Δ : TypeEnv) : List Pattern → List Ty → Option (List (String × Ty))
    | [], [] => some []
    | p :: ps, τ :: τs =>
        match checkPattern Δ p τ, checkPatternList Δ ps τs with
        | some b, some bs => some (b ++ bs)
        | _, _ => none
    | _, _ => none
end

mutual
  /-- Monomorphic typing judgment `Δ; Γ ⊢ e : τ` for the full Appendix E core language. -/
  inductive HasTypeWith (Δ : TypeEnv) : VarTypeEnv → Expr → Ty → Prop where
    /-- `Γ ⊢ () : unit`. -/
    | unit (Γ : VarTypeEnv) : HasTypeWith Δ Γ .unit .unit
    /-- Variable typing via `varType[x].top()`. -/
    | var {Γ : VarTypeEnv} {x : String} {τ : Ty} (h : Γ.top x = some τ) :
        HasTypeWith Δ Γ (.var x) τ
    /-- Typed empty list. -/
    | nil (Γ : VarTypeEnv) (τ : Ty) : HasTypeWith Δ Γ (.nil τ) (.list (Δ.resolveTy τ))
    /-- Integer literal. -/
    | intLit (Γ : VarTypeEnv) (n : ℤ) : HasTypeWith Δ Γ (.intLit n) .int
    /-- Boolean literal. -/
    | boolLit (Γ : VarTypeEnv) (b : Bool) : HasTypeWith Δ Γ (.boolLit b) .bool
    /-- Floating-point literal. -/
    | floatLit (Γ : VarTypeEnv) (q : ℚ) : HasTypeWith Δ Γ (.floatLit q) .float
    /-- Pair introduction. -/
    | pair {Γ : VarTypeEnv} {e₁ e₂ : Expr} {τ₁ τ₂ : Ty}
        (h₁ : HasTypeWith Δ Γ e₁ τ₁) (h₂ : HasTypeWith Δ Γ e₂ τ₂) :
        HasTypeWith Δ Γ (.pair e₁ e₂) (.prod τ₁ τ₂)
    /-- General `n`-tuple introduction. -/
    | tuple {Γ : VarTypeEnv} {es : List Expr} {τs : List Ty}
        (hes : HasTypeList Δ Γ es τs) :
        HasTypeWith Δ Γ (.tuple es) (.tuple τs)
    /-- ADT constructor application. -/
    | adtCtor {Γ : VarTypeEnv} {c tyName : String} {tyArgs : List Ty} {es : List Expr}
        {params : List String} {fieldTys : List Ty}
        (hlk : assocLookup Δ.ctors c = some (params, tyName, fieldTys))
        (hlen : params.length = tyArgs.length)
        (hes : HasTypeList Δ Γ es
          (fieldTys.map (fun t ↦ Δ.resolveTy (substTy (params.zip (tyArgs.map Δ.resolveTy)) t)))) :
        HasTypeWith Δ Γ (.adtCtor c tyArgs es) (.named tyName (tyArgs.map Δ.resolveTy))
    /-- Record construction. -/
    | record {Γ : VarTypeEnv} {tyName : String} {tyArgs : List Ty}
        {fields : List (String × Expr)} {params : List String}
        {declFields : List (String × Ty)}
        (hlk : assocLookup Δ.records tyName = some (params, declFields))
        (hlen : params.length = tyArgs.length)
        (hnames : fields.map Prod.fst = declFields.map Prod.fst)
        (hes : HasTypeList Δ Γ (fields.map Prod.snd)
          (declFields.map (fun p ↦
            Δ.resolveTy (substTy (params.zip (tyArgs.map Δ.resolveTy)) p.2)))) :
        HasTypeWith Δ Γ (.record tyName tyArgs fields) (.named tyName (tyArgs.map Δ.resolveTy))
    /-- Record field projection. -/
    | proj {Γ : VarTypeEnv} {e : Expr} {field tyName : String} {tyArgs : List Ty}
        {params : List String} {declFields : List (String × Ty)} {fieldTy : Ty}
        (he : HasTypeWith Δ Γ e (.named tyName tyArgs))
        (hlk : assocLookup Δ.records tyName = some (params, declFields))
        (hlen : params.length = tyArgs.length)
        (hfld : assocLookup declFields field = some fieldTy) :
        HasTypeWith Δ Γ (.proj e field) (Δ.resolveTy (substTy (params.zip tyArgs) fieldTy))
    /-- Binary operator application. -/
    | binOp {Γ : VarTypeEnv} {op : BinOp} {e₁ e₂ : Expr}
        (h₁ : HasTypeWith Δ Γ e₁ op.sig.1) (h₂ : HasTypeWith Δ Γ e₂ op.sig.2.1) :
        HasTypeWith Δ Γ (.binOp op e₁ e₂) op.sig.2.2
    /-- List cons. -/
    | cons {Γ : VarTypeEnv} {e₁ e₂ : Expr} {τ : Ty}
        (h₁ : HasTypeWith Δ Γ e₁ τ) (h₂ : HasTypeWith Δ Γ e₂ (.list τ)) :
        HasTypeWith Δ Γ (.cons e₁ e₂) (.list τ)
    /-- Sequencing `e₁ ; e₂` (returns type of `e₂`). -/
    | seq {Γ : VarTypeEnv} {e₁ e₂ : Expr} {τ₁ τ₂ : Ty}
        (h₁ : HasTypeWith Δ Γ e₁ τ₁) (h₂ : HasTypeWith Δ Γ e₂ τ₂) :
        HasTypeWith Δ Γ (.seq e₁ e₂) τ₂
    /-- Monomorphic `let x : τ₁ = e₁ in e₂`. -/
    | letIn {Γ : VarTypeEnv} {x : String} {τ₁ τ₂ : Ty} {e₁ e₂ : Expr}
        (h₁ : HasTypeWith Δ Γ e₁ (Δ.resolveTy τ₁))
        (h₂ : HasTypeWith Δ (Γ.push x (Δ.resolveTy τ₁)) e₂ τ₂) :
        HasTypeWith Δ Γ (.letIn x τ₁ e₁ e₂) τ₂
    /-- Recursive function binding `let rec fn (x : τ₁) : τ₂ = body in rest`. -/
    | letRec {Γ : VarTypeEnv} {fn x : String} {τ₁ τ₂ τ : Ty} {body rest : Expr}
        (hb : HasTypeWith Δ ((Γ.push fn (.arrow (Δ.resolveTy τ₁) (Δ.resolveTy τ₂))).push x
          (Δ.resolveTy τ₁)) body (Δ.resolveTy τ₂))
        (hr : HasTypeWith Δ (Γ.push fn (.arrow (Δ.resolveTy τ₁) (Δ.resolveTy τ₂))) rest τ) :
        HasTypeWith Δ Γ (.letRec fn x τ₁ τ₂ body rest) τ
    /-- List pattern match. -/
    | matchList {Γ : VarTypeEnv} {s nb cb : Expr} {hx hxs : String} {τElem τ : Ty}
        (hs : HasTypeWith Δ Γ s (.list τElem)) (hn : HasTypeWith Δ Γ nb τ)
        (hc : HasTypeWith Δ ((Γ.push hx τElem).push hxs (.list τElem)) cb τ) :
        HasTypeWith Δ Γ (.matchList s nb hx hxs cb) τ
    /-- General pattern match `match scrut with (| p -> rhs)+`. -/
    | matchExpr {Γ : VarTypeEnv} {scrut : Expr} {arms : List (Pattern × Expr)} {τScr τ : Ty}
        (hs : HasTypeWith Δ Γ scrut τScr)
        (hne : arms ≠ [])
        (harms : HasTypeArms Δ Γ arms τScr τ) :
        HasTypeWith Δ Γ (.matchExpr scrut arms) τ
    /-- Conditional expression. -/
    | ite {Γ : VarTypeEnv} {c t f : Expr} {τ : Ty}
        (hc : HasTypeWith Δ Γ c .bool) (ht : HasTypeWith Δ Γ t τ) (hf : HasTypeWith Δ Γ f τ) :
        HasTypeWith Δ Γ (.ite c t f) τ
    /-- Typed lambda abstraction. -/
    | lam {Γ : VarTypeEnv} {x : String} {τ₁ τ₂ : Ty} {body : Expr}
        (hb : HasTypeWith Δ (Γ.push x (Δ.resolveTy τ₁)) body (Δ.resolveTy τ₂)) :
        HasTypeWith Δ Γ (.lam x τ₁ τ₂ body) (.arrow (Δ.resolveTy τ₁) (Δ.resolveTy τ₂))
    /-- GOSPEL-annotated lambda abstraction. -/
    | lamAnnot {Γ : VarTypeEnv} {x : String} {τ₁ τ₂ : Ty} {sp : GospelSpec} {body : Expr}
        (hb : HasTypeWith Δ (Γ.push x (Δ.resolveTy τ₁)) body (Δ.resolveTy τ₂)) :
        HasTypeWith Δ Γ (.lamAnnot x τ₁ τ₂ sp body) (.arrow (Δ.resolveTy τ₁) (Δ.resolveTy τ₂))
    /-- Function application. -/
    | app {Γ : VarTypeEnv} {e₁ e₂ : Expr} {τ₁ τ₂ : Ty}
        (h₁ : HasTypeWith Δ Γ e₁ (.arrow τ₁ τ₂)) (h₂ : HasTypeWith Δ Γ e₂ τ₁) :
        HasTypeWith Δ Γ (.app e₁ e₂) τ₂

  /-- Pointwise typing judgment for expression lists. -/
  inductive HasTypeList (Δ : TypeEnv) : VarTypeEnv → List Expr → List Ty → Prop where
    | nil (Γ : VarTypeEnv) : HasTypeList Δ Γ [] []
    | cons {Γ : VarTypeEnv} {e : Expr} {es : List Expr} {τ : Ty} {τs : List Ty}
        (he : HasTypeWith Δ Γ e τ) (hes : HasTypeList Δ Γ es τs) :
        HasTypeList Δ Γ (e :: es) (τ :: τs)

  /-- Typing judgment for general pattern-match arms. -/
  inductive HasTypeArms (Δ : TypeEnv) :
      VarTypeEnv → List (Pattern × Expr) → Ty → Ty → Prop where
    | nil (Γ : VarTypeEnv) (τScr τ : Ty) : HasTypeArms Δ Γ [] τScr τ
    | cons {Γ : VarTypeEnv} {p : Pattern} {rhs : Expr} {arms : List (Pattern × Expr)}
        {τScr τ : Ty} {binds : List (String × Ty)}
        (hpat : checkPattern Δ p τScr = some binds)
        (hrhs : HasTypeWith Δ (Γ.pushMany binds) rhs τ)
        (harms : HasTypeArms Δ Γ arms τScr τ) :
        HasTypeArms Δ Γ ((p, rhs) :: arms) τScr τ
end

/-- Monomorphic typing judgment `Γ ⊢ e : τ` relative to the empty type-declaration environment. -/
abbrev HasType := HasTypeWith TypeEnv.empty

mutual
  /-- Computable syntax-directed type checker computing `e.type` (`consumeArg` on applications,
  Appendix E `main.tex:662-716`). -/
  @[expose]
  def inferTypeWith (Δ : TypeEnv) (Γ : VarTypeEnv) : Expr → Option Ty
    | .unit => some .unit
    | .var x => Γ.top x
    | .nil τ => some (.list (Δ.resolveTy τ))
    | .intLit _ => some .int
    | .boolLit _ => some .bool
    | .floatLit _ => some .float
    | .pair e₁ e₂ =>
        match inferTypeWith Δ Γ e₁, inferTypeWith Δ Γ e₂ with
        | some τ₁, some τ₂ => some (.prod τ₁ τ₂)
        | _, _ => none
    | .tuple es => (inferTypeList Δ Γ es).map Ty.tuple
    | .adtCtor c tyArgs es =>
        let tyArgs' := tyArgs.map Δ.resolveTy
        match assocLookup Δ.ctors c with
        | some (params, tyName, fieldTys) =>
            if params.length = tyArgs'.length then
              match inferTypeList Δ Γ es with
              | some argTys =>
                  let expected :=
                    fieldTys.map (fun t ↦ Δ.resolveTy (substTy (params.zip tyArgs') t))
                  if argTys = expected then some (.named tyName tyArgs') else none
              | none => none
            else none
        | none => none
    | .record tyName tyArgs fields =>
        let tyArgs' := tyArgs.map Δ.resolveTy
        match assocLookup Δ.records tyName with
        | some (params, declFields) =>
            if params.length = tyArgs'.length ∧ fields.map Prod.fst = declFields.map Prod.fst then
              match inferTypeFields Δ Γ fields with
              | some fieldTys =>
                  let expected := declFields.map (fun p ↦
                    Δ.resolveTy (substTy (params.zip tyArgs') p.2))
                  if fieldTys = expected then some (.named tyName tyArgs') else none
              | none => none
            else none
        | none => none
    | .proj e field =>
        match inferTypeWith Δ Γ e with
        | some (.named tyName tyArgs) =>
            match assocLookup Δ.records tyName with
            | some (params, declFields) =>
                if params.length = tyArgs.length then
                  match assocLookup declFields field with
                  | some fieldTy => some (Δ.resolveTy (substTy (params.zip tyArgs) fieldTy))
                  | none => none
                else none
            | none => none
        | _ => none
    | .binOp op e₁ e₂ =>
        match inferTypeWith Δ Γ e₁, inferTypeWith Δ Γ e₂ with
        | some τ₁, some τ₂ =>
            if τ₁ = op.sig.1 ∧ τ₂ = op.sig.2.1 then some op.sig.2.2 else none
        | _, _ => none
    | .cons e₁ e₂ =>
        match inferTypeWith Δ Γ e₁, inferTypeWith Δ Γ e₂ with
        | some τ₁, some τ₂ => if τ₂ = .list τ₁ then some (.list τ₁) else none
        | _, _ => none
    | .seq e₁ e₂ =>
        match inferTypeWith Δ Γ e₁ with
        | some _ => inferTypeWith Δ Γ e₂
        | none => none
    | .letIn x τ₁ e₁ e₂ =>
        let τ₁r := Δ.resolveTy τ₁
        match inferTypeWith Δ Γ e₁ with
        | some τ₁' => if τ₁' = τ₁r then inferTypeWith Δ (Γ.push x τ₁r) e₂ else none
        | none => none
    | .letRec fn x τ₁ τ₂ body rest =>
        let τ₁r := Δ.resolveTy τ₁
        let τ₂r := Δ.resolveTy τ₂
        let Γfn := Γ.push fn (.arrow τ₁r τ₂r)
        match inferTypeWith Δ (Γfn.push x τ₁r) body with
        | some τb => if τb = τ₂r then inferTypeWith Δ Γfn rest else none
        | none => none
    | .matchList s nb hx hxs cb =>
        match inferTypeWith Δ Γ s with
        | some (.list τElem) =>
            match inferTypeWith Δ Γ nb,
                inferTypeWith Δ ((Γ.push hx τElem).push hxs (.list τElem)) cb with
            | some τn, some τc => if τn = τc then some τn else none
            | _, _ => none
        | _ => none
    | .matchExpr scrut arms =>
        match inferTypeWith Δ Γ scrut with
        | some τScr =>
            match arms with
            | [] => none
            | _ :: _ =>
                match inferTypeArms Δ Γ arms τScr with
                | some (some τRes) => some τRes
                | _ => none
        | none => none
    | .ite c t f =>
        match inferTypeWith Δ Γ c, inferTypeWith Δ Γ t, inferTypeWith Δ Γ f with
        | some .bool, some τt, some τf => if τt = τf then some τt else none
        | _, _, _ => none
    | .lam x τ₁ τ₂ body =>
        let τ₁r := Δ.resolveTy τ₁
        let τ₂r := Δ.resolveTy τ₂
        match inferTypeWith Δ (Γ.push x τ₁r) body with
        | some τb => if τb = τ₂r then some (.arrow τ₁r τ₂r) else none
        | none => none
    | .lamAnnot x τ₁ τ₂ _ body =>
        let τ₁r := Δ.resolveTy τ₁
        let τ₂r := Δ.resolveTy τ₂
        match inferTypeWith Δ (Γ.push x τ₁r) body with
        | some τb => if τb = τ₂r then some (.arrow τ₁r τ₂r) else none
        | none => none
    | .app e₁ e₂ =>
        match inferTypeWith Δ Γ e₁, inferTypeWith Δ Γ e₂ with
        | some (.arrow τ₁ τ₂), some τa => if τa = τ₁ then some τ₂ else none
        | _, _ => none

  /-- Pointwise syntax-directed type inference for expression lists. -/
  @[expose]
  def inferTypeList (Δ : TypeEnv) (Γ : VarTypeEnv) : List Expr → Option (List Ty)
    | [] => some []
    | e :: es =>
        match inferTypeWith Δ Γ e, inferTypeList Δ Γ es with
        | some τ, some τs => some (τ :: τs)
        | _, _ => none

  /-- Pointwise syntax-directed type inference for record field expressions. -/
  @[expose]
  def inferTypeFields (Δ : TypeEnv) (Γ : VarTypeEnv) : List (String × Expr) → Option (List Ty)
    | [] => some []
    | (_, e) :: fs =>
        match inferTypeWith Δ Γ e, inferTypeFields Δ Γ fs with
        | some τ, some τs => some (τ :: τs)
        | _, _ => none

  /-- Syntax-directed type inference for pattern-match arms (`none` on error, `some none` on
  empty list, `some (some τ)` when all arms agree on `τ`). -/
  @[expose]
  def inferTypeArms (Δ : TypeEnv) (Γ : VarTypeEnv) :
      List (Pattern × Expr) → Ty → Option (Option Ty)
    | [], _ => some none
    | (p, rhs) :: arms, τScr =>
        match checkPattern Δ p τScr with
        | some binds =>
            match inferTypeWith Δ (Γ.pushMany binds) rhs, inferTypeArms Δ Γ arms τScr with
            | some τ, some none => some (some τ)
            | some τ, some (some τ') => if τ = τ' then some (some τ) else none
            | _, _ => none
        | none => none
end

/-- Computable type checker relative to `TypeEnv.empty`. -/
abbrev inferType := inferTypeWith TypeEnv.empty

/-! ### Public Equation Lemmas for Downstream Modules -/

/-- Equation lemma for `Pattern.boundVars` on `unit`. -/
@[simp] theorem Pattern.boundVars_unit : Pattern.boundVars .unit = [] := by
  simp [Pattern.boundVars]
/-- Equation lemma for `Pattern.boundVars` on `wildcard`. -/
@[simp] theorem Pattern.boundVars_wildcard : Pattern.boundVars .wildcard = [] := by
  simp [Pattern.boundVars]
/-- Equation lemma for `Pattern.boundVars` on `var`. -/
@[simp] theorem Pattern.boundVars_var (x : String) (τ : Ty) :
    Pattern.boundVars (.var x τ) = [(x, τ)] := by
  simp [Pattern.boundVars]
/-- Equation lemma for `Pattern.boundVars` on `intLit`. -/
@[simp] theorem Pattern.boundVars_intLit (n : ℤ) : Pattern.boundVars (.intLit n) = [] := by
  simp [Pattern.boundVars]
/-- Equation lemma for `Pattern.boundVars` on `boolLit`. -/
@[simp] theorem Pattern.boundVars_boolLit (b : Bool) : Pattern.boundVars (.boolLit b) = [] := by
  simp [Pattern.boundVars]
/-- Equation lemma for `Pattern.boundVars` on `floatLit`. -/
@[simp] theorem Pattern.boundVars_floatLit (q : ℚ) : Pattern.boundVars (.floatLit q) = [] := by
  simp [Pattern.boundVars]
/-- Equation lemma for `Pattern.boundVars` on `nil`. -/
@[simp] theorem Pattern.boundVars_nil : Pattern.boundVars .nil = [] := by
  simp [Pattern.boundVars]
/-- Equation lemma for `Pattern.boundVars` on `cons`. -/
@[simp] theorem Pattern.boundVars_cons (p₁ p₂ : Pattern) :
    Pattern.boundVars (.cons p₁ p₂) = p₁.boundVars ++ p₂.boundVars := by
  simp [Pattern.boundVars]
/-- Equation lemma for `Pattern.boundVars` on `tuple`. -/
@[simp] theorem Pattern.boundVars_tuple (ps : List Pattern) :
    Pattern.boundVars (.tuple ps) = ps.flatMap Pattern.boundVars := by
  simp [Pattern.boundVars, Pattern.boundVarsList_eq_flatMap]
/-- Equation lemma for `Pattern.boundVars` on `ctor`. -/
@[simp] theorem Pattern.boundVars_ctor (c : String) (tyArgs : List Ty) (ps : List Pattern) :
    Pattern.boundVars (.ctor c tyArgs ps) = ps.flatMap Pattern.boundVars := by
  simp [Pattern.boundVars, Pattern.boundVarsList_eq_flatMap]

/-- Characterization of `Pattern.boundVarNames`. -/
theorem Pattern.boundVarNames_def (p : Pattern) :
    p.boundVarNames = p.boundVars.map Prod.fst := rfl

/-- Equation lemma for `Pattern.boundVarNames` on `unit`. -/
@[simp] theorem Pattern.boundVarNames_unit : Pattern.boundVarNames .unit = [] := by
  simp [Pattern.boundVarNames]
/-- Equation lemma for `Pattern.boundVarNames` on `wildcard`. -/
@[simp] theorem Pattern.boundVarNames_wildcard : Pattern.boundVarNames .wildcard = [] := by
  simp [Pattern.boundVarNames]
/-- Equation lemma for `Pattern.boundVarNames` on `var`. -/
@[simp] theorem Pattern.boundVarNames_var (x : String) (τ : Ty) :
    Pattern.boundVarNames (.var x τ) = [x] := by
  simp [Pattern.boundVarNames]
/-- Equation lemma for `Pattern.boundVarNames` on `intLit`. -/
@[simp] theorem Pattern.boundVarNames_intLit (n : ℤ) :
    Pattern.boundVarNames (.intLit n) = [] := by
  simp [Pattern.boundVarNames]
/-- Equation lemma for `Pattern.boundVarNames` on `boolLit`. -/
@[simp] theorem Pattern.boundVarNames_boolLit (b : Bool) :
    Pattern.boundVarNames (.boolLit b) = [] := by
  simp [Pattern.boundVarNames]
/-- Equation lemma for `Pattern.boundVarNames` on `floatLit`. -/
@[simp] theorem Pattern.boundVarNames_floatLit (q : ℚ) :
    Pattern.boundVarNames (.floatLit q) = [] := by
  simp [Pattern.boundVarNames]
/-- Equation lemma for `Pattern.boundVarNames` on `nil`. -/
@[simp] theorem Pattern.boundVarNames_nil : Pattern.boundVarNames .nil = [] := by
  simp [Pattern.boundVarNames]
/-- Equation lemma for `Pattern.boundVarNames` on `cons`. -/
@[simp] theorem Pattern.boundVarNames_cons (p₁ p₂ : Pattern) :
    Pattern.boundVarNames (.cons p₁ p₂) = p₁.boundVarNames ++ p₂.boundVarNames := by
  simp [Pattern.boundVarNames, List.map_append]
/-- Equation lemma for `Pattern.boundVarNames` on `tuple`. -/
@[simp] theorem Pattern.boundVarNames_tuple (ps : List Pattern) :
    Pattern.boundVarNames (.tuple ps) = (ps.flatMap Pattern.boundVars).map Prod.fst := by
  simp [Pattern.boundVarNames]
/-- Equation lemma for `Pattern.boundVarNames` on `ctor`. -/
@[simp] theorem Pattern.boundVarNames_ctor (c : String) (tyArgs : List Ty) (ps : List Pattern) :
    Pattern.boundVarNames (.ctor c tyArgs ps) =
      (ps.flatMap Pattern.boundVars).map Prod.fst := by
  simp [Pattern.boundVarNames]

/-- Equation lemma for `VarTypeEnv.pushMany` on `[]`. -/
@[simp] theorem VarTypeEnv.pushMany_nil (Γ : VarTypeEnv) : Γ.pushMany [] = Γ := rfl
/-- Equation lemma for `VarTypeEnv.pushMany` on cons. -/
@[simp] theorem VarTypeEnv.pushMany_cons (Γ : VarTypeEnv) (x : String) (τ : Ty)
    (rest : List (String × Ty)) :
    Γ.pushMany ((x, τ) :: rest) = (Γ.push x τ).pushMany rest := rfl

/-- Equation lemma for `assocLookup` on `[]`. -/
@[simp] theorem assocLookup_nil {α : Type*} (key : String) :
    assocLookup ([] : List (String × α)) key = none := rfl
/-- Equation lemma for `assocLookup` on cons. -/
theorem assocLookup_cons {α : Type*} (k : String) (v : α) (rest : List (String × α))
    (key : String) :
    assocLookup ((k, v) :: rest) key = if k = key then some v else assocLookup rest key := rfl

/-- Equation lemma for `TypeEnv.resolveTy` on `Ty.unit`. -/
@[simp] theorem TypeEnv.resolveTy_unit (Δ : TypeEnv) : Δ.resolveTy .unit = .unit := by
  simp [TypeEnv.resolveTy]
/-- Equation lemma for `TypeEnv.resolveTy` on `Ty.int`. -/
@[simp] theorem TypeEnv.resolveTy_int (Δ : TypeEnv) : Δ.resolveTy .int = .int := by
  simp [TypeEnv.resolveTy]
/-- Equation lemma for `TypeEnv.resolveTy` on `Ty.bool`. -/
@[simp] theorem TypeEnv.resolveTy_bool (Δ : TypeEnv) : Δ.resolveTy .bool = .bool := by
  simp [TypeEnv.resolveTy]
/-- Equation lemma for `TypeEnv.resolveTy` on `Ty.float`. -/
@[simp] theorem TypeEnv.resolveTy_float (Δ : TypeEnv) : Δ.resolveTy .float = .float := by
  simp [TypeEnv.resolveTy]
/-- Equation lemma for `TypeEnv.resolveTy` on `Ty.list`. -/
@[simp] theorem TypeEnv.resolveTy_list (Δ : TypeEnv) (t : Ty) :
    Δ.resolveTy (.list t) = .list (Δ.resolveTy t) := by
  simp [TypeEnv.resolveTy]
/-- Equation lemma for `TypeEnv.resolveTy` on `Ty.prod`. -/
@[simp] theorem TypeEnv.resolveTy_prod (Δ : TypeEnv) (a b : Ty) :
    Δ.resolveTy (.prod a b) = .prod (Δ.resolveTy a) (Δ.resolveTy b) := by
  simp [TypeEnv.resolveTy]
/-- Equation lemma for `TypeEnv.resolveTy` on `Ty.tuple`. -/
@[simp] theorem TypeEnv.resolveTy_tuple (Δ : TypeEnv) (ts : List Ty) :
    Δ.resolveTy (.tuple ts) = .tuple (ts.map Δ.resolveTy) := by
  simp [TypeEnv.resolveTy, TypeEnv.resolveTyList_eq_map]
/-- Equation lemma for `TypeEnv.resolveTy` on `Ty.tvar`. -/
@[simp] theorem TypeEnv.resolveTy_tvar (Δ : TypeEnv) (s : String) :
    Δ.resolveTy (.tvar s) = .tvar s := by
  simp [TypeEnv.resolveTy]
/-- Equation lemma for `TypeEnv.resolveTy` on `Ty.arrow`. -/
@[simp] theorem TypeEnv.resolveTy_arrow (Δ : TypeEnv) (a b : Ty) :
    Δ.resolveTy (.arrow a b) = .arrow (Δ.resolveTy a) (Δ.resolveTy b) := by
  simp [TypeEnv.resolveTy]

/-- Equation lemma for `TypeEnv.resolveTy` on `Ty.named`. -/
theorem TypeEnv.resolveTy_named (Δ : TypeEnv) (name : String) (args : List Ty) :
    Δ.resolveTy (.named name args) =
      let args' := args.map Δ.resolveTy
      match assocLookup Δ.aliases name with
      | some (params, rhs) =>
          if params.length = args'.length then substTy (params.zip args') rhs
          else .named name args'
      | none => .named name args' := by
  simp [TypeEnv.resolveTy, TypeEnv.resolveTyList_eq_map]

/-- Equation lemma for `listInsertUnique`. -/
theorem listInsertUnique_eq (x : String) (xs : List String) :
    listInsertUnique x xs = if x ∈ xs then xs else x :: xs := rfl

/-- Equation lemma for `listUnionUnique` on `[]`. -/
@[simp] theorem listUnionUnique_nil (ys : List String) : listUnionUnique [] ys = ys := rfl

/-- Equation lemma for `listUnionUnique` on cons. -/
@[simp] theorem listUnionUnique_cons (x : String) (xs ys : List String) :
    listUnionUnique (x :: xs) ys = listInsertUnique x (listUnionUnique xs ys) := rfl

/-- Equation lemma for `listEraseAll`. -/
theorem listEraseAll_eq (x : String) (xs : List String) :
    listEraseAll x xs = xs.filter (fun y ↦ decide (y ≠ x)) := rfl

/-- Equation lemma for `BinOp.sig` on `.add`. -/
@[simp] theorem BinOp.sig_add : BinOp.sig .add = (.int, .int, .int) := rfl
/-- Equation lemma for `BinOp.sig` on `.sub`. -/
@[simp] theorem BinOp.sig_sub : BinOp.sig .sub = (.int, .int, .int) := rfl
/-- Equation lemma for `BinOp.sig` on `.mul`. -/
@[simp] theorem BinOp.sig_mul : BinOp.sig .mul = (.int, .int, .int) := rfl
/-- Equation lemma for `BinOp.sig` on `.div`. -/
@[simp] theorem BinOp.sig_div : BinOp.sig .div = (.int, .int, .int) := rfl
/-- Equation lemma for `BinOp.sig` on `.fadd`. -/
@[simp] theorem BinOp.sig_fadd : BinOp.sig .fadd = (.float, .float, .float) := rfl
/-- Equation lemma for `BinOp.sig` on `.fsub`. -/
@[simp] theorem BinOp.sig_fsub : BinOp.sig .fsub = (.float, .float, .float) := rfl
/-- Equation lemma for `BinOp.sig` on `.fmul`. -/
@[simp] theorem BinOp.sig_fmul : BinOp.sig .fmul = (.float, .float, .float) := rfl
/-- Equation lemma for `BinOp.sig` on `.fdiv`. -/
@[simp] theorem BinOp.sig_fdiv : BinOp.sig .fdiv = (.float, .float, .float) := rfl
/-- Equation lemma for `BinOp.sig` on `.and`. -/
@[simp] theorem BinOp.sig_and : BinOp.sig .and = (.bool, .bool, .bool) := rfl
/-- Equation lemma for `BinOp.sig` on `.or`. -/
@[simp] theorem BinOp.sig_or : BinOp.sig .or = (.bool, .bool, .bool) := rfl
/-- Equation lemma for `BinOp.sig` on `.eq`. -/
@[simp] theorem BinOp.sig_eq : BinOp.sig .eq = (.int, .int, .bool) := rfl

end Papers.arxiv_2011_14044
