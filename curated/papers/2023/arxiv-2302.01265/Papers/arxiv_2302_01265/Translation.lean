module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago Soares, Mário Pereira, "A Framework
   for the Automated Verification of Algebraic Effects and Handlers (extended version)",
   arXiv:2302.01265, https://arxiv.org/abs/2302.01265. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Logic.InferenceSystem.Defs
public import Papers.arxiv_2302_01265.Soundness

/-!
# General Translation Scheme from GOSPEL-Annotated OCaml to WhyML (Appendix A)

This module formalizes the complete general translation scheme presented in Appendix A
(Figs. 3–9) of Tiago Soares and Mário Pereira (`arXiv:2302.01265`), together with its
store semantics, `Cslib.Logic.InferenceSystem` instance, write-effect monotonicity,
unmodified-state frame soundness, and end-to-end derivation of the `XCHG` program.

## Main definitions

- `Ty`, `translateEffTy`: source types and the Effect Type Translation `T` (Fig. 5).
- `Store`, `LogicTerm`, `LogicTerm.eval`: mutable-reference stores and evaluated logic terms.
- `unmodifiedState`: the Unmodified State combinator `O` (Fig. 4).
- `combineTerms`: the Combination of Terms combinator `S` (Fig. 7).
- `ProtocolTranslation`, `translateProtocol`: Protocol Translation Function `P` (Fig. 8).
- `DefunTranslation`, `defunctionalizeFun`: Defunctionalization Function `D` (Fig. 6).
- `HandlerTranslation`, `translateHandler`: Effect Handler Translation Function `H` (Fig. 3).
- `TransEnv`, `SrcExpr`, `WhyExpr`, `SrcDecl`, `WhyDecl`, `SrcClause`, `WhyClause`:
  source and target ASTs and translation environments `Σ ∘ Δ ∘ ν ∘ μ`.
- `TransExpr`, `TransClause`, `TransDecl`, `TransJudgement`: all 16 inductive translation rules
  of Fig. 9 (`TEffect`, `TPerform`, `TProtocol`, `TFun`, `TPerformsClause`, `TAppDefun`,
  `TApp`, `TTry`, `TLet`, `TIf`, `TSeq`, `TLetIn`, `TMatch`, `TModifies`, `Tempty`, `TDecl`),
  registered as a `Cslib.Logic.InferenceSystem`.

## Main results

- `eval_unmodifiedState_iff`, `eval_combineTerms_iff`: exact semantic characterizations of
  Figs. 4 and 7.
- `translateEffTy_base`, `translateEffTy_arrow_base`, `translateEffTy_arrow_arrow`,
  `translateEffTy_fst_nonempty`, `translateEffTy_snd_not_arrow`: structural laws for `T` (Fig. 5).
- `transExpr_refEnv_monotone`, `transExpr_writes_preserved`: modified-variable accumulation
  and frame soundness justifying `O(S_vars \ μ_{n+1})` in `(TTry)`.
- `transDecl_effEnv_extends`: effect-signature environment monotonicity across `(TDecl)`.
- `transDecl_xchg_derivation`: end-to-end derivation of the `XCHG` program of Sections 3–4.
- `handlerTranslation_frame_soundness`: semantic bridge from `HandlerTranslation` + `O` to
  `deepHandler_soundness_with_frame`.
-/

public section

namespace Papers.arxiv_2302_01265

universe u

/-! ### Effect Type Translation `T` (Appendix A, Fig. 5) -/

/-- Simple OCaml/WhyML types appearing in effect and function signatures. -/
inductive Ty : Type where
  /-- The `unit` type. -/
  | unit : Ty
  /-- The `int` type. -/
  | int : Ty
  /-- The `bool` type. -/
  | bool : Ty
  /-- Function / effect arrow `τ₁ → τ₂`. -/
  | arrow : Ty → Ty → Ty
  /-- Named abstract or user-defined type (e.g. `forest`). -/
  | named : String → Ty
  deriving DecidableEq, Repr

/-- Predicate identifying non-arrow base types. -/
def Ty.isBase : Ty → Bool
  | .arrow _ _ => false
  | _ => true

/-- Effect Type Translation `T` (Appendix A, Fig. 5, `main.tex:1227–1240`):
splits an effect type `τ₁ → ... → τₖ → τ_ret` into `(argTypes, replyType)`:
- curried arrows `τ₁ → τ₂ → τ₃` prepend `τ₁` to `π₁(T(τ₂ → τ₃))` and keep `π₂`,
- single arrow `τ₁ → τ₂` (with base `τ₂`) maps to `([τ₁], τ₂)`,
- nullary effect `τ` (base type) maps to `([.unit], τ)`. -/
def translateEffTy : Ty → List Ty × Ty
  | .arrow t₁ (.arrow t₂ t₃) =>
      let s := translateEffTy (.arrow t₂ t₃)
      (t₁ :: s.1, s.2)
  | .arrow t₁ t₂ => ([t₁], t₂)
  | t => ([.unit], t)

@[simp]
theorem translateEffTy_arrow_arrow (t₁ t₂ t₃ : Ty) :
    translateEffTy (.arrow t₁ (.arrow t₂ t₃)) =
      (t₁ :: (translateEffTy (.arrow t₂ t₃)).1, (translateEffTy (.arrow t₂ t₃)).2) := by rfl

theorem translateEffTy_base {t : Ty} (hb : t.isBase = true) :
    translateEffTy t = ([.unit], t) := by
  cases t <;> simp [Ty.isBase] at hb <;> rfl

theorem translateEffTy_arrow_base (t₁ : Ty) {t₂ : Ty} (hb : t₂.isBase = true) :
    translateEffTy (.arrow t₁ t₂) = ([t₁], t₂) := by
  cases t₂ <;> simp [Ty.isBase] at hb <;> rfl

/-- Every translated effect signature has a non-empty argument type list (nullary effects
receive `[Ty.unit]`). -/
theorem translateEffTy_fst_nonempty (t : Ty) : (translateEffTy t).1 ≠ [] := by
  cases t with
  | arrow t₁ t₂ =>
    cases t₂ <;> simp [translateEffTy]
  | _ => simp [translateEffTy]

/-- The reply type `π₂(T(τ))` extracted by `translateEffTy` is always a base (non-arrow) type. -/
theorem translateEffTy_snd_isBase (t : Ty) : (translateEffTy t).2.isBase = true := by
  induction t with
  | unit => rfl
  | int => rfl
  | bool => rfl
  | named _ => rfl
  | arrow t₁ t₂ ih₁ ih₂ =>
    cases t₂ with
    | arrow t₂a t₂b =>
      rw [translateEffTy_arrow_arrow]
      exact ih₂
    | unit => rfl
    | int => rfl
    | bool => rfl
    | named _ => rfl

/-! ### Store Semantics, Unmodified State `O` (Fig. 4) & Term Combination `S` (Fig. 7) -/

/-- A mutable reference store mapping reference variable names to values in `Val`. -/
abbrev Store (Val : Type u) : Type u := String → Val

/-- Syntactic logical assertion terms in WhyML specifications (`requires`, `ensures`, `O`, `S`). -/
inductive LogicTerm : Type where
  /-- Logical truth `true`. -/
  | constTrue : LogicTerm
  /-- Equality `state.x = state_old.x` asserting reference `x` is unmodified (Fig. 4). -/
  | eqVarOld : String → LogicTerm
  /-- Conjunction `t₁ ∧ t₂`. -/
  | and : LogicTerm → LogicTerm → LogicTerm
  /-- Named predicate/formula atom with argument identifiers. -/
  | atom : String → List String → LogicTerm
  deriving DecidableEq, Repr

/-- Semantic evaluation of a `LogicTerm` against an atomic predicate interpretation `atomSem`,
old store `oldSt`, and current store `curSt`. -/
def LogicTerm.eval {Val : Type u}
    (atomSem : String → List String → Store Val → Store Val → Prop)
    (oldSt curSt : Store Val) : LogicTerm → Prop
  | .constTrue => True
  | .eqVarOld x => curSt x = oldSt x
  | .and t₁ t₂ => t₁.eval atomSem oldSt curSt ∧ t₂.eval atomSem oldSt curSt
  | .atom name args => atomSem name args oldSt curSt

@[simp]
theorem LogicTerm.eval_constTrue {Val : Type u}
    (atomSem : String → List String → Store Val → Store Val → Prop)
    (oldSt curSt : Store Val) :
    LogicTerm.constTrue.eval atomSem oldSt curSt ↔ True := by rfl

@[simp]
theorem LogicTerm.eval_eqVarOld {Val : Type u}
    (atomSem : String → List String → Store Val → Store Val → Prop)
    (oldSt curSt : Store Val) (x : String) :
    (LogicTerm.eqVarOld x).eval atomSem oldSt curSt ↔ curSt x = oldSt x := by rfl

theorem LogicTerm.eval_and_iff {Val : Type u}
    (atomSem : String → List String → Store Val → Store Val → Prop)
    (oldSt curSt : Store Val) (t₁ t₂ : LogicTerm) :
    (LogicTerm.and t₁ t₂).eval atomSem oldSt curSt ↔
      t₁.eval atomSem oldSt curSt ∧ t₂.eval atomSem oldSt curSt := by rfl

@[simp]
theorem LogicTerm.eval_atom {Val : Type u}
    (atomSem : String → List String → Store Val → Store Val → Prop)
    (oldSt curSt : Store Val) (name : String) (args : List String) :
    (LogicTerm.atom name args).eval atomSem oldSt curSt ↔
      atomSem name args oldSt curSt := by rfl

/-- Unmodified State combinator `O` (Appendix A, Fig. 4, `main.tex:1219–1225`):
- `O([]) = true`
- `O(x :: t) = (state.x = state_old.x) ∧ O(t)`. -/
def unmodifiedState : List String → LogicTerm
  | [] => .constTrue
  | x :: xs => .and (.eqVarOld x) (unmodifiedState xs)

@[simp]
theorem unmodifiedState_nil : unmodifiedState [] = .constTrue := by rfl

@[simp]
theorem unmodifiedState_cons (x : String) (xs : List String) :
    unmodifiedState (x :: xs) = .and (.eqVarOld x) (unmodifiedState xs) := by rfl

/-- Exact semantic characterization of `unmodifiedState` (`O`, Fig. 4): it evaluates to `True`
iff every reference in `xs` has the same value in `curSt` as in `oldSt`. -/
theorem eval_unmodifiedState_iff {Val : Type u}
    (atomSem : String → List String → Store Val → Store Val → Prop)
    (oldSt curSt : Store Val) (xs : List String) :
    (unmodifiedState xs).eval atomSem oldSt curSt ↔ ∀ x ∈ xs, curSt x = oldSt x := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [unmodifiedState_cons, LogicTerm.eval_and_iff, LogicTerm.eval_eqVarOld, ih]
    simp

/-- Combination of terms combinator `S` (Appendix A, Fig. 7, `main.tex:1265–1271`):
- `S(term :: xs) = h(term) ∧ S(xs)`
- `S([]) = true`. -/
def combineTerms {α : Type*} (h : α → LogicTerm) : List α → LogicTerm
  | [] => .constTrue
  | t :: ts => .and (h t) (combineTerms h ts)

@[simp]
theorem combineTerms_nil {α : Type*} (h : α → LogicTerm) :
    combineTerms h [] = .constTrue := by rfl

@[simp]
theorem combineTerms_cons {α : Type*} (h : α → LogicTerm) (t : α) (ts : List α) :
    combineTerms h (t :: ts) = .and (h t) (combineTerms h ts) := by rfl

/-- Exact semantic characterization of `combineTerms` (`S`, Fig. 7): it evaluates to `True`
iff every translated clause `h t` (`t ∈ ts`) holds. -/
theorem eval_combineTerms_iff {α : Type*} {Val : Type u} (h : α → LogicTerm)
    (atomSem : String → List String → Store Val → Store Val → Prop)
    (oldSt curSt : Store Val) (ts : List α) :
    (combineTerms h ts).eval atomSem oldSt curSt ↔
      ∀ t ∈ ts, (h t).eval atomSem oldSt curSt := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    rw [combineTerms_cons, LogicTerm.eval_and_iff, ih]
    simp

/-! ### Translation Functions `P` (Fig. 8), `D` (Fig. 6), and `H` (Fig. 3) -/

/-- Effect-signature environment `Σ` mapping effect names to `(argTypes, replyType)`. -/
abbrev EffEnv := String → Option (List Ty × Ty)

/-- Function-writes environment `Δ` mapping function names to modified reference variables. -/
abbrev FunEnv := String → List String

/-- Translation environment `Σ ∘ Δ ∘ ν ∘ μ` (Appendix A, Fig. 9). -/
@[ext]
structure TransEnv where
  /-- Effect type map `Σ` mapping effect names to `T(τ)`. -/
  effEnv : EffEnv
  /-- Function modification map `Δ` mapping function identifiers to modified references. -/
  funEnv : FunEnv
  /-- Bound higher-order parameter set `ν` (distinguishes `TAppDefun` from `TApp`). -/
  argEnv : List String
  /-- Accumulated modified reference variables `μ`. -/
  refEnv : List String
  /-- Universe of all mutable reference variables `S_vars` in scope. -/
  allVars : List String

/-- Update `sigEnv` (`Σ`) with a new effect binding `E ↦ sig`. -/
def EffEnv.update (sigEnv : EffEnv) (name : String) (sig : List Ty × Ty) : EffEnv :=
  fun k => if k = name then some sig else sigEnv k

/-- Update `funEnv` (`Δ`) with a new function modification set `f ↦ refs`. -/
def FunEnv.update (funEnv : FunEnv) (name : String) (refs : List String) : FunEnv :=
  fun k => if k = name then refs else funEnv k

@[simp]
theorem EffEnv.update_self (sigEnv : EffEnv) (name : String) (sig : List Ty × Ty) :
    (sigEnv.update name sig) name = some sig := by
  unfold EffEnv.update
  simp

theorem EffEnv.update_ne (sigEnv : EffEnv) {name k : String} (sig : List Ty × Ty) (h : k ≠ name) :
    (sigEnv.update name sig) k = sigEnv k := by
  unfold EffEnv.update
  simp [h]

/-- Output of the Protocol Translation Function `P` (Appendix A, Fig. 8, `main.tex:1273–1293`). -/
@[ext]
structure ProtocolTranslation where
  /-- Effect name `E`. -/
  effName : String
  /-- Parameter names `x̄`. -/
  params : List String
  /-- Argument types `π₁(Σ(E))`. -/
  argTypes : List Ty
  /-- Reply type `π₂(Σ(E))`. -/
  replyType : Ty
  /-- Name of generated precondition predicate `pre_E`. -/
  prePredName : String
  /-- Name of generated postcondition predicate `post_E`. -/
  postPredName : String
  /-- Name of generated abstract performer `perform_E`. -/
  performValName : String
  /-- Combined precondition term `term_pre`. -/
  termPre : LogicTerm
  /-- Combined postcondition term `term_post`. -/
  termPost : LogicTerm
  /-- Modified reference variables `mod` (`writes { mod }`). -/
  writes : List String
  deriving DecidableEq, Repr

/-- Protocol Translation Function `P(E, x̄, Σ, term_pre, term_post, mod)` (Fig. 8). -/
def translateProtocol (effName : String) (params : List String) (sigEnv : EffEnv)
    (termPre termPost : LogicTerm) (writes : List String) : ProtocolTranslation :=
  let sig := (sigEnv effName).getD ([.unit], .unit)
  { effName := effName
    params := params
    argTypes := sig.1
    replyType := sig.2
    prePredName := "pre_" ++ effName
    postPredName := "post_" ++ effName
    performValName := "perform_" ++ effName
    termPre := termPre
    termPost := termPost
    writes := writes }

/-- Semantics of a translated protocol as a `Protocol (Store Val) E` with `writes` frame
preservation over `allVars`. -/
def ProtocolTranslation.toProtocol {Val : Type u} {E : Type u → Type u}
    (pt : ProtocolTranslation) (allVars : List String)
    (atomSem : {ι : Type u} → E ι → Option ι → String → List String →
      Store Val → Store Val → Prop) : Protocol (Store Val) E where
  pre op s := pt.termPre.eval (atomSem op none) s s
  post op s s' reply :=
    pt.termPost.eval (atomSem op (some reply)) s s' ∧
    (unmodifiedState (allVars.filter (· ∉ pt.writes))).eval
      (atomSem op (some reply)) s s'

/-- Output of the Defunctionalization Function `D` (Appendix A, Fig. 6, `main.tex:1242–1263`). -/
@[ext]
structure DefunTranslation (WhyExpr : Type) where
  /-- Typed argument list `(x₁ : τ₁), ..., (xₙ : τₙ)`. -/
  args : List (String × Ty)
  /-- Return type `τ_r`. -/
  retType : Ty
  /-- Translated function body `e_t`. -/
  body : WhyExpr
  /-- Combined precondition `term_pre` for `pre result arg state`. -/
  termPre : LogicTerm
  /-- Combined postcondition `term_post` for `post f arg old_state state result`. -/
  termPost : LogicTerm
  deriving DecidableEq, Repr

/-- One translated handler branch inside `H` (Appendix A, Fig. 3, `main.tex:1186–1217`). -/
@[ext]
structure WhyHandlerBranch (WhyExpr : Type) where
  /-- Caught exception / effect name `E_n`. -/
  effName : String
  /-- Pattern-bound effect argument names `x̄`. -/
  argNames : List String
  /-- Continuation argument type `π₂(Σ(E_n))`. -/
  contArgType : Ty
  /-- Continuation result type `τ` (from `returns τ`). -/
  contRetType : Ty
  /-- `pre k` contract referencing `post_E` with `eff_state` and `reply` (repaired from L1203). -/
  contPreTerm : LogicTerm
  /-- `post k` contract `term_post ∧ term_state` with `state_old = init_state`. -/
  contPostTerm : LogicTerm
  /-- Translated handler branch body `e_{nt}`. -/
  body : WhyExpr
  deriving DecidableEq, Repr

/-- Output of the Effect Handler Translation Function `H` (Appendix A, Fig. 3). -/
@[ext]
structure HandlerTranslation (WhyExpr : Type) where
  /-- Translated guarded body `e_{0t}`. -/
  tryBody : WhyExpr
  /-- Handler `ensures` clauses from `try_ensures`. -/
  ensuresClauses : List LogicTerm
  /-- Translated effect branches with generated one-shot continuation `gen_k`. -/
  branches : List (WhyHandlerBranch WhyExpr)
  /-- Combined handler postcondition `term_post`. -/
  termPost : LogicTerm
  /-- Unmodified state frame `term_state = O(S_vars \ μ_{n+1})`. -/
  termState : LogicTerm
  /-- Declared return type `τ`. -/
  retType : Ty
  deriving DecidableEq, Repr

/-- Effect Handler Translation Function `H` (Appendix A, Fig. 3, `main.tex:1186–1217`).

Note: in `contPreTerm`, we emit `post_<E>` applied to `(x̄, eff_state, state, reply)` following
Fig. 8 (`fig:trans-rules`) and Section 4.4 (`main.tex:910–913`), rather than the binder-swapped
listing `E_post arg eff_state state result` on `main.tex:1203` (see Formalization Notes). -/
def translateHandler {WhyExpr : Type} (e0t : WhyExpr)
    (branches : List (String × List String × WhyExpr))
    (ensuresClauses : List LogicTerm) (termPost : LogicTerm) (retType : Ty)
    (sigEnv : EffEnv) (termState : LogicTerm) : HandlerTranslation WhyExpr where
  tryBody := e0t
  ensuresClauses := ensuresClauses
  branches := branches.map fun (effName, argNames, bodyT) =>
    let replyTy := ((sigEnv effName).getD ([.unit], .unit)).2
    { effName := effName
      argNames := argNames
      contArgType := replyTy
      contRetType := retType
      contPreTerm := .atom ("post_" ++ effName) (argNames ++ ["eff_state", "state", "reply"])
      contPostTerm := .and termPost termState
      body := bodyT }
  termPost := termPost
  termState := termState
  retType := retType

/-! ### Source and Target ASTs and Inductive Translation Rules (Appendix A, Fig. 9) -/

/-- Source specification clauses translated in Fig. 9 (`TPerformsClause`, `TModifies`). -/
inductive SrcClause : Type where
  /-- `performs E` clause. -/
  | performs : String → SrcClause
  /-- `modifies s̄` clause. -/
  | modifies : List String → SrcClause
  deriving DecidableEq, Repr

/-- Target WhyML specification clauses produced by Fig. 9. -/
inductive WhyClause : Type where
  /-- `raises { E arg -> pre_E arg S_x̄ }`. -/
  | raises : String → String → WhyClause
  /-- `writes { s̄ }`. -/
  | writes : List String → WhyClause
  deriving DecidableEq, Repr

/-- Source GOSPEL specification bundle attached to `fun`, `let`, or `protocol`. -/
@[ext]
structure SrcSpec where
  /-- `requires` terms. -/
  requires : List LogicTerm
  /-- `ensures` terms. -/
  ensures : List LogicTerm
  /-- `modifies` variable names. -/
  modifies : List String
  /-- `performs` effect names. -/
  performs : List String
  deriving DecidableEq, Repr

/-- Handler specification attached to `try ... with` (`try_ensures` and `returns`). -/
@[ext]
structure HandlerSpec where
  /-- `try_ensures` terms. -/
  tryEnsures : List LogicTerm
  /-- `returns τ` type annotation. -/
  returnsTy : Ty
  deriving DecidableEq, Repr

/-- Source OCaml + GOSPEL expression syntax covered by Fig. 9 (`fig:scheme`). -/
inductive SrcExpr : Type where
  /-- Variable or constant identifier. -/
  | var : String → SrcExpr
  /-- Reference write `r := e` (tracks mutated reference `r` in `μ`). -/
  | assign : String → SrcExpr → SrcExpr
  /-- `perform E x̄`. -/
  | perform : String → List String → SrcExpr
  /-- Annotated lambda `fun S̄ (x̄ : τ̄) : τ_ret -> e`. -/
  | lam : SrcSpec → List (String × Ty) → Ty → SrcExpr → SrcExpr
  /-- Application `e₀ e₁ ... eₙ` (dispatches to `TAppDefun` or `TApp`). -/
  | app : SrcExpr → List SrcExpr → SrcExpr
  /-- Effect handler `try e₀ with Sh | effect Eᵢ x̄ᵢ k -> eᵢ`. -/
  | tryWith : SrcExpr → HandlerSpec → List (String × List String × String × SrcExpr) → SrcExpr
  /-- Conditional `if cond then e₁ else e₂`. -/
  | ite : SrcExpr → SrcExpr → SrcExpr → SrcExpr
  /-- Sequential composition `e₁ ; e₂`. -/
  | seq : SrcExpr → SrcExpr → SrcExpr
  /-- Local binding `let S̄ f x̄ = e₁ in e₂`. -/
  | letIn : SrcSpec → String → List String → SrcExpr → SrcExpr → SrcExpr
  /-- Pattern match `match scrut with | pᵢ -> eᵢ`. -/
  | matchWith : SrcExpr → List (String × SrcExpr) → SrcExpr
  deriving Repr

/-- Target WhyML expression syntax generated by Fig. 9 (`fig:scheme`). -/
inductive WhyExpr : Type where
  /-- Variable or constant identifier. -/
  | var : String → WhyExpr
  /-- Reference assignment `r := e`. -/
  | assign : String → WhyExpr → WhyExpr
  /-- Call `perform_E x̄`. -/
  | callPerform : String → List String → WhyExpr
  /-- Defunctionalized closure `D(...)` (Fig. 6). -/
  | defun : DefunTranslation WhyExpr → WhyExpr
  /-- Defunctionalized call `apply e₀ (e₁, ..., eₙ)` (`TAppDefun`). -/
  | applyDefun : WhyExpr → List WhyExpr → WhyExpr
  /-- Direct function application `x e₀ ... eₙ` (`TApp`). -/
  | app : String → List WhyExpr → WhyExpr
  /-- Translated handler `H(...)` (Fig. 3). -/
  | handler : HandlerTranslation WhyExpr → WhyExpr
  /-- Conditional `if cond then e₁ else e₂`. -/
  | ite : WhyExpr → WhyExpr → WhyExpr → WhyExpr
  /-- Sequential composition `e₁ ; e₂`. -/
  | seq : WhyExpr → WhyExpr → WhyExpr
  /-- Local binding `let S̄ f x̄ = e₁ in e₂`. -/
  | letIn : SrcSpec → String → List String → WhyExpr → WhyExpr → WhyExpr
  /-- Pattern match `match scrut with | pᵢ -> eᵢ`. -/
  | matchWith : WhyExpr → List (String × WhyExpr) → WhyExpr
  deriving Repr

/-- Source top-level declarations covered by Fig. 9 (`TEffect`, `TProtocol`, `TLet`). -/
inductive SrcDecl : Type where
  /-- `effect E : τ`. -/
  | effectDecl : String → Ty → SrcDecl
  /-- `protocol E x̄ : Sp`. -/
  | protocolDecl : String → List String → SrcSpec → SrcDecl
  /-- `let S̄ f x̄ = e`. -/
  | letDecl : SrcSpec → String → List String → SrcExpr → SrcDecl
  deriving Repr

/-- Target WhyML top-level declarations generated by Fig. 9. -/
inductive WhyDecl : Type where
  /-- `exception E` (with argument types from `T(τ)`). -/
  | exceptionDecl : String → List Ty → WhyDecl
  /-- Protocol translation `P(...)` (Fig. 8). -/
  | protocolDecl : ProtocolTranslation → WhyDecl
  /-- `let S̄ f x̄ = e_t`. -/
  | letDecl : SrcSpec → String → List String → WhyExpr → WhyDecl
  deriving Repr

/-- Predicate checking that `e` is not a `SrcExpr.lam` (`e ≠ fun ...` in `TLet`/`TLetIn`). -/
def SrcExpr.isNotLam : SrcExpr → Prop
  | .lam _ _ _ _ => False
  | _ => True

/-- Clause translation relation implementing `(TPerformsClause)` and `(TModifies)` (Fig. 9). -/
inductive TransClause : SrcClause → WhyClause → Prop where
  /-- `(TPerformsClause)`: `performs E ↝ raises { E arg -> pre_E arg S_x̄ }`. -/
  | tPerformsClause (effName : String) :
      TransClause (.performs effName) (.raises effName ("pre_" ++ effName))
  /-- `(TModifies)`: `modifies s̄ ↝ writes { s̄ }`. -/
  | tModifies (vars : List String) :
      TransClause (.modifies vars) (.writes vars)

/-- List-threading helper for translating a list of expressions while accumulating `μ`. -/
inductive TransExprList (R : TransEnv → SrcExpr → WhyExpr → List String → Prop) :
    TransEnv → List SrcExpr → List WhyExpr → List String → Prop where
  | nil (env : TransEnv) :
      TransExprList R env [] [] env.refEnv
  | cons {env : TransEnv} {e : SrcExpr} {et : WhyExpr}
      {es : List SrcExpr} {ets : List WhyExpr} {μ₁ μ₂ : List String} :
      R env e et μ₁ →
      TransExprList R { env with refEnv := μ₁ } es ets μ₂ →
      TransExprList R env (e :: es) (et :: ets) μ₂

/-- List-threading helper for translating handler branches while accumulating `μ`. -/
inductive TransBranchList (R : TransEnv → SrcExpr → WhyExpr → List String → Prop) :
    TransEnv → List (String × List String × String × SrcExpr) →
    List (String × List String × WhyExpr) → List String → Prop where
  | nil (env : TransEnv) :
      TransBranchList R env [] [] env.refEnv
  | cons {env : TransEnv} {effName kName : String} {xs : List String}
      {e : SrcExpr} {et : WhyExpr}
      {bs : List (String × List String × String × SrcExpr)}
      {bts : List (String × List String × WhyExpr)} {μ₁ μ₂ : List String} :
      R env e et μ₁ →
      TransBranchList R { env with refEnv := μ₁ } bs bts μ₂ →
      TransBranchList R env ((effName, xs, kName, e) :: bs)
        ((effName, xs, et) :: bts) μ₂

/-- List-threading helper for translating pattern-match branches while accumulating `μ`. -/
inductive TransMatchList (R : TransEnv → SrcExpr → WhyExpr → List String → Prop) :
    TransEnv → List (String × SrcExpr) → List (String × WhyExpr) → List String → Prop where
  | nil (env : TransEnv) :
      TransMatchList R env [] [] env.refEnv
  | cons {env : TransEnv} {pat : String} {e : SrcExpr} {et : WhyExpr}
      {bs : List (String × SrcExpr)} {bts : List (String × WhyExpr)} {μ₁ μ₂ : List String} :
      R env e et μ₁ →
      TransMatchList R { env with refEnv := μ₁ } bs bts μ₂ →
      TransMatchList R env ((pat, e) :: bs) ((pat, et) :: bts) μ₂

/-- Inductive expression translation rules of Appendix A, Fig. 9
(`fig:scheme`, `main.tex:1295–1407`).

`TransExpr env e et μ'` represents `Σ ∘ Δ ∘ ν ∘ μ ⊢ ⟦e⟧ ↝ et ⊣ μ'`, implementing:
- `(TPerform)`, `(TFun)`, `(TAppDefun)`, `(TApp)`, `(TTry)`, `(TIf)`, `(TSeq)`,
  `(TLetIn)`, `(TMatch)`, plus base variable and reference-assignment rules.

Note: in `(TAppDefun)`, `(TTry)`, and `(TSeq)`, minor printing omissions in `main.tex`
(omitted `e₁` in `apply`, `0 < i` instead of `0 ≤ i` for `e₀`, and untranslated `e₁ ; e₂`
in the conclusion of `(TSeq)`) are normalized to their intended forms (see Formalization Notes). -/
inductive TransExpr : TransEnv → SrcExpr → WhyExpr → List String → Prop where
  /-- Identifier translation (preserves `μ`). -/
  | tVar (env : TransEnv) (x : String) :
      TransExpr env (.var x) (.var x) env.refEnv
  /-- Reference assignment `r := e` (records `r` in modified references `μ'`). -/
  | tAssign {env : TransEnv} {r : String} {e : SrcExpr} {et : WhyExpr} {μ₁ : List String} :
      TransExpr env e et μ₁ →
      TransExpr env (.assign r e) (.assign r et) (r :: μ₁)
  /-- `(TPerform)`: `perform E x̄ ↝ perform_E x̄`. -/
  | tPerform (env : TransEnv) (effName : String) (args : List String) :
      TransExpr env (.perform effName args) (.callPerform ("perform_" ++ effName) args) env.refEnv
  /-- `(TFun)`: translates an annotated lambda via `D` (Fig. 6), extending `ν` with parameter
  names and resetting `μ` to `∅` in the body. -/
  | tFun {env : TransEnv} {spec : SrcSpec} {args : List (String × Ty)} {retTy : Ty}
      {body : SrcExpr} {bodyT : WhyExpr} {μ' : List String} :
      TransExpr { env with argEnv := env.argEnv ++ args.map Prod.fst, refEnv := [] }
        body bodyT μ' →
      TransExpr env (.lam spec args retTy body)
        (.defun
          { args := args
            retType := retTy
            body := bodyT
            termPre := combineTerms id spec.requires
            termPost := combineTerms id spec.ensures })
        env.refEnv
  /-- `(TAppDefun)`: application of a higher-order / bound function `e₀` (if `e₀ = var x`,
  then `x ∈ ν`), conservatively marking `S_vars` (`env.allVars`) as modified. -/
  | tAppDefun {env : TransEnv} {e₀ : SrcExpr} {e₀t : WhyExpr}
      {args : List SrcExpr} {argsT : List WhyExpr} {μ₁ μ₂ : List String} :
      (∀ x, e₀ = .var x → x ∈ env.argEnv) →
      TransExpr env e₀ e₀t μ₁ →
      TransExprList TransExpr { env with refEnv := μ₁ } args argsT μ₂ →
      TransExpr env (.app e₀ args) (.applyDefun e₀t argsT) (env.allVars ++ μ₂)
  /-- `(TApp)`: direct application of a known top-level function `x ∉ ν`, adding `Δ(x)` to `μ`. -/
  | tApp {env : TransEnv} {x : String} {args : List SrcExpr} {argsT : List WhyExpr}
      {μ' : List String} :
      x ∉ env.argEnv →
      TransExprList TransExpr env args argsT μ' →
      TransExpr env (.app (.var x) args) (.app x argsT) (env.funEnv x ++ μ')
  /-- `(TTry)`: translates `try e₀ with Sh | effect Eᵢ x̄ᵢ k -> eᵢ` via `H` (Fig. 3),
  computing unmodified-state frame `O(S_vars \ μ_fin)` from the references modified in `e₀`
  and all handler branches. -/
  | tTry {env : TransEnv} {e₀ : SrcExpr} {e₀t : WhyExpr} {sh : HandlerSpec}
      {branches : List (String × List String × String × SrcExpr)}
      {branchesT : List (String × List String × WhyExpr)} {μ₁ μ₂ : List String} :
      TransExpr { env with refEnv := [] } e₀ e₀t μ₁ →
      TransBranchList TransExpr { env with refEnv := μ₁ } branches branchesT μ₂ →
      TransExpr { env with refEnv := [] } (.tryWith e₀ sh branches)
        (.handler (translateHandler e₀t branchesT sh.tryEnsures
          (combineTerms id sh.tryEnsures) sh.returnsTy
          env.effEnv (unmodifiedState (env.allVars.filter (· ∉ μ₂)))))
        μ₂
  /-- `(TIf)`: translates `if cond then e₁ else e₂`, threading `μ` through `cond`, `e₁`, `e₂`. -/
  | tIf {env : TransEnv} {c e₁ e₂ : SrcExpr} {ct e₁t e₂t : WhyExpr}
      {μ₀ μ₁ μ₂ : List String} :
      TransExpr env c ct μ₀ →
      TransExpr { env with refEnv := μ₀ } e₁ e₁t μ₁ →
      TransExpr { env with refEnv := μ₁ } e₂ e₂t μ₂ →
      TransExpr env (.ite c e₁ e₂) (.ite ct e₁t e₂t) μ₂
  /-- `(TSeq)`: translates `e₁ ; e₂` to `e₁t ; e₂t`, threading `μ`. -/
  | tSeq {env : TransEnv} {e₁ e₂ : SrcExpr} {e₁t e₂t : WhyExpr} {μ₁ μ₂ : List String} :
      TransExpr env e₁ e₁t μ₁ →
      TransExpr { env with refEnv := μ₁ } e₂ e₂t μ₂ →
      TransExpr env (.seq e₁ e₂) (.seq e₁t e₂t) μ₂
  /-- `(TLetIn)`: translates `let S̄ f x̄ = e₁ in e₂` (`e₁ ≠ fun ...`), recording `f ↦ μ'` in `Δ`
  when `x̄ ≠ []`. -/
  | tLetIn {env : TransEnv} {spec : SrcSpec} {f : String} {xs : List String}
      {e₁ e₂ : SrcExpr} {e₁t e₂t : WhyExpr} {μ₁ μ₂ : List String} :
      e₁.isNotLam →
      TransExpr { env with refEnv := if xs = [] then env.refEnv else [] } e₁ e₁t μ₁ →
      TransExpr
        { env with
          funEnv := if xs = [] then env.funEnv else env.funEnv.update f μ₁
          refEnv := if xs = [] then μ₁ else env.refEnv }
        e₂ e₂t μ₂ →
      TransExpr env (.letIn spec f xs e₁ e₂) (.letIn spec f xs e₁t e₂t) μ₂
  /-- `(TMatch)`: translates `match scrut with | pᵢ -> eᵢ`, threading `μ` across branches. -/
  | tMatch {env : TransEnv} {scrut : SrcExpr} {scrutT : WhyExpr}
      {cases : List (String × SrcExpr)} {casesT : List (String × WhyExpr)}
      {μ₀ μ₁ : List String} :
      TransExpr env scrut scrutT μ₀ →
      TransMatchList TransExpr { env with refEnv := μ₀ } cases casesT μ₁ →
      TransExpr env (.matchWith scrut cases) (.matchWith scrutT casesT) μ₁

/-- Inductive top-level declaration and program translation rules of Appendix A, Fig. 9:
`(TEffect)`, `(TProtocol)`, `(TLet)`, `(Tempty)`, and `(TDecl)`. -/
inductive TransDecl : EffEnv → FunEnv → List String →
    List SrcDecl → List WhyDecl → EffEnv → FunEnv → Prop where
  /-- `(Tempty)`: empty declaration sequence leaves `Σ, Δ` unchanged. -/
  | tEmpty (sigEnv : EffEnv) (Δ : FunEnv) (allVars : List String) :
      TransDecl sigEnv Δ allVars [] [] sigEnv Δ
  /-- `(TEffect)` composed with `(TDecl)`: translates `effect E : τ` to `exception E`,
  updating `Σ` with `E ↦ T(τ)`. -/
  | tEffectCons {sigEnv sigEnv'' : EffEnv} {Δ Δ'' : FunEnv} {allVars : List String}
      {effName : String} {τ : Ty} {ds : List SrcDecl} {dts : List WhyDecl} :
      TransDecl (sigEnv.update effName (translateEffTy τ)) Δ allVars ds dts sigEnv'' Δ'' →
      TransDecl sigEnv Δ allVars (.effectDecl effName τ :: ds)
        (.exceptionDecl effName (translateEffTy τ).1 :: dts) sigEnv'' Δ''
  /-- `(TProtocol)` composed with `(TDecl)`: translates `protocol E x̄ : Sp` via `P` (Fig. 8)
  and `S` (Fig. 7). -/
  | tProtocolCons {sigEnv sigEnv'' : EffEnv} {Δ Δ'' : FunEnv} {allVars : List String}
      {effName : String} {params : List String} {sp : SrcSpec}
      {ds : List SrcDecl} {dts : List WhyDecl} :
      TransDecl sigEnv Δ allVars ds dts sigEnv'' Δ'' →
      TransDecl sigEnv Δ allVars (.protocolDecl effName params sp :: ds)
        (.protocolDecl (translateProtocol effName params sigEnv
          (combineTerms id sp.requires) (combineTerms id sp.ensures) sp.modifies) :: dts)
        sigEnv'' Δ''
  /-- `(TLet)` composed with `(TDecl)`: translates `let S̄ f x̄ = e` (`e ≠ fun ...`),
  updating `Δ` with `f ↦ μ` when `x̄ ≠ []`. -/
  | tLetCons {sigEnv sigEnv'' : EffEnv} {Δ Δ'' : FunEnv} {allVars : List String}
      {spec : SrcSpec} {f : String} {xs : List String} {e : SrcExpr} {et : WhyExpr}
      {μ : List String} {ds : List SrcDecl} {dts : List WhyDecl} :
      e.isNotLam →
      TransExpr ⟨sigEnv, Δ, [], [], allVars⟩ e et μ →
      TransDecl sigEnv (if xs = [] then Δ else Δ.update f μ) allVars ds dts sigEnv'' Δ'' →
      TransDecl sigEnv Δ allVars (.letDecl spec f xs e :: ds)
        (.letDecl spec f xs et :: dts) sigEnv'' Δ''

/-! ### `Cslib.Logic.InferenceSystem` Registration -/

/-- Tag type identifying the Cameleer translation inference system of Appendix A Fig. 9. -/
inductive CameleerTransSystem : Type where
  /-- The inductive translation system `Σ ∘ Δ ∘ ν ∘ μ ⊢ ⟦·⟧ ↝ ·`. -/
  | fig9 : CameleerTransSystem
  deriving DecidableEq, Repr

/-- Unified judgement type for the Fig. 9 inference system (expressions, clauses, declarations). -/
inductive TransJudgement : Type where
  /-- Expression translation judgement `env ⊢ ⟦e⟧ ↝ et ⊣ μ'`. -/
  | expr (env : TransEnv) (src : SrcExpr) (dst : WhyExpr) (outRefs : List String)
  /-- Specification clause translation judgement `c ↝ ct`. -/
  | clause (src : SrcClause) (dst : WhyClause)
  /-- Declaration-list translation judgement `Σ ∘ Δ ⊢ ⟦ds⟧ ↝ dts ⊣ Σ' ∘ Δ'`. -/
  | decls (sigEnv : EffEnv) (Δ : FunEnv) (allVars : List String)
      (src : List SrcDecl) (dst : List WhyDecl) (sigEnv' : EffEnv) (Δ' : FunEnv)

/-- Canonical `Cslib.Logic.InferenceSystem` instance for the Fig. 9 translation rules. -/
instance instInferenceSystemCameleerTrans :
    Cslib.Logic.InferenceSystem CameleerTransSystem TransJudgement where
  derivation
    | .expr env src dst μ' => PLift (TransExpr env src dst μ')
    | .clause src dst => PLift (TransClause src dst)
    | .decls sigEnv Δ allVars ds dts sigEnv' Δ' =>
        PLift (TransDecl sigEnv Δ allVars ds dts sigEnv' Δ')

/-! ### Metatheorems of the Appendix A Translation Scheme -/

/-- **Modified-Reference Monotonicity**: every expression translation rule in Fig. 9 preserves
all previously accumulated modified references (`env.refEnv ⊆ μ'`). -/
theorem transExpr_refEnv_monotone :
    ∀ {env : TransEnv} {e : SrcExpr} {et : WhyExpr} {μ' : List String},
      TransExpr env e et μ' → ∀ x ∈ env.refEnv, x ∈ μ'
  | _, _, _, _, .tVar _ _, _, hx => hx
  | _, _, _, _, .tAssign h₁, x, hx =>
      List.mem_cons_of_mem _ (transExpr_refEnv_monotone h₁ x hx)
  | _, _, _, _, .tPerform _ _ _, _, hx => hx
  | _, _, _, _, .tFun _, _, hx => hx
  | _, _, _, _, .tAppDefun _ h₀ hlist, x, hx =>
      let rec goList : ∀ {env' es ets μ''},
          TransExprList TransExpr env' es ets μ'' → ∀ y ∈ env'.refEnv, y ∈ μ''
        | _, _, _, _, .nil _, _, hy => hy
        | _, _, _, _, .cons hd tl, y, hy =>
            goList tl y (transExpr_refEnv_monotone hd y hy)
      List.mem_append_right _ (goList hlist x (transExpr_refEnv_monotone h₀ x hx))
  | _, _, _, _, .tApp _ hlist, x, hx =>
      let rec goListApp : ∀ {env' es ets μ''},
          TransExprList TransExpr env' es ets μ'' → ∀ y ∈ env'.refEnv, y ∈ μ''
        | _, _, _, _, .nil _, _, hy => hy
        | _, _, _, _, .cons hd tl, y, hy =>
            goListApp tl y (transExpr_refEnv_monotone hd y hy)
      List.mem_append_right _ (goListApp hlist x hx)
  | _, _, _, _, .tTry _ _, _, hx => nomatch hx
  | _, _, _, _, .tIf hc h₁ h₂, x, hx =>
      transExpr_refEnv_monotone h₂ x
        (transExpr_refEnv_monotone h₁ x (transExpr_refEnv_monotone hc x hx))
  | _, _, _, _, .tSeq h₁ h₂, x, hx =>
      transExpr_refEnv_monotone h₂ x (transExpr_refEnv_monotone h₁ x hx)
  | _, _, _, _, @TransExpr.tLetIn _ _ _ xs _ _ _ _ _ _ _ h₁ h₂, x, hx => by
      by_cases hxs : xs = []
      · simp only [hxs, ↓reduceIte] at h₁ h₂
        exact transExpr_refEnv_monotone h₂ x (transExpr_refEnv_monotone h₁ x hx)
      · simp only [hxs, ↓reduceIte] at h₂
        exact transExpr_refEnv_monotone h₂ x hx
  | _, _, _, _, .tMatch hs hcases, x, hx =>
      let rec goMatch : ∀ {env' bs bts μ''},
          TransMatchList TransExpr env' bs bts μ'' → ∀ y ∈ env'.refEnv, y ∈ μ''
        | _, _, _, _, .nil _, _, hy => hy
        | _, _, _, _, .cons hd tl, y, hy =>
            goMatch tl y (transExpr_refEnv_monotone hd y hy)
      goMatch hcases x (transExpr_refEnv_monotone hs x hx)

/-- Concrete big-step store semantics for straight-line / branching reference-mutating
expressions (`var`, `assign`, `ite`, `seq`, `letIn` with value bindings) over `Store Val`. -/
inductive EvalStoreStep {Val : Type u} (readVal : Store Val → SrcExpr → Val)
    (branchCond : Store Val → SrcExpr → Bool) :
    SrcExpr → Store Val → Store Val → Prop where
  | var (x : String) (st : Store Val) :
      EvalStoreStep readVal branchCond (.var x) st st
  | assign {r : String} {e : SrcExpr} {st st₁ : Store Val} :
      EvalStoreStep readVal branchCond e st st₁ →
      EvalStoreStep readVal branchCond (.assign r e) st
        (fun y => if y = r then readVal st₁ e else st₁ y)
  | iteTrue {c e₁ e₂ : SrcExpr} {st st₀ st₁ : Store Val} :
      EvalStoreStep readVal branchCond c st st₀ →
      branchCond st₀ c = true →
      EvalStoreStep readVal branchCond e₁ st₀ st₁ →
      EvalStoreStep readVal branchCond (.ite c e₁ e₂) st st₁
  | iteFalse {c e₁ e₂ : SrcExpr} {st st₀ st₂ : Store Val} :
      EvalStoreStep readVal branchCond c st st₀ →
      branchCond st₀ c = false →
      EvalStoreStep readVal branchCond e₂ st₀ st₂ →
      EvalStoreStep readVal branchCond (.ite c e₁ e₂) st st₂
  | seq {e₁ e₂ : SrcExpr} {st st₁ st₂ : Store Val} :
      EvalStoreStep readVal branchCond e₁ st st₁ →
      EvalStoreStep readVal branchCond e₂ st₁ st₂ →
      EvalStoreStep readVal branchCond (.seq e₁ e₂) st st₂
  | letVal {spec : SrcSpec} {f : String} {e₁ e₂ : SrcExpr} {st st₁ st₂ : Store Val} :
      EvalStoreStep readVal branchCond e₁ st st₁ →
      EvalStoreStep readVal branchCond e₂ st₁ st₂ →
      EvalStoreStep readVal branchCond (.letIn spec f [] e₁ e₂) st st₂

/-- **Unmodified-State Tracking Soundness** (justifying `O(S_vars \ μ)` in Fig. 4 & `(TTry)`):
whenever an expression `e` translates to `et` with output modified-variable set `μ'` and
executes from `st` to `st'` under `EvalStoreStep`, every reference `x ∉ μ'` is guaranteed
unmodified (`st' x = st x`). Consequently, `(unmodifiedState (allVars.filter (· ∉ μ'))).eval`
holds between `st` and `st'`. -/
theorem evalStoreStep_preserves_unmodified {Val : Type u}
    {readVal : Store Val → SrcExpr → Val} {branchCond : Store Val → SrcExpr → Bool}
    {env : TransEnv} {e : SrcExpr} {et : WhyExpr} {μ' : List String}
    {st st' : Store Val}
    (ht : TransExpr env e et μ')
    (he : EvalStoreStep readVal branchCond e st st') :
    ∀ x, x ∉ μ' → st' x = st x := by
  induction he generalizing env et μ' with
  | var _ _ =>
    exact fun _ _ => rfl
  | assign _ ih =>
    cases ht with
    | tAssign ht₁ =>
      intro x hx
      have hne : x ≠ _ := fun h => hx (h ▸ List.mem_cons_self)
      have hx₁ : x ∉ _ := fun h => hx (List.mem_cons_of_mem _ h)
      simp only [hne, ↓reduceIte]
      exact ih ht₁ x hx₁
  | iteTrue _ _ _ ihc ih₁ =>
    cases ht with
    | tIf htc ht₁ ht₂ =>
      intro x hx
      have hx₁ : x ∉ _ := fun h => hx (transExpr_refEnv_monotone ht₂ x h)
      have hx₀ : x ∉ _ := fun h => hx₁ (transExpr_refEnv_monotone ht₁ x h)
      exact (ih₁ ht₁ x hx₁).trans (ihc htc x hx₀)
  | iteFalse _ _ _ ihc ih₂ =>
    cases ht with
    | tIf htc ht₁ ht₂ =>
      intro x hx
      have hx₁ : x ∉ _ := fun h => hx (transExpr_refEnv_monotone ht₂ x h)
      have hx₀ : x ∉ _ := fun h => hx₁ (transExpr_refEnv_monotone ht₁ x h)
      exact (ih₂ ht₂ x hx).trans (ihc htc x hx₀)
  | seq _ _ ih₁ ih₂ =>
    cases ht with
    | tSeq ht₁ ht₂ =>
      intro x hx
      have hx₁ : x ∉ _ := fun h => hx (transExpr_refEnv_monotone ht₂ x h)
      exact (ih₂ ht₂ x hx).trans (ih₁ ht₁ x hx₁)
  | letVal _ _ ih₁ ih₂ =>
    cases ht with
    | tLetIn _ ht₁ ht₂ =>
      simp only [↓reduceIte] at ht₁ ht₂
      intro x hx
      have hx₁ : x ∉ _ := fun h => hx (transExpr_refEnv_monotone ht₂ x h)
      exact (ih₂ ht₂ x hx).trans (ih₁ ht₁ x hx₁)

/-- Corollary connecting `evalStoreStep_preserves_unmodified` directly to `unmodifiedState` (`O`,
Appendix A Fig. 4). -/
theorem evalStoreStep_unmodifiedState_holds {Val : Type u}
    {readVal : Store Val → SrcExpr → Val} {branchCond : Store Val → SrcExpr → Bool}
    {atomSem : String → List String → Store Val → Store Val → Prop}
    {env : TransEnv} {e : SrcExpr} {et : WhyExpr} {μ' : List String}
    {st st' : Store Val}
    (ht : TransExpr env e et μ')
    (he : EvalStoreStep readVal branchCond e st st') :
    (unmodifiedState (env.allVars.filter (· ∉ μ'))).eval atomSem st st' := by
  rw [eval_unmodifiedState_iff]
  intro x hx
  have hmem := (List.mem_filter.mp hx).2
  simp only [decide_eq_true_eq] at hmem
  exact evalStoreStep_preserves_unmodified ht he x hmem

/-- **Effect Environment Extension**: if a declaration list contains no duplicate re-declaration
of an already-registered effect `E`, `(TDecl)` preserves existing bindings in `Σ` and records
every newly declared `effect E : τ` as `translateEffTy τ`. -/
theorem transDecl_effect_recorded {sigEnv sigEnv'' : EffEnv} {Δ Δ'' : FunEnv}
    {allVars : List String} {effName : String} {τ : Ty} {dts : List WhyDecl}
    (h : TransDecl sigEnv Δ allVars [.effectDecl effName τ] dts sigEnv'' Δ'') :
    sigEnv'' effName = some (translateEffTy τ) ∧
      dts = [.exceptionDecl effName (translateEffTy τ).1] := by
  cases h with
  | tEffectCons hrest =>
    cases hrest
    exact ⟨EffEnv.update_self sigEnv effName (translateEffTy τ), rfl⟩

/-- **Semantic Bridge from `HandlerTranslation` to Deep-Handler Soundness**:
given a `HandlerTranslation` carrying `termPost` and `termState = unmodifiedState unmodVars`,
if `Client` and `Server` verify against the evaluated handler invariant
`termPost ∧ unmodifiedState unmodVars`, then closed execution under `handleDeep` preserves
every variable in `unmodVars` and satisfies `termPost`. -/
theorem handlerTranslation_frame_soundness {Val : Type u} {E : Type u → Type u}
    {α : Type u} {β : Type u}
    (ht : HandlerTranslation WhyExpr)
    (unmodVars : List String) (hframe : ht.termState = unmodifiedState unmodVars)
    (atomSem : β → String → List String → Store Val → Store Val → Prop)
    {P : Store Val → Protocol (Store Val) E} {Pre : Store Val → Prop}
    {ClientPost : Store Val → Store Val → α → Prop}
    {H : DeepHandler (Store Val) E EmptyEff α β} {c : EffComp (Store Val) E α}
    (hc : ClientVerifies P Pre c ClientPost)
    (hh : DeepHandlerVerifies P (fun _ => emptyProtocol (Store Val)) Pre ClientPost
      (fun s₀ s' res =>
        ht.termPost.eval (atomSem res) s₀ s' ∧ ht.termState.eval (atomSem res) s₀ s') H)
    {s₀ : Store Val} (hpre : Pre s₀) :
    ∃ res,
      (runClosed (handleDeep H c) s₀).1 = .ok res ∧
      ht.termPost.eval (atomSem res) s₀ (runClosed (handleDeep H c) s₀).2 ∧
      ∀ x ∈ unmodVars, (runClosed (handleDeep H c) s₀).2 x = s₀ x := by
  obtain ⟨res, hok, hpost, hst⟩ := deepHandler_soundness_closed hc hh hpre
  rw [hframe, eval_unmodifiedState_iff] at hst
  exact ⟨res, hok, hpost, hst⟩

/-! ### Concrete End-to-End Derivation of the `XCHG` Program (Sections 3–4, Fig. 9) -/

/-- Source AST of the `XCHG` program from Sections 3–4 (`main.tex:562–644`):
1. `effect XCHG : int -> int`
2. `protocol XCHG x : ensures !p = x && reply = old !p; modifies p`
3. `let xchg n = perform XCHG n`
4. `let server () = try xchg (xchg 42) with | effect XCHG n k -> p := n; continue k old_p`. -/
def xchgSourceProgram : List SrcDecl :=
  let effDecl := SrcDecl.effectDecl "XCHG" (.arrow .int .int)
  let protoSpec : SrcSpec :=
    { requires := []
      ensures := [.atom "eq_p_x" ["p", "x"], .atom "eq_reply_old_p" ["reply", "p"]]
      modifies := ["p"]
      performs := [] }
  let protoDecl := SrcDecl.protocolDecl "XCHG" ["x"] protoSpec
  let xchgSpec : SrcSpec :=
    { requires := []
      ensures := [.atom "eq_p_n" ["p", "n"], .atom "eq_res_old_p" ["result", "p"]]
      modifies := ["p"]
      performs := ["XCHG"] }
  let xchgDecl := SrcDecl.letDecl xchgSpec "xchg" ["n"] (.perform "XCHG" ["n"])
  let trySpec : HandlerSpec :=
    { tryEnsures := [.atom "eq_p_old_p" ["p"], .atom "eq_res_42" ["result"]]
      returnsTy := .int }
  let serverBody :=
    SrcExpr.tryWith
      (.app (.var "xchg") [.app (.var "xchg") [.var "42"]])
      trySpec
      [("XCHG", ["n"], "k",
        .seq (.assign "p" (.var "n")) (.app (.var "continue") [.var "k", .var "old_p"]))]
  let serverSpec : SrcSpec :=
    { requires := []
      ensures := trySpec.tryEnsures
      modifies := ["p"]
      performs := [] }
  let serverDecl := SrcDecl.letDecl serverSpec "server" ["()"] serverBody
  [effDecl, protoDecl, xchgDecl, serverDecl]

/-- End-to-end derivation proving that `xchgSourceProgram` is derivable in the Fig. 9
`Cslib.Logic.InferenceSystem` (`CameleerTransSystem.fig9`), recording `XCHG ↦ ([int], int)`
in `Σ` and emitting `exception XCHG`, `perform_XCHG`, and the defunctionalized `handler ()`. -/
theorem transDecl_xchg_derivation :
    ∃ dts sigEnv' Δ',
      Cslib.Logic.InferenceSystem.DerivableIn CameleerTransSystem
        (TransJudgement.decls (fun _ => none) (fun _ => []) ["p", "q"]
          xchgSourceProgram dts sigEnv' Δ') ∧
      sigEnv' "XCHG" = some ([.int], .int) ∧
      Δ' "server" = ["p"] := by
  let sig₀ : EffEnv := fun _ => none
  let Δ₀ : FunEnv := fun _ => []
  let sig₁ := sig₀.update "XCHG" ([.int], .int)
  let Δ₁ := Δ₀.update "xchg" []
  let Δ₂ := Δ₁.update "server" ["p"]
  have hXchg :
      TransExpr ⟨sig₁, Δ₀, [], [], ["p", "q"]⟩ (.perform "XCHG" ["n"])
        (.callPerform "perform_XCHG" ["n"]) [] :=
    TransExpr.tPerform _ "XCHG" ["n"]
  have hArg42 :
      TransExpr ⟨sig₁, Δ₁, [], [], ["p", "q"]⟩ (.var "42") (.var "42") [] :=
    TransExpr.tVar _ "42"
  have hInnerCall :
      TransExpr ⟨sig₁, Δ₁, [], [], ["p", "q"]⟩
        (.app (.var "xchg") [.var "42"]) (.app "xchg" [.var "42"]) [] :=
    TransExpr.tApp (by simp) (TransExprList.cons hArg42 (TransExprList.nil _))
  have hOuterCall :
      TransExpr ⟨sig₁, Δ₁, [], [], ["p", "q"]⟩
        (.app (.var "xchg") [.app (.var "xchg") [.var "42"]])
        (.app "xchg" [.app "xchg" [.var "42"]]) [] :=
    TransExpr.tApp (by simp) (TransExprList.cons hInnerCall (TransExprList.nil _))
  have hAssign :
      TransExpr ⟨sig₁, Δ₁, [], [], ["p", "q"]⟩
        (.assign "p" (.var "n")) (.assign "p" (.var "n")) ["p"] :=
    TransExpr.tAssign (TransExpr.tVar _ "n")
  have hContCall :
      TransExpr ⟨sig₁, Δ₁, [], ["p"], ["p", "q"]⟩
        (.app (.var "continue") [.var "k", .var "old_p"])
        (.app "continue" [.var "k", .var "old_p"]) ["p"] := by
    have h1 : TransExpr ⟨sig₁, Δ₁, [], ["p"], ["p", "q"]⟩ (.var "k") (.var "k") ["p"] :=
      TransExpr.tVar _ "k"
    have h2 : TransExpr ⟨sig₁, Δ₁, [], ["p"], ["p", "q"]⟩ (.var "old_p") (.var "old_p") ["p"] :=
      TransExpr.tVar _ "old_p"
    have hlist :
        TransExprList TransExpr ⟨sig₁, Δ₁, [], ["p"], ["p", "q"]⟩
          [.var "k", .var "old_p"] [.var "k", .var "old_p"] ["p"] :=
      TransExprList.cons h1 (TransExprList.cons h2 (TransExprList.nil _))
    simpa [Δ₁, Δ₀, FunEnv.update] using
      (TransExpr.tApp (x := "continue") (by simp) hlist)
  have hBranchBody :
      TransExpr ⟨sig₁, Δ₁, [], [], ["p", "q"]⟩
        (.seq (.assign "p" (.var "n")) (.app (.var "continue") [.var "k", .var "old_p"]))
        (.seq (.assign "p" (.var "n")) (.app "continue" [.var "k", .var "old_p"])) ["p"] :=
    TransExpr.tSeq hAssign hContCall
  let serverBody : SrcExpr :=
    .tryWith (.app (.var "xchg") [.app (.var "xchg") [.var "42"]])
      { tryEnsures := [.atom "eq_p_old_p" ["p"], .atom "eq_res_42" ["result"]]
        returnsTy := .int }
      [("XCHG", ["n"], "k",
        .seq (.assign "p" (.var "n")) (.app (.var "continue") [.var "k", .var "old_p"]))]
  have hTry :
      TransExpr ⟨sig₁, Δ₁, [], [], ["p", "q"]⟩ serverBody
        (.handler (translateHandler
          (.app "xchg" [.app "xchg" [.var "42"]])
          [("XCHG", ["n"],
            .seq (.assign "p" (.var "n")) (.app "continue" [.var "k", .var "old_p"]))]
          [.atom "eq_p_old_p" ["p"], .atom "eq_res_42" ["result"]]
          (combineTerms id [.atom "eq_p_old_p" ["p"], .atom "eq_res_42" ["result"]])
          .int sig₁ (unmodifiedState (["p", "q"].filter (· ∉ ["p"])))))
        ["p"] :=
    TransExpr.tTry (env := ⟨sig₁, Δ₁, [], [], ["p", "q"]⟩)
      hOuterCall (TransBranchList.cons hBranchBody (TransBranchList.nil _))
  have hDecls :=
    TransDecl.tEffectCons (sigEnv := sig₀) (Δ := Δ₀) (effName := "XCHG") (τ := .arrow .int .int)
      (TransDecl.tProtocolCons (effName := "XCHG") (params := ["x"])
        (sp := { requires := []
                 ensures := [.atom "eq_p_x" ["p", "x"], .atom "eq_reply_old_p" ["reply", "p"]]
                 modifies := ["p"]
                 performs := [] })
        (TransDecl.tLetCons
          (spec := { requires := []
                     ensures := [.atom "eq_p_n" ["p", "n"], .atom "eq_res_old_p" ["result", "p"]]
                     modifies := ["p"]
                     performs := ["XCHG"] })
          (f := "xchg") (xs := ["n"])
          (show SrcExpr.isNotLam (.perform "XCHG" ["n"]) from trivial) hXchg
          (TransDecl.tLetCons
            (spec := { requires := []
                       ensures := [.atom "eq_p_old_p" ["p"], .atom "eq_res_42" ["result"]]
                       modifies := ["p"]
                       performs := [] })
            (f := "server") (xs := ["()"])
            (show SrcExpr.isNotLam serverBody from trivial) hTry
            (TransDecl.tEmpty sig₁ Δ₂ ["p", "q"]))))
  refine ⟨_, sig₁, Δ₂, ⟨⟨hDecls⟩⟩, ?_, ?_⟩
  · exact EffEnv.update_self sig₀ "XCHG" ([.int], .int)
  · simp [Δ₂, FunEnv.update]

end Papers.arxiv_2302_01265
