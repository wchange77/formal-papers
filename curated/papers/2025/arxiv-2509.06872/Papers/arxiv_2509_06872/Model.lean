module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Kent, Ugur Y. Yavuz, Siddhartha
   Jayanti, Stephanie Balzer, Guy Blelloch, "Mechanized Metatheory of Forward Reasoning for
   End-to-End Linearizability Proofs", arXiv:2509.06872, https://arxiv.org/abs/2509.06872.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

import Mathlib.Tactic.Common

/-!
# Concurrent System Model, Operational Semantics, and Linearizability

This module formalizes Section 3 of Kent, Yavuz, Jayanti, Balzer, and
Blelloch (`arXiv:2509.06872`): values, shared object types, execution lines and runs,
imperative implementations over base objects (terms, statements, frames, configurations, and
small-step global dynamics), atomic configurations and runs, and Lynch-style linearizability.

## Main definitions

* `Papers.arxiv_2509_06872.Val` — value domain (`int`, `bool`, `unit`, `pair`).
* `Papers.arxiv_2509_06872.ObjectType` and `Papers.arxiv_2509_06872.Object` — shared
  object state machines with nondeterministic transition relations.
* `Papers.arxiv_2509_06872.Line`, `Papers.arxiv_2509_06872.Run`,
  `Papers.arxiv_2509_06872.Run.final`, `Papers.arxiv_2509_06872.Run.behavior`, and
  `Papers.arxiv_2509_06872.WellFormedRun` — syntactic runs, histories, and well-formedness.
* `Papers.arxiv_2509_06872.Term`, `Papers.arxiv_2509_06872.Stmt`,
  `Papers.arxiv_2509_06872.TermEval`, `Papers.arxiv_2509_06872.StmtEval`,
  `Papers.arxiv_2509_06872.Implementation`, `Papers.arxiv_2509_06872.Frame`,
  `Papers.arxiv_2509_06872.FrameEval`, `Papers.arxiv_2509_06872.ImplConfig`,
  `Papers.arxiv_2509_06872.ImplStep`, and `Papers.arxiv_2509_06872.WFImpl` — concrete
  imperative implementations using base objects.
* `Papers.arxiv_2509_06872.Status`, `Papers.arxiv_2509_06872.AtomicConfig`,
  `Papers.arxiv_2509_06872.AtomicStep`, `Papers.arxiv_2509_06872.WFAtomic`, and
  `Papers.arxiv_2509_06872.Linearizable` — reference atomic runs and linearizability.
* `Papers.arxiv_2509_06872.atomicImpl` — the canonical two-line atomic implementation of an
  object using itself as a base object.

## Main results

* `Papers.arxiv_2509_06872.atomicImpl_linearizable` — every canonical two-line atomic
  implementation is linearizable.
-/

public section

namespace Papers.arxiv_2509_06872

universe u v w v₁ w₁ v₂ w₂ r s t

/-! ### Relational Point Updates -/

/-- Relational point update of a function `f : α → β` at key `a` with value `b`:
`f' a = b` and `f'` agrees with `f` at every `x ≠ a`. -/
def IsUpdate {α : Type u} {β : Type v} (f : α → β) (a : α) (b : β) (f' : α → β) : Prop :=
  f' a = b ∧ ∀ x, x ≠ a → f' x = f x

/-- Characterization of `IsUpdate`. -/
theorem isUpdate_iff {α : Type u} {β : Type v} {f f' : α → β} {a : α} {b : β} :
    IsUpdate f a b f' ↔ f' a = b ∧ ∀ x, x ≠ a → f' x = f x :=
  Iff.rfl

/-- An updated function takes the new value at the updated point. -/
theorem IsUpdate.apply_self {α : Type u} {β : Type v} {f f' : α → β}
    {a : α} {b : β} (h : IsUpdate f a b f') : f' a = b :=
  h.1

/-- An updated function agrees with the original function away from the updated point. -/
theorem IsUpdate.apply_ne {α : Type u} {β : Type v} {f f' : α → β}
    {a x : α} {b : β} (h : IsUpdate f a b f') (hx : x ≠ a) : f' x = f x :=
  h.2 x hx

/-- Updating a point with its existing value leaves the function unchanged. -/
theorem IsUpdate.refl {α : Type u} {β : Type v} (f : α → β) (a : α) :
    IsUpdate f a (f a) f :=
  ⟨rfl, fun _ _ ↦ rfl⟩

/-- Any two point updates at the same key with the same value are extensionally equal. -/
theorem IsUpdate.unique {α : Type u} {β : Type v} {f f₁ f₂ : α → β}
    {a : α} {b : β} (h₁ : IsUpdate f a b f₁) (h₂ : IsUpdate f a b f₂) : f₁ = f₂ := by
  classical
  funext x
  by_cases hx : x = a
  · subst hx
    exact h₁.1.trans h₂.1.symm
  · exact (h₁.2 x hx).trans (h₂.2 x hx).symm

/-- Updating at a point with its existing value yields the original function. -/
theorem IsUpdate.eq_self {α : Type u} {β : Type v} {f f' : α → β}
    {a : α} (h : IsUpdate f a (f a) f') : f' = f :=
  h.unique (IsUpdate.refl f a)

/-- Reversing a point update restores the original function. -/
theorem IsUpdate.symm {α : Type u} {β : Type v} {f f' : α → β}
    {a : α} {b : β} (h : IsUpdate f a b f') : IsUpdate f' a (f a) f :=
  ⟨rfl, fun x hx ↦ (h.2 x hx).symm⟩

/-- Every function admits a point update at any key with any value. -/
theorem IsUpdate.exists {α : Type u} {β : Type v} (f : α → β) (a : α) (b : β) :
    ∃ f', IsUpdate f a b f' := by
  classical
  refine ⟨fun x ↦ if x = a then b else f x, ?_, ?_⟩
  · simp
  · intro x hx
    simp [hx]

/-- Overwriting twice at the same key is equivalent to overwriting once with the final value. -/
theorem IsUpdate.overwrite {α : Type u} {β : Type v} {f f₁ f₂ : α → β}
    {a : α} {b₁ b₂ : β} (h₁ : IsUpdate f a b₁ f₁) (h₂ : IsUpdate f₁ a b₂ f₂) :
    IsUpdate f a b₂ f₂ :=
  ⟨h₂.1, fun x hx ↦ (h₂.2 x hx).trans (h₁.2 x hx)⟩

/-- Relational point update of a dependent function `f : (a : α) → β a` at key `a` with value
`b : β a`. -/
def IsDepUpdate {α : Type u} {β : α → Type v} (f : (a : α) → β a) (a : α) (b : β a)
    (f' : (a : α) → β a) : Prop :=
  f' a = b ∧ ∀ x, x ≠ a → f' x = f x

/-- Characterization of `IsDepUpdate`. -/
theorem isDepUpdate_iff {α : Type u} {β : α → Type v} {f f' : (a : α) → β a}
    {a : α} {b : β a} :
    IsDepUpdate f a b f' ↔ f' a = b ∧ ∀ x, x ≠ a → f' x = f x :=
  Iff.rfl

/-- An updated dependent function takes the new value at the updated point. -/
theorem IsDepUpdate.apply_self {α : Type u} {β : α → Type v} {f f' : (a : α) → β a}
    {a : α} {b : β a} (h : IsDepUpdate f a b f') : f' a = b :=
  h.1

/-- An updated dependent function agrees with the original function away from the updated
point. -/
theorem IsDepUpdate.apply_ne {α : Type u} {β : α → Type v} {f f' : (a : α) → β a}
    {a x : α} {b : β a} (h : IsDepUpdate f a b f') (hx : x ≠ a) : f' x = f x :=
  h.2 x hx

/-- Updating a dependent function with its existing value leaves it unchanged. -/
theorem IsDepUpdate.refl {α : Type u} {β : α → Type v} (f : (a : α) → β a) (a : α) :
    IsDepUpdate f a (f a) f :=
  ⟨rfl, fun _ _ ↦ rfl⟩

/-- Any two dependent point updates at the same key with the same value are equal. -/
theorem IsDepUpdate.unique {α : Type u} {β : α → Type v} {f f₁ f₂ : (a : α) → β a}
    {a : α} {b : β a} (h₁ : IsDepUpdate f a b f₁) (h₂ : IsDepUpdate f a b f₂) : f₁ = f₂ := by
  classical
  funext x
  by_cases hx : x = a
  · subst hx
    exact h₁.1.trans h₂.1.symm
  · exact (h₁.2 x hx).trans (h₂.2 x hx).symm

/-- Updating a dependent function at a key with its existing value yields the original
function. -/
theorem IsDepUpdate.eq_self {α : Type u} {β : α → Type v} {f f' : (a : α) → β a}
    {a : α} (h : IsDepUpdate f a (f a) f') : f' = f :=
  h.unique (IsDepUpdate.refl f a)

/-- Every dependent function admits a point update at any key with any value. -/
theorem IsDepUpdate.exists {α : Type u} {β : α → Type v} (f : (a : α) → β a) (a : α) (b : β a) :
    ∃ f', IsDepUpdate f a b f' := by
  classical
  refine ⟨fun x ↦ if hx : x = a then hx ▸ b else f x, ?_, ?_⟩
  · simp
  · intro x hx
    simp [hx]

/-! ### Values and Shared Object Types (§3.1) -/

/-- Value domain `Val` of arguments and return values on shared objects (`main.tex`, §3.1). -/
inductive Val where
  /-- Integer value. -/
  | int (n : Int)
  /-- Boolean value. -/
  | bool (b : Bool)
  /-- Unit value. -/
  | unit
  /-- Ordered pair of values. -/
  | pair (v v' : Val)
  deriving DecidableEq, Repr

/-- Specification of a shared object type parameterized over process identifiers `Proc`
(`object_type` in `main.tex`, §3.1). -/
structure ObjectType (Proc : Type u) : Type (max u (v + 1) (w + 1)) where
  /-- State space `Σ` of the object. -/
  State : Type v
  /-- Set `OP` of operations supported by the object. -/
  Op : Type w
  /-- Nondeterministic transition relation `δ(σ, π, op, arg, σ', ret)`. -/
  delta : State → Proc → Op → Val → State → Val → Prop

/-- Typeclass associating every shared object identifier `ω : Obj` with an `ObjectType Proc`
(`Object` in `main.tex`, §3.1). -/
class Object (Proc : Type u) (Obj : Type r) where
  /-- The object type associated with each shared object identifier. -/
  type : Obj → ObjectType.{u, v, w} Proc

/-- State space `Σ_ω` of object `ω`. -/
abbrev ObjState (Proc : Type u) {Obj : Type r} [Object.{u, v, w, r} Proc Obj] (ω : Obj) : Type v :=
  (Object.type (Proc := Proc) ω).State

/-- Operation set `OP_ω` of object `ω`. -/
abbrev ObjOp (Proc : Type u) {Obj : Type r} [Object.{u, v, w, r} Proc Obj] (ω : Obj) : Type w :=
  (Object.type (Proc := Proc) ω).Op

/-- Transition relation `δ_ω` of object `ω`. -/
abbrev objDelta {Proc : Type u} {Obj : Type r} [Object.{u, v, w, r} Proc Obj] (ω : Obj) :
    ObjState Proc ω → Proc → ObjOp Proc ω → Val → ObjState Proc ω → Val → Prop :=
  (Object.type (Proc := Proc) ω).delta

/-! ### Lines, Runs, Histories, and Well-Formed Runs (§3.1) -/

/-- The three kinds of program execution lines on object `ω` (`line` in `main.tex`, §3.1). -/
inductive Line (Proc : Type u) {Obj : Type r} [Object.{u, v, w, r} Proc Obj] (ω : Obj) where
  /-- Invocation of operation `op` with argument `arg`. -/
  | invoke (op : ObjOp Proc ω) (arg : Val)
  /-- Execution of an internal intermediate statement. -/
  | intermediate
  /-- Response returning value `resp`. -/
  | response (resp : Val)

/-- A syntactic run: an alternating sequence of configurations and `(π, l)` events starting from
an initial configuration (`run` in `main.tex`, §3.1). -/
inductive Run (C : Type s) (Proc : Type u) {Obj : Type r} [Object.{u, v, w, r} Proc Obj]
    (ω : Obj) where
  /-- Initial configuration `c`. -/
  | initial (c : C)
  /-- Extending run `r` by process `π` executing line `l` to reach configuration `c`. -/
  | step (r : Run C Proc ω) (π : Proc) (l : Line Proc ω) (c : C)

/-- The final configuration reached by a run (`final` in `main.tex`, §3.1). -/
@[expose]
def Run.final {C : Type s} {Proc : Type u} {Obj : Type r}
    [Object.{u, v, w, r} Proc Obj] {ω : Obj} : Run C Proc ω → C
  | .initial c => c
  | .step _ _ _ c => c

@[simp]
theorem Run.final_initial {C : Type s} {Proc : Type u} {Obj : Type r}
    [Object.{u, v, w, r} Proc Obj] {ω : Obj} (c : C) :
    (Run.initial (Proc := Proc) (ω := ω) c).final = c :=
  rfl

@[simp]
theorem Run.final_step {C : Type s} {Proc : Type u} {Obj : Type r}
    [Object.{u, v, w, r} Proc Obj] {ω : Obj}
    (r : Run C Proc ω) (π : Proc) (l : Line Proc ω) (c : C) :
    (Run.step r π l c).final = c :=
  rfl

/-- The observable behavior (history) of a run: the list of `(π, l)` events with all
`Line.intermediate` events filtered out (`behavior` in `main.tex`, §3.4). -/
@[expose]
def Run.behavior {C : Type s} {Proc : Type u} {Obj : Type r}
    [Object.{u, v, w, r} Proc Obj] {ω : Obj} :
    Run C Proc ω → List (Proc × Line Proc ω)
  | .initial _ => []
  | .step r π (.invoke op arg) _ => r.behavior ++ [(π, .invoke op arg)]
  | .step r _ .intermediate _ => r.behavior
  | .step r π (.response resp) _ => r.behavior ++ [(π, .response resp)]

@[simp]
theorem Run.behavior_initial {C : Type s} {Proc : Type u} {Obj : Type r}
    [Object.{u, v, w, r} Proc Obj] {ω : Obj} (c : C) :
    (Run.initial (Proc := Proc) (ω := ω) c).behavior = [] :=
  rfl

@[simp]
theorem Run.behavior_step_invoke {C : Type s} {Proc : Type u} {Obj : Type r}
    [Object.{u, v, w, r} Proc Obj] {ω : Obj}
    (r : Run C Proc ω) (π : Proc) (op : ObjOp Proc ω) (arg : Val) (c : C) :
    (Run.step r π (.invoke op arg) c).behavior = r.behavior ++ [(π, .invoke op arg)] :=
  rfl

@[simp]
theorem Run.behavior_step_intermediate {C : Type s} {Proc : Type u} {Obj : Type r}
    [Object.{u, v, w, r} Proc Obj] {ω : Obj}
    (r : Run C Proc ω) (π : Proc) (c : C) :
    (Run.step r π .intermediate c).behavior = r.behavior :=
  rfl

@[simp]
theorem Run.behavior_step_response {C : Type s} {Proc : Type u} {Obj : Type r}
    [Object.{u, v, w, r} Proc Obj] {ω : Obj}
    (r : Run C Proc ω) (π : Proc) (resp : Val) (c : C) :
    (Run.step r π (.response resp) c).behavior = r.behavior ++ [(π, .response resp)] :=
  rfl

/-- Well-formedness of a run with respect to an initial configuration `c₀` and step semantics
`stepRel` (`WF` in `main.tex`, §3.1, §3.3, §4.1). -/
inductive WellFormedRun {C : Type s} {Proc : Type u} {Obj : Type r}
    [Object.{u, v, w, r} Proc Obj] {ω : Obj}
    (c₀ : C) (stepRel : C → Proc → Line Proc ω → C → Prop) : Run C Proc ω → Prop where
  /-- The empty run starting at `c₀` is well-formed. -/
  | initial : WellFormedRun c₀ stepRel (.initial c₀)
  /-- Extending a well-formed run by a valid step yields a well-formed run. -/
  | step {r : Run C Proc ω} {π : Proc} {l : Line Proc ω} {c : C} :
      WellFormedRun c₀ stepRel r →
      stepRel r.final π l c →
      WellFormedRun c₀ stepRel (.step r π l c)

/-! ### Implementations Using Base Objects (§3.2) -/

/-- Unary operators on `Val`. -/
inductive Uop where
  /-- Integer negation. -/
  | neg
  /-- Boolean negation. -/
  | not
  deriving DecidableEq, Repr

/-- Terms in the imperative implementation language (`main.tex`, §3.2). -/
inductive Term (Proc : Type u) (BaseObj : Type r) (Var : Type s)
    [Object.{u, v, w, r} Proc BaseObj] where
  /-- Local register lookup. -/
  | var (x : Var)
  /-- Argument passed to the enclosing high-level operation. -/
  | arg
  /-- Base-object operation invocation returning a value. -/
  | invoke (ωb : BaseObj) (op : ObjOp Proc ωb) (e : Term Proc BaseObj Var)
  /-- Unary operator application. -/
  | uop (u : Uop) (e : Term Proc BaseObj Var)
  /-- Pair construction. -/
  | pair (e₁ e₂ : Term Proc BaseObj Var)
  /-- First projection of a pair. -/
  | projL (e : Term Proc BaseObj Var)
  /-- Second projection of a pair. -/
  | projR (e : Term Proc BaseObj Var)
  /-- Integer literal. -/
  | int (n : Int)
  /-- Boolean literal. -/
  | bool (b : Bool)
  /-- Unit literal. -/
  | unit

/-- Statements executed atomically at each intermediate line (`main.tex`, §3.2). -/
inductive Stmt (Proc : Type u) (BaseObj : Type r) (Var : Type s)
    [Object.{u, v, w, r} Proc BaseObj] where
  /-- No-op statement. -/
  | skip
  /-- Sequential composition. -/
  | seq (s₁ s₂ : Stmt Proc BaseObj Var)
  /-- Conditional branch. -/
  | ite (e : Term Proc BaseObj Var) (s₁ s₂ : Stmt Proc BaseObj Var)
  /-- Assignment of a term's value to a local variable. -/
  | assign (x : Var) (e : Term Proc BaseObj Var)
  /-- Unconditional jump to program counter `l`. -/
  | goto (l : Nat)
  /-- Procedure return with the value of term `e`. -/
  | ret (e : Term Proc BaseObj Var)
  /-- Base-object operation invocation discarding its return value. -/
  | invoke (ωb : BaseObj) (op : ObjOp Proc ωb) (e : Term Proc BaseObj Var)

/-- Control-transfer signal produced by evaluating a statement (`signal` in `main.tex`, §3.2). -/
inductive Signal where
  /-- Advance to the next line (`pc + 1`). -/
  | cont
  /-- Jump to program counter `l`. -/
  | goto (l : Nat)
  /-- Return value `v` from the procedure. -/
  | ret (v : Val)
  deriving DecidableEq, Repr

/-- Big-step evaluation of terms `⟨π, arg, ψ, ε, e⟩ ⇓_e ⟨ε', v⟩` (`main.tex`, §3.2). -/
inductive TermEval {Proc : Type u} {BaseObj : Type r} {Var : Type s}
    [Object.{u, v, w, r} Proc BaseObj] :
    Proc → Val → (Var → Option Val) → ((ωb : BaseObj) → ObjState Proc ωb) →
    Term Proc BaseObj Var → ((ωb : BaseObj) → ObjState Proc ωb) → Val → Prop where
  /-- Reading a bound local variable. -/
  | var {π arg ψ ε x val} :
      ψ x = some val →
      TermEval π arg ψ ε (.var x) ε val
  /-- Reading the high-level operation argument. -/
  | arg {π arg ψ ε} :
      TermEval π arg ψ ε .arg ε arg
  /-- Evaluating an integer literal. -/
  | int {π arg ψ ε n} :
      TermEval π arg ψ ε (.int n) ε (.int n)
  /-- Evaluating a boolean literal. -/
  | bool {π arg ψ ε b} :
      TermEval π arg ψ ε (.bool b) ε (.bool b)
  /-- Evaluating the unit literal. -/
  | unit {π arg ψ ε} :
      TermEval π arg ψ ε .unit ε .unit
  /-- Evaluating a pair left-to-right. -/
  | pair {π arg ψ ε ε₁ ε₂ e₁ e₂ v₁ v₂} :
      TermEval π arg ψ ε e₁ ε₁ v₁ →
      TermEval π arg ψ ε₁ e₂ ε₂ v₂ →
      TermEval π arg ψ ε (.pair e₁ e₂) ε₂ (.pair v₁ v₂)
  /-- Projecting the first component of a pair. -/
  | projL {π arg ψ ε ε' e v₁ v₂} :
      TermEval π arg ψ ε e ε' (.pair v₁ v₂) →
      TermEval π arg ψ ε (.projL e) ε' v₁
  /-- Projecting the second component of a pair. -/
  | projR {π arg ψ ε ε' e v₁ v₂} :
      TermEval π arg ψ ε e ε' (.pair v₁ v₂) →
      TermEval π arg ψ ε (.projR e) ε' v₂
  /-- Negating an integer value. -/
  | uopNeg {π arg ψ ε ε' e n} :
      TermEval π arg ψ ε e ε' (.int n) →
      TermEval π arg ψ ε (.uop .neg e) ε' (.int (-n))
  /-- Negating a boolean value. -/
  | uopNot {π arg ψ ε ε' e b} :
      TermEval π arg ψ ε e ε' (.bool b) →
      TermEval π arg ψ ε (.uop .not e) ε' (.bool (!b))
  /-- Invoking a base-object operation and returning its result. -/
  | invoke {π arg ψ ε ε₁ ε₂ ωb op e vArg σ' vRet} :
      TermEval π arg ψ ε e ε₁ vArg →
      objDelta ωb (ε₁ ωb) π op vArg σ' vRet →
      IsDepUpdate ε₁ ωb σ' ε₂ →
      TermEval π arg ψ ε (.invoke ωb op e) ε₂ vRet

/-- Big-step evaluation of statements `⟨π, arg, ψ, ε, s⟩ ⇓_s ⟨ψ', ε', sig⟩`
(`main.tex`, §3.2). -/
inductive StmtEval {Proc : Type u} {BaseObj : Type r} {Var : Type s}
    [Object.{u, v, w, r} Proc BaseObj] :
    Proc → Val → (Var → Option Val) → ((ωb : BaseObj) → ObjState Proc ωb) →
    Stmt Proc BaseObj Var → (Var → Option Val) → ((ωb : BaseObj) → ObjState Proc ωb) →
    Signal → Prop where
  /-- Evaluating `skip` preserves state and yields `cont`. -/
  | skip {π arg ψ ε} :
      StmtEval π arg ψ ε .skip ψ ε .cont
  /-- Sequential composition when the first statement yields `cont`. -/
  | seqContinue {π arg ψ ψ₁ ψ₂ ε ε₁ ε₂ s₁ s₂ sig} :
      StmtEval π arg ψ ε s₁ ψ₁ ε₁ .cont →
      StmtEval π arg ψ₁ ε₁ s₂ ψ₂ ε₂ sig →
      StmtEval π arg ψ ε (.seq s₁ s₂) ψ₂ ε₂ sig
  /-- Sequential composition short-circuits on `goto`. -/
  | seqGoto {π arg ψ ψ₁ ε ε₁ s₁ s₂ l} :
      StmtEval π arg ψ ε s₁ ψ₁ ε₁ (.goto l) →
      StmtEval π arg ψ ε (.seq s₁ s₂) ψ₁ ε₁ (.goto l)
  /-- Sequential composition short-circuits on `ret`. -/
  | seqReturn {π arg ψ ψ₁ ε ε₁ s₁ s₂ val} :
      StmtEval π arg ψ ε s₁ ψ₁ ε₁ (.ret val) →
      StmtEval π arg ψ ε (.seq s₁ s₂) ψ₁ ε₁ (.ret val)
  /-- Conditional branch taking the `then` arm. -/
  | iteTrue {π arg ψ ψ' ε ε₁ ε' e s₁ s₂ sig} :
      TermEval π arg ψ ε e ε₁ (.bool true) →
      StmtEval π arg ψ ε₁ s₁ ψ' ε' sig →
      StmtEval π arg ψ ε (.ite e s₁ s₂) ψ' ε' sig
  /-- Conditional branch taking the `else` arm. -/
  | iteFalse {π arg ψ ψ' ε ε₁ ε' e s₁ s₂ sig} :
      TermEval π arg ψ ε e ε₁ (.bool false) →
      StmtEval π arg ψ ε₁ s₂ ψ' ε' sig →
      StmtEval π arg ψ ε (.ite e s₁ s₂) ψ' ε' sig
  /-- Local variable assignment. -/
  | assign {π arg ψ ψ' ε ε' x e val} :
      TermEval π arg ψ ε e ε' val →
      IsUpdate ψ x (some val) ψ' →
      StmtEval π arg ψ ε (.assign x e) ψ' ε' .cont
  /-- Unconditional jump. -/
  | goto {π arg ψ ε l} :
      StmtEval π arg ψ ε (.goto l) ψ ε (.goto l)
  /-- Returning the value of term `e`. -/
  | ret {π arg ψ ε ε' e val} :
      TermEval π arg ψ ε e ε' val →
      StmtEval π arg ψ ε (.ret e) ψ ε' (.ret val)
  /-- Invoking a base-object operation as a statement (discarding its return value). -/
  | invoke {π arg ψ ε ε₁ ε₂ ωb op e vArg σ' vRet} :
      TermEval π arg ψ ε e ε₁ vArg →
      objDelta ωb (ε₁ ωb) π op vArg σ' vRet →
      IsDepUpdate ε₁ ωb σ' ε₂ →
      StmtEval π arg ψ ε (.invoke ωb op e) ψ ε₂ .cont

/-- Implementation of a high-level shared object `ω : Obj` in terms of base objects `BaseObj`
(`Implementation` in `main.tex`, §3.2). -/
structure Implementation (Proc : Type u) (BaseObj : Type r) {Obj : Type t} (Var : Type s)
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] (ω : Obj) where
  /-- Initial state `σ₀ ∈ Σ_ω` of the implemented object. -/
  initialState : ObjState Proc ω
  /-- Initial state assignment for every base object `ωb ∈ BaseObj`. -/
  initialBaseStates : (ωb : BaseObj) → ObjState Proc ωb
  /-- Procedure (list of statements) implementing each operation on `ω`. -/
  procedures : ObjOp Proc ω → List (Stmt Proc BaseObj Var)

/-- Local execution frame of a process with an outstanding operation (`frame` in
`main.tex`, §3.2). -/
@[ext]
structure Frame (Proc : Type u) {Obj : Type t} (Var : Type s)
    [Object.{u, v, w, t} Proc Obj] (ω : Obj) where
  /-- Pending high-level operation. -/
  op : ObjOp Proc ω
  /-- Current program counter (0-indexed into the procedure). -/
  pc : Nat
  /-- Argument with which the pending operation was invoked. -/
  arg : Val
  /-- Partial valuation of private local registers. -/
  registers : Var → Option Val

/-- Initial frame created when a process invokes `op` with argument `arg`. -/
@[expose]
def initialFrame {Proc : Type u} {Obj : Type t} {Var : Type s}
    [Object.{u, v, w, t} Proc Obj] {ω : Obj} (op : ObjOp Proc ω) (arg : Val) :
    Frame Proc Var ω where
  op := op
  pc := 0
  arg := arg
  registers := fun _ ↦ none

@[simp]
theorem initialFrame_op {Proc : Type u} {Obj : Type t} {Var : Type s}
    [Object.{u, v, w, t} Proc Obj] {ω : Obj} (op : ObjOp Proc ω) (arg : Val) :
    (initialFrame (Proc := Proc) (Var := Var) (ω := ω) op arg).op = op :=
  rfl

@[simp]
theorem initialFrame_pc {Proc : Type u} {Obj : Type t} {Var : Type s}
    [Object.{u, v, w, t} Proc Obj] {ω : Obj} (op : ObjOp Proc ω) (arg : Val) :
    (initialFrame (Proc := Proc) (Var := Var) (ω := ω) op arg).pc = 0 :=
  rfl

@[simp]
theorem initialFrame_arg {Proc : Type u} {Obj : Type t} {Var : Type s}
    [Object.{u, v, w, t} Proc Obj] {ω : Obj} (op : ObjOp Proc ω) (arg : Val) :
    (initialFrame (Proc := Proc) (Var := Var) (ω := ω) op arg).arg = arg :=
  rfl

@[simp]
theorem initialFrame_registers {Proc : Type u} {Obj : Type t} {Var : Type s}
    [Object.{u, v, w, t} Proc Obj] {ω : Obj} (op : ObjOp Proc ω) (arg : Val) (x : Var) :
    (initialFrame (Proc := Proc) (Var := Var) (ω := ω) op arg).registers x = none :=
  rfl

/-- Outcome of stepping a frame by one line (`procedure_signal` in `main.tex`, §3.2). -/
inductive ProcedureSignal (Proc : Type u) {Obj : Type t} (Var : Type s)
    [Object.{u, v, w, t} Proc Obj] (ω : Obj) where
  /-- Operation continues with updated frame `f`. -/
  | next (f : Frame Proc Var ω)
  /-- Operation returns value `v`. -/
  | ret (v : Val)

/-- Big-step dynamics for frames `⟨π, ε, f⟩ ⇓_f ⟨ε', sig⟩` (`main.tex`, §3.2). -/
inductive FrameEval {Proc : Type u} {BaseObj : Type r} {Obj : Type t} {Var : Type s}
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    (impl : Implementation Proc BaseObj Var ω) :
    Proc → ((ωb : BaseObj) → ObjState Proc ωb) → Frame Proc Var ω →
    ((ωb : BaseObj) → ObjState Proc ωb) → ProcedureSignal Proc Var ω → Prop where
  /-- Statement returns `cont`: increment `pc` and update registers. -/
  | cont {π ε ε' f stmt ψ'} :
      (impl.procedures f.op)[f.pc]? = some stmt →
      StmtEval π f.arg f.registers ε stmt ψ' ε' .cont →
      FrameEval impl π ε f ε' (.next { f with pc := f.pc + 1, registers := ψ' })
  /-- Statement returns `goto pc'`: jump to `pc'` and update registers. -/
  | goto {π ε ε' f stmt ψ' pc'} :
      (impl.procedures f.op)[f.pc]? = some stmt →
      StmtEval π f.arg f.registers ε stmt ψ' ε' (.goto pc') →
      FrameEval impl π ε f ε' (.next { f with pc := pc', registers := ψ' })
  /-- Statement returns `ret val`: propagate return value. -/
  | ret {π ε ε' f stmt ψ' val} :
      (impl.procedures f.op)[f.pc]? = some stmt →
      StmtEval π f.arg f.registers ε stmt ψ' ε' (.ret val) →
      FrameEval impl π ε f ε' (.ret val)

/-! ### Global Implementation Dynamics (§3.3) -/

/-- Global concrete configuration of an implementation: per-process optional frame and
shared base-object state assignment (`configuration` in `main.tex`, §3.3). -/
@[ext]
structure ImplConfig (Proc : Type u) (BaseObj : Type r) {Obj : Type t} (Var : Type s)
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] (ω : Obj) where
  /-- Mapping from each process to its active frame (or `none` if idle). -/
  outstanding : Proc → Option (Frame Proc Var ω)
  /-- Current state of every base object. -/
  baseStates : (ωb : BaseObj) → ObjState Proc ωb

/-- Initial concrete configuration specified by an implementation (`main.tex`, §3.3). -/
@[expose]
def Implementation.initialConfig {Proc : Type u} {BaseObj : Type r} {Obj : Type t} {Var : Type s}
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    (impl : Implementation Proc BaseObj Var ω) : ImplConfig Proc BaseObj Var ω where
  outstanding := fun _ ↦ none
  baseStates := impl.initialBaseStates

@[simp]
theorem Implementation.initialConfig_outstanding {Proc : Type u} {BaseObj : Type r} {Obj : Type t}
    {Var : Type s} [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    (impl : Implementation Proc BaseObj Var ω) (π : Proc) :
    impl.initialConfig.outstanding π = none :=
  rfl

@[simp]
theorem Implementation.initialConfig_baseStates {Proc : Type u} {BaseObj : Type r} {Obj : Type t}
    {Var : Type s} [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    (impl : Implementation Proc BaseObj Var ω) (ωb : BaseObj) :
    impl.initialConfig.baseStates ωb = impl.initialBaseStates ωb :=
  rfl

/-- Small-step global dynamics `⟨χ, ε, π, l⟩ ↦ ⟨χ', ε'⟩` for an implementation
(`main.tex`, §3.3). -/
inductive ImplStep {Proc : Type u} {BaseObj : Type r} {Obj : Type t} {Var : Type s}
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    (impl : Implementation Proc BaseObj Var ω) :
    ImplConfig Proc BaseObj Var ω → Proc → Line Proc ω → ImplConfig Proc BaseObj Var ω → Prop where
  /-- An idle process invokes operation `op` with argument `arg`. -/
  | invoke {c c' π op arg} :
      c.outstanding π = none →
      IsUpdate c.outstanding π (some (initialFrame op arg)) c'.outstanding →
      c'.baseStates = c.baseStates →
      ImplStep impl c π (.invoke op arg) c'
  /-- An active process takes an intermediate step advancing its frame. -/
  | intermediate {c c' π f f'} :
      c.outstanding π = some f →
      FrameEval impl π c.baseStates f c'.baseStates (.next f') →
      IsUpdate c.outstanding π (some f') c'.outstanding →
      ImplStep impl c π .intermediate c'
  /-- An active process finishes its procedure and responds with value `val`. -/
  | response {c c' π f val} :
      c.outstanding π = some f →
      FrameEval impl π c.baseStates f c'.baseStates (.ret val) →
      IsUpdate c.outstanding π none c'.outstanding →
      ImplStep impl c π (.response val) c'

/-- Well-formed runs of an implementation (`WF_impl` in `main.tex`, §3.3). -/
abbrev WFImpl {Proc : Type u} {BaseObj : Type r} {Obj : Type t} {Var : Type s}
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    (impl : Implementation Proc BaseObj Var ω) :
    Run (ImplConfig Proc BaseObj Var ω) Proc ω → Prop :=
  WellFormedRun impl.initialConfig (ImplStep impl)

/-! ### Atomic Configurations, Atomic Runs, and Linearizability (§3.3–3.4) -/

/-- Status of a process in a reference atomic run (`status` in `main.tex`, §3.3). -/
inductive Status (Proc : Type u) {Obj : Type t} [Object.{u, v, w, t} Proc Obj] (ω : Obj) where
  /-- The process has no outstanding operation. -/
  | idle
  /-- The process invoked `op(arg)` and has not yet linearized. -/
  | pending (op : ObjOp Proc ω) (arg : Val)
  /-- The process linearized its outstanding operation with return value `res`. -/
  | linearized (res : Val)

/-- Configuration of the reference atomic system: object state `σ` and process-status
mapping `f` (`main.tex`, §3.3). -/
@[ext]
structure AtomicConfig (Proc : Type u) {Obj : Type t}
    [Object.{u, v, w, t} Proc Obj] (ω : Obj) where
  /-- Current abstract state of object `ω`. -/
  state : ObjState Proc ω
  /-- Status of every process in `Proc`. -/
  status : Proc → Status Proc ω

/-- Initial atomic configuration for initial object state `σ₀` (`main.tex`, §3.3). -/
@[expose]
def initialAtomicConfig {Proc : Type u} {Obj : Type t} [Object.{u, v, w, t} Proc Obj] {ω : Obj}
    (σ₀ : ObjState Proc ω) : AtomicConfig Proc ω where
  state := σ₀
  status := fun _ ↦ .idle

@[simp]
theorem initialAtomicConfig_state {Proc : Type u} {Obj : Type t}
    [Object.{u, v, w, t} Proc Obj] {ω : Obj} (σ₀ : ObjState Proc ω) :
    (initialAtomicConfig (Proc := Proc) (ω := ω) σ₀).state = σ₀ :=
  rfl

@[simp]
theorem initialAtomicConfig_status {Proc : Type u} {Obj : Type t}
    [Object.{u, v, w, t} Proc Obj] {ω : Obj} (σ₀ : ObjState Proc ω) (π : Proc) :
    (initialAtomicConfig (Proc := Proc) (ω := ω) σ₀).status π = .idle :=
  rfl

/-- Small-step dynamics `⟨σ, f, π, l⟩ ⇝ ⟨σ', f'⟩` of the reference atomic object
(`main.tex`, §3.3). -/
inductive AtomicStep {Proc : Type u} {Obj : Type t} [Object.{u, v, w, t} Proc Obj] {ω : Obj} :
    AtomicConfig Proc ω → Proc → Line Proc ω → AtomicConfig Proc ω → Prop where
  /-- An idle process invokes `op(arg)`. -/
  | invoke {c c' π op arg} :
      c.status π = .idle →
      c'.state = c.state →
      IsUpdate c.status π (.pending op arg) c'.status →
      AtomicStep c π (.invoke op arg) c'
  /-- A pending process linearizes its operation atomically via `δ_ω`. -/
  | linearize {c c' π op arg res} :
      c.status π = .pending op arg →
      objDelta ω c.state π op arg c'.state res →
      IsUpdate c.status π (.linearized res) c'.status →
      AtomicStep c π .intermediate c'
  /-- A linearized process returns its recorded result `val` and becomes idle. -/
  | response {c c' π val} :
      c.status π = .linearized val →
      c'.state = c.state →
      IsUpdate c.status π .idle c'.status →
      AtomicStep c π (.response val) c'

/-- Well-formed atomic runs starting from initial state `σ₀` (`WF_atomic` in
`main.tex`, §3.3). -/
abbrev WFAtomic {Proc : Type u} {Obj : Type t} [Object.{u, v, w, t} Proc Obj] {ω : Obj}
    (σ₀ : ObjState Proc ω) : Run (AtomicConfig Proc ω) Proc ω → Prop :=
  WellFormedRun (initialAtomicConfig σ₀) AtomicStep

/-- An atomic run `rAtomic` is a linearization of a run `r` (with respect to initial state `σ₀`)
if `rAtomic` is a well-formed atomic run with the same observable behavior (`main.tex`, §3.4). -/
def IsLinearization {C : Type s} {Proc : Type u} {Obj : Type t}
    [Object.{u, v, w, t} Proc Obj] {ω : Obj}
    (σ₀ : ObjState Proc ω) (r : Run C Proc ω) (rAtomic : Run (AtomicConfig Proc ω) Proc ω) : Prop :=
  WFAtomic σ₀ rAtomic ∧ r.behavior = rAtomic.behavior

/-- Characterization of `IsLinearization`. -/
theorem isLinearization_iff {C : Type s} {Proc : Type u} {Obj : Type t}
    [Object.{u, v, w, t} Proc Obj] {ω : Obj}
    {σ₀ : ObjState Proc ω} {r : Run C Proc ω} {rAtomic : Run (AtomicConfig Proc ω) Proc ω} :
    IsLinearization σ₀ r rAtomic ↔ WFAtomic σ₀ rAtomic ∧ r.behavior = rAtomic.behavior :=
  Iff.rfl

/-- Lynch-style linearizability of an implementation: every well-formed run admitted by `impl`
has a linearization (`linearizable` in `main.tex`, §3.4). -/
def Linearizable {Proc : Type u} {BaseObj : Type r} {Obj : Type t} {Var : Type s}
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    (impl : Implementation Proc BaseObj Var ω) : Prop :=
  ∀ r, WFImpl impl r → ∃ rAtomic, IsLinearization impl.initialState r rAtomic

/-- Characterization of `Linearizable`. -/
theorem linearizable_iff {Proc : Type u} {BaseObj : Type r} {Obj : Type t} {Var : Type s}
    [Object.{u, v₁, w₁, r} Proc BaseObj] [Object.{u, v₂, w₂, t} Proc Obj] {ω : Obj}
    (impl : Implementation Proc BaseObj Var ω) :
    Linearizable impl ↔
      ∀ r, WFImpl impl r →
        ∃ rAtomic, WFAtomic impl.initialState rAtomic ∧ r.behavior = rAtomic.behavior :=
  Iff.rfl

/-! ### Inversion Lemmas for Term and Statement Evaluation -/

/-- Inversion lemma for evaluating a local variable term. -/
theorem TermEval.var_inv {Proc : Type u} {BaseObj : Type r} {Var : Type s}
    [Object.{u, v, w, r} Proc BaseObj] {π arg ψ ε ε' x val}
    (h : TermEval (Proc := Proc) (BaseObj := BaseObj) (Var := Var)
      π arg ψ ε (.var x) ε' val) :
    ε' = ε ∧ ψ x = some val := by
  cases h
  exact ⟨rfl, ‹_›⟩

/-- Inversion lemma for evaluating the argument term. -/
theorem TermEval.arg_inv {Proc : Type u} {BaseObj : Type r} {Var : Type s}
    [Object.{u, v, w, r} Proc BaseObj] {π arg ψ ε ε' val}
    (h : TermEval (Proc := Proc) (BaseObj := BaseObj) (Var := Var)
      π arg ψ ε .arg ε' val) :
    ε' = ε ∧ val = arg := by
  cases h
  exact ⟨rfl, rfl⟩

/-- Inversion lemma for evaluating the unit literal term. -/
theorem TermEval.unit_inv {Proc : Type u} {BaseObj : Type r} {Var : Type s}
    [Object.{u, v, w, r} Proc BaseObj] {π arg ψ ε ε' val}
    (h : TermEval (Proc := Proc) (BaseObj := BaseObj) (Var := Var)
      π arg ψ ε .unit ε' val) :
    ε' = ε ∧ val = .unit := by
  cases h
  exact ⟨rfl, rfl⟩

/-- Inversion lemma for evaluating a pair term. -/
theorem TermEval.pair_inv {Proc : Type u} {BaseObj : Type r} {Var : Type s}
    [Object.{u, v, w, r} Proc BaseObj] {π arg ψ ε ε' e₁ e₂ val}
    (h : TermEval (Proc := Proc) (BaseObj := BaseObj) (Var := Var)
      π arg ψ ε (.pair e₁ e₂) ε' val) :
    ∃ ε₁ v₁ v₂,
      TermEval π arg ψ ε e₁ ε₁ v₁ ∧
      TermEval π arg ψ ε₁ e₂ ε' v₂ ∧
      val = .pair v₁ v₂ := by
  cases h with
  | pair h₁ h₂ => exact ⟨_, _, _, h₁, h₂, rfl⟩

/-- Inversion lemma for evaluating a base-object invocation term. -/
theorem TermEval.invoke_inv {Proc : Type u} {BaseObj : Type r} {Var : Type s}
    [Object.{u, v, w, r} Proc BaseObj] {π arg ψ ε ε' ωb op e val}
    (h : TermEval (Proc := Proc) (BaseObj := BaseObj) (Var := Var)
      π arg ψ ε (.invoke ωb op e) ε' val) :
    ∃ ε₁ vArg σ',
      TermEval π arg ψ ε e ε₁ vArg ∧
      objDelta ωb (ε₁ ωb) π op vArg σ' val ∧
      IsDepUpdate ε₁ ωb σ' ε' := by
  cases h with
  | invoke he hd hu => exact ⟨_, _, _, he, hd, hu⟩

/-- Inversion lemma for evaluating a local variable assignment statement. -/
theorem StmtEval.assign_inv {Proc : Type u} {BaseObj : Type r} {Var : Type s}
    [Object.{u, v, w, r} Proc BaseObj] {π arg ψ ψ' ε ε' x e sig}
    (h : StmtEval (Proc := Proc) (BaseObj := BaseObj) (Var := Var)
      π arg ψ ε (.assign x e) ψ' ε' sig) :
    ∃ val, TermEval π arg ψ ε e ε' val ∧ IsUpdate ψ x (some val) ψ' ∧ sig = .cont := by
  cases h with
  | assign he hu => exact ⟨_, he, hu, rfl⟩

/-- Inversion lemma for evaluating a return statement. -/
theorem StmtEval.ret_inv {Proc : Type u} {BaseObj : Type r} {Var : Type s}
    [Object.{u, v, w, r} Proc BaseObj] {π arg ψ ψ' ε ε' e sig}
    (h : StmtEval (Proc := Proc) (BaseObj := BaseObj) (Var := Var)
      π arg ψ ε (.ret e) ψ' ε' sig) :
    ∃ val, TermEval π arg ψ ε e ε' val ∧ ψ' = ψ ∧ sig = .ret val := by
  cases h with
  | ret he => exact ⟨_, he, rfl, rfl⟩

/-- Inversion lemma for evaluating a base-object invocation statement. -/
theorem StmtEval.invoke_inv {Proc : Type u} {BaseObj : Type r} {Var : Type s}
    [Object.{u, v, w, r} Proc BaseObj] {π arg ψ ψ' ε ε' ωb op e sig}
    (h : StmtEval (Proc := Proc) (BaseObj := BaseObj) (Var := Var)
      π arg ψ ε (.invoke ωb op e) ψ' ε' sig) :
    ∃ ε₁ vArg σ' vRet,
      TermEval π arg ψ ε e ε₁ vArg ∧
      objDelta ωb (ε₁ ωb) π op vArg σ' vRet ∧
      IsDepUpdate ε₁ ωb σ' ε' ∧
      ψ' = ψ ∧ sig = .cont := by
  cases h with
  | invoke he hd hu => exact ⟨_, _, _, _, he, hd, hu, rfl, rfl⟩

/-! ### Canonical Two-Line Atomic Implementation (§3.3) -/

/-- The canonical two-line atomic implementation of `ω : Obj` using `Obj` itself as the set of
base objects (`main.tex`, §3.3): line 0 invokes `op(arg)` on `ω` and stores the result in
`retVar`, and line 1 returns `retVar`. -/
def atomicImpl {Proc : Type u} {Obj : Type t} {Var : Type s} [Object.{u, v, w, t} Proc Obj]
    (ω : Obj) (retVar : Var) (initStates : (ω' : Obj) → ObjState Proc ω') :
    Implementation Proc Obj Var ω where
  initialState := initStates ω
  initialBaseStates := initStates
  procedures op := [.assign retVar (.invoke ω op .arg), .ret (.var retVar)]

/-- Map a configuration of `atomicImpl` to its corresponding `AtomicConfig`. -/
private def atomicImplToConfig {Proc : Type u} {Obj : Type t} {Var : Type s}
    [Object.{u, v, w, t} Proc Obj] {ω : Obj} (retVar : Var)
    (c : ImplConfig Proc Obj Var ω) : AtomicConfig Proc ω where
  state := c.baseStates ω
  status π :=
    match c.outstanding π with
    | none => .idle
    | some f =>
        match f.pc, f.registers retVar with
        | 0, _ => .pending f.op f.arg
        | _, some v => .linearized v
        | _, none => .pending f.op f.arg

private def AtomicImplFrameWF {Proc : Type u} {Obj : Type t} {Var : Type s}
    [Object.{u, v, w, t} Proc Obj] {ω : Obj} (retVar : Var)
    (c : ImplConfig Proc Obj Var ω) : Prop :=
  ∀ π f, c.outstanding π = some f →
    f.pc = 0 ∨ (f.pc = 1 ∧ ∃ v, f.registers retVar = some v)

private theorem atomicImpl_simulates {Proc : Type u} {Obj : Type t} {Var : Type s}
    [Object.{u, v, w, t} Proc Obj] {ω : Obj} (retVar : Var)
    (initStates : (ω' : Obj) → ObjState Proc ω')
    {r : Run (ImplConfig Proc Obj Var ω) Proc ω}
    (hr : WFImpl (atomicImpl ω retVar initStates) r) :
    AtomicImplFrameWF retVar r.final ∧
      ∃ rAtomic,
        WFAtomic (initStates ω) rAtomic ∧
        r.behavior = rAtomic.behavior ∧
        rAtomic.final = atomicImplToConfig retVar r.final := by
  classical
  induction hr with
  | initial =>
    refine ⟨?_, .initial (initialAtomicConfig (initStates ω)), .initial, rfl, ?_⟩
    · intro π f hf
      simp [Implementation.initialConfig] at hf
    · ext
      · rfl
      · simp [atomicImplToConfig, Implementation.initialConfig]
  | @step r π l c _ hstep ih =>
    rcases ih with ⟨hwf, rAtomic, hat, hbeh, hfin⟩
    cases hstep with
    | invoke hout hupd hbase =>
      rename_i op arg
      refine ⟨?_, .step rAtomic π (.invoke op arg) (atomicImplToConfig retVar c), ?_, ?_, rfl⟩
      · intro π' f' hf'
        simp only [Run.final_step] at hf'
        by_cases hEq : π' = π
        · subst hEq
          rw [hupd.apply_self] at hf'
          cases hf'
          exact Or.inl rfl
        · rw [hupd.apply_ne hEq] at hf'
          exact hwf π' f' hf'
      · refine .step hat ?_
        rw [hfin]
        refine .invoke ?_ ?_ ?_
        · simp [atomicImplToConfig, hout]
        · simp [atomicImplToConfig, hbase]
        · refine ⟨?_, ?_⟩
          · simp [atomicImplToConfig, hupd.apply_self]
          · intro π' hne
            simp [atomicImplToConfig, hupd.apply_ne hne]
      · simp [hbeh]
    | intermediate hout hfeval hupd =>
      rename_i f f'
      rcases hwf π f hout with hpc0 | ⟨hpc1, _, _⟩
      · cases hfeval with
        | cont hstmt hseval =>
          simp only [atomicImpl, hpc0, List.getElem?_cons_zero, Option.some.injEq] at hstmt
          subst hstmt
          rcases hseval.assign_inv with ⟨val, hteval, hregUpd, _⟩
          rcases hteval.invoke_inv with ⟨ε₁, vArg, σ', harg, hdelta, hbaseUpd⟩
          rcases harg.arg_inv with ⟨rfl, rfl⟩
          refine ⟨?_, .step rAtomic π .intermediate (atomicImplToConfig retVar c), ?_, ?_, rfl⟩
          · intro π' g hg
            simp only [Run.final_step] at hg
            by_cases hEq : π' = π
            · subst hEq
              rw [hupd.apply_self] at hg
              cases hg
              exact Or.inr ⟨by simp [hpc0], val, hregUpd.apply_self⟩
            · rw [hupd.apply_ne hEq] at hg
              exact hwf π' g hg
          · refine .step hat ?_
            rw [hfin]
            refine .linearize (op := f.op) (arg := f.arg) (res := val) ?_ ?_ ?_
            · simp [atomicImplToConfig, hout, hpc0]
            · simpa [atomicImplToConfig, hbaseUpd.apply_self] using hdelta
            · refine ⟨?_, ?_⟩
              · simp [atomicImplToConfig, hupd.apply_self, hpc0, hregUpd.apply_self]
              · intro π' hne
                simp [atomicImplToConfig, hupd.apply_ne hne]
          · simp [hbeh]
        | goto hstmt hseval =>
          simp only [atomicImpl, hpc0, List.getElem?_cons_zero, Option.some.injEq] at hstmt
          subst hstmt
          rcases hseval.assign_inv with ⟨_, _, _, hsig⟩
          cases hsig
      · cases hfeval with
        | cont hstmt hseval =>
          simp only [atomicImpl, hpc1, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq] at hstmt
          subst hstmt
          rcases hseval.ret_inv with ⟨_, _, _, hsig⟩
          cases hsig
        | goto hstmt hseval =>
          simp only [atomicImpl, hpc1, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq] at hstmt
          subst hstmt
          rcases hseval.ret_inv with ⟨_, _, _, hsig⟩
          cases hsig
    | response hout hfeval hupd =>
      rename_i f val
      rcases hwf π f hout with hpc0 | ⟨hpc1, v, hv⟩
      · cases hfeval with
        | ret hstmt hseval =>
          simp only [atomicImpl, hpc0, List.getElem?_cons_zero, Option.some.injEq] at hstmt
          subst hstmt
          rcases hseval.assign_inv with ⟨_, _, _, hsig⟩
          cases hsig
      · cases hfeval with
        | ret hstmt hseval =>
          simp only [atomicImpl, hpc1, List.getElem?_cons_succ, List.getElem?_cons_zero,
            Option.some.injEq] at hstmt
          subst hstmt
          rcases hseval.ret_inv with ⟨val', hteval, _, hsig⟩
          cases hsig
          rcases hteval.var_inv with ⟨hbaseEq, hvar⟩
          have hveq : val = v := Option.some.inj (hvar.symm.trans hv)
          subst hveq
          refine ⟨?_, .step rAtomic π (.response val) (atomicImplToConfig retVar c),
            ?_, ?_, rfl⟩
          · intro π' g hg
            simp only [Run.final_step] at hg
            by_cases hEq : π' = π
            · subst hEq
              rw [hupd.apply_self] at hg
              cases hg
            · rw [hupd.apply_ne hEq] at hg
              exact hwf π' g hg
          · refine .step hat ?_
            rw [hfin]
            refine .response ?_ ?_ ?_
            · simp [atomicImplToConfig, hout, hpc1, hv]
            · simp [atomicImplToConfig, hbaseEq]
            · refine ⟨?_, ?_⟩
              · simp [atomicImplToConfig, hupd.apply_self]
              · intro π' hne
                simp [atomicImplToConfig, hupd.apply_ne hne]
          · simp [hbeh]

/-- The canonical two-line atomic implementation of any shared object is linearizable. -/
theorem atomicImpl_linearizable {Proc : Type u} {Obj : Type t} {Var : Type s}
    [Object.{u, v, w, t} Proc Obj] (ω : Obj) (retVar : Var)
    (initStates : (ω' : Obj) → ObjState Proc ω') :
    Linearizable (atomicImpl ω retVar initStates) := by
  intro r hr
  rcases (atomicImpl_simulates retVar initStates hr).2 with ⟨rAtomic, hat, hbeh, _⟩
  exact ⟨rAtomic, hat, hbeh⟩

end Papers.arxiv_2509_06872

end
