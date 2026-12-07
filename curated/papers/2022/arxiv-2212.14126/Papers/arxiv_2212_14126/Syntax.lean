module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justus Fasse, Bart Jacobs, "Modular
   termination verification with a higher-order concurrent separation logic (Intermediate
   report)", arXiv:2212.14126, https://arxiv.org/abs/2212.14126. Original paper copyright (c)
   2022 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Foundations.Syntax.Context
public import Cslib.Foundations.Syntax.HasSubstitution
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Set.Finite.Basic

import Mathlib.Data.Finset.Max
import Mathlib.Data.Multiset.AddSub
import Mathlib.Data.Multiset.Replicate
import Mathlib.Data.Set.Finite.Lattice

/-!
# Syntax, State, Configurations, and Evaluation Contexts of HeapLang^<

This module defines the syntax, finite-domain heaps, program states with call permissions,
configurations, substitution, operator evaluation, and right-to-left evaluation contexts for
HeapLang^< (Section 2, Figures 1, 2, and 5, and Definition 1 of `arXiv:2212.14126`).

## Main definitions

- `Loc`, `ProphId`, `CP`: locations (`ℤ`), prophecy IDs (`ℤ`), and call permission levels (`ℕ`).
- `Val`, `Expr`: mutually inductive values and expressions of HeapLang^<, extending HeapLang
  with `Expr.burn` and `Expr.atomicBlock` (Figure 2).
- `Heap`, `State`, `Cfg`: finite-domain heap, adapted state carrying a multiset of call
  permissions (Figure 1), and program configuration (Definition 1).
- `Ectx`, `NonEmptyEctx`: right-to-left evaluation contexts (Figure 5).
- `subst`, `subst'`: capture-avoiding substitution of closed values into expressions.
-/

public section

namespace Papers.arxiv_2212_14126

/-- Memory locations (`Loc := ℤ`, Figure 1). -/
public abbrev Loc : Type := ℤ

/-- Prophecy variable identifiers (`ProphId := ℤ`, Figure 1). -/
public abbrev ProphId : Type := ℤ

/-- Call permission levels (`CP := ℕ`, Figure 1). -/
public abbrev CP : Type := ℕ

/-- Variable binders (anonymous `_` or named string). -/
public inductive Binder where
  /-- Anonymous binder `_`. -/
  | anon
  /-- Named variable binder. -/
  | named (name : String)
  deriving DecidableEq, Repr

/-- Base literals of HeapLang^< (Figure 2). -/
public inductive BaseLit where
  /-- Integer literal `z ∈ ℤ`. -/
  | int (z : ℤ)
  /-- Boolean literal `true` or `false`. -/
  | bool (b : Bool)
  /-- Unit literal `()`. -/
  | unit
  /-- Poison literal `☠`. -/
  | poison
  /-- Heap location literal `l ∈ Loc`. -/
  | loc (l : Loc)
  /-- Prophecy identifier literal `p ∈ ProphId`. -/
  | proph (p : ProphId)
  deriving DecidableEq, Repr

/-- Unary operators of HeapLang^< (Figure 2). -/
public inductive UnOp where
  /-- Boolean negation (`~`). -/
  | neg
  /-- Integer unary minus (`-`). -/
  | minus
  deriving DecidableEq, Repr

/-- Binary operators of HeapLang^< (Figure 2). -/
public inductive BinOp where
  /-- Integer addition (`+`). -/
  | plus
  /-- Integer subtraction (`-`). -/
  | minus
  /-- Integer multiplication (`*`). -/
  | mult
  /-- Integer division (`/`). -/
  | quot
  /-- Integer remainder (`%`). -/
  | rem
  /-- Integer less-than-or-equal (`≤`). -/
  | le
  /-- Integer strict less-than (`<`). -/
  | lt
  /-- Structural equality on unboxed values (`=`). -/
  | eq
  /-- Pointer offset addition (`+ₗ`). -/
  | offset
  deriving DecidableEq, Repr

mutual
  /-- Values of HeapLang^< (Figure 2). -/
  public inductive Val where
    /-- Base literal value. -/
    | litV (l : BaseLit)
    /-- Recursive closure value `rec f(x) = e`. -/
    | recV (f x : Binder) (e : Expr)
    /-- Pair value `(v₁, v₂)`. -/
    | pairV (v₁ v₂ : Val)
    /-- Left injection value `Inl(v)`. -/
    | injLV (v : Val)
    /-- Right injection value `Inr(v)`. -/
    | injRV (v : Val)
    deriving DecidableEq, Repr

  /-- Expressions of HeapLang^< (Figure 2), extending HeapLang with `burn` and `atomicBlock`. -/
  public inductive Expr where
    /-- Embedded value `v`. -/
    | val (v : Val)
    /-- Variable `x`. -/
    | var (x : String)
    /-- Recursive function expression `rec f(x) = e`. -/
    | recE (f x : Binder) (e : Expr)
    /-- Function application `e₁(e₂)`. -/
    | app (e₁ e₂ : Expr)
    /-- Unary operation `op e`. -/
    | unOp (op : UnOp) (e : Expr)
    /-- Binary operation `e₁ op e₂`. -/
    | binOp (op : BinOp) (e₁ e₂ : Expr)
    /-- Conditional expression `if e then e₁ else e₂`. -/
    | ite (e e₁ e₂ : Expr)
    /-- Pair construction `(e₁, e₂)`. -/
    | pair (e₁ e₂ : Expr)
    /-- First projection `Fst(e)`. -/
    | fst (e : Expr)
    /-- Second projection `Snd(e)`. -/
    | snd (e : Expr)
    /-- Left injection `Inl(e)`. -/
    | injL (e : Expr)
    /-- Right injection `Inr(e)`. -/
    | injR (e : Expr)
    /-- Sum elimination `match e with Inl => e₁ | Inr => e₂ end`. -/
    | case (e e₁ e₂ : Expr)
    /-- Heap block allocation `Alloc(e₁, e₂)`. -/
    | alloc (e₁ e₂ : Expr)
    /-- Heap deallocation `Free(e)`. -/
    | free (e : Expr)
    /-- Heap load `!e`. -/
    | load (e : Expr)
    /-- Heap store `e₁ ← e₂`. -/
    | store (e₁ e₂ : Expr)
    /-- Compare-and-exchange `CmpXchg(e₁, e₂, e₃)`. -/
    | cmpXchg (e₁ e₂ e₃ : Expr)
    /-- Atomic exchange `Xchg(e₁, e₂)`. -/
    | xchg (e₁ e₂ : Expr)
    /-- Atomic fetch-and-add `FAA(e₁, e₂)`. -/
    | faa (e₁ e₂ : Expr)
    /-- Thread creation `Fork e`. -/
    | fork (e : Expr)
    /-- Prophecy allocation `NewProph`. -/
    | newProph
    /-- Prophecy resolution `Resolve e₁ at e₂ to e₃`. -/
    | resolve (e₁ e₂ e₃ : Expr)
    /-- Call-permission burn `Burn(e₁, cp, e₂, cp')`. -/
    | burn (e₁ : Expr) (cp : CP) (e₂ : Expr) (cp' : CP)
    /-- Atomic block `AtomicBlock(e)`. -/
    | atomicBlock (e : Expr)
    deriving DecidableEq, Repr
end

/-! ### Value classification and operator evaluation -/

/-- Check whether a base literal is valid for unboxed equality comparison (`valIsUnboxed`). -/
@[expose] public def Val.isLit : Val → Bool
  | .litV _ => true
  | _ => false

/-- Check whether a value is unboxed (a literal or an injection of a literal), matching Iris
HeapLang's `val_is_unboxed`. -/
@[expose] public def Val.isUnboxed : Val → Bool
  | .litV _ => true
  | .injLV v => v.isLit
  | .injRV v => v.isLit
  | _ => false

/-- Two values are safely comparable by `=` when at least one is unboxed and neither is `poison`
at the literal level (`vals_compare_safe` in Iris HeapLang). -/
@[expose] public def valsCompareSafe (v₁ v₂ : Val) : Prop :=
  v₁.isUnboxed = true ∨ v₂.isUnboxed = true

/-- Evaluation of unary operators on values. -/
@[expose] public def unOpEval : UnOp → Val → Option Val
  | .neg, .litV (.bool b) => some (.litV (.bool (!b)))
  | .minus, .litV (.int z) => some (.litV (.int (-z)))
  | _, _ => none

/-- Evaluation of binary operators on values. -/
@[expose] public def binOpEval : BinOp → Val → Val → Option Val
  | .plus, .litV (.int z₁), .litV (.int z₂) => some (.litV (.int (z₁ + z₂)))
  | .minus, .litV (.int z₁), .litV (.int z₂) => some (.litV (.int (z₁ - z₂)))
  | .mult, .litV (.int z₁), .litV (.int z₂) => some (.litV (.int (z₁ * z₂)))
  | .quot, .litV (.int z₁), .litV (.int z₂) =>
      if z₂ = 0 then none else some (.litV (.int (z₁ / z₂)))
  | .rem, .litV (.int z₁), .litV (.int z₂) =>
      if z₂ = 0 then none else some (.litV (.int (z₁ % z₂)))
  | .le, .litV (.int z₁), .litV (.int z₂) => some (.litV (.bool (decide (z₁ ≤ z₂))))
  | .lt, .litV (.int z₁), .litV (.int z₂) => some (.litV (.bool (decide (z₁ < z₂))))
  | .offset, .litV (.loc l), .litV (.int z) => some (.litV (.loc (l + z)))
  | .eq, v₁, v₂ =>
      if v₁.isUnboxed || v₂.isUnboxed then some (.litV (.bool (decide (v₁ = v₂))))
      else none
  | _, _, _ => none

/-- Integer addition evaluation lemma for `binOpEval`. -/
public theorem binOpEval_plus_int (z₁ z₂ : ℤ) :
    binOpEval .plus (.litV (.int z₁)) (.litV (.int z₂)) = some (.litV (.int (z₁ + z₂))) := rfl

/-- Unboxed equality evaluation when both operands are equal. -/
public theorem binOpEval_eq_self {v : Val} (h : v.isUnboxed = true) :
    binOpEval .eq v v = some (.litV (.bool true)) := by
  simp [binOpEval, h]

/-- Unboxed equality evaluation when the left operand is unboxed and operands differ. -/
public theorem binOpEval_eq_ne_left {v₁ v₂ : Val} (h : v₁.isUnboxed = true) (hne : v₁ ≠ v₂) :
    binOpEval .eq v₁ v₂ = some (.litV (.bool false)) := by
  simp [binOpEval, h, hne]

/-- Unboxed equality evaluation when the right operand is unboxed and operands differ. -/
public theorem binOpEval_eq_ne_right {v₁ v₂ : Val} (h : v₂.isUnboxed = true) (hne : v₁ ≠ v₂) :
    binOpEval .eq v₁ v₂ = some (.litV (.bool false)) := by
  simp [binOpEval, h, hne]

/-- `NONE` (`injLV (litV unit)`) is unboxed. -/
public theorem isUnboxed_noneV : (Val.injLV (.litV .unit)).isUnboxed = true := rfl

/-- `SOME #l` (`injRV (litV (loc l))`) is unboxed. -/
public theorem isUnboxed_someV_locV (l : Loc) : (Val.injRV (.litV (.loc l))).isUnboxed = true := rfl

/-- Every result of `unOpEval` is a base literal value. -/
public theorem unOpEval_isLit {op : UnOp} {v w : Val} (h : unOpEval op v = some w) :
    ∃ l, w = .litV l := by
  cases op <;> cases v <;> simp only [unOpEval, reduceCtorEq] at h
  · rename_i lit
    cases lit <;> simp only [Option.some.injEq, reduceCtorEq] at h
    exact ⟨_, h.symm⟩
  · rename_i lit
    cases lit <;> simp only [Option.some.injEq, reduceCtorEq] at h
    exact ⟨_, h.symm⟩

/-- Every result of `binOpEval` is a base literal value. -/
public theorem binOpEval_isLit {op : BinOp} {v₁ v₂ w : Val} (h : binOpEval op v₁ v₂ = some w) :
    ∃ l, w = .litV l := by
  cases op with
  | eq =>
    simp only [binOpEval] at h
    split_ifs at h
    simp only [Option.some.injEq] at h
    exact ⟨_, h.symm⟩
  | plus | minus | mult | quot | rem | le | lt | offset =>
    cases v₁ <;> cases v₂ <;> simp only [binOpEval, reduceCtorEq] at h
    rename_i l₁ l₂
    cases l₁ <;> cases l₂ <;> simp only [reduceCtorEq] at h
    try split_ifs at h
    simp only [Option.some.injEq] at h
    exact ⟨_, h.symm⟩

/-! ### Substitution -/

/-- Substitute closed value `v` for free occurrences of variable `x` in expression `e`. -/
@[expose] public def subst (x : String) (v : Val) : Expr → Expr
  | .val w => .val w
  | .var y => if y = x then .val v else .var y
  | .recE f y e =>
      .recE f y (if Binder.named x = f ∨ Binder.named x = y then e else subst x v e)
  | .app e₁ e₂ => .app (subst x v e₁) (subst x v e₂)
  | .unOp op e => .unOp op (subst x v e)
  | .binOp op e₁ e₂ => .binOp op (subst x v e₁) (subst x v e₂)
  | .ite e e₁ e₂ => .ite (subst x v e) (subst x v e₁) (subst x v e₂)
  | .pair e₁ e₂ => .pair (subst x v e₁) (subst x v e₂)
  | .fst e => .fst (subst x v e)
  | .snd e => .snd (subst x v e)
  | .injL e => .injL (subst x v e)
  | .injR e => .injR (subst x v e)
  | .case e e₁ e₂ => .case (subst x v e) (subst x v e₁) (subst x v e₂)
  | .alloc e₁ e₂ => .alloc (subst x v e₁) (subst x v e₂)
  | .free e => .free (subst x v e)
  | .load e => .load (subst x v e)
  | .store e₁ e₂ => .store (subst x v e₁) (subst x v e₂)
  | .cmpXchg e₁ e₂ e₃ => .cmpXchg (subst x v e₁) (subst x v e₂) (subst x v e₃)
  | .xchg e₁ e₂ => .xchg (subst x v e₁) (subst x v e₂)
  | .faa e₁ e₂ => .faa (subst x v e₁) (subst x v e₂)
  | .fork e => .fork (subst x v e)
  | .newProph => .newProph
  | .resolve e₁ e₂ e₃ => .resolve (subst x v e₁) (subst x v e₂) (subst x v e₃)
  | .burn e₁ cp e₂ cp' => .burn (subst x v e₁) cp (subst x v e₂) cp'
  | .atomicBlock e => .atomicBlock (subst x v e)

/-- Binder-aware substitution: no-op for anonymous binders, `subst` for named binders. -/
@[expose] public def subst' : Binder → Val → Expr → Expr
  | .anon, _, e => e
  | .named x, v, e => subst x v e

public instance instHasSubstitutionExpr : Cslib.HasSubstitution Expr String Val where
  subst e x v := subst x v e

@[simp] public theorem subst_val (x : String) (v w : Val) : subst x v (.val w) = .val w := rfl
@[simp] public theorem subst_var (x y : String) (v : Val) :
    subst x v (.var y) = if y = x then .val v else .var y := rfl
@[simp] public theorem subst_recE (x : String) (v : Val) (f y : Binder) (e : Expr) :
    subst x v (.recE f y e) =
      .recE f y (if Binder.named x = f ∨ Binder.named x = y then e else subst x v e) := rfl
@[simp] public theorem subst_app (x : String) (v : Val) (e₁ e₂ : Expr) :
    subst x v (.app e₁ e₂) = .app (subst x v e₁) (subst x v e₂) := rfl
@[simp] public theorem subst_unOp (x : String) (v : Val) (op : UnOp) (e : Expr) :
    subst x v (.unOp op e) = .unOp op (subst x v e) := rfl
@[simp] public theorem subst_binOp (x : String) (v : Val) (op : BinOp) (e₁ e₂ : Expr) :
    subst x v (.binOp op e₁ e₂) = .binOp op (subst x v e₁) (subst x v e₂) := rfl
@[simp] public theorem subst_ite (x : String) (v : Val) (e e₁ e₂ : Expr) :
    subst x v (.ite e e₁ e₂) = .ite (subst x v e) (subst x v e₁) (subst x v e₂) := rfl
@[simp] public theorem subst_pair (x : String) (v : Val) (e₁ e₂ : Expr) :
    subst x v (.pair e₁ e₂) = .pair (subst x v e₁) (subst x v e₂) := rfl
@[simp] public theorem subst_fst (x : String) (v : Val) (e : Expr) :
    subst x v (.fst e) = .fst (subst x v e) := rfl
@[simp] public theorem subst_snd (x : String) (v : Val) (e : Expr) :
    subst x v (.snd e) = .snd (subst x v e) := rfl
@[simp] public theorem subst_injL (x : String) (v : Val) (e : Expr) :
    subst x v (.injL e) = .injL (subst x v e) := rfl
@[simp] public theorem subst_injR (x : String) (v : Val) (e : Expr) :
    subst x v (.injR e) = .injR (subst x v e) := rfl
@[simp] public theorem subst_case (x : String) (v : Val) (e e₁ e₂ : Expr) :
    subst x v (.case e e₁ e₂) = .case (subst x v e) (subst x v e₁) (subst x v e₂) := rfl
@[simp] public theorem subst_alloc (x : String) (v : Val) (e₁ e₂ : Expr) :
    subst x v (.alloc e₁ e₂) = .alloc (subst x v e₁) (subst x v e₂) := rfl
@[simp] public theorem subst_free (x : String) (v : Val) (e : Expr) :
    subst x v (.free e) = .free (subst x v e) := rfl
@[simp] public theorem subst_load (x : String) (v : Val) (e : Expr) :
    subst x v (.load e) = .load (subst x v e) := rfl
@[simp] public theorem subst_store (x : String) (v : Val) (e₁ e₂ : Expr) :
    subst x v (.store e₁ e₂) = .store (subst x v e₁) (subst x v e₂) := rfl
@[simp] public theorem subst_cmpXchg (x : String) (v : Val) (e₁ e₂ e₃ : Expr) :
    subst x v (.cmpXchg e₁ e₂ e₃) = .cmpXchg (subst x v e₁) (subst x v e₂) (subst x v e₃) := rfl
@[simp] public theorem subst_xchg (x : String) (v : Val) (e₁ e₂ : Expr) :
    subst x v (.xchg e₁ e₂) = .xchg (subst x v e₁) (subst x v e₂) := rfl
@[simp] public theorem subst_faa (x : String) (v : Val) (e₁ e₂ : Expr) :
    subst x v (.faa e₁ e₂) = .faa (subst x v e₁) (subst x v e₂) := rfl
@[simp] public theorem subst_fork (x : String) (v : Val) (e : Expr) :
    subst x v (.fork e) = .fork (subst x v e) := rfl
@[simp] public theorem subst_newProph (x : String) (v : Val) :
    subst x v .newProph = .newProph := rfl
@[simp] public theorem subst_resolve (x : String) (v : Val) (e₁ e₂ e₃ : Expr) :
    subst x v (.resolve e₁ e₂ e₃) = .resolve (subst x v e₁) (subst x v e₂) (subst x v e₃) := rfl
@[simp] public theorem subst_burn (x : String) (v : Val) (e₁ : Expr) (cp : CP) (e₂ : Expr)
    (cp' : CP) :
    subst x v (.burn e₁ cp e₂ cp') = .burn (subst x v e₁) cp (subst x v e₂) cp' := rfl
@[simp] public theorem subst_atomicBlock (x : String) (v : Val) (e : Expr) :
    subst x v (.atomicBlock e) = .atomicBlock (subst x v e) := rfl

@[simp] public theorem subst'_anon (v : Val) (e : Expr) : subst' .anon v e = e := rfl

@[simp] public theorem subst'_named (x : String) (v : Val) (e : Expr) :
    subst' (.named x) v e = subst x v e := rfl

/-! ### Finite-domain heaps, program states, and configurations -/

/-- A finite-domain HeapLang^< heap mapping locations to values (`Loc ⇀_fin Val`, Figure 1). -/
@[ext]
public structure Heap where
  /-- Partial lookup function from locations to values. -/
  lookup : Loc → Option Val
  /-- The allocated domain of the heap is finite. -/
  finite_dom : Set.Finite {l : Loc | (lookup l).isSome}

namespace Heap

/-- The empty heap. -/
public def empty : Heap where
  lookup _ := none
  finite_dom := by simp

@[simp] public theorem lookup_empty (l : Loc) : empty.lookup l = none := by rfl

/-- Update or insert a single location `l` with value `v`. -/
public def insert (l : Loc) (v : Val) (h : Heap) : Heap where
  lookup := Function.update h.lookup l (some v)
  finite_dom := by
    refine (h.finite_dom.union (Set.finite_singleton l)).subset ?_
    intro k hk
    by_cases hkl : k = l
    · exact Or.inr hkl
    · simp only [Set.mem_ofPred_eq, Function.update_of_ne hkl] at hk
      exact Or.inl hk

@[simp] public theorem lookup_insert_self (l : Loc) (v : Val) (h : Heap) :
    (h.insert l v).lookup l = some v := by
  simp [insert]

@[simp] public theorem lookup_insert_ne {l k : Loc} (hne : k ≠ l) (v : Val) (h : Heap) :
    (h.insert l v).lookup k = h.lookup k := by
  simp [insert, Function.update_of_ne hne]

/-- Deallocate location `l` from the heap. -/
public def erase (l : Loc) (h : Heap) : Heap where
  lookup := Function.update h.lookup l none
  finite_dom := by
    refine h.finite_dom.subset ?_
    intro k hk
    by_cases hkl : k = l
    · subst hkl; simp at hk
    · simp only [Set.mem_ofPred_eq, Function.update_of_ne hkl] at hk
      exact hk

@[simp] public theorem lookup_erase_self (l : Loc) (h : Heap) :
    (h.erase l).lookup l = none := by
  simp [erase]

@[simp] public theorem lookup_erase_ne {l k : Loc} (hne : k ≠ l) (h : Heap) :
    (h.erase l).lookup k = h.lookup k := by
  simp [erase, Function.update_of_ne hne]

/-- Allocate a contiguous block `[l, l + n)` initialized to `v`. -/
public def insertRange (l : Loc) (n : ℕ) (v : Val) (h : Heap) : Heap where
  lookup k := if l ≤ k ∧ k < l + n then some v else h.lookup k
  finite_dom := by
    have hseg : Set.Finite {k : Loc | l ≤ k ∧ k < l + n} := by
      refine (((Finset.range n).image (fun i : ℕ => l + (i : ℤ))) : Set Loc).toFinite.subset ?_
      intro k ⟨hlo, hhi⟩
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio]
      dsimp only [Loc] at hlo hhi ⊢
      refine ⟨(k - l).toNat, ?_, ?_⟩ <;> omega
    refine (h.finite_dom.union hseg).subset ?_
    intro k hk
    simp only [Set.mem_ofPred_eq] at hk
    split_ifs at hk with hcond
    · exact Or.inr hcond
    · exact Or.inl hk

@[simp] public theorem lookup_insertRange_of_mem {l k : Loc} {n : ℕ} {v : Val} {h : Heap}
    (hlo : l ≤ k) (hhi : k < l + n) : (h.insertRange l n v).lookup k = some v := by
  simp [insertRange, hlo, hhi]

@[simp] public theorem lookup_insertRange_of_not_mem {l k : Loc} {n : ℕ} {v : Val} {h : Heap}
    (hnot : ¬ (l ≤ k ∧ k < l + n)) : (h.insertRange l n v).lookup k = h.lookup k := by
  simp [insertRange, hnot]

/-- Every finite-domain heap admits a fresh location above all currently allocated addresses. -/
public theorem exists_fresh_range (h : Heap) (z : ℤ) :
    ∃ l : Loc, ∀ i : ℤ, 0 ≤ i → i < z → h.lookup (l + i) = none := by
  classical
  let s : Finset Loc := h.finite_dom.toFinset
  by_cases hs : s.Nonempty
  · refine ⟨s.max' hs + 1, fun i hi _ => ?_⟩
    by_contra hne
    have hmem : s.max' hs + 1 + i ∈ s := by
      rw [Set.Finite.mem_toFinset]
      exact Option.isSome_iff_ne_none.mpr hne
    have hle : s.max' hs + 1 + i ≤ s.max' hs := Finset.le_max' s _ hmem
    dsimp only [Loc] at hle
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    refine ⟨0, fun i _ _ => ?_⟩
    by_contra hne
    have hmem : 0 + i ∈ s := by
      rw [Set.Finite.mem_toFinset]
      exact Option.isSome_iff_ne_none.mpr hne
    simp [hs] at hmem

end Heap

/-- Adapted program state for HeapLang^< (Figure 1), extending HeapLang's state with a multiset
of call permissions. -/
@[ext]
public structure State where
  /-- Program heap mapping locations to values. -/
  heap : Heap
  /-- Finite set of allocated prophecy identifiers. -/
  prophs : Finset ProphId
  /-- Global multiset stock of call permissions. -/
  callPerms : Multiset CP

namespace State

/-- Empty initial state with empty heap, no prophecies, and no call permissions. -/
public def empty : State where
  heap := Heap.empty
  prophs := ∅
  callPerms := 0

@[simp] public theorem empty_heap : empty.heap = Heap.empty := by rfl

@[simp] public theorem empty_prophs : empty.prophs = ∅ := by rfl

@[simp] public theorem empty_callPerms : empty.callPerms = 0 := by rfl

/-- State with empty heap, no prophecies, and initial call permissions `cps`. -/
public def withCallPerms (cps : Multiset CP) : State where
  heap := Heap.empty
  prophs := ∅
  callPerms := cps

@[simp] public theorem withCallPerms_heap (cps : Multiset CP) :
    (withCallPerms cps).heap = Heap.empty := by rfl

@[simp] public theorem withCallPerms_prophs (cps : Multiset CP) :
    (withCallPerms cps).prophs = ∅ := by rfl

@[simp] public theorem withCallPerms_callPerms (cps : Multiset CP) :
    (withCallPerms cps).callPerms = cps := by rfl

/-- Replace one copy of call permission `cp` by `n` copies of `cp'` in `σ.callPerms`
(written `σ : CallPerms[cp ↦ n · cp']` in Section 2.1). -/
public def burnCallPerm (σ : State) (cp : CP) (n : ℕ) (cp' : CP) : State :=
  { σ with callPerms := σ.callPerms.erase cp + Multiset.replicate n cp' }

@[simp] public theorem burnCallPerm_heap (σ : State) (cp : CP) (n : ℕ) (cp' : CP) :
    (σ.burnCallPerm cp n cp').heap = σ.heap := by rfl

@[simp] public theorem burnCallPerm_prophs (σ : State) (cp : CP) (n : ℕ) (cp' : CP) :
    (σ.burnCallPerm cp n cp').prophs = σ.prophs := by rfl

@[simp] public theorem burnCallPerm_callPerms (σ : State) (cp : CP) (n : ℕ) (cp' : CP) :
    (σ.burnCallPerm cp n cp').callPerms = σ.callPerms.erase cp + Multiset.replicate n cp' := by rfl

/-- Every state admits a fresh prophecy identifier outside `σ.prophs`. -/
public theorem exists_fresh_proph (σ : State) : ∃ p : ProphId, p ∉ σ.prophs := by
  by_cases hs : σ.prophs.Nonempty
  · refine ⟨σ.prophs.max' hs + 1, fun hmem => ?_⟩
    have hle : σ.prophs.max' hs + 1 ≤ σ.prophs.max' hs :=
      Finset.le_max' σ.prophs _ hmem
    dsimp only [ProphId] at hle
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    exact ⟨0, by simp [hs]⟩

end State

/-- A prophecy observation `(p, (v, w))` emitted by `Resolve`. -/
public abbrev Observation : Type := ProphId × (Val × Val)

/-- Program configuration `ρ` consisting of a thread pool and global state (Definition 1). -/
@[ext]
public structure Cfg where
  /-- List of thread expressions. -/
  threads : List Expr
  /-- Shared global state. -/
  state : State

/-! ### Right-to-left evaluation contexts (Figure 5) -/

mutual
  /-- Right-to-left evaluation contexts `K ∈ Lctx` of HeapLang^< (Figure 5). -/
  public inductive Ectx where
    /-- Empty context `•`. -/
    | hole
    /-- Non-empty evaluation context `K_>`. -/
    | cons (K : NonEmptyEctx)

  /-- Non-empty right-to-left evaluation contexts `K_> ∈ Lctx_>` (Figure 5).
  Note that the expressions wrapped by `Burn` (first argument) and `AtomicBlock` are not
  evaluation contexts, whereas the burn count (third argument of `Burn`) is. -/
  public inductive NonEmptyEctx where
    /-- Right-hand argument of application `e₁(K)`. -/
    | appR (e₁ : Expr) (K : Ectx)
    /-- Left-hand function of application `K(v₂)`. -/
    | appL (K : Ectx) (v₂ : Val)
    /-- Operand of unary operation `op K`. -/
    | unOp (op : UnOp) (K : Ectx)
    /-- Right operand of binary operation `e₁ op K`. -/
    | binOpR (op : BinOp) (e₁ : Expr) (K : Ectx)
    /-- Left operand of binary operation `K op v₂`. -/
    | binOpL (op : BinOp) (K : Ectx) (v₂ : Val)
    /-- Condition of conditional `if K then e₁ else e₂`. -/
    | ite (K : Ectx) (e₁ e₂ : Expr)
    /-- Right component of pair `(e₁, K)`. -/
    | pairR (e₁ : Expr) (K : Ectx)
    /-- Left component of pair `(K, v₂)`. -/
    | pairL (K : Ectx) (v₂ : Val)
    /-- Argument of first projection `Fst(K)`. -/
    | fst (K : Ectx)
    /-- Argument of second projection `Snd(K)`. -/
    | snd (K : Ectx)
    /-- Argument of left injection `Inl(K)`. -/
    | injL (K : Ectx)
    /-- Argument of right injection `Inr(K)`. -/
    | injR (K : Ectx)
    /-- Scrutinee of sum elimination `match K with Inl => e₁ | Inr => e₂`. -/
    | case (K : Ectx) (e₁ e₂ : Expr)
    /-- Value argument of allocation `Alloc(e₁, K)`. -/
    | allocR (e₁ : Expr) (K : Ectx)
    /-- Count argument of allocation `Alloc(K, v₂)`. -/
    | allocL (K : Ectx) (v₂ : Val)
    /-- Location argument of deallocation `Free(K)`. -/
    | free (K : Ectx)
    /-- Location argument of load `!K`. -/
    | load (K : Ectx)
    /-- Value argument of store `e₁ ← K`. -/
    | storeR (e₁ : Expr) (K : Ectx)
    /-- Location argument of store `K ← v₂`. -/
    | storeL (K : Ectx) (v₂ : Val)
    /-- New-value argument of `CmpXchg(e₁, e₂, K)`. -/
    | cmpXchgR (e₁ e₂ : Expr) (K : Ectx)
    /-- Expected-value argument of `CmpXchg(e₁, K, v₃)`. -/
    | cmpXchgM (e₁ : Expr) (K : Ectx) (v₃ : Val)
    /-- Location argument of `CmpXchg(K, v₂, v₃)`. -/
    | cmpXchgL (K : Ectx) (v₂ v₃ : Val)
    /-- New-value argument of `Xchg(e₁, K)`. -/
    | xchgR (e₁ : Expr) (K : Ectx)
    /-- Location argument of `Xchg(K, v₂)`. -/
    | xchgL (K : Ectx) (v₂ : Val)
    /-- Delta argument of `FAA(e₁, K)`. -/
    | faaR (e₁ : Expr) (K : Ectx)
    /-- Location argument of `FAA(K, v₂)`. -/
    | faaL (K : Ectx) (v₂ : Val)
    /-- Resolved value argument of `Resolve e₁ at e₂ to K`. -/
    | resolveR (e₁ e₂ : Expr) (K : Ectx)
    /-- Prophecy ID argument of `Resolve e₁ at K to v₃`. -/
    | resolveM (e₁ : Expr) (K : Ectx) (v₃ : Val)
    /-- Non-empty inner context of `Resolve K_> at v₂ to v₃`. -/
    | resolveL (K : NonEmptyEctx) (v₂ v₃ : Val)
    /-- Count expression of `Burn(e₁, cp, K, cp')`. -/
    | burn (e₁ : Expr) (cp : CP) (K : Ectx) (cp' : CP)
end

mutual
  /-- Plug an expression `e` into an evaluation context `K`. -/
  @[expose] public def Ectx.fill : Ectx → Expr → Expr
    | .hole, e => e
    | .cons K, e => K.fill e

  /-- Plug an expression `e` into a non-empty evaluation context `K`. -/
  @[expose] public def NonEmptyEctx.fill : NonEmptyEctx → Expr → Expr
    | .appR e₁ K, e => .app e₁ (K.fill e)
    | .appL K v₂, e => .app (K.fill e) (.val v₂)
    | .unOp op K, e => .unOp op (K.fill e)
    | .binOpR op e₁ K, e => .binOp op e₁ (K.fill e)
    | .binOpL op K v₂, e => .binOp op (K.fill e) (.val v₂)
    | .ite K e₁ e₂, e => .ite (K.fill e) e₁ e₂
    | .pairR e₁ K, e => .pair e₁ (K.fill e)
    | .pairL K v₂, e => .pair (K.fill e) (.val v₂)
    | .fst K, e => .fst (K.fill e)
    | .snd K, e => .snd (K.fill e)
    | .injL K, e => .injL (K.fill e)
    | .injR K, e => .injR (K.fill e)
    | .case K e₁ e₂, e => .case (K.fill e) e₁ e₂
    | .allocR e₁ K, e => .alloc e₁ (K.fill e)
    | .allocL K v₂, e => .alloc (K.fill e) (.val v₂)
    | .free K, e => .free (K.fill e)
    | .load K, e => .load (K.fill e)
    | .storeR e₁ K, e => .store e₁ (K.fill e)
    | .storeL K v₂, e => .store (K.fill e) (.val v₂)
    | .cmpXchgR e₁ e₂ K, e => .cmpXchg e₁ e₂ (K.fill e)
    | .cmpXchgM e₁ K v₃, e => .cmpXchg e₁ (K.fill e) (.val v₃)
    | .cmpXchgL K v₂ v₃, e => .cmpXchg (K.fill e) (.val v₂) (.val v₃)
    | .xchgR e₁ K, e => .xchg e₁ (K.fill e)
    | .xchgL K v₂, e => .xchg (K.fill e) (.val v₂)
    | .faaR e₁ K, e => .faa e₁ (K.fill e)
    | .faaL K v₂, e => .faa (K.fill e) (.val v₂)
    | .resolveR e₁ e₂ K, e => .resolve e₁ e₂ (K.fill e)
    | .resolveM e₁ K v₃, e => .resolve e₁ (K.fill e) (.val v₃)
    | .resolveL K v₂ v₃, e => .resolve (K.fill e) (.val v₂) (.val v₃)
    | .burn e₁ cp K cp', e => .burn e₁ cp (K.fill e) cp'
end

public instance instHasContextExpr : Cslib.HasContext Expr where
  Context := Ectx
  fill := Ectx.fill

mutual
  /-- Compose two evaluation contexts `K₁` and `K₂` (`K₁[K₂[·]]`). -/
  @[expose] public def Ectx.comp : Ectx → Ectx → Ectx
    | .hole, K₂ => K₂
    | .cons K₁, K₂ => .cons (K₁.comp K₂)

  /-- Compose a non-empty evaluation context `K₁` with an evaluation context `K₂`. -/
  @[expose] public def NonEmptyEctx.comp : NonEmptyEctx → Ectx → NonEmptyEctx
    | .appR e₁ K, K₂ => .appR e₁ (K.comp K₂)
    | .appL K v₂, K₂ => .appL (K.comp K₂) v₂
    | .unOp op K, K₂ => .unOp op (K.comp K₂)
    | .binOpR op e₁ K, K₂ => .binOpR op e₁ (K.comp K₂)
    | .binOpL op K v₂, K₂ => .binOpL op (K.comp K₂) v₂
    | .ite K e₁ e₂, K₂ => .ite (K.comp K₂) e₁ e₂
    | .pairR e₁ K, K₂ => .pairR e₁ (K.comp K₂)
    | .pairL K v₂, K₂ => .pairL (K.comp K₂) v₂
    | .fst K, K₂ => .fst (K.comp K₂)
    | .snd K, K₂ => .snd (K.comp K₂)
    | .injL K, K₂ => .injL (K.comp K₂)
    | .injR K, K₂ => .injR (K.comp K₂)
    | .case K e₁ e₂, K₂ => .case (K.comp K₂) e₁ e₂
    | .allocR e₁ K, K₂ => .allocR e₁ (K.comp K₂)
    | .allocL K v₂, K₂ => .allocL (K.comp K₂) v₂
    | .free K, K₂ => .free (K.comp K₂)
    | .load K, K₂ => .load (K.comp K₂)
    | .storeR e₁ K, K₂ => .storeR e₁ (K.comp K₂)
    | .storeL K v₂, K₂ => .storeL (K.comp K₂) v₂
    | .cmpXchgR e₁ e₂ K, K₂ => .cmpXchgR e₁ e₂ (K.comp K₂)
    | .cmpXchgM e₁ K v₃, K₂ => .cmpXchgM e₁ (K.comp K₂) v₃
    | .cmpXchgL K v₂ v₃, K₂ => .cmpXchgL (K.comp K₂) v₂ v₃
    | .xchgR e₁ K, K₂ => .xchgR e₁ (K.comp K₂)
    | .xchgL K v₂, K₂ => .xchgL (K.comp K₂) v₂
    | .faaR e₁ K, K₂ => .faaR e₁ (K.comp K₂)
    | .faaL K v₂, K₂ => .faaL (K.comp K₂) v₂
    | .resolveR e₁ e₂ K, K₂ => .resolveR e₁ e₂ (K.comp K₂)
    | .resolveM e₁ K v₃, K₂ => .resolveM e₁ (K.comp K₂) v₃
    | .resolveL K v₂ v₃, K₂ => .resolveL (K.comp K₂) v₂ v₃
    | .burn e₁ cp K cp', K₂ => .burn e₁ cp (K.comp K₂) cp'
end

mutual
  /-- Filling a composed evaluation context equals nested filling. -/
  public theorem Ectx.fill_comp (K₁ K₂ : Ectx) (e : Expr) :
      (K₁.comp K₂).fill e = K₁.fill (K₂.fill e) := by
    cases K₁ with
    | hole => rfl
    | cons K₁ => exact NonEmptyEctx.fill_comp K₁ K₂ e

  /-- Filling a composed non-empty evaluation context equals nested filling. -/
  public theorem NonEmptyEctx.fill_comp (K₁ : NonEmptyEctx) (K₂ : Ectx) (e : Expr) :
      (K₁.comp K₂).fill e = K₁.fill (K₂.fill e) := by
    cases K₁ with
    | resolveL K v₂ v₃ =>
      simp only [NonEmptyEctx.comp, NonEmptyEctx.fill, NonEmptyEctx.fill_comp K K₂ e]
    | _ =>
      simp only [NonEmptyEctx.comp, NonEmptyEctx.fill, Ectx.fill_comp _ K₂ e]
end

/-- Plugging any expression into a non-empty evaluation context never yields a value. -/
public theorem NonEmptyEctx.fill_ne_val (K : NonEmptyEctx) (e : Expr) (v : Val) :
    K.fill e ≠ .val v := by
  cases K <;> simp [NonEmptyEctx.fill]

/-- An expression `K.fill e` is a value iff `K = .hole` and `e` is that value. -/
public theorem Ectx.fill_eq_val_iff (K : Ectx) (e : Expr) (v : Val) :
    K.fill e = .val v ↔ K = .hole ∧ e = .val v := by
  cases K with
  | hole => simp [Ectx.fill]
  | cons K => simp [Ectx.fill, K.fill_ne_val]

/-! ### Standard HeapLang syntactic sugar -/

/-- Extract a value from an expression if it is already `Expr.val`. -/
@[expose] public def toVal : Expr → Option Val
  | .val v => some v
  | _ => none

@[simp] public theorem toVal_val (v : Val) : toVal (.val v) = some v := rfl

/-- Characterization of `toVal e = some v`. -/
public theorem toVal_eq_some_iff {e : Expr} {v : Val} : toVal e = some v ↔ e = .val v := by
  cases e <;> simp [toVal]

/-- Characterization of `toVal e = none`. -/
public theorem toVal_eq_none_iff {e : Expr} : toVal e = none ↔ ∀ v, e ≠ .val v := by
  cases e <;> simp [toVal]

/-- Unit value `#()`. -/
public abbrev unitV : Val := .litV .unit

/-- Integer value `#z`. -/
public abbrev intV (z : ℤ) : Val := .litV (.int z)

/-- Boolean value `#b`. -/
public abbrev boolV (b : Bool) : Val := .litV (.bool b)

/-- Location value `#l`. -/
public abbrev locV (l : Loc) : Val := .litV (.loc l)

/-- Option `NONE` value `Inl #()`. -/
public abbrev noneV : Val := .injLV unitV

/-- Option `SOME v` value `Inr v`. -/
public abbrev someV (v : Val) : Val := .injRV v

/-- Option `NONE` expression. -/
public abbrev noneE : Expr := .val noneV

/-- Option `SOME e` expression. -/
public abbrev someE (e : Expr) : Expr := .injR e

/-- Single-cell allocation `ref e := Alloc(#1, e)`. -/
public abbrev refE (e : Expr) : Expr := .alloc (.val (intV 1)) e

/-- Anonymous lambda `λ x, e := rec _ (x) = e`. -/
public abbrev lamE (x : Binder) (e : Expr) : Expr := .recE .anon x e

/-- Let-binding `let: x := e₁ in e₂ := (λ x, e₂) e₁`. -/
public abbrev letE (x : String) (e₁ e₂ : Expr) : Expr :=
  .app (lamE (.named x) e₂) e₁

/-- Sequential composition `e₁ ;; e₂ := (λ _, e₂) e₁`. -/
public abbrev seqE (e₁ e₂ : Expr) : Expr :=
  .app (lamE .anon e₂) e₁

/-- Burn shorthand `burn cp in e := Burn(e, cp, #0, 0)` (Section 4). -/
public abbrev burnZeroE (cp : CP) (e : Expr) : Expr :=
  .burn e cp (.val (intV 0)) 0

end Papers.arxiv_2212_14126
