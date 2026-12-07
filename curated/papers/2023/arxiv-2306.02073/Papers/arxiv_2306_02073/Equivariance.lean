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

public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Finset.Union
public import Mathlib.Logic.Equiv.Defs
public import Papers.arxiv_2306_02073.SyntaxProps

import Mathlib.Data.Finset.Max
import Mathlib.Data.Multiset.MapFold
import Mathlib.Logic.Equiv.Basic

/-!
# Allocation-Identifier Equivariance and Fresh Identifiers

This module defines allocation-identifier renaming (`renameId`) along any bijection
`π : ℕ ≃ ℕ`, finite support sets (`ids`) of allocation identifiers occurring in syntax and heaps,
and proves equivariance of static types, downcast, `ValidPtr`, `dtype`, evaluation of assertion
terms, and capture-free substitution for `arXiv:2306.02073`.

## Main definitions

- `ObjPtr.renameId`, `Val.renameId`, `AVal.renameId`, `AExpr.renameId`, `Asn.renameId`,
  `Expr.renameId`, `Cmd.renameId`, `Resource.renameId`, `Heap.renameId`, `ExprCtx.renameId`,
  `CmdCtx.renameId`: allocation-ID renaming along `π : ℕ ≃ ℕ`.
- `Program.classIds`, `FixesProg`: finite allocation-ID support of class declarations.
- `allocRange`: multiset of `Resource.alloc k` tokens for `k < n`.

## Main results

- `dtype_renameId`, `downcast_renameId_iff`, `validPtr_renameId_iff`: structural equivariance.
- `asn_renameId_substEnv`, `expr_renameId_substEnv`, `cmd_renameId_substEnv`: commutation of
  allocation-ID renaming with simultaneous substitution.
- `exists_fresh_id`: existence of an allocation ID outside any finite set.
-/

public section

namespace Papers.arxiv_2306_02073

/-- Rename allocation IDs in an object pointer by a bijection `π : ℕ ≃ ℕ`. -/
@[expose] public def ObjPtr.renameId (π : ℕ ≃ ℕ) : ObjPtr → ObjPtr
  | .alloc id C => .alloc (π id) C
  | .sub o C => .sub (o.renameId π) C

/-- Rename allocation IDs in a runtime value. -/
@[expose] public def Val.renameId (π : ℕ ≃ ℕ) : Val → Val
  | .null => .null
  | .obj o => .obj (o.renameId π)

/-- Rename allocation IDs in an assertion value. -/
@[expose] public def AVal.renameId (π : ℕ ≃ ℕ) : AVal → AVal
  | .val v => .val (v.renameId π)
  | .cls C => .cls C

/-- Rename allocation IDs in an assertion term. -/
@[expose] public def AExpr.renameId (π : ℕ ≃ ℕ) : AExpr → AExpr
  | .var x => .var x
  | .lit ν => .lit (ν.renameId π)
  | .sub e C => .sub (e.renameId π) C

/-- Rename allocation IDs in an assertion. -/
@[expose] public def Asn.renameId (π : ℕ ≃ ℕ) : Asn → Asn
  | .true => .true
  | .false => .false
  | .eq e₁ e₂ => .eq (e₁.renameId π) (e₂.renameId π)
  | .and P Q => .and (P.renameId π) (Q.renameId π)
  | .or P Q => .or (P.renameId π) (Q.renameId π)
  | .sep P Q => .sep (P.renameId π) (Q.renameId π)
  | .exists_ x P => .exists_ x (P.renameId π)
  | .field e₁ f e₂ => .field (e₁.renameId π) f (e₂.renameId π)
  | .pred e p idx args =>
      .pred (e.renameId π) p (idx.renameId π) (args.map (AExpr.renameId π))
  | .cted e idx => .cted (e.renameId π) (idx.renameId π)
  | .dyn e idx => .dyn (e.renameId π) (idx.renameId π)

/-- Rename allocation IDs in an expression. -/
@[expose] public def Expr.renameId (π : ℕ ≃ ℕ) : Expr → Expr
  | .val v => .val (v.renameId π)
  | .var x => .var x
  | .field e f => .field (e.renameId π) f
  | .new C args => .new C (args.map (Expr.renameId π))
  | .upcast C e => .upcast C (e.renameId π)

/-- Rename allocation IDs in a command. -/
@[expose] public def Cmd.renameId (π : ℕ ≃ ℕ) : Cmd → Cmd
  | .letIn x e c => .letIn x (e.renameId π) (c.renameId π)
  | .delete e => .delete (e.renameId π)
  | .update e₁ f e₂ => .update (e₁.renameId π) f (e₂.renameId π)
  | .staticCall e C m args =>
      .staticCall (e.renameId π) C m (args.map (Expr.renameId π))
  | .dynamicCall e m args =>
      .dynamicCall (e.renameId π) m (args.map (Expr.renameId π))
  | .seq c₁ c₂ => .seq (c₁.renameId π) (c₂.renameId π)
  | .skip => .skip

/-- Rename allocation IDs in a heap resource. -/
@[expose] public def Resource.renameId (π : ℕ ≃ ℕ) : Resource → Resource
  | .alloc id => .alloc (π id)
  | .cted o C => .cted (o.renameId π) C
  | .field o f v => .field (o.renameId π) f (v.renameId π)
  | .dyn o C => .dyn (o.renameId π) C

/-- Rename allocation IDs in a heap. -/
@[expose] public def Heap.renameId (π : ℕ ≃ ℕ) (h : Heap) : Heap :=
  h.map (Resource.renameId π)

/-- Rename allocation IDs in an expression context. -/
@[expose] public def ExprCtx.renameId (π : ℕ ≃ ℕ) : ExprCtx → ExprCtx
  | .hole => .hole
  | .field K f => .field (K.renameId π) f
  | .new C vs K es => .new C (vs.map (Val.renameId π)) (K.renameId π) (es.map (Expr.renameId π))
  | .upcast C K => .upcast C (K.renameId π)

/-- Rename allocation IDs in a command context. -/
@[expose] public def CmdCtx.renameId (π : ℕ ≃ ℕ) : CmdCtx → CmdCtx
  | .delete K => .delete (K.renameId π)
  | .updateL K f e => .updateL (K.renameId π) f (e.renameId π)
  | .updateR o f K => .updateR (o.renameId π) f (K.renameId π)
  | .staticRecv K C m es => .staticRecv (K.renameId π) C m (es.map (Expr.renameId π))
  | .staticArg o C m vs K es =>
      .staticArg (o.renameId π) C m (vs.map (Val.renameId π)) (K.renameId π)
        (es.map (Expr.renameId π))
  | .dynamicRecv K m es => .dynamicRecv (K.renameId π) m (es.map (Expr.renameId π))
  | .dynamicArg o m vs K es =>
      .dynamicArg (o.renameId π) m (vs.map (Val.renameId π)) (K.renameId π)
        (es.map (Expr.renameId π))

/-- Allocation IDs occurring in an object pointer. -/
@[expose] public def ObjPtr.ids : ObjPtr → Finset ℕ
  | .alloc id _ => {id}
  | .sub o _ => o.ids

/-- Allocation IDs occurring in a value. -/
@[expose] public def Val.ids : Val → Finset ℕ
  | .null => ∅
  | .obj o => o.ids

/-- Allocation IDs occurring in an assertion value. -/
@[expose] public def AVal.ids : AVal → Finset ℕ
  | .val v => v.ids
  | .cls _ => ∅

/-- Allocation IDs occurring in an assertion term. -/
@[expose] public def AExpr.ids : AExpr → Finset ℕ
  | .var _ => ∅
  | .lit ν => ν.ids
  | .sub e _ => e.ids

/-- Allocation IDs occurring in an assertion. -/
@[expose] public def Asn.ids : Asn → Finset ℕ
  | .true | .false => ∅
  | .eq e₁ e₂ => e₁.ids ∪ e₂.ids
  | .and P Q | .or P Q | .sep P Q => P.ids ∪ Q.ids
  | .exists_ _ P => P.ids
  | .field e₁ _ e₂ => e₁.ids ∪ e₂.ids
  | .pred e _ idx args =>
      e.ids ∪ idx.ids ∪ args.foldr (fun a acc => a.ids ∪ acc) ∅
  | .cted e idx | .dyn e idx => e.ids ∪ idx.ids

/-- Allocation IDs occurring in an expression. -/
@[expose] public def Expr.ids : Expr → Finset ℕ
  | .val v => v.ids
  | .var _ => ∅
  | .field e _ => e.ids
  | .new _ args => args.foldr (fun a acc => a.ids ∪ acc) ∅
  | .upcast _ e => e.ids

/-- Allocation IDs occurring in a command. -/
@[expose] public def Cmd.ids : Cmd → Finset ℕ
  | .letIn _ e c => e.ids ∪ c.ids
  | .delete e => e.ids
  | .update e₁ _ e₂ => e₁.ids ∪ e₂.ids
  | .staticCall e _ _ args => e.ids ∪ args.foldr (fun a acc => a.ids ∪ acc) ∅
  | .dynamicCall e _ args => e.ids ∪ args.foldr (fun a acc => a.ids ∪ acc) ∅
  | .seq c₁ c₂ => c₁.ids ∪ c₂.ids
  | .skip => ∅

/-- Allocation IDs occurring in a heap resource. -/
@[expose] public def Resource.ids : Resource → Finset ℕ
  | .alloc id => {id}
  | .cted o _ => o.ids
  | .field o _ v => o.ids ∪ v.ids
  | .dyn o _ => o.ids

/-- Allocation IDs occurring in a heap. -/
@[expose] public def Heap.ids (h : Heap) : Finset ℕ :=
  h.toFinset.biUnion Resource.ids

/-- Allocation IDs occurring in an expression context. -/
@[expose] public def ExprCtx.ids : ExprCtx → Finset ℕ
  | .hole => ∅
  | .field K _ => K.ids
  | .new _ vs K es =>
      vs.foldr (fun v acc => v.ids ∪ acc) ∅ ∪ K.ids ∪
        es.foldr (fun e acc => e.ids ∪ acc) ∅
  | .upcast _ K => K.ids

/-- Allocation IDs occurring in a command context. -/
@[expose] public def CmdCtx.ids : CmdCtx → Finset ℕ
  | .delete K => K.ids
  | .updateL K _ e => K.ids ∪ e.ids
  | .updateR o _ K => o.ids ∪ K.ids
  | .staticRecv K _ _ es => K.ids ∪ es.foldr (fun e acc => e.ids ∪ acc) ∅
  | .staticArg o _ _ vs K es =>
      o.ids ∪ vs.foldr (fun v acc => v.ids ∪ acc) ∅ ∪ K.ids ∪
        es.foldr (fun e acc => e.ids ∪ acc) ∅
  | .dynamicRecv K _ es => K.ids ∪ es.foldr (fun e acc => e.ids ∪ acc) ∅
  | .dynamicArg o _ vs K es =>
      o.ids ∪ vs.foldr (fun v acc => v.ids ∪ acc) ∅ ∪ K.ids ∪
        es.foldr (fun e acc => e.ids ∪ acc) ∅

/-- Allocation IDs occurring in a method declaration. -/
@[expose] public def MethodDecl.ids (m : MethodDecl) : Finset ℕ :=
  m.req.ids ∪ m.ens.ids ∪ m.body.ids

/-- Allocation IDs occurring in a base-initializer list. -/
@[expose] public def baseInitsIds (inits : List (ClassName × List Expr)) : Finset ℕ :=
  inits.foldr (fun bi acc => bi.2.foldr (fun e a => e.ids ∪ a) ∅ ∪ acc) ∅

/-- Allocation IDs occurring anywhere in a class declaration. -/
@[expose] public def ClassDecl.ids (cls : ClassDecl) : Finset ℕ :=
  cls.preds.foldr (fun p acc => p.body.ids ∪ acc) ∅ ∪
  cls.ctor.req.ids ∪ cls.ctor.ens.ids ∪ cls.ctor.body.ids ∪
  baseInitsIds cls.ctor.baseInits ∪
  cls.dtor.req.ids ∪ cls.dtor.ens.ids ∪ cls.dtor.body.ids ∪
  cls.methods.foldr (fun m acc => m.ids ∪ acc) ∅

/-- Allocation IDs occurring anywhere in `prog.classes`. -/
@[expose] public def Program.classIds (prog : Program) : Finset ℕ :=
  prog.classes.foldr (fun cls acc => cls.ids ∪ acc) ∅

/-- A bijection `π : ℕ ≃ ℕ` fixes a program if it fixes every ID in `prog.classIds`. -/
@[expose] public def FixesProg (prog : Program) (π : ℕ ≃ ℕ) : Prop :=
  ∀ id ∈ prog.classIds, π id = id

/-- Multiset of `Resource.alloc k` tokens for all `k ∈ s`. -/
@[expose] public def allocFinset (s : Finset ℕ) : Heap :=
  s.val.map Resource.alloc

/-- Check whether a heap consists exclusively of `Resource.alloc` tokens. -/
@[expose] public def IsAllocHeap (a : Heap) : Prop :=
  ∀ r ∈ a, ∃ id, r = Resource.alloc id

theorem isAllocHeap_zero : IsAllocHeap 0 := by
  intro r hr; cases hr

theorem isAllocHeap_singleton (id : ℕ) : IsAllocHeap ({Resource.alloc id} : Heap) := by
  intro r hr
  simp only [Multiset.mem_singleton] at hr
  exact ⟨id, hr⟩

theorem isAllocHeap_add {a₁ a₂ : Heap} (h₁ : IsAllocHeap a₁) (h₂ : IsAllocHeap a₂) :
    IsAllocHeap (a₁ + a₂) := by
  intro r hr
  rcases Multiset.mem_add.mp hr with hr₁ | hr₂
  · exact h₁ r hr₁
  · exact h₂ r hr₂

theorem isAllocHeap_allocFinset (s : Finset ℕ) : IsAllocHeap (allocFinset s) := by
  intro r hr
  simp only [allocFinset, Multiset.mem_map] at hr
  rcases hr with ⟨id, _, rfl⟩
  exact ⟨id, rfl⟩

theorem mem_allocFinset_iff {s : Finset ℕ} {id : ℕ} :
    Resource.alloc id ∈ allocFinset s ↔ id ∈ s := by
  simp only [allocFinset, Multiset.mem_map, Finset.mem_val]
  constructor
  · rintro ⟨k, hk, heq⟩; injection heq with h; subst h; exact hk
  · intro hid; exact ⟨id, hid, rfl⟩

/-- Fresh allocation ID outside any finite set `s : Finset ℕ`. -/
theorem exists_fresh_id (s : Finset ℕ) : ∃ id : ℕ, id ∉ s :=
  ⟨s.sup id + 1, fun hmem => by
    have hle : s.sup id + 1 ≤ s.sup id := Finset.le_sup (f := id) hmem
    omega⟩

/-- If `id ∉ h.ids`, then `Resource.alloc id ∉ h`. -/
theorem alloc_not_mem_of_not_mem_ids {h : Heap} {id : ℕ} (hnot : id ∉ h.ids) :
    Resource.alloc id ∉ h := by
  intro hmem
  apply hnot
  exact Finset.mem_biUnion.mpr
    ⟨Resource.alloc id, Multiset.mem_toFinset.mpr hmem, by simp [Resource.ids]⟩

/-! ### Equivariance Lemmas -/

@[simp] theorem ObjPtr.renameId_staticType (π : ℕ ≃ ℕ) (o : ObjPtr) :
    (o.renameId π).staticType = o.staticType := by
  cases o <;> rfl

@[simp] theorem ObjPtr.renameId_symm (π : ℕ ≃ ℕ) (o : ObjPtr) :
    (o.renameId π).renameId π.symm = o := by
  induction o with
  | alloc id C => simp [ObjPtr.renameId]
  | sub o C ih => simp [ObjPtr.renameId, ih]

@[simp] theorem Val.renameId_symm (π : ℕ ≃ ℕ) (v : Val) :
    (v.renameId π).renameId π.symm = v := by
  cases v <;> simp [Val.renameId]

@[simp] theorem AVal.renameId_symm (π : ℕ ≃ ℕ) (ν : AVal) :
    (ν.renameId π).renameId π.symm = ν := by
  cases ν <;> simp [AVal.renameId]

@[simp] theorem AExpr.renameId_symm (π : ℕ ≃ ℕ) (e : AExpr) :
    (e.renameId π).renameId π.symm = e := by
  induction e with
  | var _ => rfl
  | lit _ => simp [AExpr.renameId]
  | sub _ _ ih => simp [AExpr.renameId, ih]

@[simp] theorem Asn.renameId_symm (π : ℕ ≃ ℕ) (P : Asn) :
    (P.renameId π).renameId π.symm = P := by
  induction P with
  | true | false => rfl
  | eq _ _ | field _ _ _ | cted _ _ | dyn _ _ => simp [Asn.renameId]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | sep _ _ ih₁ ih₂ => simp [Asn.renameId, ih₁, ih₂]
  | exists_ _ _ ih => simp [Asn.renameId, ih]
  | pred _ _ _ args =>
      simp only [Asn.renameId, AExpr.renameId_symm, List.map_map]
      congr 1
      have : (AExpr.renameId π.symm ∘ AExpr.renameId π) = id := by
        funext a; exact AExpr.renameId_symm π a
      simp [this]

private theorem list_map_eq_self {α : Type*} {f : α → α} {l : List α}
    (h : ∀ a ∈ l, f a = a) : l.map f = l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      simp [h a List.mem_cons_self, ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

@[simp] theorem Expr.renameId_symm (π : ℕ ≃ ℕ) :
    ∀ e : Expr, (e.renameId π).renameId π.symm = e
  | .val v => by simp [Expr.renameId]
  | .var _ => by simp [Expr.renameId]
  | .field e _ => by simp [Expr.renameId, Expr.renameId_symm π e]
  | .new _ args => by
      simp only [Expr.renameId, List.map_map]
      congr 1
      exact list_map_eq_self fun a ha => by
        have : sizeOf a < sizeOf args := List.sizeOf_lt_of_mem ha
        exact Expr.renameId_symm π a
  | .upcast _ e => by simp [Expr.renameId, Expr.renameId_symm π e]
termination_by e => sizeOf e

@[simp] theorem Cmd.renameId_symm (π : ℕ ≃ ℕ) (c : Cmd) :
    (c.renameId π).renameId π.symm = c := by
  induction c with
  | letIn _ _ _ ih => simp [Cmd.renameId, ih]
  | delete _ | update _ _ _ | skip => simp [Cmd.renameId]
  | staticCall _ _ _ args | dynamicCall _ _ args =>
      simp only [Cmd.renameId, Expr.renameId_symm, List.map_map]
      congr 1
      have : (Expr.renameId π.symm ∘ Expr.renameId π) = id := by
        funext a; exact Expr.renameId_symm π a
      simp [this]
  | seq _ _ ih₁ ih₂ => simp [Cmd.renameId, ih₁, ih₂]

@[simp] theorem Resource.renameId_symm (π : ℕ ≃ ℕ) (r : Resource) :
    (r.renameId π).renameId π.symm = r := by
  cases r <;> simp [Resource.renameId]

@[simp] theorem Heap.renameId_symm (π : ℕ ≃ ℕ) (h : Heap) :
    (h.renameId π).renameId π.symm = h := by
  simp only [Heap.renameId, Multiset.map_map]
  have : (Resource.renameId π.symm ∘ Resource.renameId π) = id := by
    funext r; exact Resource.renameId_symm π r
  simp

@[simp] theorem Heap.renameId_zero (π : ℕ ≃ ℕ) : Heap.renameId π 0 = 0 := rfl

@[simp] theorem Heap.renameId_add (π : ℕ ≃ ℕ) (h₁ h₂ : Heap) :
    Heap.renameId π (h₁ + h₂) = Heap.renameId π h₁ + Heap.renameId π h₂ :=
  Multiset.map_add _ h₁ h₂

@[simp] theorem Heap.renameId_singleton (π : ℕ ≃ ℕ) (r : Resource) :
    Heap.renameId π ({r} : Heap) = {r.renameId π} := rfl

theorem Resource.renameId_injective (π : ℕ ≃ ℕ) : Function.Injective (Resource.renameId π) := by
  intro r₁ r₂ h
  have := congrArg (Resource.renameId π.symm) h
  simpa using this

theorem ObjPtr.renameId_injective (π : ℕ ≃ ℕ) : Function.Injective (ObjPtr.renameId π) := by
  intro o₁ o₂ h
  have := congrArg (ObjPtr.renameId π.symm) h
  simpa using this

theorem Val.renameId_injective (π : ℕ ≃ ℕ) : Function.Injective (Val.renameId π) := by
  intro v₁ v₂ h
  have := congrArg (Val.renameId π.symm) h
  simpa using this

theorem AVal.renameId_injective (π : ℕ ≃ ℕ) : Function.Injective (AVal.renameId π) := by
  intro v₁ v₂ h
  have := congrArg (AVal.renameId π.symm) h
  simpa using this

theorem Heap.mem_renameId_iff (π : ℕ ≃ ℕ) {h : Heap} {r : Resource} :
    r.renameId π ∈ h.renameId π ↔ r ∈ h := by
  simp only [Heap.renameId, Multiset.mem_map]
  constructor
  · rintro ⟨r', hr', heq⟩
    have := Resource.renameId_injective π heq
    subst this; exact hr'
  · intro hr; exact ⟨r, hr, rfl⟩

theorem Heap.renameId_le_iff (π : ℕ ≃ ℕ) {h₁ h₂ : Heap} :
    h₁.renameId π ≤ h₂.renameId π ↔ h₁ ≤ h₂ := by
  constructor
  · intro hle
    have := Multiset.map_le_map (f := Resource.renameId π.symm) hle
    simpa [Heap.renameId] using this
  · intro hle
    exact Multiset.map_le_map hle

theorem downcast_renameId_iff (π : ℕ ≃ ℕ) {o o' : ObjPtr} {C : ClassName} :
    Downcast (o.renameId π) C (o'.renameId π) ↔ Downcast o C o' := by
  constructor
  · intro h
    have hinv : ∀ {a b : ObjPtr}, Downcast a C b →
        Downcast (a.renameId π.symm) C (b.renameId π.symm) := by
      intro a b hd
      clear h
      induction hd with
      | refl hst => exact .refl (by simpa using hst)
      | sub _ ih => exact .sub ih
    simpa using hinv h
  · intro h
    induction h with
    | refl hst => exact .refl (by simpa using hst)
    | sub _ ih => exact .sub ih

theorem validPtr_renameId_iff (prog : Program) (π : ℕ ≃ ℕ) {o : ObjPtr} :
    ValidPtr prog (o.renameId π) ↔ ValidPtr prog o := by
  constructor
  · intro h
    have hinv : ∀ {a : ObjPtr}, ValidPtr prog a → ValidPtr prog (a.renameId π.symm) := by
      intro a ha
      induction ha with
      | alloc hC => exact .alloc hC
      | sub _ hB ih => exact .sub ih (by simpa using hB)
    simpa using hinv h
  · intro h
    induction h with
    | alloc hC => exact .alloc hC
    | sub _ hB ih => exact .sub ih (by simpa using hB)

theorem dtypeSetAux_renameId (prog : Program) (π : ℕ ≃ ℕ) :
    ∀ (n : ℕ) (o : ObjPtr) (C : ClassName),
      dtypeSetAux prog n (o.renameId π) C =
        (dtypeSetAux prog n o C).image (Resource.renameId π) := by
  intro n
  induction n with
  | zero => intro o C; simp [Resource.renameId]
  | succ n' ih =>
      intro o C
      rw [dtypeSetAux_succ, dtypeSetAux_succ, ObjPtr.renameId_staticType]
      cases hbs : prog.bases o.staticType with
      | nil => simp [Resource.renameId]
      | cons b bs =>
          have hfold : ∀ (l : List ClassName),
              l.foldr (fun B acc => dtypeSetAux prog n' (.sub (o.renameId π) B) C ∪ acc) ∅ =
              (l.foldr (fun B acc => dtypeSetAux prog n' (.sub o B) C ∪ acc) ∅).image
                (Resource.renameId π) := by
            intro l
            induction l with
            | nil => simp
            | cons x xs ihf =>
                simp only [List.foldr_cons, Finset.image_union]
                rw [← ihf]
                congr 1
                exact ih (.sub o x) C
          exact hfold (b :: bs)

theorem dtype_renameId (prog : Program) (π : ℕ ≃ ℕ) (o : ObjPtr) (C : ClassName) :
    dtype prog (o.renameId π) C = (dtype prog o C).renameId π := by
  simp only [dtype_eq_val, dtypeSet_eq_aux, Heap.renameId]
  rw [dtypeSetAux_renameId]
  exact Finset.image_val_of_injOn (Resource.renameId_injective π).injOn

theorem evalAExpr_renameId (π : ℕ ≃ ℕ) (e : AExpr) :
    evalAExpr (e.renameId π) = (evalAExpr e).map (AVal.renameId π) := by
  induction e with
  | var _ => rfl
  | lit _ => rfl
  | sub e C ih =>
      simp only [AExpr.renameId, evalAExpr_sub, ih]
      cases evalAExpr e with
      | none => rfl
      | some ν =>
          cases ν with
          | cls _ => rfl
          | val v => cases v <;> rfl

theorem aexpr_renameId_substEnv (π : ℕ ≃ ℕ) (σ : VarName → Option AVal) (e : AExpr) :
    (e.substEnv σ).renameId π =
      (e.renameId π).substEnv (fun y => (σ y).map (AVal.renameId π)) := by
  induction e with
  | var x =>
      simp only [AExpr.substEnv_var, AExpr.renameId]
      cases σ x <;> rfl
  | lit _ => rfl
  | sub e C ih => simp [AExpr.renameId, ih]

theorem asn_renameId_substEnv (π : ℕ ≃ ℕ) (σ : VarName → Option AVal) (P : Asn) :
    (P.substEnv σ).renameId π =
      (P.renameId π).substEnv (fun y => (σ y).map (AVal.renameId π)) := by
  induction P generalizing σ with
  | true | false => rfl
  | eq _ _ | field _ _ _ | cted _ _ | dyn _ _ =>
      simp [Asn.renameId, aexpr_renameId_substEnv]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | sep _ _ ih₁ ih₂ =>
      simp [Asn.renameId, ih₁, ih₂]
  | exists_ x P ih =>
      simp only [Asn.substEnv_exists, Asn.renameId]
      rw [ih]
      congr 1
      apply asn_substEnv_congr
      intro y
      by_cases hy : y = x <;> simp [hy]
  | pred _ _ _ args =>
      simp only [Asn.substEnv_pred, Asn.renameId, aexpr_renameId_substEnv, List.map_map]
      congr 1
      apply List.map_congr_left
      intro a _
      exact aexpr_renameId_substEnv π σ a

theorem expr_substEnv_congr {σ₁ σ₂ : VarName → Option Val} (h : ∀ x, σ₁ x = σ₂ x) :
    ∀ e : Expr, e.substEnv σ₁ = e.substEnv σ₂
  | .val _ => by simp
  | .var x => by simp [h x]
  | .field e _ => by simp [expr_substEnv_congr h e]
  | .new _ args => by
      simp only [Expr.substEnv_new]
      congr 1
      exact List.map_congr_left fun a ha => by
        have : sizeOf a < sizeOf args := List.sizeOf_lt_of_mem ha
        exact expr_substEnv_congr h a
  | .upcast _ e => by simp [expr_substEnv_congr h e]
termination_by e => sizeOf e

theorem cmd_substEnv_congr {σ₁ σ₂ : VarName → Option Val} (h : ∀ x, σ₁ x = σ₂ x) :
    ∀ c : Cmd, c.substEnv σ₁ = c.substEnv σ₂
  | .letIn x e c => by
      simp only [Cmd.substEnv_letIn, expr_substEnv_congr h e]
      congr 1
      exact cmd_substEnv_congr (fun y => by simp [envRemove_apply, h y]) c
  | .delete e => by simp [expr_substEnv_congr h e]
  | .update e₁ _ e₂ => by simp [expr_substEnv_congr h]
  | .staticCall e _ _ args => by
      simp only [Cmd.substEnv_staticCall, expr_substEnv_congr h e]
      congr 1
      exact List.map_congr_left (fun a _ => expr_substEnv_congr h a)
  | .dynamicCall e _ args => by
      simp only [Cmd.substEnv_dynamicCall, expr_substEnv_congr h e]
      congr 1
      exact List.map_congr_left (fun a _ => expr_substEnv_congr h a)
  | .seq c₁ c₂ => by simp [cmd_substEnv_congr h c₁, cmd_substEnv_congr h c₂]
  | .skip => rfl

theorem expr_renameId_substEnv (π : ℕ ≃ ℕ) (σ : VarName → Option Val) :
    ∀ e : Expr,
      (e.substEnv σ).renameId π =
        (e.renameId π).substEnv (fun y => (σ y).map (Val.renameId π))
  | .val _ => by simp [Expr.renameId]
  | .var x => by
      simp only [Expr.substEnv_var, Expr.renameId]
      cases σ x <;> simp [Expr.renameId]
  | .field e _ => by simp [Expr.renameId, expr_renameId_substEnv π σ e]
  | .new _ args => by
      simp only [Expr.substEnv_new, Expr.renameId, List.map_map]
      congr 1
      exact List.map_congr_left fun a ha => by
        have : sizeOf a < sizeOf args := List.sizeOf_lt_of_mem ha
        exact expr_renameId_substEnv π σ a
  | .upcast _ e => by simp [Expr.renameId, expr_renameId_substEnv π σ e]
termination_by e => sizeOf e

theorem cmd_renameId_substEnv (π : ℕ ≃ ℕ) (σ : VarName → Option Val) (c : Cmd) :
    (c.substEnv σ).renameId π =
      (c.renameId π).substEnv (fun y => (σ y).map (Val.renameId π)) := by
  induction c generalizing σ with
  | letIn x e c ih =>
      simp only [Cmd.substEnv_letIn, Cmd.renameId, expr_renameId_substEnv]
      congr 1
      rw [ih]
      apply cmd_substEnv_congr
      intro y
      by_cases hy : y = x <;> simp [hy]
  | delete _ | update _ _ _ | skip =>
      simp [Cmd.renameId, expr_renameId_substEnv]
  | staticCall _ _ _ args | dynamicCall _ _ args =>
      simp only [Cmd.substEnv_staticCall, Cmd.substEnv_dynamicCall, Cmd.renameId,
        expr_renameId_substEnv, List.map_map]
      congr 1
      exact List.map_congr_left (fun a _ => expr_renameId_substEnv π σ a)
  | seq _ _ ih₁ ih₂ => simp [Cmd.renameId, ih₁, ih₂]

theorem ObjPtr.renameId_eq_self {π : ℕ ≃ ℕ} {o : ObjPtr} (h : ∀ id ∈ o.ids, π id = id) :
    o.renameId π = o := by
  induction o with
  | alloc id C => simp [ObjPtr.renameId, h id (by simp [ObjPtr.ids])]
  | sub o C ih => simp [ObjPtr.renameId, ih (by simpa [ObjPtr.ids] using h)]

theorem Val.renameId_eq_self {π : ℕ ≃ ℕ} {v : Val} (h : ∀ id ∈ v.ids, π id = id) :
    v.renameId π = v := by
  cases v with
  | null => rfl
  | obj o => simp [Val.renameId, ObjPtr.renameId_eq_self h]

theorem AVal.renameId_eq_self {π : ℕ ≃ ℕ} {ν : AVal} (h : ∀ id ∈ ν.ids, π id = id) :
    ν.renameId π = ν := by
  cases ν with
  | val v => simp [AVal.renameId, Val.renameId_eq_self h]
  | cls _ => rfl

theorem AExpr.renameId_eq_self {π : ℕ ≃ ℕ} {e : AExpr} (h : ∀ id ∈ e.ids, π id = id) :
    e.renameId π = e := by
  induction e with
  | var _ => rfl
  | lit ν => simp [AExpr.renameId, AVal.renameId_eq_self h]
  | sub e C ih => simp [AExpr.renameId, ih h]

theorem Asn.renameId_eq_self {π : ℕ ≃ ℕ} {P : Asn} (h : ∀ id ∈ P.ids, π id = id) :
    P.renameId π = P := by
  induction P with
  | true | false => rfl
  | eq e₁ e₂ | field e₁ _ e₂ | cted e₁ e₂ | dyn e₁ e₂ =>
      simp only [Asn.ids, Finset.mem_union] at h
      simp [Asn.renameId, AExpr.renameId_eq_self (fun id hid => h id (.inl hid)),
        AExpr.renameId_eq_self (fun id hid => h id (.inr hid))]
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ | sep _ _ ih₁ ih₂ =>
      simp only [Asn.ids, Finset.mem_union] at h
      simp [Asn.renameId, ih₁ (fun id hid => h id (.inl hid)),
        ih₂ (fun id hid => h id (.inr hid))]
  | exists_ _ _ ih => simp [Asn.renameId, ih h]
  | pred e p idx args =>
      simp only [Asn.ids, Finset.mem_union] at h
      simp only [Asn.renameId,
        AExpr.renameId_eq_self (fun id hid => h id (.inl (.inl hid))),
        AExpr.renameId_eq_self (fun id hid => h id (.inl (.inr hid)))]
      congr 1
      exact list_map_eq_self fun a ha =>
        AExpr.renameId_eq_self fun id hid =>
          h id (.inr ((mem_foldr_union AExpr.ids args id).mpr ⟨a, ha, hid⟩))

theorem Expr.renameId_eq_self {π : ℕ ≃ ℕ} :
    ∀ {e : Expr}, (∀ id ∈ e.ids, π id = id) → e.renameId π = e
  | .val v, h => by
      simp only [Expr.ids] at h
      simp [Expr.renameId, Val.renameId_eq_self h]
  | .var _, _ => by simp [Expr.renameId]
  | .field e _, h => by
      simp only [Expr.ids] at h
      simp [Expr.renameId, Expr.renameId_eq_self h]
  | .new _ args, h => by
      simp only [Expr.ids] at h
      simp only [Expr.renameId]
      congr 1
      exact list_map_eq_self fun a ha => by
        have : sizeOf a < sizeOf args := List.sizeOf_lt_of_mem ha
        exact Expr.renameId_eq_self fun id hid =>
          h id ((mem_foldr_union Expr.ids args id).mpr ⟨a, ha, hid⟩)
  | .upcast _ e, h => by
      simp only [Expr.ids] at h
      simp [Expr.renameId, Expr.renameId_eq_self h]
termination_by e => sizeOf e

theorem Cmd.renameId_eq_self {π : ℕ ≃ ℕ} {c : Cmd} (h : ∀ id ∈ c.ids, π id = id) :
    c.renameId π = c := by
  induction c with
  | letIn _ e _ ih =>
      simp only [Cmd.ids, Finset.mem_union] at h
      simp [Cmd.renameId, Expr.renameId_eq_self (fun id hid => h id (.inl hid)),
        ih (fun id hid => h id (.inr hid))]
  | delete _ => simp [Cmd.renameId, Expr.renameId_eq_self h]
  | update _ _ _ =>
      simp only [Cmd.ids, Finset.mem_union] at h
      simp [Cmd.renameId, Expr.renameId_eq_self (fun id hid => h id (.inl hid)),
        Expr.renameId_eq_self (fun id hid => h id (.inr hid))]
  | staticCall _ _ _ args | dynamicCall _ _ args =>
      simp only [Cmd.ids, Finset.mem_union] at h
      simp only [Cmd.renameId, Expr.renameId_eq_self (fun id hid => h id (.inl hid))]
      congr 1
      exact list_map_eq_self fun a ha =>
        Expr.renameId_eq_self fun id hid =>
          h id (.inr ((mem_foldr_union Expr.ids args id).mpr ⟨a, ha, hid⟩))
  | seq _ _ ih₁ ih₂ =>
      simp only [Cmd.ids, Finset.mem_union] at h
      simp [Cmd.renameId, ih₁ (fun id hid => h id (.inl hid)),
        ih₂ (fun id hid => h id (.inr hid))]
  | skip => rfl

theorem Resource.renameId_eq_self {π : ℕ ≃ ℕ} {r : Resource} (h : ∀ id ∈ r.ids, π id = id) :
    r.renameId π = r := by
  cases r with
  | alloc id => simp [Resource.renameId, h id (by simp [Resource.ids])]
  | cted o _ | dyn o _ => simp [Resource.renameId, ObjPtr.renameId_eq_self h]
  | field o _ v =>
      simp only [Resource.ids, Finset.mem_union] at h
      simp [Resource.renameId, ObjPtr.renameId_eq_self (fun id hid => h id (.inl hid)),
        Val.renameId_eq_self (fun id hid => h id (.inr hid))]

theorem Heap.renameId_eq_self {π : ℕ ≃ ℕ} {h : Heap} (hfix : ∀ id ∈ h.ids, π id = id) :
    h.renameId π = h := by
  simp only [Heap.renameId]
  conv_rhs => rw [← Multiset.map_id h]
  apply Multiset.map_congr rfl
  intro r hr
  exact Resource.renameId_eq_self (fun id hid =>
    hfix id (Finset.mem_biUnion.mpr ⟨r, Multiset.mem_toFinset.mpr hr, hid⟩))

theorem ExprCtx.renameId_plug (π : ℕ ≃ ℕ) (K : ExprCtx) (e : Expr) :
    (K.plug e).renameId π = (K.renameId π).plug (e.renameId π) := by
  induction K with
  | hole => rfl
  | field K f ih => simp [ExprCtx.renameId, Expr.renameId, ih]
  | new C vs K es ih =>
      simp only [ExprCtx.plug_new, ExprCtx.renameId, Expr.renameId, List.map_append,
        List.map_cons, List.map_map, ih]
      congr 2
      exact List.map_congr_left (fun _ _ => by simp [Expr.renameId])
  | upcast C K ih => simp [ExprCtx.renameId, Expr.renameId, ih]

theorem CmdCtx.renameId_plug (π : ℕ ≃ ℕ) (K : CmdCtx) (e : Expr) :
    (K.plug e).renameId π = (K.renameId π).plug (e.renameId π) := by
  cases K with
  | delete K => simp [CmdCtx.renameId, Cmd.renameId, ExprCtx.renameId_plug]
  | updateL K f e₂ => simp [CmdCtx.renameId, Cmd.renameId, ExprCtx.renameId_plug]
  | updateR o f K =>
      simp [CmdCtx.renameId, Cmd.renameId, Expr.renameId, Val.renameId, ExprCtx.renameId_plug]
  | staticRecv K C m es =>
      simp [CmdCtx.renameId, Cmd.renameId, ExprCtx.renameId_plug]
  | staticArg o C m vs K es =>
      simp only [CmdCtx.plug_staticArg, CmdCtx.renameId, Cmd.renameId, Expr.renameId,
        Val.renameId, List.map_append, List.map_cons, List.map_map, ExprCtx.renameId_plug]
      congr 2
      exact List.map_congr_left (fun _ _ => by simp [Expr.renameId])
  | dynamicRecv K m es =>
      simp [CmdCtx.renameId, Cmd.renameId, ExprCtx.renameId_plug]
  | dynamicArg o m vs K es =>
      simp only [CmdCtx.plug_dynamicArg, CmdCtx.renameId, Cmd.renameId, Expr.renameId,
        Val.renameId, List.map_append, List.map_cons, List.map_map, ExprCtx.renameId_plug]
      congr 2
      exact List.map_congr_left (fun _ _ => by simp [Expr.renameId])

theorem ExprCtx.renameId_eq_self {π : ℕ ≃ ℕ} {K : ExprCtx} (h : ∀ id ∈ K.ids, π id = id) :
    K.renameId π = K := by
  induction K with
  | hole => rfl
  | field K f ih => simp [ExprCtx.renameId, ih h]
  | new C vs K es ih =>
      simp only [ExprCtx.ids, Finset.mem_union] at h
      simp only [ExprCtx.renameId, ih (fun id hid => h id (.inl (.inr hid)))]
      congr 1
      · exact list_map_eq_self fun v hv =>
          Val.renameId_eq_self fun id hid =>
            h id (.inl (.inl ((mem_foldr_union Val.ids vs id).mpr ⟨v, hv, hid⟩)))
      · exact list_map_eq_self fun a ha =>
          Expr.renameId_eq_self fun id hid =>
            h id (.inr ((mem_foldr_union Expr.ids es id).mpr ⟨a, ha, hid⟩))
  | upcast C K ih => simp [ExprCtx.renameId, ih h]

theorem CmdCtx.renameId_eq_self {π : ℕ ≃ ℕ} {K : CmdCtx} (h : ∀ id ∈ K.ids, π id = id) :
    K.renameId π = K := by
  cases K with
  | delete K => simp [CmdCtx.renameId, ExprCtx.renameId_eq_self h]
  | updateL K f e =>
      simp only [CmdCtx.ids, Finset.mem_union] at h
      simp [CmdCtx.renameId, ExprCtx.renameId_eq_self (fun id hid => h id (.inl hid)),
        Expr.renameId_eq_self (fun id hid => h id (.inr hid))]
  | updateR o f K =>
      simp only [CmdCtx.ids, Finset.mem_union] at h
      simp [CmdCtx.renameId, ObjPtr.renameId_eq_self (fun id hid => h id (.inl hid)),
        ExprCtx.renameId_eq_self (fun id hid => h id (.inr hid))]
  | staticRecv K C m es | dynamicRecv K m es =>
      simp only [CmdCtx.ids, Finset.mem_union] at h
      simp only [CmdCtx.renameId, ExprCtx.renameId_eq_self (fun id hid => h id (.inl hid))]
      congr 1
      exact list_map_eq_self fun a ha =>
        Expr.renameId_eq_self fun id hid =>
          h id (.inr ((mem_foldr_union Expr.ids es id).mpr ⟨a, ha, hid⟩))
  | staticArg o C m vs K es | dynamicArg o m vs K es =>
      simp only [CmdCtx.ids, Finset.mem_union] at h
      simp only [CmdCtx.renameId,
        ObjPtr.renameId_eq_self (fun id hid => h id (.inl (.inl (.inl hid)))),
        ExprCtx.renameId_eq_self (fun id hid => h id (.inl (.inr hid)))]
      congr 1
      · exact list_map_eq_self fun v hv =>
          Val.renameId_eq_self fun id hid =>
            h id (.inl (.inl (.inr ((mem_foldr_union Val.ids vs id).mpr ⟨v, hv, hid⟩))))
      · exact list_map_eq_self fun a ha =>
          Expr.renameId_eq_self fun id hid =>
            h id (.inr ((mem_foldr_union Expr.ids es id).mpr ⟨a, ha, hid⟩))

theorem fixesProg_symm {prog : Program} {π : ℕ ≃ ℕ} (h : FixesProg prog π) :
    FixesProg prog π.symm := by
  intro id hid
  exact (π.symm_apply_eq).mpr (h id hid).symm

theorem fixesProg_class_ids {prog : Program} {π : ℕ ≃ ℕ} (h : FixesProg prog π)
    {cls : ClassDecl} (hcls : cls ∈ prog.classes) :
    ∀ id ∈ cls.ids, π id = id := by
  intro id hid
  exact h id ((mem_foldr_union ClassDecl.ids prog.classes id).mpr ⟨cls, hcls, hid⟩)

private theorem fixesProg_method_ids {prog : Program} {π : ℕ ≃ ℕ} (h : FixesProg prog π)
    {cls : ClassDecl} (hcls : cls ∈ prog.classes)
    {m : MethodDecl} (hm : m ∈ cls.methods) :
    ∀ id ∈ m.ids, π id = id := by
  intro id hid
  apply fixesProg_class_ids h hcls
  unfold ClassDecl.ids
  refine Finset.mem_union_right _ ?_
  exact (mem_foldr_union MethodDecl.ids cls.methods id).mpr ⟨m, hm, hid⟩

theorem fixesProg_method_body {prog : Program} {π : ℕ ≃ ℕ} (h : FixesProg prog π)
    {cls : ClassDecl} (hcls : cls ∈ prog.classes)
    {m : MethodDecl} (hm : m ∈ cls.methods) :
    m.body.renameId π = m.body :=
  Cmd.renameId_eq_self fun id hid =>
    fixesProg_method_ids h hcls hm id (Finset.mem_union_right _ hid)

theorem fixesProg_method_req {prog : Program} {π : ℕ ≃ ℕ} (h : FixesProg prog π)
    {cls : ClassDecl} (hcls : cls ∈ prog.classes)
    {m : MethodDecl} (hm : m ∈ cls.methods) :
    m.req.renameId π = m.req :=
  Asn.renameId_eq_self fun id hid =>
    fixesProg_method_ids h hcls hm id (Finset.mem_union_left _ (Finset.mem_union_left _ hid))

theorem fixesProg_method_ens {prog : Program} {π : ℕ ≃ ℕ} (h : FixesProg prog π)
    {cls : ClassDecl} (hcls : cls ∈ prog.classes)
    {m : MethodDecl} (hm : m ∈ cls.methods) :
    m.ens.renameId π = m.ens :=
  Asn.renameId_eq_self fun id hid =>
    fixesProg_method_ids h hcls hm id (Finset.mem_union_left _ (Finset.mem_union_right _ hid))

private theorem fixesProg_asn_of_subset {prog : Program} {π : ℕ ≃ ℕ} (h : FixesProg prog π)
    {cls : ClassDecl} (hcls : cls ∈ prog.classes) {P : Asn} (hsub : P.ids ⊆ cls.ids) :
    P.renameId π = P :=
  Asn.renameId_eq_self fun id hid => fixesProg_class_ids h hcls id (hsub hid)

theorem fixesProg_ctor_req {prog : Program} {π : ℕ ≃ ℕ} (h : FixesProg prog π)
    {cls : ClassDecl} (hcls : cls ∈ prog.classes) :
    cls.ctor.req.renameId π = cls.ctor.req :=
  fixesProg_asn_of_subset h hcls fun _ hid => by
    unfold ClassDecl.ids
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_left _ (Finset.mem_union_right _ hid)))))))

theorem fixesProg_ctor_ens {prog : Program} {π : ℕ ≃ ℕ} (h : FixesProg prog π)
    {cls : ClassDecl} (hcls : cls ∈ prog.classes) :
    cls.ctor.ens.renameId π = cls.ctor.ens :=
  fixesProg_asn_of_subset h hcls fun _ hid => by
    unfold ClassDecl.ids
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_union_right _ hid))))))

theorem fixesProg_ctor_body {prog : Program} {π : ℕ ≃ ℕ} (h : FixesProg prog π)
    {cls : ClassDecl} (hcls : cls ∈ prog.classes) :
    cls.ctor.body.renameId π = cls.ctor.body := by
  apply Cmd.renameId_eq_self
  intro id hid
  apply fixesProg_class_ids h hcls
  unfold ClassDecl.ids
  exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hid)))))

theorem fixesProg_ctor_baseInit {prog : Program} {π : ℕ ≃ ℕ} (h : FixesProg prog π)
    {cls : ClassDecl} (hcls : cls ∈ prog.classes)
    {bi : ClassName × List Expr} (hbi : bi ∈ cls.ctor.baseInits)
    {e : Expr} (he : e ∈ bi.2) :
    e.renameId π = e := by
  apply Expr.renameId_eq_self
  intro id hid
  apply fixesProg_class_ids h hcls
  unfold ClassDecl.ids
  refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_right _ ?_))))
  unfold baseInitsIds
  exact (mem_foldr_union (fun b : ClassName × List Expr => b.2.foldr (fun ex a => ex.ids ∪ a) ∅)
    cls.ctor.baseInits id).mpr ⟨bi, hbi, (mem_foldr_union Expr.ids bi.2 id).mpr ⟨e, he, hid⟩⟩

theorem fixesProg_dtor_req {prog : Program} {π : ℕ ≃ ℕ} (h : FixesProg prog π)
    {cls : ClassDecl} (hcls : cls ∈ prog.classes) :
    cls.dtor.req.renameId π = cls.dtor.req :=
  fixesProg_asn_of_subset h hcls fun _ hid => by
    unfold ClassDecl.ids
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_right _ hid)))

theorem fixesProg_dtor_ens {prog : Program} {π : ℕ ≃ ℕ} (h : FixesProg prog π)
    {cls : ClassDecl} (hcls : cls ∈ prog.classes) :
    cls.dtor.ens.renameId π = cls.dtor.ens :=
  fixesProg_asn_of_subset h hcls fun _ hid => by
    unfold ClassDecl.ids
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hid))

theorem fixesProg_dtor_body {prog : Program} {π : ℕ ≃ ℕ} (h : FixesProg prog π)
    {cls : ClassDecl} (hcls : cls ∈ prog.classes) :
    cls.dtor.body.renameId π = cls.dtor.body := by
  apply Cmd.renameId_eq_self
  intro id hid
  apply fixesProg_class_ids h hcls
  unfold ClassDecl.ids
  exact Finset.mem_union_left _ (Finset.mem_union_right _ hid)

theorem fixesProg_pred_body {prog : Program} {π : ℕ ≃ ℕ} (h : FixesProg prog π)
    {cls : ClassDecl} (hcls : cls ∈ prog.classes)
    {pd : PredDecl} (hpd : pd ∈ cls.preds) :
    pd.body.renameId π = pd.body := by
  apply Asn.renameId_eq_self
  intro id hid
  apply fixesProg_class_ids h hcls
  unfold ClassDecl.ids
  refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
    (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_union_left _ (Finset.mem_union_left _ ?_)))))))
  exact (mem_foldr_union (fun p => p.body.ids) cls.preds id).mpr ⟨pd, hpd, hid⟩

theorem fieldNullRes_renameId (π : ℕ ≃ ℕ) (o : ObjPtr) (fs : List FieldName) :
    (fieldNullRes o fs).renameId π = fieldNullRes (o.renameId π) fs := by
  simp only [fieldNullRes_eq, Heap.renameId, Multiset.map_coe, List.map_map]
  rfl

theorem fieldRes_renameId (π : ℕ ≃ ℕ) (o : ObjPtr) (fs : List FieldName) (vs : List Val) :
    (fieldRes o fs vs).renameId π = fieldRes (o.renameId π) fs (vs.map (Val.renameId π)) := by
  simp only [fieldRes_eq, Heap.renameId, Multiset.map_coe, List.map_map]
  congr 1
  induction fs generalizing vs with
  | nil => simp
  | cons f fs ih =>
      cases vs with
      | nil => simp
      | cons v vs => simp [Resource.renameId, ih]

/-! ### Constructor Equation API for `renameId` and `ids` -/

/-- Renaming an allocation pointer. -/
@[simp] theorem ObjPtr.renameId_alloc (π : ℕ ≃ ℕ) (id : ℕ) (C : ClassName) :
    (ObjPtr.alloc id C).renameId π = .alloc (π id) C := rfl

/-- Renaming a base subobject pointer. -/
@[simp] theorem ObjPtr.renameId_sub (π : ℕ ≃ ℕ) (o : ObjPtr) (C : ClassName) :
    (ObjPtr.sub o C).renameId π = .sub (o.renameId π) C := rfl

/-- Renaming `Val.null`. -/
@[simp] theorem Val.renameId_null (π : ℕ ≃ ℕ) : Val.null.renameId π = .null := rfl

/-- Renaming `Val.obj`. -/
@[simp] theorem Val.renameId_obj (π : ℕ ≃ ℕ) (o : ObjPtr) :
    (Val.obj o).renameId π = .obj (o.renameId π) := rfl

/-- Renaming `AVal.val`. -/
@[simp] theorem AVal.renameId_val (π : ℕ ≃ ℕ) (v : Val) :
    (AVal.val v).renameId π = .val (v.renameId π) := rfl

/-- Renaming `AVal.cls`. -/
@[simp] theorem AVal.renameId_cls (π : ℕ ≃ ℕ) (C : ClassName) :
    (AVal.cls C).renameId π = .cls C := rfl

/-- Renaming a variable `AExpr`. -/
@[simp] theorem AExpr.renameId_var (π : ℕ ≃ ℕ) (x : VarName) :
    (AExpr.var x).renameId π = .var x := rfl

/-- Renaming a literal `AExpr`. -/
@[simp] theorem AExpr.renameId_lit (π : ℕ ≃ ℕ) (ν : AVal) :
    (AExpr.lit ν).renameId π = .lit (ν.renameId π) := rfl

/-- Renaming a subobject `AExpr`. -/
@[simp] theorem AExpr.renameId_sub (π : ℕ ≃ ℕ) (e : AExpr) (C : ClassName) :
    (AExpr.sub e C).renameId π = .sub (e.renameId π) C := rfl

/-- Renaming `Asn.true`. -/
@[simp] theorem Asn.renameId_true (π : ℕ ≃ ℕ) : Asn.true.renameId π = .true := rfl

/-- Renaming `Asn.false`. -/
@[simp] theorem Asn.renameId_false (π : ℕ ≃ ℕ) : Asn.false.renameId π = .false := rfl

/-- Renaming `Asn.eq`. -/
@[simp] theorem Asn.renameId_eq (π : ℕ ≃ ℕ) (e₁ e₂ : AExpr) :
    (Asn.eq e₁ e₂).renameId π = .eq (e₁.renameId π) (e₂.renameId π) := rfl

/-- Renaming `Asn.and`. -/
@[simp] theorem Asn.renameId_and (π : ℕ ≃ ℕ) (P Q : Asn) :
    (Asn.and P Q).renameId π = .and (P.renameId π) (Q.renameId π) := rfl

/-- Renaming `Asn.or`. -/
@[simp] theorem Asn.renameId_or (π : ℕ ≃ ℕ) (P Q : Asn) :
    (Asn.or P Q).renameId π = .or (P.renameId π) (Q.renameId π) := rfl

/-- Renaming `Asn.sep`. -/
@[simp] theorem Asn.renameId_sep (π : ℕ ≃ ℕ) (P Q : Asn) :
    (Asn.sep P Q).renameId π = .sep (P.renameId π) (Q.renameId π) := rfl

/-- Renaming `Asn.exists_`. -/
@[simp] theorem Asn.renameId_exists (π : ℕ ≃ ℕ) (x : VarName) (P : Asn) :
    (Asn.exists_ x P).renameId π = .exists_ x (P.renameId π) := rfl

/-- Renaming `Asn.field`. -/
@[simp] theorem Asn.renameId_field (π : ℕ ≃ ℕ) (e₁ : AExpr) (f : FieldName) (e₂ : AExpr) :
    (Asn.field e₁ f e₂).renameId π = .field (e₁.renameId π) f (e₂.renameId π) := rfl

/-- Renaming `Asn.pred`. -/
@[simp] theorem Asn.renameId_pred (π : ℕ ≃ ℕ) (e : AExpr) (p : PredName)
    (idx : AExpr) (args : List AExpr) :
    (Asn.pred e p idx args).renameId π =
      .pred (e.renameId π) p (idx.renameId π) (args.map (AExpr.renameId π)) := rfl

/-- Renaming `Asn.cted`. -/
@[simp] theorem Asn.renameId_cted (π : ℕ ≃ ℕ) (e idx : AExpr) :
    (Asn.cted e idx).renameId π = .cted (e.renameId π) (idx.renameId π) := rfl

/-- Renaming `Asn.dyn`. -/
@[simp] theorem Asn.renameId_dyn (π : ℕ ≃ ℕ) (e idx : AExpr) :
    (Asn.dyn e idx).renameId π = .dyn (e.renameId π) (idx.renameId π) := rfl

/-- Renaming a value `Expr`. -/
@[simp] theorem Expr.renameId_val (π : ℕ ≃ ℕ) (v : Val) :
    (Expr.val v).renameId π = .val (v.renameId π) := by rw [Expr.renameId]

/-- Renaming a variable `Expr`. -/
@[simp] theorem Expr.renameId_var (π : ℕ ≃ ℕ) (x : VarName) :
    (Expr.var x).renameId π = .var x := by rw [Expr.renameId]

/-- Renaming a field-lookup `Expr`. -/
@[simp] theorem Expr.renameId_field (π : ℕ ≃ ℕ) (e : Expr) (f : FieldName) :
    (Expr.field e f).renameId π = .field (e.renameId π) f := by rw [Expr.renameId]

/-- Renaming an allocation `Expr`. -/
@[simp] theorem Expr.renameId_new (π : ℕ ≃ ℕ) (C : ClassName) (args : List Expr) :
    (Expr.new C args).renameId π = .new C (args.map (Expr.renameId π)) := by rw [Expr.renameId]

/-- Renaming an upcast `Expr`. -/
@[simp] theorem Expr.renameId_upcast (π : ℕ ≃ ℕ) (C : ClassName) (e : Expr) :
    (Expr.upcast C e).renameId π = .upcast C (e.renameId π) := by rw [Expr.renameId]

/-- Renaming `Cmd.letIn`. -/
@[simp] theorem Cmd.renameId_letIn (π : ℕ ≃ ℕ) (x : VarName) (e : Expr) (c : Cmd) :
    (Cmd.letIn x e c).renameId π = .letIn x (e.renameId π) (c.renameId π) := rfl

/-- Renaming `Cmd.delete`. -/
@[simp] theorem Cmd.renameId_delete (π : ℕ ≃ ℕ) (e : Expr) :
    (Cmd.delete e).renameId π = .delete (e.renameId π) := rfl

/-- Renaming `Cmd.update`. -/
@[simp] theorem Cmd.renameId_update (π : ℕ ≃ ℕ) (e₁ : Expr) (f : FieldName) (e₂ : Expr) :
    (Cmd.update e₁ f e₂).renameId π = .update (e₁.renameId π) f (e₂.renameId π) := rfl

/-- Renaming `Cmd.staticCall`. -/
@[simp] theorem Cmd.renameId_staticCall (π : ℕ ≃ ℕ) (e : Expr) (C : ClassName)
    (m : MethodName) (args : List Expr) :
    (Cmd.staticCall e C m args).renameId π =
      .staticCall (e.renameId π) C m (args.map (Expr.renameId π)) := rfl

/-- Renaming `Cmd.dynamicCall`. -/
@[simp] theorem Cmd.renameId_dynamicCall (π : ℕ ≃ ℕ) (e : Expr)
    (m : MethodName) (args : List Expr) :
    (Cmd.dynamicCall e m args).renameId π =
      .dynamicCall (e.renameId π) m (args.map (Expr.renameId π)) := rfl

/-- Renaming `Cmd.seq`. -/
@[simp] theorem Cmd.renameId_seq (π : ℕ ≃ ℕ) (c₁ c₂ : Cmd) :
    (Cmd.seq c₁ c₂).renameId π = .seq (c₁.renameId π) (c₂.renameId π) := rfl

/-- Renaming `Cmd.skip`. -/
@[simp] theorem Cmd.renameId_skip (π : ℕ ≃ ℕ) : Cmd.skip.renameId π = .skip := rfl

/-- Renaming `Resource.alloc`. -/
@[simp] theorem Resource.renameId_alloc (π : ℕ ≃ ℕ) (id : ℕ) :
    (Resource.alloc id).renameId π = .alloc (π id) := rfl

/-- Renaming `Resource.cted`. -/
@[simp] theorem Resource.renameId_cted (π : ℕ ≃ ℕ) (o : ObjPtr) (C : ClassName) :
    (Resource.cted o C).renameId π = .cted (o.renameId π) C := rfl

/-- Renaming `Resource.field`. -/
@[simp] theorem Resource.renameId_field (π : ℕ ≃ ℕ) (o : ObjPtr) (f : FieldName) (v : Val) :
    (Resource.field o f v).renameId π = .field (o.renameId π) f (v.renameId π) := rfl

/-- Renaming `Resource.dyn`. -/
@[simp] theorem Resource.renameId_dyn (π : ℕ ≃ ℕ) (o : ObjPtr) (C : ClassName) :
    (Resource.dyn o C).renameId π = .dyn (o.renameId π) C := rfl

/-- Characterization of `Heap.renameId` as `Multiset.map`. -/
theorem Heap.renameId_eq (π : ℕ ≃ ℕ) (h : Heap) :
    h.renameId π = h.map (Resource.renameId π) := rfl

/-- Allocation IDs of an allocation pointer. -/
@[simp] theorem ObjPtr.ids_alloc (id : ℕ) (C : ClassName) :
    (ObjPtr.alloc id C).ids = {id} := rfl

/-- Allocation IDs of a subobject pointer. -/
@[simp] theorem ObjPtr.ids_sub (o : ObjPtr) (C : ClassName) :
    (ObjPtr.sub o C).ids = o.ids := rfl

/-- Allocation IDs of `Val.null`. -/
@[simp] theorem Val.ids_null : Val.null.ids = ∅ := rfl

/-- Allocation IDs of `Val.obj`. -/
@[simp] theorem Val.ids_obj (o : ObjPtr) : (Val.obj o).ids = o.ids := rfl

/-- Allocation IDs of a value `Expr`. -/
@[simp] theorem Expr.ids_val (v : Val) : (Expr.val v).ids = v.ids := by rw [Expr.ids]

/-- Allocation IDs of a variable `Expr`. -/
@[simp] theorem Expr.ids_var (x : VarName) : (Expr.var x).ids = ∅ := by rw [Expr.ids]

/-- Allocation IDs of a field-lookup `Expr`. -/
@[simp] theorem Expr.ids_field (e : Expr) (f : FieldName) :
    (Expr.field e f).ids = e.ids := by rw [Expr.ids]

/-- Allocation IDs of an allocation `Expr`. -/
@[simp] theorem Expr.ids_new (C : ClassName) (args : List Expr) :
    (Expr.new C args).ids = args.foldr (fun a acc => a.ids ∪ acc) ∅ := by rw [Expr.ids]

/-- Allocation IDs of an upcast `Expr`. -/
@[simp] theorem Expr.ids_upcast (C : ClassName) (e : Expr) :
    (Expr.upcast C e).ids = e.ids := by rw [Expr.ids]

/-- Allocation IDs of `Cmd.letIn`. -/
@[simp] theorem Cmd.ids_letIn (x : VarName) (e : Expr) (c : Cmd) :
    (Cmd.letIn x e c).ids = e.ids ∪ c.ids := rfl

/-- Allocation IDs of `Cmd.delete`. -/
@[simp] theorem Cmd.ids_delete (e : Expr) : (Cmd.delete e).ids = e.ids := rfl

/-- Allocation IDs of `Cmd.update`. -/
@[simp] theorem Cmd.ids_update (e₁ : Expr) (f : FieldName) (e₂ : Expr) :
    (Cmd.update e₁ f e₂).ids = e₁.ids ∪ e₂.ids := rfl

/-- Allocation IDs of `Cmd.staticCall`. -/
@[simp] theorem Cmd.ids_staticCall (e : Expr) (C : ClassName) (m : MethodName)
    (args : List Expr) :
    (Cmd.staticCall e C m args).ids = e.ids ∪ args.foldr (fun a acc => a.ids ∪ acc) ∅ := rfl

/-- Allocation IDs of `Cmd.dynamicCall`. -/
@[simp] theorem Cmd.ids_dynamicCall (e : Expr) (m : MethodName) (args : List Expr) :
    (Cmd.dynamicCall e m args).ids = e.ids ∪ args.foldr (fun a acc => a.ids ∪ acc) ∅ := rfl

/-- Allocation IDs of `Cmd.seq`. -/
@[simp] theorem Cmd.ids_seq (c₁ c₂ : Cmd) : (Cmd.seq c₁ c₂).ids = c₁.ids ∪ c₂.ids := rfl

/-- Allocation IDs of `Cmd.skip`. -/
@[simp] theorem Cmd.ids_skip : Cmd.skip.ids = ∅ := rfl

/-- Allocation IDs of `Resource.alloc`. -/
@[simp] theorem Resource.ids_alloc (id : ℕ) : (Resource.alloc id).ids = {id} := rfl

/-- Allocation IDs of `Resource.cted`. -/
@[simp] theorem Resource.ids_cted (o : ObjPtr) (C : ClassName) :
    (Resource.cted o C).ids = o.ids := rfl

/-- Allocation IDs of `Resource.field`. -/
@[simp] theorem Resource.ids_field (o : ObjPtr) (f : FieldName) (v : Val) :
    (Resource.field o f v).ids = o.ids ∪ v.ids := rfl

/-- Allocation IDs of `Resource.dyn`. -/
@[simp] theorem Resource.ids_dyn (o : ObjPtr) (C : ClassName) :
    (Resource.dyn o C).ids = o.ids := rfl

/-- Characterization of `Heap.ids`. -/
theorem Heap.ids_eq (h : Heap) : h.ids = h.toFinset.biUnion Resource.ids := rfl

/-- Allocation IDs of `ExprCtx.hole`. -/
@[simp] theorem ExprCtx.ids_hole : ExprCtx.hole.ids = ∅ := rfl

/-- Allocation IDs of `ExprCtx.field`. -/
@[simp] theorem ExprCtx.ids_field (K : ExprCtx) (f : FieldName) :
    (ExprCtx.field K f).ids = K.ids := rfl

/-- Allocation IDs of `ExprCtx.new`. -/
@[simp] theorem ExprCtx.ids_new (C : ClassName) (vs : List Val) (K : ExprCtx) (es : List Expr) :
    (ExprCtx.new C vs K es).ids =
      vs.foldr (fun v acc => v.ids ∪ acc) ∅ ∪ K.ids ∪
        es.foldr (fun e acc => e.ids ∪ acc) ∅ := rfl

/-- Allocation IDs of `ExprCtx.upcast`. -/
@[simp] theorem ExprCtx.ids_upcast (C : ClassName) (K : ExprCtx) :
    (ExprCtx.upcast C K).ids = K.ids := rfl

/-- Characterization of `baseInitsIds`. -/
theorem baseInitsIds_eq (inits : List (ClassName × List Expr)) :
    baseInitsIds inits = inits.foldr (fun bi acc => bi.2.foldr (fun e a => e.ids ∪ a) ∅ ∪ acc) ∅ :=
  rfl

/-- Characterization of `ClassDecl.ids`. -/
theorem ClassDecl.ids_eq (cls : ClassDecl) :
    cls.ids =
      cls.preds.foldr (fun p acc => p.body.ids ∪ acc) ∅ ∪
      cls.ctor.req.ids ∪ cls.ctor.ens.ids ∪ cls.ctor.body.ids ∪
      baseInitsIds cls.ctor.baseInits ∪
      cls.dtor.req.ids ∪ cls.dtor.ens.ids ∪ cls.dtor.body.ids ∪
      cls.methods.foldr (fun m acc => m.ids ∪ acc) ∅ := rfl

end Papers.arxiv_2306_02073

end
