module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wannes Tas, Bart Jacobs, "Towards verifying
   unsafe Rust programs against Rust's pointer-aliasing restrictions", arXiv:2603.28326,
   https://arxiv.org/abs/2603.28326. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Defs

import Mathlib.Data.Set.Basic

/-!
# Syntax of the Mini-Language `λ_PA`

Formalizes Section 2 (Figure 1) of Tas and Jacobs, *Towards verifying unsafe Rust programs
against Rust's pointer-aliasing restrictions* (`arXiv:2603.28326`): pointer provenances
partitioned into owning, mutable-reference, and shared-reference tags, pointers pairing a
provenance with a natural-number memory address, values, pure expressions, expressions of
`λ_PA`, and capture-avoiding value substitution.

## Main definitions

- `Provenance`: disjoint provenance tags (`owning`, `mutRef`, `sharedRef`) with unique identifiers.
- `Pointer`: memory pointer `{ prov : Provenance, address : ℕ }`, partitioned into
  `owningPointers`, `mutRefs`, and `sharedRefs`.
- `Value`, `PureExpr`, `Expr`: the abstract syntax of `λ_PA` (Figure 1).
- `Expr.seq`: sequencing sugar `e₁; e₂ := let "_" := e₁ in e₂`.
- `PureExpr.subst`, `Expr.subst`: capture-avoiding substitution `e[v/x]`.

## Main results

- `pointer_partition`: every pointer belongs to `owningPointers ∪ mutRefs ∪ sharedRefs`.
- `owning_mutRef_disjoint`, `owning_sharedRef_disjoint`, `mutRef_sharedRef_disjoint`:
  the three pointer provenance classes are pairwise disjoint.
-/

public section

namespace Papers.arxiv_2603_28326

/-- Pointer provenance tag partitioned into `OwningProv`, `MutRefProv`, and `SharedRefProv`
(Section 2, Figure 1 of `arXiv:2603.28326`), each carrying a unique numeric identifier. -/
inductive Provenance : Type
  | owning (id : ℕ)
  | mutRef (id : ℕ)
  | sharedRef (id : ℕ)
  deriving DecidableEq, Repr

/-- Extracts the numeric allocation/borrow identifier from a provenance tag. -/
def Provenance.id : Provenance → ℕ
  | .owning n => n
  | .mutRef n => n
  | .sharedRef n => n

@[simp]
theorem Provenance.id_owning (n : ℕ) : (Provenance.owning n).id = n := by rfl

@[simp]
theorem Provenance.id_mutRef (n : ℕ) : (Provenance.mutRef n).id = n := by rfl

@[simp]
theorem Provenance.id_sharedRef (n : ℕ) : (Provenance.sharedRef n).id = n := by rfl

/-- Membership in `OwningProv`. -/
def Provenance.isOwning : Provenance → Prop
  | .owning _ => True
  | .mutRef _ => False
  | .sharedRef _ => False

/-- Membership in `MutRefProv`. -/
def Provenance.isMutRef : Provenance → Prop
  | .owning _ => False
  | .mutRef _ => True
  | .sharedRef _ => False

/-- Membership in `SharedRefProv`. -/
def Provenance.isSharedRef : Provenance → Prop
  | .owning _ => False
  | .mutRef _ => False
  | .sharedRef _ => True

@[simp]
theorem Provenance.isOwning_owning (n : ℕ) : (Provenance.owning n).isOwning := by
  trivial

@[simp]
theorem Provenance.not_isOwning_mutRef (n : ℕ) : ¬ (Provenance.mutRef n).isOwning := by
  exact fun h ↦ h

@[simp]
theorem Provenance.not_isOwning_sharedRef (n : ℕ) : ¬ (Provenance.sharedRef n).isOwning := by
  exact fun h ↦ h

@[simp]
theorem Provenance.not_isMutRef_owning (n : ℕ) : ¬ (Provenance.owning n).isMutRef := by
  exact fun h ↦ h

@[simp]
theorem Provenance.isMutRef_mutRef (n : ℕ) : (Provenance.mutRef n).isMutRef := by
  trivial

@[simp]
theorem Provenance.not_isMutRef_sharedRef (n : ℕ) : ¬ (Provenance.sharedRef n).isMutRef := by
  exact fun h ↦ h

@[simp]
theorem Provenance.not_isSharedRef_owning (n : ℕ) : ¬ (Provenance.owning n).isSharedRef := by
  exact fun h ↦ h

@[simp]
theorem Provenance.not_isSharedRef_mutRef (n : ℕ) : ¬ (Provenance.mutRef n).isSharedRef := by
  exact fun h ↦ h

@[simp]
theorem Provenance.isSharedRef_sharedRef (n : ℕ) : (Provenance.sharedRef n).isSharedRef := by
  trivial

/-- Decidable instance for `Provenance.isOwning`. -/
instance Provenance.instDecidableIsOwning (pr : Provenance) : Decidable pr.isOwning :=
  match pr with
  | .owning n => isTrue (Provenance.isOwning_owning n)
  | .mutRef n => isFalse (Provenance.not_isOwning_mutRef n)
  | .sharedRef n => isFalse (Provenance.not_isOwning_sharedRef n)

/-- Decidable instance for `Provenance.isMutRef`. -/
instance Provenance.instDecidableIsMutRef (pr : Provenance) : Decidable pr.isMutRef :=
  match pr with
  | .owning n => isFalse (Provenance.not_isMutRef_owning n)
  | .mutRef n => isTrue (Provenance.isMutRef_mutRef n)
  | .sharedRef n => isFalse (Provenance.not_isMutRef_sharedRef n)

/-- Decidable instance for `Provenance.isSharedRef`. -/
instance Provenance.instDecidableIsSharedRef (pr : Provenance) : Decidable pr.isSharedRef :=
  match pr with
  | .owning n => isFalse (Provenance.not_isSharedRef_owning n)
  | .mutRef n => isFalse (Provenance.not_isSharedRef_mutRef n)
  | .sharedRef n => isTrue (Provenance.isSharedRef_sharedRef n)

/-- A `λ_PA` pointer pairing a provenance tag with a memory address (Figure 1). -/
@[ext]
structure Pointer : Type where
  /-- Provenance tag tracking ownership or borrow origin. -/
  prov : Provenance
  /-- Underlying memory address. -/
  address : ℕ
  deriving DecidableEq, Repr

/-- Predicate stating that `p` belongs to `OwningPointers`. -/
def Pointer.isOwning (p : Pointer) : Prop := p.prov.isOwning

/-- Predicate stating that `p` belongs to `MutRefs`. -/
def Pointer.isMutRef (p : Pointer) : Prop := p.prov.isMutRef

/-- Predicate stating that `p` belongs to `SharedRefs`. -/
def Pointer.isSharedRef (p : Pointer) : Prop := p.prov.isSharedRef

@[simp]
theorem Pointer.isOwning_mk (pr : Provenance) (a : ℕ) :
    (Pointer.mk pr a).isOwning ↔ pr.isOwning := by rfl

@[simp]
theorem Pointer.isMutRef_mk (pr : Provenance) (a : ℕ) :
    (Pointer.mk pr a).isMutRef ↔ pr.isMutRef := by rfl

@[simp]
theorem Pointer.isSharedRef_mk (pr : Provenance) (a : ℕ) :
    (Pointer.mk pr a).isSharedRef ↔ pr.isSharedRef := by rfl

/-- An owning pointer is never a mutable reference. -/
theorem Pointer.not_isMutRef_of_isOwning {p : Pointer} (h : p.isOwning) : ¬ p.isMutRef := by
  cases hp : p.prov with
  | owning _ => simp [Pointer.isMutRef, hp]
  | mutRef _ => simp [Pointer.isOwning, hp] at h
  | sharedRef _ => simp [Pointer.isOwning, hp] at h

/-- An owning pointer is never a shared reference. -/
theorem Pointer.not_isSharedRef_of_isOwning {p : Pointer} (h : p.isOwning) : ¬ p.isSharedRef := by
  cases hp : p.prov with
  | owning _ => simp [Pointer.isSharedRef, hp]
  | mutRef _ => simp [Pointer.isOwning, hp] at h
  | sharedRef _ => simp [Pointer.isOwning, hp] at h

/-- A mutable reference is never a shared reference. -/
theorem Pointer.not_isSharedRef_of_isMutRef {p : Pointer} (h : p.isMutRef) : ¬ p.isSharedRef := by
  cases hp : p.prov with
  | owning _ => simp [Pointer.isMutRef, hp] at h
  | mutRef _ => simp [Pointer.isSharedRef, hp]
  | sharedRef _ => simp [Pointer.isMutRef, hp] at h

/-- An owning pointer and a mutable reference are always distinct pointers. -/
theorem Pointer.ne_of_isOwning_isMutRef {p q : Pointer}
    (hp : p.isOwning) (hq : q.isMutRef) : p ≠ q := by
  intro heq
  subst heq
  exact Pointer.not_isMutRef_of_isOwning hp hq

/-- An owning pointer and a shared reference are always distinct pointers. -/
theorem Pointer.ne_of_isOwning_isSharedRef {p q : Pointer}
    (hp : p.isOwning) (hq : q.isSharedRef) : p ≠ q := by
  intro heq
  subst heq
  exact Pointer.not_isSharedRef_of_isOwning hp hq

/-- The set `OwningPointers ≜ { p | p.prov ∈ OwningProv }` (Figure 1). -/
def owningPointers : Set Pointer := {p | p.isOwning}

/-- The set `MutRefs ≜ { p | p.prov ∈ MutRefProv }` (Figure 1). -/
def mutRefs : Set Pointer := {p | p.isMutRef}

/-- The set `SharedRefs ≜ { p | p.prov ∈ SharedRefProv }` (Figure 1). -/
def sharedRefs : Set Pointer := {p | p.isSharedRef}

/-- Membership characterization for `owningPointers`. -/
theorem mem_owningPointers_iff (p : Pointer) : p ∈ owningPointers ↔ p.isOwning := by rfl

/-- Membership characterization for `mutRefs`. -/
theorem mem_mutRefs_iff (p : Pointer) : p ∈ mutRefs ↔ p.isMutRef := by rfl

/-- Membership characterization for `sharedRefs`. -/
theorem mem_sharedRefs_iff (p : Pointer) : p ∈ sharedRefs ↔ p.isSharedRef := by rfl

/-- Every pointer belongs to one of `owningPointers`, `mutRefs`, or `sharedRefs`. -/
theorem pointer_partition (p : Pointer) :
    p ∈ owningPointers ∨ p ∈ mutRefs ∨ p ∈ sharedRefs := by
  cases hp : p.prov with
  | owning _ => exact Or.inl (by simp [owningPointers, Pointer.isOwning, hp])
  | mutRef _ => exact Or.inr (Or.inl (by simp [mutRefs, Pointer.isMutRef, hp]))
  | sharedRef _ => exact Or.inr (Or.inr (by simp [sharedRefs, Pointer.isSharedRef, hp]))

/-- `owningPointers` and `mutRefs` are disjoint. -/
theorem owning_mutRef_disjoint : owningPointers ∩ mutRefs = ∅ := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨ho, hm⟩
  exact Pointer.not_isMutRef_of_isOwning ho hm

/-- `owningPointers` and `sharedRefs` are disjoint. -/
theorem owning_sharedRef_disjoint : owningPointers ∩ sharedRefs = ∅ := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨ho, hs⟩
  exact Pointer.not_isSharedRef_of_isOwning ho hs

/-- `mutRefs` and `sharedRefs` are disjoint. -/
theorem mutRef_sharedRef_disjoint : mutRefs ∩ sharedRefs = ∅ := by
  ext p
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hm, hs⟩
  exact Pointer.not_isSharedRef_of_isMutRef hm hs

/-- Values of `λ_PA`: pointers `p` and integers `z ∈ ℤ` (Figure 1). -/
inductive Value : Type
  | ptr (p : Pointer)
  | int (z : Int)
  deriving DecidableEq, Repr

/-- Program variables of `λ_PA`. -/
abbrev Var : Type := String

/-- Pure expressions `ε ::= v | x` of `λ_PA` (Figure 1). -/
inductive PureExpr : Type
  | val (v : Value)
  | var (x : Var)
  deriving DecidableEq, Repr

/-- Expressions `e` of `λ_PA` (Figure 1 of `arXiv:2603.28326`). -/
inductive Expr : Type
  | pure (ε : PureExpr)
  | new (ε : PureExpr)
  | free (ε : PureExpr)
  | shrBorrow (ε : PureExpr)
  | mutBorrow (ε : PureExpr)
  | deref (ε : PureExpr)
  | write (dst : PureExpr) (rhs : PureExpr)
  | letIn (x : Var) (e₁ : Expr) (e₂ : Expr)
  deriving DecidableEq, Repr

/-- Syntactic sugar for sequencing `e₁; e₂ ≜ let "_" := e₁ in e₂` (Section 2, Figure 1). -/
abbrev Expr.seq (e₁ e₂ : Expr) : Expr := .letIn "_" e₁ e₂

/-- Value substitution `ε[v/x]` on pure expressions. -/
def PureExpr.subst (x : Var) (v : Value) : PureExpr → PureExpr
  | .val w => .val w
  | .var y => if y = x then .val v else .var y

@[simp]
theorem PureExpr.subst_val (x : Var) (v w : Value) :
    (PureExpr.val w).subst x v = .val w := by rfl

@[simp]
theorem PureExpr.subst_var_self (x : Var) (v : Value) :
    (PureExpr.var x).subst x v = .val v := by
  simp [PureExpr.subst]

@[simp]
theorem PureExpr.subst_var_ne {x y : Var} (h : y ≠ x) (v : Value) :
    (PureExpr.var y).subst x v = .var y := by
  simp [PureExpr.subst, h]

/-- Capture-avoiding value substitution `e[v/x]` on `λ_PA` expressions. -/
def Expr.subst (x : Var) (v : Value) : Expr → Expr
  | .pure ε => .pure (ε.subst x v)
  | .new ε => .new (ε.subst x v)
  | .free ε => .free (ε.subst x v)
  | .shrBorrow ε => .shrBorrow (ε.subst x v)
  | .mutBorrow ε => .mutBorrow (ε.subst x v)
  | .deref ε => .deref (ε.subst x v)
  | .write dst rhs => .write (dst.subst x v) (rhs.subst x v)
  | .letIn y e₁ e₂ =>
      .letIn y (e₁.subst x v) (if y = x then e₂ else e₂.subst x v)

@[simp]
theorem Expr.subst_pure (x : Var) (v : Value) (ε : PureExpr) :
    (Expr.pure ε).subst x v = .pure (ε.subst x v) := by rfl

@[simp]
theorem Expr.subst_new (x : Var) (v : Value) (ε : PureExpr) :
    (Expr.new ε).subst x v = .new (ε.subst x v) := by rfl

@[simp]
theorem Expr.subst_free (x : Var) (v : Value) (ε : PureExpr) :
    (Expr.free ε).subst x v = .free (ε.subst x v) := by rfl

@[simp]
theorem Expr.subst_shrBorrow (x : Var) (v : Value) (ε : PureExpr) :
    (Expr.shrBorrow ε).subst x v = .shrBorrow (ε.subst x v) := by rfl

@[simp]
theorem Expr.subst_mutBorrow (x : Var) (v : Value) (ε : PureExpr) :
    (Expr.mutBorrow ε).subst x v = .mutBorrow (ε.subst x v) := by rfl

@[simp]
theorem Expr.subst_deref (x : Var) (v : Value) (ε : PureExpr) :
    (Expr.deref ε).subst x v = .deref (ε.subst x v) := by rfl

@[simp]
theorem Expr.subst_write (x : Var) (v : Value) (dst rhs : PureExpr) :
    (Expr.write dst rhs).subst x v = .write (dst.subst x v) (rhs.subst x v) := by rfl

@[simp]
theorem Expr.subst_letIn_self (x : Var) (v : Value) (e₁ e₂ : Expr) :
    (Expr.letIn x e₁ e₂).subst x v = .letIn x (e₁.subst x v) e₂ := by
  simp [Expr.subst]

@[simp]
theorem Expr.subst_letIn_ne {x y : Var} (h : y ≠ x) (v : Value) (e₁ e₂ : Expr) :
    (Expr.letIn y e₁ e₂).subst x v = .letIn y (e₁.subst x v) (e₂.subst x v) := by
  simp [Expr.subst, h]

@[simp]
theorem Expr.subst_seq {x : Var} (h : x ≠ "_") (v : Value) (e₁ e₂ : Expr) :
    (Expr.seq e₁ e₂).subst x v = Expr.seq (e₁.subst x v) (e₂.subst x v) := by
  simp [Expr.seq, Ne.symm h]

/-- Substitution for the discarded binder `"_"` in `Expr.seq` only recurses into `e₁`. -/
theorem Expr.subst_seq_discard (v : Value) (e₁ e₂ : Expr) :
    (Expr.seq e₁ e₂).subst "_" v = Expr.seq (e₁.subst "_" v) e₂ := by
  simp [Expr.seq]

end Papers.arxiv_2603_28326

end
