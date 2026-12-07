module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui Li, Francesco Belardinelli, "A
   Sahlqvist-style Correspondence Theorem for Linear-time Temporal Logic", arXiv:2206.05973,
   https://arxiv.org/abs/2206.05973. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.OmegaSequence.Defs
public import CslibFrontier.Logics.SecondOrder.Existential
public import Mathlib.ModelTheory.Semantics

import Cslib.Foundations.Data.OmegaSequence.Init

/-!
# Linear-Time Temporal Logic, Auxiliary Logic LTL', and Translation

This module formalizes Section 2.1 and Section 2.2 of Rui Li and Francesco Belardinelli,
*A Sahlqvist-style Correspondence Theorem for Linear-time Temporal Logic* (`arXiv:2206.05973`):

* Transition systems `T = (S, →)`, infinite paths `Path T` backed by `Cslib.ωSequence`, and the
  path relations `≤`, `<`, and successor `S` (`main.tex:230–244`).
* The first-order path language `pathLang` (with unary successor function `S` and binary relations
  `≤`, `<`) and its relational expansion `modelLang Atom` with unary predicates for atoms.
* The syntax and satisfaction semantics of `LTL` (`main.tex:204`, `main.tex:286–294`) and of the
  auxiliary logic `LTL'` (`main.tex:212`, `main.tex:247–269`), with path-based assignments
  `h : Atom → Set (Path T)` matching Definition Assignment (`main.tex:274–283`).
* The translation `τ` from `LTL` to `LTL'` (`main.tex:298–316`) and the proof that `φ` and `τ(φ)`
  are semantically equivalent (, `main.tex:326–343`).
-/

public section

namespace Papers.arxiv_2206_05973

universe u v

open FirstOrder Language

/-! ### Transition Systems and Infinite Paths -/

/-- A transition system `T = (S, →)` consists of a type of states and a binary transition relation
(`main.tex:230`). -/
@[ext]
structure TransitionSystem (State : Type v) where
  /-- The binary transition relation `s → s'` on states. -/
  step : State → State → Prop

/-- A transition system is serial when every state has at least one outgoing transition
(`main.tex:230`). -/
def TransitionSystem.IsSerial {State : Type v} (T : TransitionSystem State) : Prop :=
  ∀ s : State, ∃ s' : State, T.step s s'

/-- Characterization of `TransitionSystem.IsSerial`. -/
theorem TransitionSystem.isSerial_iff {State : Type v} (T : TransitionSystem State) :
    T.IsSerial ↔ ∀ s : State, ∃ s' : State, T.step s s' := by rfl

/-- An infinite path in a transition system `T`, backed by `Cslib.ωSequence` (`main.tex:232`). -/
@[ext]
structure Path {State : Type v} (T : TransitionSystem State) where
  /-- The underlying infinite sequence of states `s₀, s₁, s₂, …`. -/
  toSeq : Cslib.ωSequence State
  /-- Consecutive states along the path are linked by a transition in `T`. -/
  step_mem : ∀ i : ℕ, T.step (toSeq i) (toSeq (i + 1))

namespace Path

variable {State : Type v} {T : TransitionSystem State}

instance : FunLike (Path T) ℕ State where
  coe w := w.toSeq
  coe_injective w₁ w₂ h := by
    cases w₁ with | mk s₁ hs₁ =>
    cases w₂ with | mk s₂ hs₂ =>
    have hs : s₁ = s₂ := DFunLike.coe_injective h
    subst hs
    rfl

@[simp]
theorem coe_toSeq (w : Path T) (i : ℕ) : w.toSeq i = w i := by rfl

/-- The suffix path obtained by dropping the first `k` states of `w`. -/
def drop (k : ℕ) (w : Path T) : Path T where
  toSeq := w.toSeq.drop k
  step_mem i := by
    change T.step (w.toSeq (i + k)) (w.toSeq (i + 1 + k))
    have hidx : i + 1 + k = (i + k) + 1 := by omega
    rw [hidx]
    exact w.step_mem (i + k)

@[simp]
theorem drop_apply (k : ℕ) (w : Path T) (i : ℕ) : w.drop k i = w (i + k) := by rfl

@[simp]
theorem drop_zero (w : Path T) : w.drop 0 = w := by
  apply DFunLike.ext
  intro i
  simp [drop_apply]

@[simp]
theorem drop_drop (k m : ℕ) (w : Path T) : (w.drop k).drop m = w.drop (k + m) := by
  apply DFunLike.ext
  intro i
  simp only [drop_apply]
  congr 1
  omega

/-- The successor path `S(w)` obtained by dropping the head state (`main.tex:240`). -/
def tail (w : Path T) : Path T where
  toSeq := w.toSeq.tail
  step_mem i := w.step_mem (i + 1)

@[simp]
theorem tail_apply (w : Path T) (i : ℕ) : w.tail i = w (i + 1) := by rfl

theorem tail_eq_drop_one (w : Path T) : w.tail = w.drop 1 := by
  ext i
  rfl

/-- The subpath relation `w ≤ v` on paths (`main.tex:236–238`): `v` is a suffix `w.drop k`
of `w`. -/
def Le (w v : Path T) : Prop :=
  ∃ k : ℕ, v = w.drop k

/-- Characterization of the subpath relation `Path.Le`. -/
theorem le_iff (w v : Path T) : w.Le v ↔ ∃ k : ℕ, v = w.drop k := by rfl

theorem le_refl (w : Path T) : w.Le w :=
  ⟨0, (drop_zero w).symm⟩

theorem le_trans {w u v : Path T} (h₁ : w.Le u) (h₂ : u.Le v) : w.Le v := by
  rcases h₁ with ⟨k, rfl⟩
  rcases h₂ with ⟨m, rfl⟩
  exact ⟨k + m, drop_drop k m w⟩

theorem le_drop (k : ℕ) (w : Path T) : w.Le (w.drop k) :=
  ⟨k, rfl⟩

theorem le_tail (w : Path T) : w.Le w.tail :=
  ⟨1, tail_eq_drop_one w⟩

/-- The strict subpath relation `w < v` (`main.tex:238`): `w ≤ v` and `w ≠ v`. -/
def Lt (w v : Path T) : Prop :=
  w.Le v ∧ w ≠ v

/-- Characterization of the strict subpath relation `Path.Lt`. -/
theorem lt_iff (w v : Path T) : w.Lt v ↔ w.Le v ∧ w ≠ v := by rfl

theorem lt_irrefl (w : Path T) : ¬ w.Lt w :=
  fun h => h.2 rfl

theorem lt_ne {w v : Path T} (h : w.Lt v) : w ≠ v :=
  h.2

theorem le_of_lt {w v : Path T} (h : w.Lt v) : w.Le v :=
  h.1

end Path

/-! ### First-Order Language of Path Frames and Model Expansion -/

/-- Function symbols of the path-frame language: the unary successor operator `S`. -/
inductive PathFunc : ℕ → Type
  | succ : PathFunc 1
  deriving DecidableEq

/-- Relation symbols of the path-frame language: the binary relations `≤` and `<`. -/
inductive PathRel : ℕ → Type
  | le : PathRel 2
  | lt : PathRel 2
  deriving DecidableEq

/-- The first-order language `{S, ≤, <}` of transition-system path frames (`main.tex:236–240`). -/
@[expose]
def pathLang : Language.{0, 0} where
  Functions := PathFunc
  Relations := PathRel

/-- The unary successor function symbol `S` of `pathLang`. -/
@[expose]
def pathSuccFunc : pathLang.Functions 1 := PathFunc.succ

/-- The binary subpath relation symbol `≤` of `pathLang`. -/
@[expose]
def pathLeRel : pathLang.Relations 2 := PathRel.le

/-- The binary strict-subpath relation symbol `<` of `pathLang`. -/
@[expose]
def pathLtRel : pathLang.Relations 2 := PathRel.lt

/-- Canonical `pathLang`-structure on the set of infinite paths `Path T` of a transition system. -/
instance instPathLangStructure {State : Type v} (T : TransitionSystem State) :
    pathLang.Structure (Path T) where
  funMap
    | .succ, xs => (xs 0).tail
  RelMap
    | .le, xs => (xs 0).Le (xs 1)
    | .lt, xs => (xs 0).Lt (xs 1)

@[simp]
theorem pathLang_funMap_succ {State : Type v} {T : TransitionSystem State}
    (xs : Fin 1 → Path T) :
    Structure.funMap (L := pathLang) pathSuccFunc xs = (xs 0).tail := by
  rfl

@[simp]
theorem pathLang_relMap_le {State : Type v} {T : TransitionSystem State}
    (xs : Fin 2 → Path T) :
    Structure.RelMap (L := pathLang) pathLeRel xs ↔
      (xs 0).Le (xs 1) := by
  rfl

@[simp]
theorem pathLang_relMap_lt {State : Type v} {T : TransitionSystem State}
    (xs : Fin 2 → Path T) :
    Structure.RelMap (L := pathLang) pathLtRel xs ↔
      (xs 0).Lt (xs 1) := by
  rfl

/-- The pure unary-predicate language for propositional atoms `Atom`. -/
@[expose]
def atomLang (Atom : Type u) : Language.{0, u} where
  Functions _ := PEmpty
  Relations
    | 1 => Atom
    | _ => PEmpty

/-- The unary relation symbol of `atomLang Atom` corresponding to an atom `q`. -/
@[expose]
def atomRel {Atom : Type u} (q : Atom) : (atomLang Atom).Relations 1 := q

/-- The expanded first-order language `pathLang + atomLang Atom` used for the standard translation
(`main.tex:351–367`). -/
abbrev modelLang (Atom : Type u) : Language.{0, u} :=
  pathLang.sum (atomLang Atom)

/-- The unary relation symbol of `modelLang Atom` corresponding to an atom `q`. -/
@[expose]
def modelAtomRel {Atom : Type u} (q : Atom) : (modelLang Atom).Relations 1 :=
  Sum.inr (atomRel q)

/-- Structure interpreting `atomLang Atom` via a path assignment `h : Atom → Set (Path T)`. -/
@[expose, instance_reducible]
def atomLangStructure {State : Type v} {T : TransitionSystem State} {Atom : Type u}
    (h : Atom → Set (Path T)) : (atomLang Atom).Structure (Path T) where
  funMap f := PEmpty.elim f
  RelMap {n} r xs :=
    match n, r with
    | 1, q => xs 0 ∈ h q
    | 0, r => PEmpty.elim r
    | _ + 2, r => PEmpty.elim r

/-- Structure interpreting `modelLang Atom` on `(Path T)` given an assignment `h`. -/
@[expose, instance_reducible]
def modelLangStructure {State : Type v} {T : TransitionSystem State} {Atom : Type u}
    (h : Atom → Set (Path T)) : (modelLang Atom).Structure (Path T) :=
  let _ : (atomLang Atom).Structure (Path T) := atomLangStructure h
  inferInstance

@[simp]
theorem modelLang_relMap_atom {State : Type v} {T : TransitionSystem State} {Atom : Type u}
    (h : Atom → Set (Path T)) (q : Atom) (xs : Fin 1 → Path T) :
    (modelLangStructure h).RelMap (modelAtomRel q) xs ↔ xs 0 ∈ h q := by
  rfl

/-- Language isomorphism identifying `atomLang Atom` (for `Atom : Type`) with `Cslib`'s unary
second-order relation-variable language `Cslib.Logic.ESO.varLanguage (fun _ : Atom ↦ 1)`. -/
@[expose]
def atomLangEquivESO (Atom : Type) :
    atomLang Atom ≃ᴸ Cslib.Logic.ESO.varLanguage (fun _ : Atom ↦ 1) where
  toLHom :=
    { onFunction := fun _ f => PEmpty.elim f
      onRelation := fun n r =>
        match n, r with
        | 1, q => ⟨q, rfl⟩
        | 0, r => PEmpty.elim r
        | _ + 2, r => PEmpty.elim r }
  invLHom :=
    { onFunction := fun _ f => Empty.elim f
      onRelation := fun n r =>
        match n, r with
        | 1, ⟨q, _⟩ => q
        | 0, ⟨_, h⟩ => nomatch h
        | _ + 2, ⟨_, h⟩ => nomatch h }
  left_inv := by
    ext n f
    · exact PEmpty.elim f
    · match n, f with
      | 1, _ => rfl
      | 0, f => exact PEmpty.elim f
      | _ + 2, f => exact PEmpty.elim f
  right_inv := by
    ext n f
    · exact Empty.elim f
    · match n, f with
      | 1, ⟨_, _⟩ => rfl
      | 0, ⟨_, h⟩ => exact nomatch h
      | _ + 2, ⟨_, h⟩ => exact nomatch h

/-- Language isomorphism identifying `modelLang Atom` with
`pathLang.sum (Cslib.Logic.ESO.varLanguage (fun _ : Atom ↦ 1))`. -/
@[expose]
def modelLangEquivESO (Atom : Type) :
    modelLang Atom ≃ᴸ pathLang.sum (Cslib.Logic.ESO.varLanguage (fun _ : Atom ↦ 1)) where
  toLHom := LHom.sumMap (LHom.id pathLang) (atomLangEquivESO Atom).toLHom
  invLHom := LHom.sumMap (LHom.id pathLang) (atomLangEquivESO Atom).invLHom
  left_inv := by
    ext n f
    · cases f with
      | inl _ => rfl
      | inr f => exact PEmpty.elim f
    · cases f with
      | inl _ => rfl
      | inr r =>
          match n, r with
          | 1, _ => rfl
          | 0, r => exact PEmpty.elim r
          | _ + 2, r => exact PEmpty.elim r
  right_inv := by
    ext n f
    · cases f with
      | inl _ => rfl
      | inr f => exact Empty.elim f
    · cases f with
      | inl _ => rfl
      | inr r =>
          match n, r with
          | 1, ⟨_, _⟩ => rfl
          | 0, ⟨_, h⟩ => exact nomatch h
          | _ + 2, ⟨_, h⟩ => exact nomatch h

/-! ### Path Terms and Variable Manipulation -/

namespace PathTerm

/-- Apply the successor function symbol `S` to a `pathLang` term. -/
@[expose]
def succ {α : Type*} (t : pathLang.Term α) : pathLang.Term α :=
  Functions.apply₁ (L := pathLang) pathSuccFunc t

/-- Lift a variable map `f : Fin n → Fin n'` under one newly bound path variable. -/
@[expose]
def liftFin {n n' : ℕ} (f : Fin n → Fin n') : Fin (n + 1) → Fin (n' + 1) :=
  Fin.snoc (Fin.castSucc ∘ f) (Fin.last n')

/-- Weaken a path term from `Fin n` to `Fin (n + 1)` by shifting over one fresh bound variable. -/
@[expose]
def weaken {n : ℕ} (t : pathLang.Term (Fin n)) : pathLang.Term (Fin (n + 1)) :=
  t.relabel Fin.castSucc

/-- Embed a `pathLang.Term (Fin n)` into `pathLang.Term (Empty ⊕ Fin n)`. -/
@[expose]
def toFO {n : ℕ} (t : pathLang.Term (Fin n)) : pathLang.Term (Empty ⊕ Fin n) :=
  t.relabel Sum.inr

/-- Embed a `pathLang.Term (Fin n)` into `(modelLang Atom).Term (Empty ⊕ Fin n)`. -/
@[expose]
def toModel {Atom : Type u} {n : ℕ} (t : pathLang.Term (Fin n)) :
    (modelLang Atom).Term (Empty ⊕ Fin n) :=
  LHom.sumInl.onTerm (toFO t)

@[simp]
theorem realize_succ {State : Type v} {T : TransitionSystem State} {α : Type*}
    (t : pathLang.Term α) (xs : α → Path T) :
    (succ t).realize xs = (t.realize xs).tail := by
  simp [succ, Functions.apply₁]

@[simp]
theorem liftFin_castSucc {n n' : ℕ} (f : Fin n → Fin n') (i : Fin n) :
    liftFin f i.castSucc = (f i).castSucc := by
  simp [liftFin]

@[simp]
theorem liftFin_last {n n' : ℕ} (f : Fin n → Fin n') :
    liftFin f (Fin.last n) = Fin.last n' := by
  simp [liftFin]

@[simp]
theorem liftFin_id (n : ℕ) : liftFin (id : Fin n → Fin n) = id := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem liftFin_comp {n₁ n₂ n₃ : ℕ} (g : Fin n₂ → Fin n₃) (f : Fin n₁ → Fin n₂) :
    liftFin (g ∘ f) = liftFin g ∘ liftFin f := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

theorem snoc_comp_liftFin {α : Type*} {n n' : ℕ} (xs : Fin n' → α) (a : α)
    (f : Fin n → Fin n') :
    Fin.snoc xs a ∘ liftFin f = Fin.snoc (xs ∘ f) a := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp

@[simp]
theorem realize_weaken {State : Type v} {T : TransitionSystem State} {n : ℕ}
    (t : pathLang.Term (Fin n)) (xs : Fin n → Path T) (a : Path T) :
    (weaken t).realize (Fin.snoc xs a) = t.realize xs := by
  rw [weaken, Term.realize_relabel]
  congr 1
  funext i
  simp

@[simp]
theorem realize_toFO {State : Type v} {T : TransitionSystem State} {n : ℕ}
    (t : pathLang.Term (Fin n)) (xs : Fin n → Path T) :
    (toFO t).realize (Sum.elim Empty.elim xs) = t.realize xs := by
  rw [toFO, Term.realize_relabel]
  rfl

@[simp]
theorem realize_toModel {State : Type v} {T : TransitionSystem State} {Atom : Type u}
    (h : Atom → Set (Path T)) {n : ℕ}
    (t : pathLang.Term (Fin n)) (xs : Fin n → Path T) :
    let _ := modelLangStructure h
    (toModel (Atom := Atom) t).realize (Sum.elim Empty.elim xs) = t.realize xs := by
  let _ : (atomLang Atom).Structure (Path T) := atomLangStructure h
  change (LHom.sumInl.onTerm (toFO t)).realize (Sum.elim Empty.elim xs) = t.realize xs
  rw [LHom.realize_onTerm]
  exact realize_toFO t xs

/-- Atomic first-order formula `t₁ ≤ t₂` in `pathLang`. -/
@[expose]
def leFO {n : ℕ} (t₁ t₂ : pathLang.Term (Empty ⊕ Fin n)) : pathLang.BoundedFormula Empty n :=
  Relations.boundedFormula₂ (L := pathLang) pathLeRel t₁ t₂

/-- Atomic first-order formula `t₁ < t₂` in `pathLang`. -/
@[expose]
def ltFO {n : ℕ} (t₁ t₂ : pathLang.Term (Empty ⊕ Fin n)) : pathLang.BoundedFormula Empty n :=
  Relations.boundedFormula₂ (L := pathLang) pathLtRel t₁ t₂

@[simp]
theorem realize_leFO {State : Type v} {T : TransitionSystem State} {n : ℕ}
    (t₁ t₂ : pathLang.Term (Empty ⊕ Fin n)) (xs : Fin n → Path T) :
    (leFO t₁ t₂).Realize Empty.elim xs ↔
      (t₁.realize (Sum.elim Empty.elim xs)).Le (t₂.realize (Sum.elim Empty.elim xs)) := by
  rw [leFO, BoundedFormula.realize_rel₂, pathLang_relMap_le]
  rfl

@[simp]
theorem realize_ltFO {State : Type v} {T : TransitionSystem State} {n : ℕ}
    (t₁ t₂ : pathLang.Term (Empty ⊕ Fin n)) (xs : Fin n → Path T) :
    (ltFO t₁ t₂).Realize Empty.elim xs ↔
      (t₁.realize (Sum.elim Empty.elim xs)).Lt (t₂.realize (Sum.elim Empty.elim xs)) := by
  rw [ltFO, BoundedFormula.realize_rel₂, pathLang_relMap_lt]
  rfl

end PathTerm

/-! ### Syntax and Semantics of LTL and LTL' -/

/-- Formulas of Linear-time Temporal Logic (`main.tex:204`):
`ϕ ::= q | ⊥ | ⊤ | ¬ϕ | ϕ ∧ ϕ | ϕ ∨ ϕ | G ϕ | F ϕ | X ϕ | ϕ U ϕ`. -/
inductive LTL (Atom : Type u) : Type u
  | atom (q : Atom) : LTL Atom
  | bot : LTL Atom
  | top : LTL Atom
  | neg (φ : LTL Atom) : LTL Atom
  | and (φ ψ : LTL Atom) : LTL Atom
  | or (φ ψ : LTL Atom) : LTL Atom
  | always (φ : LTL Atom) : LTL Atom
  | eventually (φ : LTL Atom) : LTL Atom
  | next (φ : LTL Atom) : LTL Atom
  | untilOp (φ ψ : LTL Atom) : LTL Atom

/-- Formulas of the auxiliary logic `LTL'` with `n` path variables in scope (`main.tex:212`):
`ϕ ::= q | ⊥ | ⊤ | ¬ϕ | ϕ ∧ ϕ | ϕ ∨ ϕ | G ϕ | F_x ϕ | Ĝ_{s,s'} ϕ | X ϕ`.
The operators `always`, `eventually`, and `boundedAlways` bind their newly quantified path as the
newest De Bruijn index `Fin.last n`, and `boundedAlways s s' φ` takes path terms
`s, s' : pathLang.Term (Fin n)` referring to in-scope path variables and successors. -/
inductive LTLPrime (Atom : Type u) : ℕ → Type u
  | atom {n : ℕ} (q : Atom) : LTLPrime Atom n
  | bot {n : ℕ} : LTLPrime Atom n
  | top {n : ℕ} : LTLPrime Atom n
  | neg {n : ℕ} (φ : LTLPrime Atom n) : LTLPrime Atom n
  | and {n : ℕ} (φ ψ : LTLPrime Atom n) : LTLPrime Atom n
  | or {n : ℕ} (φ ψ : LTLPrime Atom n) : LTLPrime Atom n
  | always {n : ℕ} (φ : LTLPrime Atom (n + 1)) : LTLPrime Atom n
  | eventually {n : ℕ} (φ : LTLPrime Atom (n + 1)) : LTLPrime Atom n
  | boundedAlways {n : ℕ} (s s' : pathLang.Term (Fin n)) (φ : LTLPrime Atom (n + 1)) :
      LTLPrime Atom n
  | next {n : ℕ} (φ : LTLPrime Atom n) : LTLPrime Atom n

namespace LTL

variable {Atom : Type u} {State : Type v}

/-- Satisfaction relation `(T, h, w) ⊨ φ` for LTL formulas with path-based assignment
`h : Atom → Set (Path T)` (`main.tex:247–294`). -/
def Sat (T : TransitionSystem State) (h : Atom → Set (Path T)) : Path T → LTL Atom → Prop
  | w, .atom q => w ∈ h q
  | _, .bot => False
  | _, .top => True
  | w, .neg φ => ¬ Sat T h w φ
  | w, .and φ ψ => Sat T h w φ ∧ Sat T h w ψ
  | w, .or φ ψ => Sat T h w φ ∨ Sat T h w ψ
  | w, .always φ => ∀ v : Path T, w.Le v → Sat T h v φ
  | w, .eventually φ => ∃ x : Path T, w.Le x ∧ Sat T h x φ
  | w, .next φ => Sat T h w.tail φ
  | w, .untilOp φ ψ =>
      ∃ u : Path T, w.Le u ∧ Sat T h u ψ ∧ ∀ v : Path T, w.Le v → v.Lt u → Sat T h v φ

/-- The extension of an assignment `h` to the set of all paths satisfying an LTL formula
(`main.tex:274–283`). -/
def evalSet (T : TransitionSystem State) (h : Atom → Set (Path T)) (φ : LTL Atom) : Set (Path T) :=
  { w : Path T | Sat T h w φ }

@[simp]
theorem mem_evalSet_iff (T : TransitionSystem State) (h : Atom → Set (Path T))
    (φ : LTL Atom) (w : Path T) :
    w ∈ evalSet T h φ ↔ Sat T h w φ := by rfl

@[simp]
theorem sat_atom (T : TransitionSystem State) (h : Atom → Set (Path T)) (w : Path T) (q : Atom) :
    Sat T h w (.atom q) ↔ w ∈ h q := by rfl

@[simp]
theorem sat_bot (T : TransitionSystem State) (h : Atom → Set (Path T)) (w : Path T) :
    Sat T h w .bot ↔ False := by rfl

@[simp]
theorem sat_top (T : TransitionSystem State) (h : Atom → Set (Path T)) (w : Path T) :
    Sat T h w .top ↔ True := by rfl

@[simp]
theorem sat_neg (T : TransitionSystem State) (h : Atom → Set (Path T)) (w : Path T)
    (φ : LTL Atom) :
    Sat T h w (.neg φ) ↔ ¬ Sat T h w φ := by rfl

theorem sat_and_iff (T : TransitionSystem State) (h : Atom → Set (Path T)) (w : Path T)
    (φ ψ : LTL Atom) :
    Sat T h w (.and φ ψ) ↔ Sat T h w φ ∧ Sat T h w ψ := by rfl

theorem sat_or_iff (T : TransitionSystem State) (h : Atom → Set (Path T)) (w : Path T)
    (φ ψ : LTL Atom) :
    Sat T h w (.or φ ψ) ↔ Sat T h w φ ∨ Sat T h w ψ := by rfl

theorem sat_always_iff (T : TransitionSystem State) (h : Atom → Set (Path T)) (w : Path T)
    (φ : LTL Atom) :
    Sat T h w (.always φ) ↔ ∀ v : Path T, w.Le v → Sat T h v φ := by rfl

theorem sat_eventually_iff (T : TransitionSystem State) (h : Atom → Set (Path T)) (w : Path T)
    (φ : LTL Atom) :
    Sat T h w (.eventually φ) ↔ ∃ x : Path T, w.Le x ∧ Sat T h x φ := by rfl

@[simp]
theorem sat_next (T : TransitionSystem State) (h : Atom → Set (Path T)) (w : Path T)
    (φ : LTL Atom) :
    Sat T h w (.next φ) ↔ Sat T h w.tail φ := by rfl

theorem sat_untilOp_iff (T : TransitionSystem State) (h : Atom → Set (Path T)) (w : Path T)
    (φ ψ : LTL Atom) :
    Sat T h w (.untilOp φ ψ) ↔
      ∃ u : Path T, w.Le u ∧ Sat T h u ψ ∧ ∀ v : Path T, w.Le v → v.Lt u → Sat T h v φ := by
  rfl

end LTL

namespace LTLPrime

variable {Atom : Type u} {State : Type v}

/-- Satisfaction relation `(T, h, xs, w) ⊨ φ` for LTL' formulas (`main.tex:247–269`), where `xs`
interprets the `n` in-scope path variables and `w` is the current evaluation path. -/
def Sat (T : TransitionSystem State) (h : Atom → Set (Path T)) :
    {n : ℕ} → (Fin n → Path T) → Path T → LTLPrime Atom n → Prop
  | _, _, w, .atom q => w ∈ h q
  | _, _, _, .bot => False
  | _, _, _, .top => True
  | _, xs, w, .neg φ => ¬ Sat T h xs w φ
  | _, xs, w, .and φ ψ => Sat T h xs w φ ∧ Sat T h xs w ψ
  | _, xs, w, .or φ ψ => Sat T h xs w φ ∨ Sat T h xs w ψ
  | _, xs, w, .always φ => ∀ v : Path T, w.Le v → Sat T h (Fin.snoc xs v) v φ
  | _, xs, w, .eventually φ => ∃ x : Path T, w.Le x ∧ Sat T h (Fin.snoc xs x) x φ
  | _, xs, _, .boundedAlways s s' φ =>
      ∀ u : Path T, (s.realize xs).Le u → u.Lt (s'.realize xs) → Sat T h (Fin.snoc xs u) u φ
  | _, xs, w, .next φ => Sat T h xs w.tail φ

/-- The extension of an assignment `h` to all paths satisfying an LTL' formula under context `xs`
(`main.tex:274–283`). -/
def evalSet (T : TransitionSystem State) (h : Atom → Set (Path T)) {n : ℕ}
    (xs : Fin n → Path T) (φ : LTLPrime Atom n) : Set (Path T) :=
  { w : Path T | Sat T h xs w φ }

@[simp]
theorem mem_evalSet_iff (T : TransitionSystem State) (h : Atom → Set (Path T)) {n : ℕ}
    (xs : Fin n → Path T) (φ : LTLPrime Atom n) (w : Path T) :
    w ∈ evalSet T h xs φ ↔ Sat T h xs w φ := by rfl

@[simp]
theorem sat_atom (T : TransitionSystem State) (h : Atom → Set (Path T)) {n : ℕ}
    (xs : Fin n → Path T) (w : Path T) (q : Atom) :
    Sat T h xs w (.atom q) ↔ w ∈ h q := by rfl

@[simp]
theorem sat_bot (T : TransitionSystem State) (h : Atom → Set (Path T)) {n : ℕ}
    (xs : Fin n → Path T) (w : Path T) :
    Sat T h xs w .bot ↔ False := by rfl

@[simp]
theorem sat_top (T : TransitionSystem State) (h : Atom → Set (Path T)) {n : ℕ}
    (xs : Fin n → Path T) (w : Path T) :
    Sat T h xs w .top ↔ True := by rfl

@[simp]
theorem sat_neg (T : TransitionSystem State) (h : Atom → Set (Path T)) {n : ℕ}
    (xs : Fin n → Path T) (w : Path T) (φ : LTLPrime Atom n) :
    Sat T h xs w (.neg φ) ↔ ¬ Sat T h xs w φ := by rfl

theorem sat_and_iff (T : TransitionSystem State) (h : Atom → Set (Path T)) {n : ℕ}
    (xs : Fin n → Path T) (w : Path T) (φ ψ : LTLPrime Atom n) :
    Sat T h xs w (.and φ ψ) ↔ Sat T h xs w φ ∧ Sat T h xs w ψ := by rfl

theorem sat_or_iff (T : TransitionSystem State) (h : Atom → Set (Path T)) {n : ℕ}
    (xs : Fin n → Path T) (w : Path T) (φ ψ : LTLPrime Atom n) :
    Sat T h xs w (.or φ ψ) ↔ Sat T h xs w φ ∨ Sat T h xs w ψ := by rfl

theorem sat_always_iff (T : TransitionSystem State) (h : Atom → Set (Path T)) {n : ℕ}
    (xs : Fin n → Path T) (w : Path T) (φ : LTLPrime Atom (n + 1)) :
    Sat T h xs w (.always φ) ↔ ∀ v : Path T, w.Le v → Sat T h (Fin.snoc xs v) v φ := by rfl

theorem sat_eventually_iff (T : TransitionSystem State) (h : Atom → Set (Path T)) {n : ℕ}
    (xs : Fin n → Path T) (w : Path T) (φ : LTLPrime Atom (n + 1)) :
    Sat T h xs w (.eventually φ) ↔ ∃ x : Path T, w.Le x ∧ Sat T h (Fin.snoc xs x) x φ := by rfl

theorem sat_boundedAlways_iff (T : TransitionSystem State) (h : Atom → Set (Path T)) {n : ℕ}
    (xs : Fin n → Path T) (w : Path T) (s s' : pathLang.Term (Fin n))
    (φ : LTLPrime Atom (n + 1)) :
    Sat T h xs w (.boundedAlways s s' φ) ↔
      ∀ u : Path T, (s.realize xs).Le u → u.Lt (s'.realize xs) → Sat T h (Fin.snoc xs u) u φ := by
  rfl

@[simp]
theorem sat_next (T : TransitionSystem State) (h : Atom → Set (Path T)) {n : ℕ}
    (xs : Fin n → Path T) (w : Path T) (φ : LTLPrime Atom n) :
    Sat T h xs w (.next φ) ↔ Sat T h xs w.tail φ := by rfl

/-- Relabel the in-scope path variables of an `LTL'` formula along `f : Fin n → Fin n'`. -/
def relabel {n n' : ℕ} (f : Fin n → Fin n') : LTLPrime Atom n → LTLPrime Atom n'
  | .atom q => .atom q
  | .bot => .bot
  | .top => .top
  | .neg φ => .neg (relabel f φ)
  | .and φ ψ => .and (relabel f φ) (relabel f ψ)
  | .or φ ψ => .or (relabel f φ) (relabel f ψ)
  | .always φ => .always (relabel (PathTerm.liftFin f) φ)
  | .eventually φ => .eventually (relabel (PathTerm.liftFin f) φ)
  | .boundedAlways s s' φ =>
      .boundedAlways (s.relabel f) (s'.relabel f) (relabel (PathTerm.liftFin f) φ)
  | .next φ => .next (relabel f φ)

@[simp]
theorem relabel_atom {n n' : ℕ} (f : Fin n → Fin n') (q : Atom) :
    relabel f (.atom q : LTLPrime Atom n) = .atom q := by rfl

@[simp]
theorem relabel_bot {n n' : ℕ} (f : Fin n → Fin n') :
    relabel f (.bot : LTLPrime Atom n) = .bot := by rfl

@[simp]
theorem relabel_top {n n' : ℕ} (f : Fin n → Fin n') :
    relabel f (.top : LTLPrime Atom n) = .top := by rfl

@[simp]
theorem relabel_neg {n n' : ℕ} (f : Fin n → Fin n') (φ : LTLPrime Atom n) :
    relabel f (.neg φ) = .neg (relabel f φ) := by rfl

@[simp]
theorem relabel_and {n n' : ℕ} (f : Fin n → Fin n') (φ ψ : LTLPrime Atom n) :
    relabel f (.and φ ψ) = .and (relabel f φ) (relabel f ψ) := by rfl

@[simp]
theorem relabel_or {n n' : ℕ} (f : Fin n → Fin n') (φ ψ : LTLPrime Atom n) :
    relabel f (.or φ ψ) = .or (relabel f φ) (relabel f ψ) := by rfl

@[simp]
theorem relabel_always {n n' : ℕ} (f : Fin n → Fin n') (φ : LTLPrime Atom (n + 1)) :
    relabel f (.always φ) = .always (relabel (PathTerm.liftFin f) φ) := by rfl

@[simp]
theorem relabel_eventually {n n' : ℕ} (f : Fin n → Fin n') (φ : LTLPrime Atom (n + 1)) :
    relabel f (.eventually φ) = .eventually (relabel (PathTerm.liftFin f) φ) := by rfl

@[simp]
theorem relabel_boundedAlways {n n' : ℕ} (f : Fin n → Fin n')
    (s s' : pathLang.Term (Fin n)) (φ : LTLPrime Atom (n + 1)) :
    relabel f (.boundedAlways s s' φ) =
      .boundedAlways (s.relabel f) (s'.relabel f) (relabel (PathTerm.liftFin f) φ) := by rfl

@[simp]
theorem relabel_next {n n' : ℕ} (f : Fin n → Fin n') (φ : LTLPrime Atom n) :
    relabel f (.next φ) = .next (relabel f φ) := by rfl

/-- Relabeling path variables commutes with satisfaction by precomposing the environment `xs'`. -/
theorem sat_relabel_iff (T : TransitionSystem State) (h : Atom → Set (Path T))
    {n n' : ℕ} (f : Fin n → Fin n') (xs' : Fin n' → Path T) (w : Path T)
    (φ : LTLPrime Atom n) :
    Sat T h xs' w (relabel f φ) ↔ Sat T h (xs' ∘ f) w φ := by
  induction φ generalizing n' w with
  | atom q => rfl
  | bot => rfl
  | top => rfl
  | neg φ ih => exact not_congr (ih f xs' w)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ f xs' w) (ihψ f xs' w)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ f xs' w) (ihψ f xs' w)
  | always φ ih =>
      simp only [relabel_always, sat_always_iff]
      refine forall_congr' fun v => imp_congr_right fun _ => ?_
      rw [ih (PathTerm.liftFin f) (Fin.snoc xs' v) v, PathTerm.snoc_comp_liftFin]
  | eventually φ ih =>
      simp only [relabel_eventually, sat_eventually_iff]
      refine exists_congr fun x => and_congr_right fun _ => ?_
      rw [ih (PathTerm.liftFin f) (Fin.snoc xs' x) x, PathTerm.snoc_comp_liftFin]
  | boundedAlways s s' φ ih =>
      simp only [relabel_boundedAlways, sat_boundedAlways_iff, Term.realize_relabel]
      refine forall_congr' fun u => imp_congr_right fun _ => imp_congr_right fun _ => ?_
      rw [ih (PathTerm.liftFin f) (Fin.snoc xs' u) u, PathTerm.snoc_comp_liftFin]
  | next φ ih =>
      exact ih f xs' w.tail

/-- Rename the propositional atoms of an `LTL'` formula along `g : Atom → Atom'`. -/
def mapAtom {Atom' : Type*} (g : Atom → Atom') : {n : ℕ} → LTLPrime Atom n → LTLPrime Atom' n
  | _, .atom q => .atom (g q)
  | _, .bot => .bot
  | _, .top => .top
  | _, .neg φ => .neg (mapAtom g φ)
  | _, .and φ ψ => .and (mapAtom g φ) (mapAtom g ψ)
  | _, .or φ ψ => .or (mapAtom g φ) (mapAtom g ψ)
  | _, .always φ => .always (mapAtom g φ)
  | _, .eventually φ => .eventually (mapAtom g φ)
  | _, .boundedAlways s s' φ => .boundedAlways s s' (mapAtom g φ)
  | _, .next φ => .next (mapAtom g φ)

@[simp]
theorem mapAtom_atom {Atom' : Type*} (g : Atom → Atom') {n : ℕ} (q : Atom) :
    mapAtom g (.atom q : LTLPrime Atom n) = .atom (g q) := by rfl

@[simp]
theorem mapAtom_bot {Atom' : Type*} (g : Atom → Atom') {n : ℕ} :
    mapAtom g (.bot : LTLPrime Atom n) = .bot := by rfl

@[simp]
theorem mapAtom_top {Atom' : Type*} (g : Atom → Atom') {n : ℕ} :
    mapAtom g (.top : LTLPrime Atom n) = .top := by rfl

@[simp]
theorem mapAtom_neg {Atom' : Type*} (g : Atom → Atom') {n : ℕ} (φ : LTLPrime Atom n) :
    mapAtom g (.neg φ) = .neg (mapAtom g φ) := by rfl

@[simp]
theorem mapAtom_and {Atom' : Type*} (g : Atom → Atom') {n : ℕ} (φ ψ : LTLPrime Atom n) :
    mapAtom g (.and φ ψ) = .and (mapAtom g φ) (mapAtom g ψ) := by rfl

@[simp]
theorem mapAtom_or {Atom' : Type*} (g : Atom → Atom') {n : ℕ} (φ ψ : LTLPrime Atom n) :
    mapAtom g (.or φ ψ) = .or (mapAtom g φ) (mapAtom g ψ) := by rfl

@[simp]
theorem mapAtom_always {Atom' : Type*} (g : Atom → Atom') {n : ℕ}
    (φ : LTLPrime Atom (n + 1)) :
    mapAtom g (.always φ) = .always (mapAtom g φ) := by rfl

@[simp]
theorem mapAtom_eventually {Atom' : Type*} (g : Atom → Atom') {n : ℕ}
    (φ : LTLPrime Atom (n + 1)) :
    mapAtom g (.eventually φ) = .eventually (mapAtom g φ) := by rfl

@[simp]
theorem mapAtom_boundedAlways {Atom' : Type*} (g : Atom → Atom') {n : ℕ}
    (s s' : pathLang.Term (Fin n)) (φ : LTLPrime Atom (n + 1)) :
    mapAtom g (.boundedAlways s s' φ) = .boundedAlways s s' (mapAtom g φ) := by rfl

@[simp]
theorem mapAtom_next {Atom' : Type*} (g : Atom → Atom') {n : ℕ} (φ : LTLPrime Atom n) :
    mapAtom g (.next φ) = .next (mapAtom g φ) := by rfl

/-- Satisfaction of an atom-renamed `LTL'` formula reduces to pulling back the assignment. -/
theorem sat_mapAtom_iff {Atom' : Type*} (T : TransitionSystem State)
    (h : Atom' → Set (Path T)) (g : Atom → Atom')
    {n : ℕ} (xs : Fin n → Path T) (w : Path T) (φ : LTLPrime Atom n) :
    Sat T h xs w (mapAtom g φ) ↔ Sat T (h ∘ g) xs w φ := by
  induction φ generalizing w with
  | atom q => rfl
  | bot => rfl
  | top => rfl
  | neg φ ih => exact not_congr (ih xs w)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ xs w) (ihψ xs w)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ xs w) (ihψ xs w)
  | always φ ih =>
      simp only [mapAtom, sat_always_iff]
      exact forall_congr' fun v => imp_congr_right fun _ => ih (Fin.snoc xs v) v
  | eventually φ ih =>
      simp only [mapAtom, sat_eventually_iff]
      exact exists_congr fun x => and_congr_right fun _ => ih (Fin.snoc xs x) x
  | boundedAlways s s' φ ih =>
      simp only [mapAtom, sat_boundedAlways_iff]
      exact forall_congr' fun u => imp_congr_right fun _ => imp_congr_right fun _ =>
        ih (Fin.snoc xs u) u
  | next φ ih => exact ih xs w.tail

end LTLPrime

/-! ### Translation from LTL to LTL' (Definition `translation` & Lemma `translation_lemma`) -/

namespace LTL

variable {Atom : Type u} {State : Type v}

/-- Translation `τ` from `LTL` into `LTL'` parameterized by the current evaluation-path term `t`
(`main.tex:298–316`). Tracking `t` explicitly handles nested `U` operators under `G`, `F`, `X`,
and `U`, while De Bruijn indexing automatically satisfies the Variable Convention
(`main.tex:317–322`). -/
def translateAt {n : ℕ} (t : pathLang.Term (Fin n)) : LTL Atom → LTLPrime Atom n
  | .atom q => .atom q
  | .bot => .bot
  | .top => .top
  | .neg φ => .neg (translateAt t φ)
  | .and φ ψ => .and (translateAt t φ) (translateAt t ψ)
  | .or φ ψ => .or (translateAt t φ) (translateAt t ψ)
  | .always φ => .always (translateAt (.var (Fin.last n)) φ)
  | .eventually φ => .eventually (translateAt (.var (Fin.last n)) φ)
  | .next φ => .next (translateAt (PathTerm.succ t) φ)
  | .untilOp φ ψ =>
      .eventually
        (.and (translateAt (.var (Fin.last n)) ψ)
          (.boundedAlways (PathTerm.weaken t) (.var (Fin.last n))
            (translateAt (.var (Fin.last (n + 1))) φ)))

/-- Top-level translation `τ : LTL Atom → LTLPrime Atom 1` evaluated at the root path variable `0`
(`main.tex:298–316`). -/
def translate (φ : LTL Atom) : LTLPrime Atom 1 :=
  translateAt (.var 0) φ

theorem translate_eq (φ : LTL Atom) : translate φ = translateAt (.var 0) φ := by rfl

@[simp]
theorem translateAt_atom {n : ℕ} (t : pathLang.Term (Fin n)) (q : Atom) :
    translateAt t (.atom q) = .atom q := by rfl

@[simp]
theorem translateAt_bot {n : ℕ} (t : pathLang.Term (Fin n)) :
    translateAt t (.bot : LTL Atom) = .bot := by rfl

@[simp]
theorem translateAt_top {n : ℕ} (t : pathLang.Term (Fin n)) :
    translateAt t (.top : LTL Atom) = .top := by rfl

@[simp]
theorem translateAt_neg {n : ℕ} (t : pathLang.Term (Fin n)) (φ : LTL Atom) :
    translateAt t (.neg φ) = .neg (translateAt t φ) := by rfl

@[simp]
theorem translateAt_and {n : ℕ} (t : pathLang.Term (Fin n)) (φ ψ : LTL Atom) :
    translateAt t (.and φ ψ) = .and (translateAt t φ) (translateAt t ψ) := by rfl

@[simp]
theorem translateAt_or {n : ℕ} (t : pathLang.Term (Fin n)) (φ ψ : LTL Atom) :
    translateAt t (.or φ ψ) = .or (translateAt t φ) (translateAt t ψ) := by rfl

@[simp]
theorem translateAt_always {n : ℕ} (t : pathLang.Term (Fin n)) (φ : LTL Atom) :
    translateAt t (.always φ) = .always (translateAt (.var (Fin.last n)) φ) := by rfl

@[simp]
theorem translateAt_eventually {n : ℕ} (t : pathLang.Term (Fin n)) (φ : LTL Atom) :
    translateAt t (.eventually φ) = .eventually (translateAt (.var (Fin.last n)) φ) := by rfl

@[simp]
theorem translateAt_next {n : ℕ} (t : pathLang.Term (Fin n)) (φ : LTL Atom) :
    translateAt t (.next φ) = .next (translateAt (PathTerm.succ t) φ) := by rfl

@[simp]
theorem translateAt_untilOp {n : ℕ} (t : pathLang.Term (Fin n)) (φ ψ : LTL Atom) :
    translateAt t (.untilOp φ ψ) =
      .eventually
        (.and (translateAt (.var (Fin.last n)) ψ)
          (.boundedAlways (PathTerm.weaken t) (.var (Fin.last n))
            (translateAt (.var (Fin.last (n + 1))) φ))) := by rfl

/-- Generalized semantic equivalence for `translateAt` at any path term `t`. -/
theorem sat_translateAt_iff (T : TransitionSystem State) (h : Atom → Set (Path T))
    {n : ℕ} (t : pathLang.Term (Fin n)) (xs : Fin n → Path T) (φ : LTL Atom) :
    LTLPrime.Sat T h xs (t.realize xs) (translateAt t φ) ↔ Sat T h (t.realize xs) φ := by
  induction φ generalizing n with
  | atom q => rfl
  | bot => rfl
  | top => rfl
  | neg φ ih => exact not_congr (ih t xs)
  | and φ ψ ihφ ihψ => exact and_congr (ihφ t xs) (ihψ t xs)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ t xs) (ihψ t xs)
  | always φ ih =>
      simp only [translateAt_always, LTLPrime.sat_always_iff, sat_always_iff]
      refine forall_congr' fun v => imp_congr_right fun _ => ?_
      simpa using ih (.var (Fin.last n)) (Fin.snoc xs v)
  | eventually φ ih =>
      simp only [translateAt_eventually, LTLPrime.sat_eventually_iff, sat_eventually_iff]
      refine exists_congr fun x => and_congr_right fun _ => ?_
      simpa using ih (.var (Fin.last n)) (Fin.snoc xs x)
  | next φ ih =>
      simp only [translateAt_next, LTLPrime.sat_next, sat_next]
      simpa [PathTerm.realize_succ] using ih (PathTerm.succ t) xs
  | untilOp φ ψ ihφ ihψ =>
      simp only [translateAt_untilOp, LTLPrime.sat_eventually_iff, LTLPrime.sat_and_iff,
        LTLPrime.sat_boundedAlways_iff, sat_untilOp_iff]
      refine exists_congr fun x => and_congr_right fun _ => ?_
      refine and_congr ?_ ?_
      · simpa using ihψ (.var (Fin.last n)) (Fin.snoc xs x)
      · simp only [PathTerm.realize_weaken, Term.realize_var, Fin.snoc_last]
        refine forall_congr' fun u => imp_congr_right fun _ => imp_congr_right fun _ => ?_
        simpa using ihφ (.var (Fin.last (n + 1))) (Fin.snoc (Fin.snoc xs x) u)

/-- **Lemma `translation_lemma`** (`main.tex:326–343`): every LTL formula `φ` and its translation
`τ(φ)` into `LTL'` are semantically equivalent at every path `w` of every transition system `T`. -/
theorem sat_translate_iff (T : TransitionSystem State) (h : Atom → Set (Path T))
    (w : Path T) (φ : LTL Atom) :
    LTLPrime.Sat T h ![w] w (translate φ) ↔ Sat T h w φ := by
  simpa [translate] using sat_translateAt_iff T h (.var (0 : Fin 1)) ![w] φ

end LTL

end Papers.arxiv_2206_05973
