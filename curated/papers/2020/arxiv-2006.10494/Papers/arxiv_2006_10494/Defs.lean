module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stephen Dolan, "The Only Undoable CRDTs are
   Counters", arXiv:2006.10494, https://arxiv.org/abs/2006.10494, DOI:
   https://doi.org/10.1145/3382734.3405749. Original paper copyright (c) 2020 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Finite.Sigma
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Logic.Equiv.Defs
import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.FinRange
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Undoable CRDTs

This module formalizes the operation-based CRDT model, axioms, action calculus, equivalence
relation, tuple construction, and counter CRDTs from Section 2 and Appendix A of Stephen Dolan,
"The Only Undoable CRDTs are Counters" (`arXiv:2006.10494`).

## Main definitions

- `Papers.arxiv_2006_10494.CRDT`: operation-based CRDT with abstract states, initial state,
  finite primitive operations as partial state transformers, reachability, and Axiom 1
  (Commutativity, ).
- `Papers.arxiv_2006_10494.CRDT.IsUndoable` and `Papers.arxiv_2006_10494.UndoableCRDT`:
  undoable CRDTs satisfying Axiom 2 (Undoability, ).
- `Papers.arxiv_2006_10494.CRDTEquiv`: equivalence of CRDTs.
- `Papers.arxiv_2006_10494.CRDT.prod`, `Papers.arxiv_2006_10494.CRDT.tuple`,
  `Papers.arxiv_2006_10494.UndoableCRDT.prod`, and
  `Papers.arxiv_2006_10494.UndoableCRDT.tuple`: binary and `n`-ary tuple constructions.
- `Papers.arxiv_2006_10494.counterCRDT`, `Papers.arxiv_2006_10494.modCounterCRDT`,
  `Papers.arxiv_2006_10494.CounterSpec`, and `Papers.arxiv_2006_10494.counterTupleCRDT`:
  unbounded counters, modulo-`n` counters, and finite tuples thereof.

## Main results

- `Papers.arxiv_2006_10494.CRDT.prop_commute`: Proposition 1,
  commutativity of actions.
- `Papers.arxiv_2006_10494.UndoableCRDT.prop_undo`: Proposition 2,
  undoability of actions.
-/

public section

namespace Papers.arxiv_2006_10494

universe u v u₁ v₁ u₂ v₂ u₃ v₃

/-- Sequential application of a finite action `a : List P` to a state `s : S` under a partial
primitive operation transition `step : S → P → Option S`. -/
@[expose]
def applyActionAux {S : Type u} {P : Type v} (step : S → P → Option S) :
    S → List P → Option S
  | s, [] => some s
  | s, p :: a => (step s p).bind (fun s' ↦ applyActionAux step s' a)

@[simp]
theorem applyActionAux_nil {S : Type u} {P : Type v} (step : S → P → Option S) (s : S) :
    applyActionAux step s [] = some s := rfl

@[simp]
theorem applyActionAux_cons {S : Type u} {P : Type v} (step : S → P → Option S)
    (s : S) (p : P) (a : List P) :
    applyActionAux step s (p :: a) = (step s p).bind (fun s' ↦ applyActionAux step s' a) := rfl

theorem applyActionAux_singleton {S : Type u} {P : Type v} (step : S → P → Option S)
    (s : S) (p : P) :
    applyActionAux step s [p] = step s p := by
  cases h : step s p <;> simp [applyActionAux, h]

theorem applyActionAux_append {S : Type u} {P : Type v} (step : S → P → Option S)
    (s : S) (a b : List P) :
    applyActionAux step s (a ++ b) =
      (applyActionAux step s a).bind (fun s' ↦ applyActionAux step s' b) := by
  induction a generalizing s with
  | nil => simp
  | cons p a ih =>
    simp only [List.cons_append, applyActionAux_cons]
    cases h : step s p with
    | none => simp
    | some s' => simpa using ih s'

/-- An operation-based CRDT in the formalization of Section 2 (`arXiv:2006.10494`): a set of
abstract states `State` with initial state `init`, a finite collection `Op` of primitive
operations acting as partial functions `step : State → Op → Option State`, reachability of every
state from `init`, and Axiom 1 (Commutativity, ). -/
structure CRDT where
  /-- The type of abstract states `S`. -/
  State : Type u
  /-- The distinguished initial state `s₀ ∈ S`. -/
  init : State
  /-- The type of primitive operations `P`. -/
  Op : Type v
  /-- Finiteness of the collection of primitive operations `P`. -/
  finiteOps : Finite Op
  /-- Partial state transition `s ⋅ p` for each primitive operation `p ∈ P`. -/
  step : State → Op → Option State
  /-- Every abstract state is reachable from `init` by some finite sequence of operations. -/
  reachable : ∀ s : State, ∃ a : List Op, applyActionAux step init a = some s
  /-- Axiom 1 (Commutativity, ): any two operations valid in `s` can be
  applied in either order and produce the same state. -/
  commute : ∀ {s s₁ s₂ : State} {p q : Op},
    step s p = some s₁ → step s q = some s₂ →
    ∃ t : State, step s₁ q = some t ∧ step s₂ p = some t

instance (C : CRDT.{u, v}) : Finite C.Op := C.finiteOps

namespace CRDT

/-- Apply an action `a : List C.Op` sequentially starting from state `s : C.State`. -/
@[expose]
def applyAction (C : CRDT.{u, v}) (s : C.State) (a : List C.Op) : Option C.State :=
  applyActionAux C.step s a

/-- `C.opOk s p` asserts that primitive operation `p` is well-defined at state `s` (`s ⋅ p ok`). -/
@[expose]
def opOk (C : CRDT.{u, v}) (s : C.State) (p : C.Op) : Prop :=
  (C.step s p).isSome = true

/-- `C.actionOk s a` asserts that action `a` is well-defined at state `s` (`s ⋅ a ok`). -/
@[expose]
def actionOk (C : CRDT.{u, v}) (s : C.State) (a : List C.Op) : Prop :=
  (C.applyAction s a).isSome = true

/-- Evaluate a valid action `a` at state `s`, returning the resulting state `s ⋅ a`. -/
@[expose]
def evalAction (C : CRDT.{u, v}) (s : C.State) (a : List C.Op) (ha : C.actionOk s a) :
    C.State :=
  (C.applyAction s a).get ha

@[simp]
theorem applyAction_nil (C : CRDT.{u, v}) (s : C.State) :
    C.applyAction s [] = some s := rfl

@[simp]
theorem applyAction_cons (C : CRDT.{u, v}) (s : C.State) (p : C.Op) (a : List C.Op) :
    C.applyAction s (p :: a) = (C.step s p).bind (fun s' ↦ C.applyAction s' a) := rfl

theorem applyAction_singleton (C : CRDT.{u, v}) (s : C.State) (p : C.Op) :
    C.applyAction s [p] = C.step s p :=
  applyActionAux_singleton C.step s p

theorem applyAction_append (C : CRDT.{u, v}) (s : C.State) (a b : List C.Op) :
    C.applyAction s (a ++ b) = (C.applyAction s a).bind (fun s' ↦ C.applyAction s' b) :=
  applyActionAux_append C.step s a b

theorem opOk_iff_exists (C : CRDT.{u, v}) {s : C.State} {p : C.Op} :
    C.opOk s p ↔ ∃ t : C.State, C.step s p = some t :=
  Option.isSome_iff_exists

theorem actionOk_iff_exists (C : CRDT.{u, v}) {s : C.State} {a : List C.Op} :
    C.actionOk s a ↔ ∃ t : C.State, C.applyAction s a = some t :=
  Option.isSome_iff_exists

theorem actionOk_nil (C : CRDT.{u, v}) (s : C.State) : C.actionOk s [] := rfl

@[simp]
theorem actionOk_singleton (C : CRDT.{u, v}) (s : C.State) (p : C.Op) :
    C.actionOk s [p] ↔ C.opOk s p := by
  simp [actionOk, opOk]

theorem applyAction_eq_some_evalAction (C : CRDT.{u, v}) {s : C.State} {a : List C.Op}
    (ha : C.actionOk s a) :
    C.applyAction s a = some (C.evalAction s a ha) :=
  (Option.some_get ha).symm

theorem evalAction_eq_of_applyAction_eq_some (C : CRDT.{u, v}) {s t : C.State} {a : List C.Op}
    (ha : C.actionOk s a) (h : C.applyAction s a = some t) :
    C.evalAction s a ha = t := by
  have hget := C.applyAction_eq_some_evalAction ha
  rw [h] at hget
  exact Option.some.inj hget.symm

theorem actionOk_of_applyAction_eq_some (C : CRDT.{u, v}) {s t : C.State} {a : List C.Op}
    (h : C.applyAction s a = some t) : C.actionOk s a := by
  rw [actionOk_iff_exists]
  exact ⟨t, h⟩

theorem opOk_of_step_eq_some (C : CRDT.{u, v}) {s t : C.State} {p : C.Op}
    (h : C.step s p = some t) : C.opOk s p := by
  rw [opOk_iff_exists]
  exact ⟨t, h⟩

theorem applyAction_append_eq_some_iff (C : CRDT.{u, v}) {s t : C.State} {a b : List C.Op} :
    C.applyAction s (a ++ b) = some t ↔
      ∃ s' : C.State, C.applyAction s a = some s' ∧ C.applyAction s' b = some t := by
  rw [applyAction_append, Option.bind_eq_some_iff]

theorem actionOk_left_of_append (C : CRDT.{u, v}) {s : C.State} {a b : List C.Op}
    (hab : C.actionOk s (a ++ b)) : C.actionOk s a := by
  rcases (C.actionOk_iff_exists).1 hab with ⟨t, ht⟩
  rcases (C.applyAction_append_eq_some_iff).1 ht with ⟨s', hs', _⟩
  exact C.actionOk_of_applyAction_eq_some hs'

theorem actionOk_right_of_append (C : CRDT.{u, v}) {s s' : C.State} {a b : List C.Op}
    (ha : C.applyAction s a = some s') (hab : C.actionOk s (a ++ b)) :
    C.actionOk s' b := by
  rcases (C.actionOk_iff_exists).1 hab with ⟨t, ht⟩
  rcases (C.applyAction_append_eq_some_iff).1 ht with ⟨s₁, hs₁, hb⟩
  rw [ha] at hs₁
  cases hs₁
  exact C.actionOk_of_applyAction_eq_some hb

/-- Axiom 1 (Commutativity, ) in `actionOk`/equality form: if `s ⋅ p ok` and
`s ⋅ q ok`, then `s ⋅ p ⋅ q ok`, `s ⋅ q ⋅ p ok`, and `s ⋅ p ⋅ q = s ⋅ q ⋅ p`. -/
theorem ax_commute (C : CRDT.{u, v}) {s : C.State} {p q : C.Op}
    (hp : C.opOk s p) (hq : C.opOk s q) :
    C.actionOk s [p, q] ∧ C.actionOk s [q, p] ∧
      C.applyAction s [p, q] = C.applyAction s [q, p] := by
  rcases (C.opOk_iff_exists).1 hp with ⟨s₁, hs₁⟩
  rcases (C.opOk_iff_exists).1 hq with ⟨s₂, hs₂⟩
  rcases C.commute hs₁ hs₂ with ⟨t, ht₁, ht₂⟩
  have hpq : C.applyAction s [p, q] = some t := by
    simp [applyAction_cons, hs₁, ht₁]
  have hqp : C.applyAction s [q, p] = some t := by
    simp [applyAction_cons, hs₂, ht₂]
  exact ⟨C.actionOk_of_applyAction_eq_some hpq, C.actionOk_of_applyAction_eq_some hqp,
    hpq.trans hqp.symm⟩

private theorem commute_op_action (C : CRDT.{u, v}) {s s₁ s₂ : C.State} {p : C.Op}
    {a : List C.Op} (hp : C.step s p = some s₁) (ha : C.applyAction s a = some s₂) :
    ∃ t : C.State, C.applyAction s₁ a = some t ∧ C.step s₂ p = some t := by
  induction a generalizing s s₁ s₂ with
  | nil =>
    simp only [applyAction_nil, Option.some.injEq] at ha
    subst ha
    exact ⟨s₁, rfl, hp⟩
  | cons q b ih =>
    simp only [applyAction_cons, Option.bind_eq_some_iff] at ha
    rcases ha with ⟨sq, hsq, hsb⟩
    rcases C.commute hp hsq with ⟨spq, hspq, hsqp⟩
    rcases ih hsqp hsb with ⟨t, htb, htp⟩
    refine ⟨t, ?_, htp⟩
    simp [applyAction_cons, hspq, htb]

/-- Commutativity of actions, existential form: if `s ⋅ a = s₁` and
`s ⋅ b = s₂`, then `s₁ ⋅ b` and `s₂ ⋅ a` are both defined and equal. -/
theorem commute_action_exists (C : CRDT.{u, v}) {s s₁ s₂ : C.State} {a b : List C.Op}
    (ha : C.applyAction s a = some s₁) (hb : C.applyAction s b = some s₂) :
    ∃ t : C.State, C.applyAction s₁ b = some t ∧ C.applyAction s₂ a = some t := by
  induction b generalizing s s₁ s₂ with
  | nil =>
    simp only [applyAction_nil, Option.some.injEq] at hb
    subst hb
    exact ⟨s₁, rfl, ha⟩
  | cons p c ih =>
    simp only [applyAction_cons, Option.bind_eq_some_iff] at hb
    rcases hb with ⟨sp, hsp, hsc⟩
    rcases C.commute_op_action hsp ha with ⟨spa, hspa, hsap⟩
    rcases ih hspa hsc with ⟨t, htc, hta⟩
    refine ⟨t, ?_, hta⟩
    simp [applyAction_cons, hsap, htc]

/-- Proposition 1 (Commutativity of actions, ): if `s ⋅ a ok` and
`s ⋅ b ok`, then `s ⋅ ab` and `s ⋅ ba` are well-defined and equal. -/
theorem prop_commute (C : CRDT.{u, v}) {s : C.State} {a b : List C.Op}
    (ha : C.actionOk s a) (hb : C.actionOk s b) :
    C.actionOk s (a ++ b) ∧ C.actionOk s (b ++ a) ∧
      C.applyAction s (a ++ b) = C.applyAction s (b ++ a) := by
  rcases (C.actionOk_iff_exists).1 ha with ⟨s₁, hs₁⟩
  rcases (C.actionOk_iff_exists).1 hb with ⟨s₂, hs₂⟩
  rcases C.commute_action_exists hs₁ hs₂ with ⟨t, ht₁, ht₂⟩
  have hab : C.applyAction s (a ++ b) = some t :=
    (C.applyAction_append_eq_some_iff).2 ⟨s₁, hs₁, ht₁⟩
  have hba : C.applyAction s (b ++ a) = some t :=
    (C.applyAction_append_eq_some_iff).2 ⟨s₂, hs₂, ht₂⟩
  exact ⟨C.actionOk_of_applyAction_eq_some hab, C.actionOk_of_applyAction_eq_some hba,
    hab.trans hba.symm⟩

/-- Axiom 2 (Undoability, ) stated as a property of a CRDT: every valid primitive
operation `p` at state `s` can be undone by some finite sequence of primitive operations `q`. -/
@[expose]
def IsUndoable (C : CRDT.{u, v}) : Prop :=
  ∀ {s : C.State} {p : C.Op}, C.opOk s p →
    ∃ q : List C.Op, C.applyAction s (p :: q) = some s

end CRDT

/-- An undoable CRDT: a `CRDT` satisfying Axiom 2 (Undoability, ). -/
structure UndoableCRDT extends CRDT.{u, v} where
  /-- Axiom 2 (Undoability, ): if `s ⋅ p ok`, there exists a sequence of
  primitive operations `q` such that `s ⋅ (p :: q) = s`. -/
  undo : ∀ {s : State} {p : Op},
    (step s p).isSome = true → ∃ q : List Op, applyActionAux step s (p :: q) = some s

namespace UndoableCRDT

/-- Every `UndoableCRDT` satisfies `CRDT.IsUndoable`. -/
theorem isUndoable (C : UndoableCRDT.{u, v}) : C.toCRDT.IsUndoable :=
  fun hp ↦ C.undo hp

/-- Package a `CRDT` together with a proof of `CRDT.IsUndoable` as an `UndoableCRDT`. -/
@[expose]
def ofCRDT (C : CRDT.{u, v}) (h : C.IsUndoable) : UndoableCRDT.{u, v} :=
  { C with undo := h }

/-- Proposition 2 (Undoability of actions, ): if `s ⋅ a ok`, then there exists
an action `aInv` such that `s ⋅ (a ++ aInv) = s`. -/
theorem prop_undo (C : UndoableCRDT.{u, v}) {s : C.State} {a : List C.Op}
    (ha : C.toCRDT.actionOk s a) :
    ∃ aInv : List C.Op, C.toCRDT.applyAction s (a ++ aInv) = some s := by
  induction a using List.reverseRecOn with
  | nil =>
    exact ⟨[], by simp⟩
  | append_singleton b p ih =>
    rcases (C.toCRDT.actionOk_iff_exists).1 ha with ⟨t, ht⟩
    rcases (C.toCRDT.applyAction_append_eq_some_iff).1 ht with ⟨sb, hsb, hsp⟩
    simp only [CRDT.applyAction_singleton] at hsp
    rcases C.undo (C.toCRDT.opOk_of_step_eq_some hsp) with ⟨q, hq⟩
    rcases ih (C.toCRDT.actionOk_of_applyAction_eq_some hsb) with ⟨bInv, hbInv⟩
    refine ⟨q ++ bInv, ?_⟩
    have hbpq : C.toCRDT.applyAction s ((b ++ [p]) ++ q) = some sb := by
      rw [List.append_assoc, C.toCRDT.applyAction_append_eq_some_iff]
      exact ⟨sb, hsb, hq⟩
    rw [← List.append_assoc, C.toCRDT.applyAction_append_eq_some_iff]
    refine ⟨sb, hbpq, ?_⟩
    rcases (C.toCRDT.applyAction_append_eq_some_iff).1 hbInv with ⟨sb', hsb', hbInv'⟩
    rw [hsb] at hsb'
    cases hsb'
    exact hbInv'

/-- A chosen inverse action `a⁻¹_s` guaranteed by `prop_undo` for a valid action `a` at `s`. -/
noncomputable def undoAction (C : UndoableCRDT.{u, v}) (s : C.State) (a : List C.Op)
    (ha : C.toCRDT.actionOk s a) : List C.Op :=
  (C.prop_undo ha).choose

/-- Defining specification of `undoAction`: `s ⋅ (a ++ a⁻¹_s) = s`. -/
theorem applyAction_undoAction (C : UndoableCRDT.{u, v}) {s : C.State} {a : List C.Op}
    (ha : C.toCRDT.actionOk s a) :
    C.toCRDT.applyAction s (a ++ C.undoAction s a ha) = some s :=
  (C.prop_undo ha).choose_spec

end UndoableCRDT

/-! ### Equivalence of CRDTs -/

/-- Equivalence of two CRDTs (Section 2.2, ): a bijection `stateEquiv` between
abstract state spaces preserving the initial state together with translations `mapOp` and
`invMapOp` of primitive operations into actions on the opposite CRDT. -/
structure CRDTEquiv (C₁ : CRDT.{u₁, v₁}) (C₂ : CRDT.{u₂, v₂}) where
  /-- Bijection `φ : S₁ ≃ S₂` between abstract states. -/
  stateEquiv : C₁.State ≃ C₂.State
  /-- Translation `ψ : P₁ → P₂*` implementing each operation of `C₁` as an action of `C₂`. -/
  mapOp : C₁.Op → List C₂.Op
  /-- Translation `ψ' : P₂ → P₁*` implementing each operation of `C₂` as an action of `C₁`. -/
  invMapOp : C₂.Op → List C₁.Op
  /-- Preservation of the initial state: `φ(s₀) = s₀'`. -/
  map_init : stateEquiv C₁.init = C₂.init
  /-- Forward simulation of valid primitive operations: `s ⋅ p = t → φ(s) ⋅ ψ(p) = φ(t)`. -/
  map_step : ∀ {s t : C₁.State} {p : C₁.Op},
    C₁.step s p = some t →
    C₂.applyAction (stateEquiv s) (mapOp p) = some (stateEquiv t)
  /-- Backward simulation of valid primitive operations:
  `s' ⋅ p' = t' → φ⁻¹(s') ⋅ ψ'(p') = φ⁻¹(t')`. -/
  invMap_step : ∀ {s' t' : C₂.State} {p' : C₂.Op},
    C₂.step s' p' = some t' →
    C₁.applyAction (stateEquiv.symm s') (invMapOp p') = some (stateEquiv.symm t')

namespace CRDTEquiv

/-- Extend the forward operation translation `ψ : P₁ → P₂*` homomorphically to actions. -/
@[expose]
def mapAction {C₁ : CRDT.{u₁, v₁}} {C₂ : CRDT.{u₂, v₂}} (e : CRDTEquiv C₁ C₂)
    (a : List C₁.Op) : List C₂.Op :=
  a.flatMap e.mapOp

/-- Extend the backward operation translation `ψ' : P₂ → P₁*` homomorphically to actions. -/
@[expose]
def invMapAction {C₁ : CRDT.{u₁, v₁}} {C₂ : CRDT.{u₂, v₂}} (e : CRDTEquiv C₁ C₂)
    (b : List C₂.Op) : List C₁.Op :=
  b.flatMap e.invMapOp

theorem map_applyAction {C₁ : CRDT.{u₁, v₁}} {C₂ : CRDT.{u₂, v₂}} (e : CRDTEquiv C₁ C₂)
    {s t : C₁.State} {a : List C₁.Op} (ha : C₁.applyAction s a = some t) :
    C₂.applyAction (e.stateEquiv s) (e.mapAction a) = some (e.stateEquiv t) := by
  induction a generalizing s with
  | nil =>
    simp only [CRDT.applyAction_nil, Option.some.injEq] at ha
    subst ha
    simp [mapAction]
  | cons p a ih =>
    simp only [CRDT.applyAction_cons, Option.bind_eq_some_iff] at ha
    rcases ha with ⟨s', hs', ha'⟩
    simp only [mapAction, List.flatMap_cons]
    rw [C₂.applyAction_append_eq_some_iff]
    exact ⟨e.stateEquiv s', e.map_step hs', ih ha'⟩

theorem invMap_applyAction {C₁ : CRDT.{u₁, v₁}} {C₂ : CRDT.{u₂, v₂}} (e : CRDTEquiv C₁ C₂)
    {s' t' : C₂.State} {b : List C₂.Op} (hb : C₂.applyAction s' b = some t') :
    C₁.applyAction (e.stateEquiv.symm s') (e.invMapAction b) = some (e.stateEquiv.symm t') := by
  induction b generalizing s' with
  | nil =>
    simp only [CRDT.applyAction_nil, Option.some.injEq] at hb
    subst hb
    simp [invMapAction]
  | cons p' b ih =>
    simp only [CRDT.applyAction_cons, Option.bind_eq_some_iff] at hb
    rcases hb with ⟨s₁', hs₁', hb'⟩
    simp only [invMapAction, List.flatMap_cons]
    rw [C₁.applyAction_append_eq_some_iff]
    exact ⟨e.stateEquiv.symm s₁', e.invMap_step hs₁', ih hb'⟩

/-- Reflexivity of CRDT equivalence. -/
@[expose]
def refl (C : CRDT.{u, v}) : CRDTEquiv C C where
  stateEquiv := Equiv.refl C.State
  mapOp p := [p]
  invMapOp p := [p]
  map_init := rfl
  map_step h := by simpa using h
  invMap_step h := by simpa using h

/-- Symmetry of CRDT equivalence. -/
@[expose]
def symm {C₁ : CRDT.{u₁, v₁}} {C₂ : CRDT.{u₂, v₂}} (e : CRDTEquiv C₁ C₂) :
    CRDTEquiv C₂ C₁ where
  stateEquiv := e.stateEquiv.symm
  mapOp := e.invMapOp
  invMapOp := e.mapOp
  map_init := by rw [← e.map_init, Equiv.symm_apply_apply]
  map_step h := e.invMap_step h
  invMap_step h := e.map_step h

/-- Transitivity of CRDT equivalence. -/
@[expose]
def trans {C₁ : CRDT.{u₁, v₁}} {C₂ : CRDT.{u₂, v₂}} {C₃ : CRDT.{u₃, v₃}}
    (e₁₂ : CRDTEquiv C₁ C₂) (e₂₃ : CRDTEquiv C₂ C₃) : CRDTEquiv C₁ C₃ where
  stateEquiv := e₁₂.stateEquiv.trans e₂₃.stateEquiv
  mapOp p := e₂₃.mapAction (e₁₂.mapOp p)
  invMapOp p := e₁₂.invMapAction (e₂₃.invMapOp p)
  map_init := by simp [e₁₂.map_init, e₂₃.map_init]
  map_step h := e₂₃.map_applyAction (e₁₂.map_step h)
  invMap_step h := e₁₂.invMap_applyAction (e₂₃.invMap_step h)

end CRDTEquiv

/-! ### The Tuple Construction (Section 2.3) -/

namespace CRDT

/-- Project an action on an `n`-tuple CRDT to the `i`-th component's action list. -/
@[expose]
def tupleProj {n : ℕ} {C : Fin n → CRDT.{u, v}} (i : Fin n)
    (a : List ((j : Fin n) × (C j).Op)) : List (C i).Op :=
  a.filterMap fun x ↦ if h : x.1 = i then some (h ▸ x.2) else none

@[simp]
theorem tupleProj_nil {n : ℕ} {C : Fin n → CRDT.{u, v}} (i : Fin n) :
    tupleProj (C := C) i [] = [] := rfl

theorem tupleProj_cons_self {n : ℕ} {C : Fin n → CRDT.{u, v}} (i : Fin n)
    (p : (C i).Op) (a : List ((j : Fin n) × (C j).Op)) :
    tupleProj (C := C) i (⟨i, p⟩ :: a) = p :: tupleProj (C := C) i a := by
  simp [tupleProj]

theorem tupleProj_cons_ne {n : ℕ} {C : Fin n → CRDT.{u, v}} {i j : Fin n} (hij : j ≠ i)
    (p : (C j).Op) (a : List ((k : Fin n) × (C k).Op)) :
    tupleProj (C := C) i (⟨j, p⟩ :: a) = tupleProj (C := C) i a := by
  simp [tupleProj, hij]

theorem tupleProj_append {n : ℕ} {C : Fin n → CRDT.{u, v}} (i : Fin n)
    (a b : List ((j : Fin n) × (C j).Op)) :
    tupleProj (C := C) i (a ++ b) = tupleProj (C := C) i a ++ tupleProj (C := C) i b := by
  simp [tupleProj, List.filterMap_append]

/-- Embed an action of the `i`-th component into the `n`-tuple CRDT. -/
@[expose]
def tupleEmbed {n : ℕ} {C : Fin n → CRDT.{u, v}} (i : Fin n) (a : List (C i).Op) :
    List ((j : Fin n) × (C j).Op) :=
  a.map (Sigma.mk i)

@[simp]
theorem tupleProj_tupleEmbed_self {n : ℕ} {C : Fin n → CRDT.{u, v}} (i : Fin n)
    (a : List (C i).Op) :
    tupleProj (C := C) i (tupleEmbed (C := C) i a) = a := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    change tupleProj (C := C) i (⟨i, p⟩ :: tupleEmbed (C := C) i a) = p :: a
    rw [tupleProj_cons_self, ih]

theorem tupleProj_tupleEmbed_ne {n : ℕ} {C : Fin n → CRDT.{u, v}} {i j : Fin n} (hij : j ≠ i)
    (a : List (C j).Op) :
    tupleProj (C := C) i (tupleEmbed (C := C) j a) = [] := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    change tupleProj (C := C) i (⟨j, p⟩ :: tupleEmbed (C := C) j a) = []
    rw [tupleProj_cons_ne hij, ih]

/-- Step function for the `n`-ary tuple construction of CRDTs. -/
@[expose]
def tupleStep {n : ℕ} (C : Fin n → CRDT.{u, v}) (s : ∀ i : Fin n, (C i).State)
    (op : (i : Fin n) × (C i).Op) : Option (∀ i : Fin n, (C i).State) :=
  ((C op.1).step (s op.1) op.2).map (Function.update s op.1)

theorem applyActionAux_tupleStep_eq_some_iff {n : ℕ} (C : Fin n → CRDT.{u, v})
    (s t : ∀ i : Fin n, (C i).State) (a : List ((i : Fin n) × (C i).Op)) :
    applyActionAux (tupleStep C) s a = some t ↔
      ∀ i : Fin n, (C i).applyAction (s i) (tupleProj (C := C) i a) = some (t i) := by
  induction a generalizing s with
  | nil =>
    simp [funext_iff]
  | cons x a ih =>
    rcases x with ⟨j, p⟩
    simp only [applyActionAux_cons, tupleStep, Option.bind_eq_some_iff, Option.map_eq_some_iff]
    constructor
    · rintro ⟨s', ⟨sj', hsj', rfl⟩, ha⟩ i
      have hi := (ih (Function.update s j sj')).1 ha i
      by_cases hij : j = i
      · subst hij
        rw [tupleProj_cons_self, applyAction_cons]
        simpa [hsj'] using hi
      · rw [tupleProj_cons_ne hij]
        simpa [Function.update_of_ne (Ne.symm hij)] using hi
    · intro hall
      have hj := hall j
      rw [tupleProj_cons_self, applyAction_cons, Option.bind_eq_some_iff] at hj
      rcases hj with ⟨sj', hsj', haj⟩
      refine ⟨Function.update s j sj', ⟨sj', hsj', rfl⟩, (ih _).2 ?_⟩
      intro i
      by_cases hij : i = j
      · subst hij
        simpa using haj
      · have hi := hall i
        rw [tupleProj_cons_ne (Ne.symm hij)] at hi
        simpa [Function.update_of_ne hij] using hi

/-- Combine a family of actions on each coordinate `i : Fin n` into a single tuple action. -/
@[expose]
def tupleAssemble {n : ℕ} {C : Fin n → CRDT.{u, v}} (a : ∀ i : Fin n, List (C i).Op) :
    List ((i : Fin n) × (C i).Op) :=
  (List.finRange n).flatMap (fun i ↦ tupleEmbed (C := C) i (a i))

theorem tupleProj_tupleAssemble {n : ℕ} {C : Fin n → CRDT.{u, v}}
    (a : ∀ i : Fin n, List (C i).Op) (i : Fin n) :
    tupleProj (C := C) i (tupleAssemble (C := C) a) = a i := by
  have hgen : ∀ (l : List (Fin n)), l.Nodup →
      tupleProj (C := C) i (l.flatMap (fun j ↦ tupleEmbed (C := C) j (a j))) =
        if i ∈ l then a i else [] := by
    intro l hl
    induction l with
    | nil => simp
    | cons j l ih =>
      rcases List.nodup_cons.1 hl with ⟨hjl, hl'⟩
      simp only [List.flatMap_cons, tupleProj_append, ih hl', List.mem_cons]
      by_cases hij : j = i
      · subst hij
        simp [hjl]
      · have hne : i ≠ j := Ne.symm hij
        simp [tupleProj_tupleEmbed_ne hij, hne]
  have h := hgen (List.finRange n) (List.nodup_finRange n)
  simpa [tupleAssemble, List.mem_finRange] using h

/-- The `n`-ary tuple construction (Section 2.3): combines `n` independent CRDTs into a single
CRDT whose state is an `n`-tuple and whose primitive operations act independently on each
coordinate. -/
@[expose]
def tuple {n : ℕ} (C : Fin n → CRDT.{u, v}) : CRDT.{u, v} where
  State := ∀ i : Fin n, (C i).State
  init i := (C i).init
  Op := (i : Fin n) × (C i).Op
  finiteOps := @Finite.instSigma (Fin n) (fun i ↦ (C i).Op) inferInstance (fun i ↦ (C i).finiteOps)
  step := tupleStep C
  reachable s := by
    classical
    choose a ha using fun i ↦ (C i).reachable (s i)
    refine ⟨tupleAssemble (C := C) a, (applyActionAux_tupleStep_eq_some_iff C _ _ _).2 ?_⟩
    intro i
    rw [tupleProj_tupleAssemble]
    exact ha i
  commute := by
    intro s s₁ s₂ x y hx hy
    rcases x with ⟨i, p⟩
    rcases y with ⟨j, q⟩
    simp only [tupleStep, Option.map_eq_some_iff] at hx hy ⊢
    rcases hx with ⟨si, hsi, rfl⟩
    rcases hy with ⟨sj, hsj, rfl⟩
    by_cases hij : i = j
    · subst hij
      rcases (C i).commute hsi hsj with ⟨t, ht₁, ht₂⟩
      refine ⟨Function.update s i t, ⟨t, ?_, ?_⟩, ⟨t, ?_, ?_⟩⟩
      · simpa using ht₁
      · simp
      · simpa using ht₂
      · simp
    · refine ⟨Function.update (Function.update s i si) j sj, ⟨sj, ?_, rfl⟩, ⟨si, ?_, ?_⟩⟩
      · simpa [Function.update_of_ne (Ne.symm hij)] using hsj
      · simpa [Function.update_of_ne hij] using hsi
      · exact Function.update_comm (Ne.symm hij) sj si s

theorem tuple_step {n : ℕ} (C : Fin n → CRDT.{u, v}) (s : ∀ i : Fin n, (C i).State)
    (i : Fin n) (p : (C i).Op) :
    (CRDT.tuple C).step s ⟨i, p⟩ = ((C i).step (s i) p).map (Function.update s i) := rfl

theorem applyAction_tuple_eq_some_iff {n : ℕ} (C : Fin n → CRDT.{u, v})
    (s t : ∀ i : Fin n, (C i).State) (a : List ((i : Fin n) × (C i).Op)) :
    (CRDT.tuple C).applyAction s a = some t ↔
      ∀ i : Fin n, (C i).applyAction (s i) (tupleProj (C := C) i a) = some (t i) :=
  applyActionAux_tupleStep_eq_some_iff C s t a

/-- Step function for the binary product construction of CRDTs. -/
@[expose]
def prodStep (A : CRDT.{u₁, v₁}) (B : CRDT.{u₂, v₂})
    (s : A.State × B.State) (op : A.Op ⊕ B.Op) : Option (A.State × B.State) :=
  match op with
  | Sum.inl p => (A.step s.1 p).map (fun s₁' ↦ (s₁', s.2))
  | Sum.inr q => (B.step s.2 q).map (fun s₂' ↦ (s.1, s₂'))

private theorem applyActionAux_prodStep_inl (A : CRDT.{u₁, v₁}) (B : CRDT.{u₂, v₂})
    {u u' : A.State} (v : B.State) (l : List A.Op)
    (hl : applyActionAux A.step u l = some u') :
    applyActionAux (prodStep A B) (u, v) (l.map Sum.inl) = some (u', v) := by
  induction l generalizing u with
  | nil =>
    simp only [applyActionAux_nil, Option.some.injEq] at hl
    subst hl
    rfl
  | cons x l ih =>
    simp only [applyActionAux_cons, Option.bind_eq_some_iff] at hl
    rcases hl with ⟨u₁, hu₁, hl'⟩
    simp only [List.map_cons, applyActionAux_cons, prodStep, hu₁, Option.map_some,
      Option.bind_some]
    exact ih hl'

private theorem applyActionAux_prodStep_inr (A : CRDT.{u₁, v₁}) (B : CRDT.{u₂, v₂})
    (u : A.State) {v v' : B.State} (l : List B.Op)
    (hl : applyActionAux B.step v l = some v') :
    applyActionAux (prodStep A B) (u, v) (l.map Sum.inr) = some (u, v') := by
  induction l generalizing v with
  | nil =>
    simp only [applyActionAux_nil, Option.some.injEq] at hl
    subst hl
    rfl
  | cons y l ih =>
    simp only [applyActionAux_cons, Option.bind_eq_some_iff] at hl
    rcases hl with ⟨v₁, hv₁, hl'⟩
    simp only [List.map_cons, applyActionAux_cons, prodStep, hv₁, Option.map_some,
      Option.bind_some]
    exact ih hl'

/-- Binary tuple (product) construction of two CRDTs `A` and `B` (Section 2.3). -/
@[expose]
def prod (A : CRDT.{u₁, v₁}) (B : CRDT.{u₂, v₂}) : CRDT.{max u₁ u₂, max v₁ v₂} where
  State := A.State × B.State
  init := (A.init, B.init)
  Op := A.Op ⊕ B.Op
  finiteOps := @Finite.instSum A.Op B.Op A.finiteOps B.finiteOps
  step := prodStep A B
  reachable s := by
    rcases A.reachable s.1 with ⟨a, ha⟩
    rcases B.reachable s.2 with ⟨b, hb⟩
    refine ⟨a.map Sum.inl ++ b.map Sum.inr, ?_⟩
    rw [applyActionAux_append, applyActionAux_prodStep_inl A B B.init a ha]
    exact applyActionAux_prodStep_inr A B s.1 b hb
  commute := by
    intro s s₁ s₂ p q hp hq
    cases p with
    | inl p₁ =>
      cases q with
      | inl q₁ =>
        simp only [prodStep, Option.map_eq_some_iff] at hp hq ⊢
        rcases hp with ⟨a₁, ha₁, rfl⟩
        rcases hq with ⟨a₂, ha₂, rfl⟩
        rcases A.commute ha₁ ha₂ with ⟨t, ht₁, ht₂⟩
        exact ⟨(t, s.2), ⟨t, ht₁, rfl⟩, ⟨t, ht₂, rfl⟩⟩
      | inr q₂ =>
        simp only [prodStep, Option.map_eq_some_iff] at hp hq ⊢
        rcases hp with ⟨a₁, ha₁, rfl⟩
        rcases hq with ⟨b₂, hb₂, rfl⟩
        exact ⟨(a₁, b₂), ⟨b₂, hb₂, rfl⟩, ⟨a₁, ha₁, rfl⟩⟩
    | inr p₂ =>
      cases q with
      | inl q₁ =>
        simp only [prodStep, Option.map_eq_some_iff] at hp hq ⊢
        rcases hp with ⟨b₁, hb₁, rfl⟩
        rcases hq with ⟨a₂, ha₂, rfl⟩
        exact ⟨(a₂, b₁), ⟨a₂, ha₂, rfl⟩, ⟨b₁, hb₁, rfl⟩⟩
      | inr q₂ =>
        simp only [prodStep, Option.map_eq_some_iff] at hp hq ⊢
        rcases hp with ⟨b₁, hb₁, rfl⟩
        rcases hq with ⟨b₂, hb₂, rfl⟩
        rcases B.commute hb₁ hb₂ with ⟨t, ht₁, ht₂⟩
        exact ⟨(s.1, t), ⟨t, ht₁, rfl⟩, ⟨t, ht₂, rfl⟩⟩

end CRDT

namespace UndoableCRDT

/-- The `n`-ary tuple of undoable CRDTs is an undoable CRDT. -/
@[expose]
def tuple {n : ℕ} (C : Fin n → UndoableCRDT.{u, v}) : UndoableCRDT.{u, v} where
  toCRDT := CRDT.tuple (fun i ↦ (C i).toCRDT)
  undo := by
    intro (s : ∀ i : Fin n, (C i).State) x hx
    rcases x with ⟨i, p⟩
    rcases Option.isSome_iff_exists.1 hx with ⟨s', hs'⟩
    change ((C i).step (s i) p).map (Function.update s i) = some s' at hs'
    rcases Option.map_eq_some_iff.1 hs' with ⟨si', hsi', rfl⟩
    rcases (C i).undo (Option.isSome_iff_exists.2 ⟨si', hsi'⟩) with ⟨q, hq⟩
    refine ⟨CRDT.tupleEmbed (C := fun j ↦ (C j).toCRDT) i q, ?_⟩
    refine (CRDT.applyActionAux_tupleStep_eq_some_iff (fun j ↦ (C j).toCRDT) s s
      (⟨i, p⟩ :: CRDT.tupleEmbed (C := fun j ↦ (C j).toCRDT) i q)).2 ?_
    intro j
    by_cases hij : i = j
    · subst hij
      rw [CRDT.tupleProj_cons_self, CRDT.tupleProj_tupleEmbed_self]
      exact hq
    · rw [CRDT.tupleProj_cons_ne hij, CRDT.tupleProj_tupleEmbed_ne hij]
      rfl

/-- The binary product of two undoable CRDTs is an undoable CRDT. -/
@[expose]
def prod (A : UndoableCRDT.{u₁, v₁}) (B : UndoableCRDT.{u₂, v₂}) :
    UndoableCRDT.{max u₁ u₂, max v₁ v₂} where
  toCRDT := CRDT.prod A.toCRDT B.toCRDT
  undo := by
    intro s op hop
    rcases Option.isSome_iff_exists.1 hop with ⟨s', hs'⟩
    cases op with
    | inl p =>
      change (A.step s.1 p).map (fun s₁' ↦ (s₁', s.2)) = some s' at hs'
      rcases Option.map_eq_some_iff.1 hs' with ⟨a', ha', rfl⟩
      rcases A.undo (Option.isSome_iff_exists.2 ⟨a', ha'⟩) with ⟨q, hq⟩
      refine ⟨q.map Sum.inl, ?_⟩
      change applyActionAux (CRDT.prodStep A.toCRDT B.toCRDT) (s.1, s.2)
        ((p :: q).map Sum.inl) = some (s.1, s.2)
      exact CRDT.applyActionAux_prodStep_inl A.toCRDT B.toCRDT s.2 (p :: q) hq
    | inr p =>
      change (B.step s.2 p).map (fun s₂' ↦ (s.1, s₂')) = some s' at hs'
      rcases Option.map_eq_some_iff.1 hs' with ⟨b', hb', rfl⟩
      rcases B.undo (Option.isSome_iff_exists.2 ⟨b', hb'⟩) with ⟨q, hq⟩
      refine ⟨q.map Sum.inr, ?_⟩
      change applyActionAux (CRDT.prodStep A.toCRDT B.toCRDT) (s.1, s.2)
        ((p :: q).map Sum.inr) = some (s.1, s.2)
      exact CRDT.applyActionAux_prodStep_inr A.toCRDT B.toCRDT s.1 (p :: q) hq

end UndoableCRDT

/-! ### Counter and Modulo-Counter CRDTs (Section 1.1) -/

/-- Primitive operations for counter and modulo-counter CRDTs: increment and decrement. -/
inductive CounterOp : Type
  | inc
  | dec
  deriving DecidableEq

instance : Finite CounterOp :=
  Finite.of_equiv Bool
    { toFun := fun b ↦ if b then .inc else .dec
      invFun := fun | .inc => true | .dec => false
      left_inv := fun | true => rfl | false => rfl
      right_inv := fun | .inc => rfl | .dec => rfl }

/-- Delta contributed by a `CounterOp` (`+1` for `inc`, `-1` for `dec`). -/
@[expose]
def CounterOp.delta : CounterOp → ℤ
  | .inc => 1
  | .dec => -1

@[simp]
theorem CounterOp.delta_inc : CounterOp.delta .inc = 1 := rfl

@[simp]
theorem CounterOp.delta_dec : CounterOp.delta .dec = -1 := rfl

/-- Net integer change of a list of `CounterOp`s. -/
@[expose]
def CounterOp.sumDelta (a : List CounterOp) : ℤ :=
  (a.map CounterOp.delta).sum

@[simp]
theorem CounterOp.sumDelta_nil : CounterOp.sumDelta [] = 0 := rfl

@[simp]
theorem CounterOp.sumDelta_cons (p : CounterOp) (a : List CounterOp) :
    CounterOp.sumDelta (p :: a) = p.delta + CounterOp.sumDelta a := rfl

theorem CounterOp.sumDelta_append (a b : List CounterOp) :
    CounterOp.sumDelta (a ++ b) = CounterOp.sumDelta a + CounterOp.sumDelta b := by
  simp [CounterOp.sumDelta, List.map_append, List.sum_append]

private theorem applyActionAux_counterStep (s : ℤ) (a : List CounterOp) :
    applyActionAux (fun x p ↦ some (x + p.delta)) s a = some (s + CounterOp.sumDelta a) := by
  induction a generalizing s with
  | nil => simp
  | cons p a ih =>
    simp only [applyActionAux_cons, Option.bind_some, ih, CounterOp.sumDelta_cons]
    ring_nf

/-- The unbounded integer counter CRDT (Section 1.1): state `ℤ`, initial state `0`, operations
`inc` (`+1`) and `dec` (`-1`). -/
@[expose]
def counterCRDT : CRDT.{0, 0} where
  State := ℤ
  init := 0
  Op := CounterOp
  finiteOps := inferInstance
  step s p := some (s + p.delta)
  reachable s := by
    rcases Int.eq_nat_or_neg s with ⟨n, rfl | rfl⟩
    · refine ⟨List.replicate n .inc, ?_⟩
      rw [applyActionAux_counterStep]
      simp [CounterOp.sumDelta, CounterOp.delta]
    · refine ⟨List.replicate n .dec, ?_⟩
      rw [applyActionAux_counterStep]
      simp [CounterOp.sumDelta, CounterOp.delta]
  commute := by
    intro s s₁ s₂ p q hs₁ hs₂
    cases hs₁; cases hs₂
    exact ⟨s + p.delta + q.delta, rfl, by congr 1; ring⟩

/-- The unbounded integer counter as an `UndoableCRDT`. -/
@[expose]
def counterUndoableCRDT : UndoableCRDT.{0, 0} where
  toCRDT := counterCRDT
  undo := by
    intro (s : ℤ) (p : CounterOp) _
    cases p with
    | inc =>
      exact ⟨[.dec], (applyActionAux_counterStep s [.inc, .dec]).trans
        (congrArg some (by simp [CounterOp.sumDelta]))⟩
    | dec =>
      exact ⟨[.inc], (applyActionAux_counterStep s [.dec, .inc]).trans
        (congrArg some (by simp [CounterOp.sumDelta]))⟩

theorem counterCRDT_step (s : ℤ) (p : CounterOp) :
    counterCRDT.step s p = some (s + p.delta) := rfl

theorem applyAction_counterCRDT (s : ℤ) (a : List CounterOp) :
    counterCRDT.applyAction s a = some (s + CounterOp.sumDelta a) :=
  applyActionAux_counterStep s a

private theorem applyActionAux_modCounterStep (n : ℕ) (s : ZMod n) (a : List CounterOp) :
    applyActionAux (fun (x : ZMod n) (p : CounterOp) ↦ some (x + (p.delta : ZMod n))) s a =
      some (s + (CounterOp.sumDelta a : ZMod n)) := by
  induction a generalizing s with
  | nil => simp
  | cons p a ih =>
    simp only [applyActionAux_cons, Option.bind_some, ih, CounterOp.sumDelta_cons, Int.cast_add]
    ring_nf

/-- The modulo-`n` counter CRDT (Section 1.1) for `n > 0`: state `ZMod n`, initial state `0`,
operations `inc` (`+1 mod n`) and `dec` (`-1 mod n`). -/
@[expose]
def modCounterCRDT (n : ℕ) (hn : 0 < n) : CRDT.{0, 0} where
  State := ZMod n
  init := 0
  Op := CounterOp
  finiteOps := inferInstance
  step s p := some (s + (p.delta : ZMod n))
  reachable s := by
    have : NeZero n := ⟨Nat.ne_of_gt hn⟩
    refine ⟨List.replicate s.val .inc, ?_⟩
    rw [applyActionAux_modCounterStep]
    simp [CounterOp.sumDelta, CounterOp.delta]
  commute := by
    intro s s₁ s₂ p q hs₁ hs₂
    cases hs₁; cases hs₂
    exact ⟨s + (p.delta : ZMod n) + (q.delta : ZMod n), rfl, by congr 1; ring⟩

/-- The modulo-`n` counter (`n > 0`) as an `UndoableCRDT`. -/
@[expose]
def modCounterUndoableCRDT (n : ℕ) (hn : 0 < n) : UndoableCRDT.{0, 0} where
  toCRDT := modCounterCRDT n hn
  undo := by
    intro (s : ZMod n) (p : CounterOp) _
    cases p with
    | inc =>
      exact ⟨[.dec], (applyActionAux_modCounterStep n s [.inc, .dec]).trans
        (congrArg some (by simp [CounterOp.sumDelta]))⟩
    | dec =>
      exact ⟨[.inc], (applyActionAux_modCounterStep n s [.dec, .inc]).trans
        (congrArg some (by simp [CounterOp.sumDelta]))⟩

theorem modCounterCRDT_step (n : ℕ) (hn : 0 < n) (s : ZMod n) (p : CounterOp) :
    (modCounterCRDT n hn).step s p = some (s + (p.delta : ZMod n)) := rfl

theorem applyAction_modCounterCRDT (n : ℕ) (hn : 0 < n) (s : ZMod n) (a : List CounterOp) :
    (modCounterCRDT n hn).applyAction s a = some (s + (CounterOp.sumDelta a : ZMod n)) :=
  applyActionAux_modCounterStep n s a

/-- Specification of a single component in a tuple of counter and modulo-counter CRDTs: either an
unbounded integer counter (`ℤ`) or a modulo-`n` counter (`ZMod n`, `0 < n`). -/
inductive CounterSpec : Type
  | unbounded
  | modulo (n : ℕ) (hn : 0 < n)

namespace CounterSpec

/-- The `UndoableCRDT` realized by a `CounterSpec`. -/
@[expose]
def toUndoableCRDT : CounterSpec → UndoableCRDT.{0, 0}
  | .unbounded => counterUndoableCRDT
  | .modulo n hn => modCounterUndoableCRDT n hn

/-- The `CRDT` realized by a `CounterSpec`. -/
@[expose]
def toCRDT (c : CounterSpec) : CRDT.{0, 0} :=
  c.toUndoableCRDT.toCRDT

@[simp]
theorem toCRDT_unbounded : CounterSpec.unbounded.toCRDT = counterCRDT := rfl

@[simp]
theorem toCRDT_modulo (n : ℕ) (hn : 0 < n) :
    (CounterSpec.modulo n hn).toCRDT = modCounterCRDT n hn := rfl

/-- Predicate asserting that any modulo component has nontrivial modulus `n > 1`. -/
@[expose]
def IsNontrivial : CounterSpec → Prop
  | .unbounded => True
  | .modulo n _ => 1 < n

end CounterSpec

/-- A tuple of `k` counter and modulo-counter CRDTs indexed by `spec : Fin k → CounterSpec`. -/
@[expose]
def counterTupleUndoableCRDT {k : ℕ} (spec : Fin k → CounterSpec) : UndoableCRDT.{0, 0} :=
  UndoableCRDT.tuple (fun i ↦ (spec i).toUndoableCRDT)

/-- The underlying `CRDT` of a tuple of `k` counter and modulo-counter CRDTs. -/
@[expose]
def counterTupleCRDT {k : ℕ} (spec : Fin k → CounterSpec) : CRDT.{0, 0} :=
  (counterTupleUndoableCRDT spec).toCRDT

theorem counterTupleCRDT_step {k : ℕ} (spec : Fin k → CounterSpec)
    (s : ∀ i : Fin k, (spec i).toCRDT.State) (i : Fin k) (p : (spec i).toCRDT.Op) :
    (counterTupleCRDT spec).step (s : (counterTupleCRDT spec).State)
      (⟨i, p⟩ : (counterTupleCRDT spec).Op) =
      ((spec i).toCRDT.step (s i) p).map (Function.update s i) := rfl

end Papers.arxiv_2006_10494
