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

public import Papers.arxiv_2006_10494.Defs
public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.GroupTheory.Finiteness
import Mathlib.Basic.Finite.Set

/-!
# The Group of Actions of an Undoable CRDT

This module formalizes Sections 2.4, 2.5, and Proposition 3 of Section 2.6
and Appendix A of Stephen Dolan, "The Only Undoable CRDTs are Counters" (`arXiv:2006.10494`).

## Main definitions

- `Papers.arxiv_2006_10494.CRDT.ActionEquiv`: the partial equivalence relation `≡_s` on actions.
- `Papers.arxiv_2006_10494.ActionGroup`: the abelian group of actions `G_s = P* / ≡_s` at state
  `s`, equipped with `AddCommGroup` and `AddGroup.FG` instances.
- `Papers.arxiv_2006_10494.ActionGroup.evalEquiv`: canonical bijection `G_{s₀} ≃ S`.
- `Papers.arxiv_2006_10494.crdtEquivOfActionGroupEquiv`: CRDT equivalence induced by an
  isomorphism of action groups.

## Main results

- `Papers.arxiv_2006_10494.CRDT.fact_concat_binary`: Fact 1.
- `Papers.arxiv_2006_10494.CRDT.fact_action_twice`: Fact 2 (`s ⋅ a ok → s ⋅ aa ok`).
- `Papers.arxiv_2006_10494.UndoableCRDT.fact_undo_twice`: Fact 3
  (`s ⋅ a ok → (s ⋅ a) ⋅ a⁻¹_s a⁻¹_s ok`).
- `Papers.arxiv_2006_10494.UndoableCRDT.fact_undo_before`: Fact 4 (`s ⋅ a ok → s ⋅ a⁻¹_s ok`).
- `Papers.arxiv_2006_10494.UndoableCRDT.fact_inverses`: Fact 5.
- `Papers.arxiv_2006_10494.UndoableCRDT.fact_ab_bok`: Fact 6.
- `Papers.arxiv_2006_10494.instAddGroupFGActionGroup`: `G_s` is finitely generated.
- `Papers.arxiv_2006_10494.prop_iso`: Proposition 3.
-/

public section

namespace Papers.arxiv_2006_10494

universe u v u₁ v₁ u₂ v₂

/-! ### Partial Equivalence Relation `≡_s` and Facts 1–5 (Section 2.4) -/

namespace CRDT

/-- The partial equivalence relation `a ≡_s b` (Section 2.4): both `s ⋅ a` and `s ⋅ b` are
well-defined and yield the same state. -/
def ActionEquiv (C : CRDT.{u, v}) (s : C.State) (a b : List C.Op) : Prop :=
  ∃ t : C.State, C.applyAction s a = some t ∧ C.applyAction s b = some t

theorem actionEquiv_iff (C : CRDT.{u, v}) {s : C.State} {a b : List C.Op} :
    C.ActionEquiv s a b ↔
      C.actionOk s a ∧ C.actionOk s b ∧ C.applyAction s a = C.applyAction s b := by
  constructor
  · rintro ⟨t, ha, hb⟩
    exact ⟨C.actionOk_of_applyAction_eq_some ha, C.actionOk_of_applyAction_eq_some hb,
      ha.trans hb.symm⟩
  · rintro ⟨ha, _, heq⟩
    rcases (C.actionOk_iff_exists).1 ha with ⟨t, ht⟩
    exact ⟨t, ht, heq.symm.trans ht⟩

theorem ActionEquiv.symm {C : CRDT.{u, v}} {s : C.State} {a b : List C.Op}
    (h : C.ActionEquiv s a b) : C.ActionEquiv s b a :=
  let ⟨t, ha, hb⟩ := h
  ⟨t, hb, ha⟩

theorem ActionEquiv.trans {C : CRDT.{u, v}} {s : C.State} {a b c : List C.Op}
    (h₁ : C.ActionEquiv s a b) (h₂ : C.ActionEquiv s b c) : C.ActionEquiv s a c := by
  rcases h₁ with ⟨t₁, ha, hb₁⟩
  rcases h₂ with ⟨t₂, hb₂, hc⟩
  rw [hb₁] at hb₂
  cases hb₂
  exact ⟨t₁, ha, hc⟩

theorem actionEquiv_self_iff (C : CRDT.{u, v}) {s : C.State} {a : List C.Op} :
    C.ActionEquiv s a a ↔ C.actionOk s a := by
  rw [C.actionEquiv_iff]
  simp

theorem ActionEquiv.left_ok {C : CRDT.{u, v}} {s : C.State} {a b : List C.Op}
    (h : C.ActionEquiv s a b) : C.actionOk s a :=
  ((C.actionEquiv_iff).1 h).1

theorem ActionEquiv.right_ok {C : CRDT.{u, v}} {s : C.State} {a b : List C.Op}
    (h : C.ActionEquiv s a b) : C.actionOk s b :=
  ((C.actionEquiv_iff).1 h).2.1

/-- Fact 1: if `a₁ ≡_s b₁` and `a₂ ≡_s b₂`, then
`a₁ ++ a₂ ≡_s b₁ ++ b₂`. -/
theorem fact_concat_binary (C : CRDT.{u, v}) {s : C.State} {a₁ b₁ a₂ b₂ : List C.Op}
    (h₁ : C.ActionEquiv s a₁ b₁) (h₂ : C.ActionEquiv s a₂ b₂) :
    C.ActionEquiv s (a₁ ++ a₂) (b₁ ++ b₂) := by
  rcases h₁ with ⟨u₁, ha₁, hb₁⟩
  rcases h₂ with ⟨u₂, ha₂, hb₂⟩
  rcases C.commute_action_exists hb₁ ha₂ with ⟨t, hta, htb⟩
  have hba : C.applyAction s (a₁ ++ a₂) = some t :=
    (C.applyAction_append_eq_some_iff).2 ⟨u₁, ha₁, hta⟩
  have hb₂b₁ : C.applyAction s (b₂ ++ b₁) = some t :=
    (C.applyAction_append_eq_some_iff).2 ⟨u₂, hb₂, htb⟩
  have hcomm := (C.prop_commute (C.actionOk_of_applyAction_eq_some hb₁)
    (C.actionOk_of_applyAction_eq_some hb₂)).2.2
  exact ⟨t, hba, hcomm.trans hb₂b₁⟩

/-- Fact 2 (Section 2.4): if `s ⋅ a ok`, then `s ⋅ aa ok`. -/
theorem fact_action_twice (C : CRDT.{u, v}) {s : C.State} {a : List C.Op}
    (ha : C.actionOk s a) : C.actionOk s (a ++ a) :=
  (C.prop_commute ha ha).1

end CRDT

namespace UndoableCRDT

/-- General form of Fact 3: if `s ⋅ a = s'` and `s' ⋅ aInv = s`, then `s' ⋅ (aInv ++ aInv) ok`. -/
theorem fact_undo_twice_of_eq (C : UndoableCRDT.{u, v}) {s s' : C.State} {aInv : List C.Op}
    (hinv : C.toCRDT.applyAction s' aInv = some s) :
    C.toCRDT.actionOk s' (aInv ++ aInv) :=
  C.toCRDT.fact_action_twice (C.toCRDT.actionOk_of_applyAction_eq_some hinv)

/-- Fact 3 (Section 2.4): if `s ⋅ a ok`, then `(s ⋅ a) ⋅ a⁻¹_s a⁻¹_s ok`. -/
theorem fact_undo_twice (C : UndoableCRDT.{u, v}) {s : C.State} {a : List C.Op}
    (ha : C.toCRDT.actionOk s a) :
    C.toCRDT.actionOk (C.toCRDT.evalAction s a ha)
      (C.undoAction s a ha ++ C.undoAction s a ha) := by
  have hspec := C.applyAction_undoAction ha
  rcases (C.toCRDT.applyAction_append_eq_some_iff).1 hspec with ⟨s', hs', hinv⟩
  have heq : C.toCRDT.evalAction s a ha = s' :=
    C.toCRDT.evalAction_eq_of_applyAction_eq_some ha hs'
  rw [heq]
  exact C.fact_undo_twice_of_eq hinv

/-- General form of Fact 4: if `s ⋅ (a ++ aInv) = s`, then `s ⋅ aInv ok`. -/
theorem fact_undo_before_of_eq (C : UndoableCRDT.{u, v}) {s : C.State} {a aInv : List C.Op}
    (hinv : C.toCRDT.applyAction s (a ++ aInv) = some s) :
    C.toCRDT.actionOk s aInv := by
  rcases (C.toCRDT.applyAction_append_eq_some_iff).1 hinv with ⟨s', _, hs'⟩
  have htwice := C.fact_undo_twice_of_eq hs'
  exact C.toCRDT.actionOk_right_of_append hs' htwice

/-- Fact 4 (Section 2.4): if `s ⋅ a ok`, then `s ⋅ a⁻¹_s ok`. -/
theorem fact_undo_before (C : UndoableCRDT.{u, v}) {s : C.State} {a : List C.Op}
    (ha : C.toCRDT.actionOk s a) :
    C.toCRDT.actionOk s (C.undoAction s a ha) :=
  C.fact_undo_before_of_eq (C.applyAction_undoAction ha)

/-- General form of Fact 5: if `s ⋅ (a ++ aInv) = s`, then
`aInv ++ a ≡_s a ++ aInv` and `a ++ aInv ≡_s []`. -/
theorem fact_inverses_of_eq (C : UndoableCRDT.{u, v}) {s : C.State} {a aInv : List C.Op}
    (hinv : C.toCRDT.applyAction s (a ++ aInv) = some s) :
    C.toCRDT.ActionEquiv s (aInv ++ a) (a ++ aInv) ∧
      C.toCRDT.ActionEquiv s (a ++ aInv) [] := by
  have ha : C.toCRDT.actionOk s a :=
    C.toCRDT.actionOk_left_of_append (C.toCRDT.actionOk_of_applyAction_eq_some hinv)
  have haInv : C.toCRDT.actionOk s aInv := C.fact_undo_before_of_eq hinv
  have hcomm := (C.toCRDT.prop_commute haInv ha).2.2
  exact ⟨⟨s, hcomm.trans hinv, hinv⟩, ⟨s, hinv, rfl⟩⟩

/-- Fact 5: if `s ⋅ a ok`, then
`a⁻¹_s ++ a ≡_s a ++ a⁻¹_s` and `a ++ a⁻¹_s ≡_s []`. -/
theorem fact_inverses (C : UndoableCRDT.{u, v}) {s : C.State} {a : List C.Op}
    (ha : C.toCRDT.actionOk s a) :
    C.toCRDT.ActionEquiv s (C.undoAction s a ha ++ a) (a ++ C.undoAction s a ha) ∧
      C.toCRDT.ActionEquiv s (a ++ C.undoAction s a ha) [] :=
  C.fact_inverses_of_eq (C.applyAction_undoAction ha)

end UndoableCRDT

/-! ### The Abelian Group of Actions `G_s = P* / ≡_s` -/

/-- Valid actions at state `s`: pairs `⟨a, ha⟩` with `s ⋅ a ok`. -/
abbrev ValidAction (C : UndoableCRDT.{u, v}) (s : C.State) : Type v :=
  { a : List C.Op // C.toCRDT.actionOk s a }

/-- The equivalence relation induced by `≡_s` on valid actions at state `s`. -/
@[expose]
def actionSetoid (C : UndoableCRDT.{u, v}) (s : C.State) : Setoid (ValidAction C s) where
  r x y := C.toCRDT.ActionEquiv s x.1 y.1
  iseqv :=
    { refl := fun x ↦ (C.toCRDT.actionEquiv_self_iff).2 x.2
      symm := fun h ↦ h.symm
      trans := fun h₁ h₂ ↦ h₁.trans h₂ }

/-- The group of actions `G_s = P* / ≡_s` of an undoable CRDT `C` at state `s` (Section 2.4). -/
@[expose]
def ActionGroup (C : UndoableCRDT.{u, v}) (s : C.State) : Type v :=
  Quotient (actionSetoid C s)

namespace ActionGroup

/-- Canonical quotient map sending a valid action `a` at `s` to its class `[a] ∈ G_s`. -/
@[expose]
def mk (C : UndoableCRDT.{u, v}) (s : C.State) (a : List C.Op) (ha : C.toCRDT.actionOk s a) :
    ActionGroup C s :=
  Quotient.mk (actionSetoid C s) ⟨a, ha⟩

theorem ind {C : UndoableCRDT.{u, v}} {s : C.State} {p : ActionGroup C s → Prop}
    (h : ∀ (a : List C.Op) (ha : C.toCRDT.actionOk s a), p (mk C s a ha))
    (g : ActionGroup C s) : p g :=
  Quotient.inductionOn g fun ⟨a, ha⟩ ↦ h a ha

theorem mk_eq_mk_iff {C : UndoableCRDT.{u, v}} {s : C.State} {a b : List C.Op}
    (ha : C.toCRDT.actionOk s a) (hb : C.toCRDT.actionOk s b) :
    mk C s a ha = mk C s b hb ↔ C.toCRDT.applyAction s a = C.toCRDT.applyAction s b := by
  change Quotient.mk (actionSetoid C s) ⟨a, ha⟩ = Quotient.mk (actionSetoid C s) ⟨b, hb⟩ ↔ _
  rw [@Quotient.eq _ (actionSetoid C s)]
  change C.toCRDT.ActionEquiv s a b ↔ _
  rw [C.toCRDT.actionEquiv_iff]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨ha, hb, h⟩⟩

/-- Equivalent valid actions at state `s` have equivalent undo actions. -/
theorem undoAction_equiv {C : UndoableCRDT.{u, v}} {s : C.State} {a b : List C.Op}
    (ha : C.toCRDT.actionOk s a) (hb : C.toCRDT.actionOk s b)
    (hab : C.toCRDT.ActionEquiv s a b) :
    C.toCRDT.ActionEquiv s (C.undoAction s a ha) (C.undoAction s b hb) := by
  have hinv_a := C.fact_inverses ha
  have hinv_b := C.fact_inverses hb
  have hstep₁ : C.toCRDT.ActionEquiv s (C.undoAction s a ha ++ [])
      (C.undoAction s a ha ++ (b ++ C.undoAction s b hb)) :=
    C.toCRDT.fact_concat_binary ((C.toCRDT.actionEquiv_self_iff).2 (C.fact_undo_before ha))
      hinv_b.2.symm
  have hstep₂ : C.toCRDT.ActionEquiv s (C.undoAction s a ha ++ (b ++ C.undoAction s b hb))
      ((C.undoAction s a ha ++ a) ++ C.undoAction s b hb) := by
    rw [← List.append_assoc]
    exact C.toCRDT.fact_concat_binary
      (C.toCRDT.fact_concat_binary ((C.toCRDT.actionEquiv_self_iff).2 (C.fact_undo_before ha))
        hab.symm)
      ((C.toCRDT.actionEquiv_self_iff).2 (C.fact_undo_before hb))
  have hstep₃ : C.toCRDT.ActionEquiv s ((C.undoAction s a ha ++ a) ++ C.undoAction s b hb)
      ([] ++ C.undoAction s b hb) :=
    C.toCRDT.fact_concat_binary (hinv_a.1.trans hinv_a.2)
      ((C.toCRDT.actionEquiv_self_iff).2 (C.fact_undo_before hb))
  simpa using (hstep₁.trans hstep₂).trans hstep₃

instance instZero (C : UndoableCRDT.{u, v}) (s : C.State) : Zero (ActionGroup C s) where
  zero := mk C s [] (C.toCRDT.actionOk_nil s)

instance instAdd (C : UndoableCRDT.{u, v}) (s : C.State) : Add (ActionGroup C s) where
  add := @Quotient.lift₂ _ _ _ (actionSetoid C s) (actionSetoid C s)
    (fun (x y : ValidAction C s) ↦
      mk C s (x.1 ++ y.1) (C.toCRDT.prop_commute x.2 y.2).1)
    (fun _ _ _ _ hx hy ↦ Quotient.sound (C.toCRDT.fact_concat_binary hx hy))

noncomputable instance instNeg (C : UndoableCRDT.{u, v}) (s : C.State) : Neg (ActionGroup C s) where
  neg := @Quotient.lift _ _ (actionSetoid C s)
    (fun (x : ValidAction C s) ↦ mk C s (C.undoAction s x.1 x.2) (C.fact_undo_before x.2))
    (fun x y hxy ↦ Quotient.sound (undoAction_equiv x.2 y.2 hxy))

/-- The abelian group structure (`AddCommGroup`) on `ActionGroup C s`, where `0` is the empty
action `[]`, `+` is action concatenation `++`, and `-` is action undo `a⁻¹_s`. -/
noncomputable instance instAddCommGroup (C : UndoableCRDT.{u, v}) (s : C.State) :
    AddCommGroup (ActionGroup C s) where
  add_assoc g₁ g₂ g₃ :=
    Quotient.inductionOn₃ g₁ g₂ g₃ fun ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩ ↦ by
      change mk C s ((a ++ b) ++ c) _ = mk C s (a ++ (b ++ c)) _
      rw [mk_eq_mk_iff, List.append_assoc]
  zero_add g :=
    Quotient.inductionOn g fun ⟨a, ha⟩ ↦ by
      change mk C s ([] ++ a) _ = mk C s a ha
      rw [mk_eq_mk_iff]
      rfl
  add_zero g :=
    Quotient.inductionOn g fun ⟨a, ha⟩ ↦ by
      change mk C s (a ++ []) _ = mk C s a ha
      rw [mk_eq_mk_iff, List.append_nil]
  add_comm g₁ g₂ :=
    Quotient.inductionOn₂ g₁ g₂ fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      change mk C s (a ++ b) _ = mk C s (b ++ a) _
      rw [mk_eq_mk_iff]
      exact (C.toCRDT.prop_commute ha hb).2.2
  neg_add_cancel g :=
    Quotient.inductionOn g fun ⟨a, ha⟩ ↦ by
      change mk C s (C.undoAction s a ha ++ a) _ = mk C s [] (C.toCRDT.actionOk_nil s)
      apply Quotient.sound
      have hinv := C.fact_inverses ha
      exact hinv.1.trans hinv.2
  nsmul := nsmulRec
  zsmul := zsmulRec

@[simp]
theorem mk_nil (C : UndoableCRDT.{u, v}) (s : C.State) :
    mk C s [] (C.toCRDT.actionOk_nil s) = 0 := rfl

theorem mk_append {C : UndoableCRDT.{u, v}} {s : C.State} {a b : List C.Op}
    (ha : C.toCRDT.actionOk s a) (hb : C.toCRDT.actionOk s b)
    (hab : C.toCRDT.actionOk s (a ++ b)) :
    mk C s (a ++ b) hab = mk C s a ha + mk C s b hb := by
  change mk C s (a ++ b) hab = mk C s (a ++ b) _
  rw [mk_eq_mk_iff]

theorem mk_undoAction {C : UndoableCRDT.{u, v}} {s : C.State} {a : List C.Op}
    (ha : C.toCRDT.actionOk s a) :
    mk C s (C.undoAction s a ha) (C.fact_undo_before ha) = -mk C s a ha := rfl

theorem mk_nsmul {C : UndoableCRDT.{u, v}} {s : C.State} {a : List C.Op}
    (ha : C.toCRDT.actionOk s a) (k : ℕ) :
    ∃ hk : C.toCRDT.actionOk s (List.replicate k a).flatten,
      mk C s (List.replicate k a).flatten hk = k • mk C s a ha := by
  induction k with
  | zero =>
    exact ⟨C.toCRDT.actionOk_nil s, by simp⟩
  | succ k ih =>
    rcases ih with ⟨hk, heq⟩
    have hsucc : C.toCRDT.actionOk s (a ++ (List.replicate k a).flatten) :=
      (C.toCRDT.prop_commute ha hk).1
    refine ⟨by simpa [List.replicate_succ] using hsucc, ?_⟩
    have h1 : mk C s (List.replicate (k + 1) a).flatten (by simpa [List.replicate_succ] using hsucc)
        = mk C s (a ++ (List.replicate k a).flatten) hsucc := by
      rw [mk_eq_mk_iff]
      simp [List.replicate_succ]
    rw [h1, mk_append ha hk hsucc, heq, add_comm, succ_nsmul]

/-- Evaluation map `G_s → S` sending `[a]` to `s ⋅ a`. -/
@[expose]
def eval {C : UndoableCRDT.{u, v}} {s : C.State} : ActionGroup C s → C.State :=
  Quotient.lift (fun x : ValidAction C s ↦ C.toCRDT.evalAction s x.1 x.2)
    (fun x y hxy ↦ by
      have heq := ((C.toCRDT.actionEquiv_iff).1 hxy).2.2
      have hx := C.toCRDT.applyAction_eq_some_evalAction x.2
      have hy := C.toCRDT.applyAction_eq_some_evalAction y.2
      rw [hx, hy] at heq
      exact Option.some.inj heq)

theorem eval_mk {C : UndoableCRDT.{u, v}} {s : C.State} {a : List C.Op}
    (ha : C.toCRDT.actionOk s a) :
    (mk C s a ha).eval = C.toCRDT.evalAction s a ha := rfl

theorem applyAction_eq_some_eval_mk {C : UndoableCRDT.{u, v}} {s : C.State} {a : List C.Op}
    (ha : C.toCRDT.actionOk s a) :
    C.toCRDT.applyAction s a = some (mk C s a ha).eval :=
  C.toCRDT.applyAction_eq_some_evalAction ha

@[simp]
theorem eval_zero (C : UndoableCRDT.{u, v}) (s : C.State) :
    (0 : ActionGroup C s).eval = s := rfl

theorem eval_injective (C : UndoableCRDT.{u, v}) (s : C.State) :
    Function.Injective (eval (C := C) (s := s)) := by
  intro g₁ g₂
  refine ind (p := fun g ↦ g.eval = g₂.eval → g = g₂) (fun a ha ↦ ?_) g₁
  refine ind (p := fun g ↦ (mk C s a ha).eval = g.eval → mk C s a ha = g) (fun b hb ↦ ?_) g₂
  intro hev
  rw [mk_eq_mk_iff]
  rw [applyAction_eq_some_eval_mk ha, applyAction_eq_some_eval_mk hb, hev]

theorem eval_surjective_init (C : UndoableCRDT.{u, v}) :
    Function.Surjective (eval (C := C) (s := C.init)) := by
  intro t
  rcases C.reachable t with ⟨a, ha⟩
  have hok : C.toCRDT.actionOk C.init a := C.toCRDT.actionOk_of_applyAction_eq_some ha
  refine ⟨mk C C.init a hok, ?_⟩
  exact C.toCRDT.evalAction_eq_of_applyAction_eq_some hok ha

/-- Canonical bijection `G_{s₀} ≃ S` between the group of actions at the initial state and the
abstract state space `S`. -/
@[expose]
noncomputable def evalEquiv (C : UndoableCRDT.{u, v}) : ActionGroup C C.init ≃ C.State :=
  Equiv.ofBijective (eval (C := C) (s := C.init))
    ⟨eval_injective C C.init, eval_surjective_init C⟩

@[simp]
theorem evalEquiv_apply (C : UndoableCRDT.{u, v}) (g : ActionGroup C C.init) :
    evalEquiv C g = g.eval := rfl

@[simp]
theorem evalEquiv_zero (C : UndoableCRDT.{u, v}) :
    evalEquiv C 0 = C.init := rfl

theorem applyAction_eval_eq_some_add {C : UndoableCRDT.{u, v}} {s : C.State}
    (g : ActionGroup C s) {b : List C.Op} (hb : C.toCRDT.actionOk s b) :
    C.toCRDT.applyAction g.eval b = some (g + mk C s b hb).eval := by
  refine ind (p := fun g ↦ C.toCRDT.applyAction g.eval b = some (g + mk C s b hb).eval)
    (fun a ha ↦ ?_) g
  have hab : C.toCRDT.actionOk s (a ++ b) := (C.toCRDT.prop_commute ha hb).1
  have h1 : C.toCRDT.applyAction s (a ++ b) = some (mk C s (a ++ b) hab).eval :=
    applyAction_eq_some_eval_mk hab
  rw [C.toCRDT.applyAction_append_eq_some_iff] at h1
  rcases h1 with ⟨s', hs', hb'⟩
  have heq : s' = (mk C s a ha).eval := by
    have h2 := applyAction_eq_some_eval_mk ha
    rw [h2] at hs'
    exact Option.some.inj hs'.symm
  rw [← heq, hb', mk_append ha hb hab]

/-- Pick a representative valid action in `P*` for any element `g ∈ G_s`. -/
noncomputable def rep {C : UndoableCRDT.{u, v}} {s : C.State} (g : ActionGroup C s) :
    List C.Op :=
  (Quotient.exists_rep g).choose.1

theorem rep_ok {C : UndoableCRDT.{u, v}} {s : C.State} (g : ActionGroup C s) :
    C.toCRDT.actionOk s g.rep :=
  (Quotient.exists_rep g).choose.2

@[simp]
theorem mk_rep {C : UndoableCRDT.{u, v}} {s : C.State} (g : ActionGroup C s) :
    mk C s g.rep g.rep_ok = g :=
  (Quotient.exists_rep g).choose_spec

theorem applyAction_rep {C : UndoableCRDT.{u, v}} {s : C.State} (g : ActionGroup C s) :
    C.toCRDT.applyAction s g.rep = some g.eval := by
  have h := applyAction_eq_some_eval_mk g.rep_ok
  simpa [mk_rep] using h

end ActionGroup

/-! ### `G_s` is Finitely Generated (Section 2.5) -/

namespace UndoableCRDT

/-- Fact 6: if `s ⋅ ab ok`, then `s ⋅ b ok`. -/
theorem fact_ab_bok (C : UndoableCRDT.{u, v}) {s : C.State} {a b : List C.Op}
    (hab : C.toCRDT.actionOk s (a ++ b)) : C.toCRDT.actionOk s b := by
  have ha : C.toCRDT.actionOk s a := C.toCRDT.actionOk_left_of_append hab
  have haInv : C.toCRDT.actionOk s (C.undoAction s a ha) := C.fact_undo_before ha
  have hcomm : C.toCRDT.actionOk s (C.undoAction s a ha ++ (a ++ b)) :=
    (C.toCRDT.prop_commute haInv hab).1
  rw [← List.append_assoc] at hcomm
  have hinv := C.fact_inverses ha
  have hleft : C.toCRDT.applyAction s (C.undoAction s a ha ++ a) = some s := by
    rcases hinv.1.trans hinv.2 with ⟨t, ht₁, ht₂⟩
    simp only [CRDT.applyAction_nil, Option.some.injEq] at ht₂
    subst ht₂
    exact ht₁
  exact C.toCRDT.actionOk_right_of_append hleft hcomm

/-- Every primitive operation occurring in an action valid at `s` is itself valid at `s`. -/
theorem opOk_of_mem_actionOk (C : UndoableCRDT.{u, v}) {s : C.State} {a : List C.Op} {p : C.Op}
    (ha : C.toCRDT.actionOk s a) (hp : p ∈ a) : C.toCRDT.opOk s p := by
  rcases List.append_of_mem hp with ⟨u, v, rfl⟩
  have huv : C.toCRDT.actionOk s ((u ++ [p]) ++ v) := by
    simpa [List.append_assoc] using ha
  have hup : C.toCRDT.actionOk s (u ++ [p]) := C.toCRDT.actionOk_left_of_append huv
  have hp_sing : C.toCRDT.actionOk s [p] := C.fact_ab_bok hup
  exact (C.toCRDT.actionOk_singleton s p).1 hp_sing

end UndoableCRDT

/-- The set of primitive-operation generators `P / ≡_s` of `ActionGroup C s`. -/
def actionGroupGenerators (C : UndoableCRDT.{u, v}) (s : C.State) : Set (ActionGroup C s) :=
  { g | ∃ (p : C.Op) (hp : C.toCRDT.opOk s p),
      g = ActionGroup.mk C s [p] ((C.toCRDT.actionOk_singleton s p).2 hp) }

theorem actionGroupGenerators_finite (C : UndoableCRDT.{u, v}) (s : C.State) :
    (actionGroupGenerators C s).Finite := by
  have hsub : actionGroupGenerators C s ⊆
      Set.range (fun x : { p : C.Op // C.toCRDT.opOk s p } ↦
        ActionGroup.mk C s [x.1] ((C.toCRDT.actionOk_singleton s x.1).2 x.2)) := by
    rintro g ⟨p, hp, rfl⟩
    exact ⟨⟨p, hp⟩, rfl⟩
  exact (Set.finite_range _).subset hsub

/-- Section 2.5: `G_s` is generated by the primitive operations valid in state `s`. -/
theorem actionGroup_closure_generators (C : UndoableCRDT.{u, v}) (s : C.State) :
    AddSubgroup.closure (actionGroupGenerators C s) = ⊤ := by
  rw [eq_top_iff]
  intro g _
  refine ActionGroup.ind (fun a ha ↦ ?_) g
  induction a with
  | nil =>
    rw [ActionGroup.mk_nil]
    exact zero_mem _
  | cons p a ih =>
    have hp : C.toCRDT.opOk s p := C.opOk_of_mem_actionOk ha (by simp)
    have hp_ok : C.toCRDT.actionOk s [p] := (C.toCRDT.actionOk_singleton s p).2 hp
    have ha_ok : C.toCRDT.actionOk s a := C.fact_ab_bok (a := [p]) (b := a) ha
    have hsplit : ActionGroup.mk C s (p :: a) ha =
        ActionGroup.mk C s [p] hp_ok + ActionGroup.mk C s a ha_ok :=
      ActionGroup.mk_append hp_ok ha_ok ha
    rw [hsplit]
    exact add_mem (AddSubgroup.subset_closure ⟨p, hp, rfl⟩) (ih ha_ok)

/-- Section 2.5: the group of actions `G_s` of any undoable CRDT is finitely generated. -/
instance instAddGroupFGActionGroup (C : UndoableCRDT.{u, v}) (s : C.State) :
    AddGroup.FG (ActionGroup C s) := by
  classical
  refine AddGroup.fg_iff.2 ⟨actionGroupGenerators C s, actionGroup_closure_generators C s,
    actionGroupGenerators_finite C s⟩

/-! ### Proposition 3: Isomorphic Action Groups Imply Equivalent CRDTs -/

private theorem opOk_init_of_step {C : UndoableCRDT.{u, v}} {s t : C.State} {p : C.Op}
    (hstep : C.step s p = some t) : C.toCRDT.opOk C.init p := by
  rcases C.reachable s with ⟨a, ha⟩
  have hap : C.toCRDT.applyAction C.init (a ++ [p]) = some t :=
    (C.toCRDT.applyAction_append_eq_some_iff).2 ⟨s, ha, by simpa using hstep⟩
  have hok : C.toCRDT.actionOk C.init [p] :=
    C.fact_ab_bok (C.toCRDT.actionOk_of_applyAction_eq_some hap)
  exact (C.toCRDT.actionOk_singleton C.init p).1 hok

/-- Constructive equivalence of two undoable CRDTs induced by an isomorphism `ψ : G_{s₀} ≃+ G_{s₀'}`
of their groups of actions at their initial states (Appendix A, proof of ). -/
noncomputable def crdtEquivOfActionGroupEquiv
    {C₁ : UndoableCRDT.{u₁, v₁}} {C₂ : UndoableCRDT.{u₂, v₂}}
    (ψ : ActionGroup C₁ C₁.init ≃+ ActionGroup C₂ C₂.init) :
    CRDTEquiv C₁.toCRDT C₂.toCRDT := by
  classical
  let φ : C₁.State ≃ C₂.State :=
    (ActionGroup.evalEquiv C₁).symm.trans (ψ.toEquiv.trans (ActionGroup.evalEquiv C₂))
  let mapOp : C₁.Op → List C₂.Op := fun p ↦
    if hp : C₁.toCRDT.opOk C₁.init p then
      (ψ (ActionGroup.mk C₁ C₁.init [p] ((C₁.toCRDT.actionOk_singleton C₁.init p).2 hp))).rep
    else []
  let invMapOp : C₂.Op → List C₁.Op := fun p' ↦
    if hp' : C₂.toCRDT.opOk C₂.init p' then
      (ψ.symm (ActionGroup.mk C₂ C₂.init [p']
        ((C₂.toCRDT.actionOk_singleton C₂.init p').2 hp'))).rep
    else []
  refine
    { stateEquiv := φ
      mapOp := mapOp
      invMapOp := invMapOp
      map_init := ?_
      map_step := ?_
      invMap_step := ?_ }
  · have h0 : (ActionGroup.evalEquiv C₁).symm C₁.init = 0 :=
      (ActionGroup.evalEquiv C₁).symm_apply_eq.2 rfl
    simp [φ, h0]
  · intro s t p hstep
    have hp : C₁.toCRDT.opOk C₁.init p := opOk_init_of_step hstep
    have hp_ok : C₁.toCRDT.actionOk C₁.init [p] :=
      (C₁.toCRDT.actionOk_singleton C₁.init p).2 hp
    set g : ActionGroup C₁ C₁.init := (ActionGroup.evalEquiv C₁).symm s
    have hgeval : g.eval = s := (ActionGroup.evalEquiv C₁).apply_symm_apply s
    have hgt : g + ActionGroup.mk C₁ C₁.init [p] hp_ok = (ActionGroup.evalEquiv C₁).symm t := by
      apply (ActionGroup.evalEquiv C₁).injective
      have h1 := ActionGroup.applyAction_eval_eq_some_add g hp_ok
      rw [hgeval, CRDT.applyAction_singleton, hstep] at h1
      simpa using Option.some.inj h1.symm
    have hmap : mapOp p = (ψ (ActionGroup.mk C₁ C₁.init [p] hp_ok)).rep := by
      simp [mapOp, hp]
    rw [hmap]
    have happly := ActionGroup.applyAction_eval_eq_some_add (ψ g)
      (ψ (ActionGroup.mk C₁ C₁.init [p] hp_ok)).rep_ok
    rw [ActionGroup.mk_rep, ← map_add, hgt] at happly
    simpa [φ, g] using happly
  · intro s' t' p' hstep'
    have hp' : C₂.toCRDT.opOk C₂.init p' := opOk_init_of_step hstep'
    have hp'_ok : C₂.toCRDT.actionOk C₂.init [p'] :=
      (C₂.toCRDT.actionOk_singleton C₂.init p').2 hp'
    set g' : ActionGroup C₂ C₂.init := (ActionGroup.evalEquiv C₂).symm s'
    have hg'eval : g'.eval = s' := (ActionGroup.evalEquiv C₂).apply_symm_apply s'
    have hgt' : g' + ActionGroup.mk C₂ C₂.init [p'] hp'_ok =
        (ActionGroup.evalEquiv C₂).symm t' := by
      apply (ActionGroup.evalEquiv C₂).injective
      have h1 := ActionGroup.applyAction_eval_eq_some_add g' hp'_ok
      rw [hg'eval, CRDT.applyAction_singleton, hstep'] at h1
      simpa using Option.some.inj h1.symm
    have hmap' : invMapOp p' = (ψ.symm (ActionGroup.mk C₂ C₂.init [p'] hp'_ok)).rep := by
      simp [invMapOp, hp']
    rw [hmap']
    have happly := ActionGroup.applyAction_eval_eq_some_add (ψ.symm g')
      (ψ.symm (ActionGroup.mk C₂ C₂.init [p'] hp'_ok)).rep_ok
    rw [ActionGroup.mk_rep, ← map_add, hgt'] at happly
    simpa [φ, g'] using happly

/-- Proposition 3: if the groups of actions `G_{s₀}` and `G_{s₀'}` of two
undoable CRDTs are isomorphic, then the CRDTs are equivalent. -/
theorem prop_iso {C₁ : UndoableCRDT.{u₁, v₁}} {C₂ : UndoableCRDT.{u₂, v₂}}
    (ψ : ActionGroup C₁ C₁.init ≃+ ActionGroup C₂ C₂.init) :
    Nonempty (CRDTEquiv C₁.toCRDT C₂.toCRDT) :=
  ⟨crdtEquivOfActionGroupEquiv ψ⟩

end Papers.arxiv_2006_10494
