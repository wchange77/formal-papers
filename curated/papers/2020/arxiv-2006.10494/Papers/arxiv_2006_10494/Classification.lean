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

public import Papers.arxiv_2006_10494.ActionGroup
public import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Group.Finsupp
import Mathlib.Data.DFinsupp.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Classification of Undoable CRDTs and Discussion Consequences

This module formalizes Section 2.6, the Main Theorem (Section 2.3), and the Discussion
consequences (Section 3) of Stephen Dolan, "The Only Undoable CRDTs are Counters"
(`arXiv:2006.10494`).

## Main definitions

- `Papers.arxiv_2006_10494.CounterSpec.Group`: the cyclic abelian group (`ℤ` or `ZMod n`)
  associated with a `CounterSpec`.
- `Papers.arxiv_2006_10494.actionGroupCounterEquiv`: `G_0(counter) ≃+ ℤ`.
- `Papers.arxiv_2006_10494.actionGroupModCounterEquiv`: `G_0(modCounter n) ≃+ ZMod n`.
- `Papers.arxiv_2006_10494.actionGroupTupleDirectSumEquiv`: `G_{s₀}(tuple C) ≃+ ⨁ i, G_{s₀}(C i)`.

## Main results

- `Papers.arxiv_2006_10494.fg_abelian_group_equiv_directSum_cyclic`: Theorem (Poincaré 1900;
  Kronecker 1870, Noether 1926), every finitely generated abelian group is isomorphic to a finite
  direct sum of cyclic groups.
- `Papers.arxiv_2006_10494.undoable_crdt_equiv_counter_tuple`: Main Theorem, every undoable
  CRDT is equivalent to a tuple of counter and modulo-counter CRDTs.
- `Papers.arxiv_2006_10494.UndoableCRDT.opOk_of_opOk`,
  `Papers.arxiv_2006_10494.UndoableCRDT.all_ops_always_valid`,
  `Papers.arxiv_2006_10494.UndoableCRDT.exists_state_applyAction_eq_init`, and
  `Papers.arxiv_2006_10494.CRDT.set_crdt_tradeoff_trilemma`: Discussion consequences (Section 3).
-/

public section

namespace Papers.arxiv_2006_10494

open scoped DirectSum

universe u v

/-! ### Action Groups of Counters, Modulo Counters, and Tuples (Section 2.6) -/

namespace CounterSpec

/-- The cyclic abelian group corresponding to a counter specification: `ℤ` for an unbounded
counter and `ZMod n` for a modulo-`n` counter. -/
@[expose]
def Group : CounterSpec → Type
  | .unbounded => ℤ
  | .modulo n _ => ZMod n

instance instAddCommGroup (c : CounterSpec) : AddCommGroup c.Group := by
  cases c with
  | unbounded => exact inferInstanceAs (AddCommGroup ℤ)
  | modulo n _ => exact inferInstanceAs (AddCommGroup (ZMod n))

/-- Every counter specification's group is cyclic (`IsAddCyclic`). -/
theorem isAddCyclic_group (c : CounterSpec) : IsAddCyclic c.Group := by
  cases c with
  | unbounded =>
    change IsAddCyclic ℤ
    exact ⟨⟨(1 : ℤ), fun z ↦ ⟨z, by simp⟩⟩⟩
  | modulo n hn =>
    change IsAddCyclic (ZMod n)
    refine ⟨⟨(1 : ZMod n), fun z ↦ ?_⟩⟩
    cases n with
    | zero => exact False.elim (Nat.lt_irrefl 0 hn)
    | succ m =>
      exact ⟨(z.val : ℤ), by simp⟩

end CounterSpec

/-- The group of actions of the unbounded counter CRDT at state `0` is isomorphic to `ℤ`. -/
noncomputable def actionGroupCounterEquiv :
    ActionGroup counterUndoableCRDT counterUndoableCRDT.init ≃+ ℤ where
  toFun g := (g.eval : ℤ)
  invFun z := (ActionGroup.evalEquiv counterUndoableCRDT).symm z
  left_inv g := (ActionGroup.evalEquiv counterUndoableCRDT).symm_apply_apply g
  right_inv z := (ActionGroup.evalEquiv counterUndoableCRDT).apply_symm_apply z
  map_add' g₁ g₂ :=
    Quotient.inductionOn₂ g₁ g₂ fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      let a' : List CounterOp := a
      let b' : List CounterOp := b
      have hab : counterCRDT.actionOk counterUndoableCRDT.init (a ++ b) :=
        (counterCRDT.prop_commute ha hb).1
      have hsum : ActionGroup.mk counterUndoableCRDT counterUndoableCRDT.init a ha +
          ActionGroup.mk counterUndoableCRDT counterUndoableCRDT.init b hb =
          ActionGroup.mk counterUndoableCRDT counterUndoableCRDT.init (a ++ b) hab :=
        (ActionGroup.mk_append ha hb hab).symm
      let f : ActionGroup counterUndoableCRDT counterUndoableCRDT.init → ℤ := fun g ↦ g.eval
      change f (ActionGroup.mk counterUndoableCRDT counterUndoableCRDT.init a ha +
          ActionGroup.mk counterUndoableCRDT counterUndoableCRDT.init b hb) =
        f (ActionGroup.mk counterUndoableCRDT counterUndoableCRDT.init a ha) +
          f (ActionGroup.mk counterUndoableCRDT counterUndoableCRDT.init b hb)
      rw [hsum]
      have h1 : f (ActionGroup.mk counterUndoableCRDT counterUndoableCRDT.init a ha) =
          CounterOp.sumDelta a' :=
        (counterCRDT.evalAction_eq_of_applyAction_eq_some ha
          (applyAction_counterCRDT 0 a')).trans (Int.zero_add _)
      have h2 : f (ActionGroup.mk counterUndoableCRDT counterUndoableCRDT.init b hb) =
          CounterOp.sumDelta b' :=
        (counterCRDT.evalAction_eq_of_applyAction_eq_some hb
          (applyAction_counterCRDT 0 b')).trans (Int.zero_add _)
      have h12 : f (ActionGroup.mk counterUndoableCRDT counterUndoableCRDT.init (a ++ b) hab) =
          CounterOp.sumDelta (a' ++ b') :=
        (counterCRDT.evalAction_eq_of_applyAction_eq_some hab
          (applyAction_counterCRDT 0 (a' ++ b'))).trans (Int.zero_add _)
      rw [h1, h2, h12, CounterOp.sumDelta_append]

/-- The group of actions of the modulo-`n` counter CRDT at state `0` is isomorphic to `ZMod n`. -/
noncomputable def actionGroupModCounterEquiv (n : ℕ) (hn : 0 < n) :
    ActionGroup (modCounterUndoableCRDT n hn) (modCounterUndoableCRDT n hn).init ≃+ ZMod n where
  toFun g := (g.eval : ZMod n)
  invFun z := (ActionGroup.evalEquiv (modCounterUndoableCRDT n hn)).symm z
  left_inv g := (ActionGroup.evalEquiv (modCounterUndoableCRDT n hn)).symm_apply_apply g
  right_inv z := (ActionGroup.evalEquiv (modCounterUndoableCRDT n hn)).apply_symm_apply z
  map_add' g₁ g₂ :=
    Quotient.inductionOn₂ g₁ g₂ fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      let a' : List CounterOp := a
      let b' : List CounterOp := b
      have hab : (modCounterCRDT n hn).actionOk (modCounterUndoableCRDT n hn).init (a ++ b) :=
        ((modCounterCRDT n hn).prop_commute ha hb).1
      have hsum : ActionGroup.mk (modCounterUndoableCRDT n hn)
          (modCounterUndoableCRDT n hn).init a ha +
          ActionGroup.mk (modCounterUndoableCRDT n hn)
            (modCounterUndoableCRDT n hn).init b hb =
          ActionGroup.mk (modCounterUndoableCRDT n hn)
            (modCounterUndoableCRDT n hn).init (a ++ b) hab :=
        (ActionGroup.mk_append ha hb hab).symm
      let f : ActionGroup (modCounterUndoableCRDT n hn)
          (modCounterUndoableCRDT n hn).init → ZMod n := fun g ↦ g.eval
      change f (ActionGroup.mk (modCounterUndoableCRDT n hn)
          (modCounterUndoableCRDT n hn).init a ha +
          ActionGroup.mk (modCounterUndoableCRDT n hn)
            (modCounterUndoableCRDT n hn).init b hb) =
        f (ActionGroup.mk (modCounterUndoableCRDT n hn)
          (modCounterUndoableCRDT n hn).init a ha) +
          f (ActionGroup.mk (modCounterUndoableCRDT n hn)
            (modCounterUndoableCRDT n hn).init b hb)
      rw [hsum]
      have h1 : f (ActionGroup.mk (modCounterUndoableCRDT n hn)
          (modCounterUndoableCRDT n hn).init a ha) = (CounterOp.sumDelta a' : ZMod n) :=
        ((modCounterCRDT n hn).evalAction_eq_of_applyAction_eq_some ha
          (applyAction_modCounterCRDT n hn 0 a')).trans (zero_add (M := ZMod n) _)
      have h2 : f (ActionGroup.mk (modCounterUndoableCRDT n hn)
          (modCounterUndoableCRDT n hn).init b hb) = (CounterOp.sumDelta b' : ZMod n) :=
        ((modCounterCRDT n hn).evalAction_eq_of_applyAction_eq_some hb
          (applyAction_modCounterCRDT n hn 0 b')).trans (zero_add (M := ZMod n) _)
      have h12 : f (ActionGroup.mk (modCounterUndoableCRDT n hn)
          (modCounterUndoableCRDT n hn).init (a ++ b) hab) =
          (CounterOp.sumDelta (a' ++ b') : ZMod n) :=
        ((modCounterCRDT n hn).evalAction_eq_of_applyAction_eq_some hab
          (applyAction_modCounterCRDT n hn 0 (a' ++ b'))).trans (zero_add (M := ZMod n) _)
      rw [h1, h2, h12, CounterOp.sumDelta_append, Int.cast_add]

/-- The group of actions of a single counter-specification CRDT is isomorphic to its cyclic group
`c.Group`. -/
noncomputable def actionGroupCounterSpecEquiv (c : CounterSpec) :
    ActionGroup c.toUndoableCRDT c.toUndoableCRDT.init ≃+ c.Group := by
  cases c with
  | unbounded => exact actionGroupCounterEquiv
  | modulo n hn => exact actionGroupModCounterEquiv n hn

private def piAddEquivDirectSum {ι : Type*} [Fintype ι]
    (G : ι → Type*) [∀ i, AddCommGroup (G i)] :
    (∀ i : ι, G i) ≃+ ⨁ i : ι, G i where
  toEquiv := DFinsupp.equivFunOnFintype.symm
  map_add' _ _ := by
    ext i
    rfl

/-- The group of actions of an `n`-tuple of undoable CRDTs is isomorphic to the pointwise product
of their groups of actions. -/
noncomputable def actionGroupTupleEquiv {n : ℕ} (C : Fin n → UndoableCRDT.{u, v}) :
    ActionGroup (UndoableCRDT.tuple C) (UndoableCRDT.tuple C).init ≃+
      ((i : Fin n) → ActionGroup (C i) (C i).init) where
  toEquiv :=
    (ActionGroup.evalEquiv (UndoableCRDT.tuple C)).trans
      (Equiv.piCongrRight fun i ↦ (ActionGroup.evalEquiv (C i)).symm)
  map_add' g₁ g₂ :=
    Quotient.inductionOn₂ g₁ g₂ fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      let T := UndoableCRDT.tuple C
      have hab : T.toCRDT.actionOk T.init (a ++ b) := (T.toCRDT.prop_commute ha hb).1
      have hsum : ActionGroup.mk T T.init a ha + ActionGroup.mk T T.init b hb =
          ActionGroup.mk T T.init (a ++ b) hab := (ActionGroup.mk_append ha hb hab).symm
      ext i
      have hproj : ∀ {x : List T.Op} (hx : T.toCRDT.actionOk T.init x),
          ∃ hxi : (C i).toCRDT.actionOk (C i).init
              (CRDT.tupleProj (C := fun j ↦ (C j).toCRDT) i x),
            (ActionGroup.evalEquiv (C i)).symm ((ActionGroup.mk T T.init x hx).eval i) =
              ActionGroup.mk (C i) (C i).init
                (CRDT.tupleProj (C := fun j ↦ (C j).toCRDT) i x) hxi := by
        intro x hx
        have hev : T.toCRDT.applyAction T.init x = some (ActionGroup.mk T T.init x hx).eval :=
          ActionGroup.applyAction_eq_some_eval_mk hx
        have hi := (CRDT.applyAction_tuple_eq_some_iff (fun j ↦ (C j).toCRDT) T.init _ x).1 hev i
        have hxi : (C i).toCRDT.actionOk (C i).init
            (CRDT.tupleProj (C := fun j ↦ (C j).toCRDT) i x) :=
          (C i).toCRDT.actionOk_of_applyAction_eq_some hi
        refine ⟨hxi, ?_⟩
        apply (ActionGroup.evalEquiv (C i)).injective
        rw [Equiv.apply_symm_apply]
        exact ((C i).toCRDT.evalAction_eq_of_applyAction_eq_some hxi hi).symm
      rcases hproj ha with ⟨hai, hia⟩
      rcases hproj hb with ⟨hbi, hib⟩
      rcases hproj hab with ⟨habi, hiab⟩
      change (ActionGroup.evalEquiv (C i)).symm
          ((ActionGroup.mk T T.init a ha + ActionGroup.mk T T.init b hb).eval i) =
        (ActionGroup.evalEquiv (C i)).symm ((ActionGroup.mk T T.init a ha).eval i) +
          (ActionGroup.evalEquiv (C i)).symm ((ActionGroup.mk T T.init b hb).eval i)
      rw [hsum, hia, hib, hiab]
      have hsplit : CRDT.tupleProj (C := fun j ↦ (C j).toCRDT) i (a ++ b) =
          CRDT.tupleProj (C := fun j ↦ (C j).toCRDT) i a ++
            CRDT.tupleProj (C := fun j ↦ (C j).toCRDT) i b :=
        CRDT.tupleProj_append i a b
      have hmk : ActionGroup.mk (C i) (C i).init
          (CRDT.tupleProj (C := fun j ↦ (C j).toCRDT) i (a ++ b)) habi =
          ActionGroup.mk (C i) (C i).init
            (CRDT.tupleProj (C := fun j ↦ (C j).toCRDT) i a ++
              CRDT.tupleProj (C := fun j ↦ (C j).toCRDT) i b) (hsplit ▸ habi) := by
        rw [ActionGroup.mk_eq_mk_iff, hsplit]
      rw [hmk, ActionGroup.mk_append hai hbi (hsplit ▸ habi)]

/-- Section 2.6: the group of actions of a tuple of `n` undoable CRDTs is isomorphic to the direct
sum of their groups of actions. -/
noncomputable def actionGroupTupleDirectSumEquiv {n : ℕ} (C : Fin n → UndoableCRDT.{u, v}) :
    ActionGroup (UndoableCRDT.tuple C) (UndoableCRDT.tuple C).init ≃+
      ⨁ i : Fin n, ActionGroup (C i) (C i).init :=
  (actionGroupTupleEquiv C).trans
    (piAddEquivDirectSum (fun i : Fin n ↦ ActionGroup (C i) (C i).init))

/-- The group of actions of a counter-tuple CRDT is isomorphic to the direct sum of its cyclic
groups. -/
noncomputable def actionGroupCounterTupleDirectSumEquiv {k : ℕ} (spec : Fin k → CounterSpec) :
    ActionGroup (counterTupleUndoableCRDT spec) (counterTupleUndoableCRDT spec).init ≃+
      ⨁ i : Fin k, (spec i).Group :=
  (actionGroupTupleEquiv (fun i ↦ (spec i).toUndoableCRDT)).trans
    ((AddEquiv.piCongrRight fun i ↦ actionGroupCounterSpecEquiv (spec i)).trans
      (piAddEquivDirectSum (fun i : Fin k ↦ (spec i).Group)))

/-! ### Fundamental Theorem of Finitely Generated Abelian Groups and Main Theorem -/

/-- Theorem (Poincaré 1900; Kronecker 1870, Noether 1926, Section 2.6): every finitely generated
abelian group is isomorphic to the direct sum of finitely many cyclic groups (`ℤ` and `ZMod m`
with `1 < m`). -/
theorem fg_abelian_group_equiv_directSum_cyclic {G : Type*} [AddCommGroup G] [AddGroup.FG G] :
    ∃ (k : ℕ) (spec : Fin k → CounterSpec),
      (∀ i : Fin k, (spec i).IsNontrivial) ∧
      Nonempty (G ≃+ ⨁ i : Fin k, (spec i).Group) := by
  classical
  rcases AddCommGroup.equiv_free_prod_directSum_zmod (G := G) with
    ⟨n, ι, hfin, p, hp, e, ⟨iso⟩⟩
  let ι' := { i : ι // 0 < e i }
  have hfin' : Fintype ι' := inferInstance
  let eqvFin : ι' ≃ Fin (Fintype.card ι') := Fintype.equivFin ι'
  let m : ℕ := Fintype.card ι'
  let specSum : Fin n ⊕ Fin m → CounterSpec :=
    Sum.elim (fun _ ↦ .unbounded)
      (fun j ↦ .modulo (p (eqvFin.symm j).1 ^ e (eqvFin.symm j).1)
        (pow_pos (hp (eqvFin.symm j).1).pos (e (eqvFin.symm j).1)))
  let spec : Fin (n + m) → CounterSpec := fun idx ↦ specSum (finSumFinEquiv.symm idx)
  have hnt : ∀ idx : Fin (n + m), (spec idx).IsNontrivial := by
    intro idx
    dsimp only [spec, specSum]
    cases finSumFinEquiv.symm idx with
    | inl _ => trivial
    | inr j =>
      exact one_lt_pow₀ (hp (eqvFin.symm j).1).one_lt (Nat.ne_of_gt (eqvFin.symm j).2)
  have hdrop : (⨁ i : ι, ZMod (p i ^ e i)) ≃+ (∀ i : ι', ZMod (p i.1 ^ e i.1)) :=
    { toFun := fun f i ↦ f i.1
      invFun := fun g ↦
        DFinsupp.equivFunOnFintype.symm fun i ↦
          if h : 0 < e i then g ⟨i, h⟩ else 0
      left_inv := fun f ↦ by
        ext i
        change (if h : 0 < e i then f i else 0) = f i
        split_ifs with h
        · rfl
        · have he0 : e i = 0 := Nat.eq_zero_of_not_pos h
          have h1 : p i ^ e i = 1 := by simp [he0]
          have hsub : Subsingleton (ZMod (p i ^ e i)) :=
            h1 ▸ inferInstanceAs (Subsingleton (ZMod 1))
          exact Subsingleton.elim _ _
      right_inv := fun g ↦ by
        ext ⟨i, hi⟩
        change (if h : 0 < e i then g ⟨i, h⟩ else 0) = g ⟨i, hi⟩
        simp [hi]
      map_add' := fun f₁ f₂ ↦ by
        ext i
        simp [DirectSum.add_apply] }
  have hfree : (Fin n →₀ ℤ) ≃+ (Fin n → ℤ) := Finsupp.addEquivFunOnFinite
  have htor : (∀ i : ι', ZMod (p i.1 ^ e i.1)) ≃+
      (∀ j : Fin m, ZMod (p (eqvFin.symm j).1 ^ e (eqvFin.symm j).1)) :=
    (piAddEquivDirectSum (fun i : ι' ↦ ZMod (p i.1 ^ e i.1))).trans
      ((DirectSum.equivCongrLeft eqvFin).trans
        (piAddEquivDirectSum
          (fun j : Fin m ↦ ZMod (p (eqvFin.symm j).1 ^ e (eqvFin.symm j).1))).symm)
  have hsum : ((Fin n → ℤ) × ∀ j : Fin m, ZMod (p (eqvFin.symm j).1 ^ e (eqvFin.symm j).1)) ≃+
      (∀ s : Fin n ⊕ Fin m, (specSum s).Group) :=
    { toFun := fun x s ↦
        match s with
        | Sum.inl i => x.1 i
        | Sum.inr j => x.2 j
      invFun := fun f ↦ (fun i ↦ f (Sum.inl i), fun j ↦ f (Sum.inr j))
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun f ↦ by
        funext s
        cases s <;> rfl
      map_add' := fun _ _ ↦ by
        funext s
        cases s <;> rfl }
  let totalIso : G ≃+ ⨁ idx : Fin (n + m), (spec idx).Group :=
    iso.trans
      ((AddEquiv.prodCongr hfree (hdrop.trans htor)).trans
        ((hsum.trans (piAddEquivDirectSum (fun s : Fin n ⊕ Fin m ↦ (specSum s).Group))).trans
          (DirectSum.equivCongrLeft finSumFinEquiv)))
  exact ⟨n + m, spec, hnt, ⟨totalIso⟩⟩

/-- Main Theorem (Section 2.3): every undoable CRDT is equivalent to a tuple of counter and
modulo-counter CRDTs (with every modulo counter having modulus `> 1`). -/
theorem undoable_crdt_equiv_counter_tuple (C : UndoableCRDT.{u, v}) :
    ∃ (k : ℕ) (spec : Fin k → CounterSpec),
      (∀ i : Fin k, (spec i).IsNontrivial) ∧
      Nonempty (CRDTEquiv C.toCRDT (counterTupleCRDT spec)) := by
  rcases fg_abelian_group_equiv_directSum_cyclic (G := ActionGroup C C.init) with
    ⟨k, spec, hnt, ⟨ψ⟩⟩
  refine ⟨k, spec, hnt, ?_⟩
  exact prop_iso (ψ.trans (actionGroupCounterTupleDirectSumEquiv spec).symm)

/-! ### Immediate Consequences from Discussion (Section 3) -/

namespace UndoableCRDT

/-- Section 3 ("All operations are always valid"): in an undoable CRDT, any action valid in some
state `s` is valid in every state `t`. -/
theorem actionOk_of_actionOk (C : UndoableCRDT.{u, v}) {s t : C.State} {a : List C.Op}
    (hs : C.toCRDT.actionOk s a) : C.toCRDT.actionOk t a := by
  rcases C.reachable s with ⟨b, hb⟩
  rcases C.reachable t with ⟨c, hc⟩
  rcases (C.toCRDT.actionOk_iff_exists).1 hs with ⟨s', hs'⟩
  have hba : C.toCRDT.applyAction C.init (b ++ a) = some s' :=
    (C.toCRDT.applyAction_append_eq_some_iff).2 ⟨s, hb, hs'⟩
  have ha0 : C.toCRDT.actionOk C.init a :=
    C.fact_ab_bok (C.toCRDT.actionOk_of_applyAction_eq_some hba)
  have hc0 : C.toCRDT.actionOk C.init c := C.toCRDT.actionOk_of_applyAction_eq_some hc
  have hca : C.toCRDT.actionOk C.init (c ++ a) := (C.toCRDT.prop_commute hc0 ha0).1
  exact C.toCRDT.actionOk_right_of_append hc hca

/-- Section 3 ("All operations are always valid"): in an undoable CRDT, any primitive operation
valid in some state `s` is valid in every state `t`. -/
theorem opOk_of_opOk (C : UndoableCRDT.{u, v}) {s t : C.State} {p : C.Op}
    (hs : C.toCRDT.opOk s p) : C.toCRDT.opOk t p :=
  (C.toCRDT.actionOk_singleton t p).1
    (C.actionOk_of_actionOk ((C.toCRDT.actionOk_singleton s p).2 hs))

/-- Section 3 ("All operations are always valid"): if every primitive operation is enabled in at
least one state, then every primitive operation is valid in every state. -/
theorem all_ops_always_valid (C : UndoableCRDT.{u, v})
    (hactive : ∀ p : C.Op, ∃ s : C.State, C.toCRDT.opOk s p)
    (s : C.State) (p : C.Op) : C.toCRDT.opOk s p :=
  let ⟨_, ht⟩ := hactive p
  C.opOk_of_opOk ht

/-- Section 3 ("Negative states always exist"): for any action `a` valid in some state, there
exists a state `s` from which applying `a` returns to the initial state `s₀`. -/
theorem exists_state_applyAction_eq_init (C : UndoableCRDT.{u, v}) {a : List C.Op}
    (ha : ∃ t : C.State, C.toCRDT.actionOk t a) :
    ∃ s : C.State, C.toCRDT.applyAction s a = some C.init := by
  rcases ha with ⟨_, ht⟩
  have ha0 : C.toCRDT.actionOk C.init a := C.actionOk_of_actionOk ht
  refine ⟨(-ActionGroup.mk C C.init a ha0).eval, ?_⟩
  have h := ActionGroup.applyAction_eval_eq_some_add (-ActionGroup.mk C C.init a ha0) ha0
  simpa using h

/-- Section 3 (cyclic operations in finite undoable CRDTs): if an undoable CRDT has finitely many
states, then `k = Nat.card C.State > 0` iterations of any valid action return every state to
itself. -/
theorem finite_action_cyclic (C : UndoableCRDT.{u, v}) [Finite C.State] :
    ∃ k : ℕ, 0 < k ∧
      ∀ (a : List C.Op), (∃ s : C.State, C.toCRDT.actionOk s a) →
        ∀ t : C.State, C.toCRDT.applyAction t (List.replicate k a).flatten = some t := by
  have : Nonempty C.State := ⟨C.init⟩
  have hfinG : Finite (ActionGroup C C.init) :=
    Finite.of_equiv C.State (ActionGroup.evalEquiv C).symm
  have hcard_eq : Nat.card (ActionGroup C C.init) = Nat.card C.State :=
    Nat.card_congr (ActionGroup.evalEquiv C)
  refine ⟨Nat.card C.State, Nat.card_pos, ?_⟩
  intro a ⟨s, hs⟩ t
  have ha0 : C.toCRDT.actionOk C.init a := C.actionOk_of_actionOk hs
  rcases ActionGroup.mk_nsmul ha0 (Nat.card C.State) with ⟨hk, hmk⟩
  have hzero : ActionGroup.mk C C.init (List.replicate (Nat.card C.State) a).flatten hk = 0 := by
    rw [hmk, ← hcard_eq]
    exact card_nsmul_eq_zero'
  set g : ActionGroup C C.init := (ActionGroup.evalEquiv C).symm t
  have hgeval : g.eval = t := (ActionGroup.evalEquiv C).apply_symm_apply t
  have happly := ActionGroup.applyAction_eval_eq_some_add g hk
  rw [hgeval, hzero, add_zero, hgeval] at happly
  exact happly

end UndoableCRDT

namespace CRDT

/-- Section 3 (Set-CRDT trade-off trilemma): for any CRDT `C`, at least one of the following holds:
1. some operation is not undoable (`¬ C.IsUndoable`),
2. there are infinitely many abstract states (`Infinite C.State`), or
3. all valid operations are cyclic, undoing themselves after a uniform positive number of
   iterations (`∃ k > 0`, repeating any valid `p` `k` times returns every state to itself). -/
theorem set_crdt_tradeoff_trilemma (C : CRDT.{u, v}) :
    ¬ C.IsUndoable ∨
      Infinite C.State ∨
      ∃ k : ℕ, 0 < k ∧
        ∀ (p : C.Op), (∃ s : C.State, C.opOk s p) →
          ∀ t : C.State, C.applyAction t (List.replicate k p) = some t := by
  by_cases hundo : C.IsUndoable
  · by_cases hfin : Finite C.State
    · right; right
      let U : UndoableCRDT.{u, v} := UndoableCRDT.ofCRDT C hundo
      rcases @UndoableCRDT.finite_action_cyclic U hfin with ⟨k, hk, hcyc⟩
      refine ⟨k, hk, fun p ⟨s, hs⟩ t ↦ ?_⟩
      have hflat : ∀ n : ℕ, (List.replicate n [p]).flatten = List.replicate n p := by
        intro n
        induction n with
        | zero => rfl
        | succ m ih =>
          rw [List.replicate_succ, List.flatten_cons, List.replicate_succ, List.singleton_append,
            ih]
      have h : C.applyAction t (List.replicate k [p]).flatten = some t :=
        hcyc [p] ⟨s, (C.actionOk_singleton s p).2 hs⟩ t
      rw [hflat k] at h
      exact h
    · right; left
      exact not_finite_iff_infinite.1 hfin
  · left
    exact hundo

end CRDT

end Papers.arxiv_2006_10494
