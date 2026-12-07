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

public import Papers.arxiv_2006_10494.Classification
public import Mathlib.Basic.Finite.Prod
public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Multiset.Count
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring

/-!
# Concrete CRDT Examples, Trade-Off Witnesses, and Section 1 Formalization

This module formalizes the concrete CRDTs, counterexamples, and equivalences from Section 1,
Section 2.2, and Section 3 of Stephen Dolan, "The Only Undoable CRDTs are Counters"
(`arXiv:2006.10494`).

## Main definitions

- `Papers.arxiv_2006_10494.gSetCRDT`: the grow-only set CRDT (Section 1.2).
- `Papers.arxiv_2006_10494.ORSetState`, `Papers.arxiv_2006_10494.ORSetOp`, and
  `Papers.arxiv_2006_10494.orSetCRDT`: the Observed-Remove (add-wins) set CRDT (Section 1.3).
- `Papers.arxiv_2006_10494.SetOp`, `Papers.arxiv_2006_10494.pnSetCRDT`,
  `Papers.arxiv_2006_10494.pnSetUndoableCRDT`, and
  `Papers.arxiv_2006_10494.pnSetLogCRDT`: the PN-Set CRDT in both counter and unordered-log
  representations (Section 1.4, Section 2.2).
- `Papers.arxiv_2006_10494.tSetCRDT` and `Papers.arxiv_2006_10494.tSetUndoableCRDT`:
  the toggle-set (T-Set) CRDT using modulo-2 counters (Section 1.5).
- `Papers.arxiv_2006_10494.counterWithInc2CRDT`: counter CRDT with an extra "increment twice"
  operation (Section 2.2).
- `Papers.arxiv_2006_10494.nonnegCounterStep`: partial transition of the nonnegative counter
  (Section 3).
- `Papers.arxiv_2006_10494.counterWithDeadOpUndoableCRDT`: witness showing that a never-valid
  primitive operation satisfies all Section 2 axioms of an undoable CRDT.

## Main results

- `Papers.arxiv_2006_10494.gSetCRDT_not_undoable`: a nonempty G-Set is not undoable.
- `Papers.arxiv_2006_10494.orSet_fig1_traces` and
  `Papers.arxiv_2006_10494.orSetCRDT_not_undoable`: Figure 1 trace separation and
  non-undoability of the OR-Set.
- `Papers.arxiv_2006_10494.pnSet_negative_state`,
  `Papers.arxiv_2006_10494.pnSet_equiv_counterTuple`, and
  `Papers.arxiv_2006_10494.pnSetLog_equiv_pnSet`: negative `-1` state and equivalences of
  PN-Set representations.
- `Papers.arxiv_2006_10494.tSet_add_eq_remove` and
  `Papers.arxiv_2006_10494.tSet_equiv_mod2CounterTuple`: T-Set toggle behavior and equivalence
  to a tuple of modulo-2 counters.
- `Papers.arxiv_2006_10494.counter_equiv_counterWithInc2`: equivalence of the standard counter
  and counter-with-increment-twice CRDTs.
- `Papers.arxiv_2006_10494.nonnegCounter_not_commute` and
  `Papers.arxiv_2006_10494.no_undoable_crdt_with_partial_op`: impossibility of the nonnegative
  counter as an undoable CRDT.
-/

public section

namespace Papers.arxiv_2006_10494

universe u v

/-! ### Section 1.2: The G-Set CRDT -/

private theorem applyActionAux_gSet {α : Type u} [DecidableEq α] (s : Finset α) (a : List α) :
    applyActionAux (fun (t : Finset α) (x : α) ↦ some (insert x t)) s a =
      some (a.foldl (fun t x ↦ insert x t) s) := by
  induction a generalizing s with
  | nil => rfl
  | cons x a ih =>
    simp only [applyActionAux_cons, Option.bind_some, List.foldl_cons]
    exact ih (insert x s)

private theorem subset_foldl_insert {α : Type u} [DecidableEq α] (s : Finset α) (a : List α) :
    s ⊆ a.foldl (fun t x ↦ insert x t) s := by
  induction a generalizing s with
  | nil => exact Finset.Subset.rfl
  | cons x a ih =>
    simp only [List.foldl_cons]
    exact (Finset.subset_insert x s).trans (ih (insert x s))

private theorem mem_foldl_insert_iff {α : Type u} [DecidableEq α] (s : Finset α) (a : List α)
    (y : α) : y ∈ a.foldl (fun t x ↦ insert x t) s ↔ y ∈ s ∨ y ∈ a := by
  induction a generalizing s with
  | nil => simp
  | cons x a ih =>
    simp only [List.foldl_cons, ih, Finset.mem_insert, List.mem_cons]
    tauto

/-- The grow-only set (G-Set) CRDT on a finite universe of elements `α` (Section 1.2): states are
finite sets `Finset α`, initial state is `∅`, and operations insert an element. -/
@[expose]
def gSetCRDT (α : Type u) [Fintype α] [DecidableEq α] : CRDT.{u, u} where
  State := Finset α
  init := ∅
  Op := α
  finiteOps := inferInstance
  step s x := some (insert x s)
  reachable s := by
    refine ⟨s.toList, ?_⟩
    rw [applyActionAux_gSet]
    congr 1
    ext y
    rw [mem_foldl_insert_iff]
    simp
  commute := by
    intro s s₁ s₂ x y hx hy
    cases hx; cases hy
    exact ⟨insert y (insert x s), rfl, by rw [Finset.insert_comm]⟩

/-- Section 1.2: a G-Set over a nonempty element type is not undoable. -/
theorem gSetCRDT_not_undoable (α : Type u) [Fintype α] [DecidableEq α] [Nonempty α] :
    ¬ (gSetCRDT α).IsUndoable := by
  intro hundo
  obtain ⟨x⟩ := ‹Nonempty α›
  have hx : (gSetCRDT α).opOk (gSetCRDT α).init x := rfl
  rcases hundo hx with ⟨q, hq⟩
  let q' : List α := q
  change applyActionAux (fun (t : Finset α) (y : α) ↦ some (insert y t))
    (∅ : Finset α) (x :: q') = some (∅ : Finset α) at hq
  rw [applyActionAux_gSet] at hq
  have heq : (x :: q').foldl (fun t y ↦ insert y t) (∅ : Finset α) = ∅ := Option.some.inj hq
  have hmem : x ∈ (x :: q').foldl (fun t y ↦ insert y t) (∅ : Finset α) := by
    rw [mem_foldl_insert_iff]
    simp
  rw [heq] at hmem
  exact Finset.notMem_empty x hmem

/-! ### Section 1.3 and Figure 1: The OR-Set CRDT -/

/-- Abstract state of an OR-Set (add-wins set, Section 1.3): two G-Sets `added` and `removed` of
`(element, id)` pairs with `removed ⊆ added`. -/
@[ext]
structure ORSetState (α : Type u) (ι : Type v) where
  /-- Set of added `(element, id)` tags. -/
  added : Finset (α × ι)
  /-- Set of removed `(element, id)` tags. -/
  removed : Finset (α × ι)
  /-- Only previously added tags can be marked removed. -/
  removed_subset : removed ⊆ added

namespace ORSetState

/-- Element `a` is present in an OR-Set state `s` iff there is some ID `i` such that `(a, i)` is
in `added` and not in `removed` (Section 1.3). -/
def mem {α : Type u} {ι : Type v} (a : α) (s : ORSetState α ι) : Prop :=
  ∃ i : ι, (a, i) ∈ s.added ∧ (a, i) ∉ s.removed

end ORSetState

/-- Primitive operations of an OR-Set tagged with unique IDs `i : ι` (Section 1.3, Figure 1). -/
inductive ORSetOp (α : Type u) (ι : Type v) : Type (max u v)
  | add (a : α) (i : ι)
  | remove (a : α) (i : ι)
  deriving DecidableEq

instance {α : Type u} {ι : Type v} [Finite α] [Finite ι] : Finite (ORSetOp α ι) :=
  Finite.of_equiv ((α × ι) ⊕ (α × ι))
    { toFun := fun
        | Sum.inl (a, i) => .add a i
        | Sum.inr (a, i) => .remove a i
      invFun := fun
        | .add a i => Sum.inl (a, i)
        | .remove a i => Sum.inr (a, i)
      left_inv := fun
        | Sum.inl (_, _) => rfl
        | Sum.inr (_, _) => rfl
      right_inv := fun
        | .add _ _ => rfl
        | .remove _ _ => rfl }

/-- Partial state transition of the OR-Set CRDT: `add a i` inserts `(a, i)` into `added`, and
`remove a i` inserts `(a, i)` into `removed` when `(a, i) ∈ added`. -/
@[expose]
def orSetStep {α : Type u} {ι : Type v} [DecidableEq α] [DecidableEq ι]
    (s : ORSetState α ι) : ORSetOp α ι → Option (ORSetState α ι)
  | .add a i =>
    some ⟨insert (a, i) s.added, s.removed, s.removed_subset.trans (Finset.subset_insert _ _)⟩
  | .remove a i =>
    if h : (a, i) ∈ s.added then
      some ⟨s.added, insert (a, i) s.removed, Finset.insert_subset h s.removed_subset⟩
    else none

private theorem orSetStep_removed_subset {α : Type u} {ι : Type v} [DecidableEq α] [DecidableEq ι]
    {s t : ORSetState α ι} {op : ORSetOp α ι} (h : orSetStep s op = some t) :
    s.removed ⊆ t.removed := by
  cases op with
  | add a i =>
    simp only [orSetStep, Option.some.injEq] at h
    subst h
    exact Finset.Subset.rfl
  | remove a i =>
    simp only [orSetStep] at h
    split_ifs at h with hmem
    simp only [Option.some.injEq] at h
    subst h
    exact Finset.subset_insert _ _

private theorem applyActionAux_orSetStep_removed_subset {α : Type u} {ι : Type v}
    [DecidableEq α] [DecidableEq ι] {s t : ORSetState α ι} {a : List (ORSetOp α ι)}
    (h : applyActionAux orSetStep s a = some t) : s.removed ⊆ t.removed := by
  induction a generalizing s with
  | nil =>
    simp only [applyActionAux_nil, Option.some.injEq] at h
    subst h
    exact Finset.Subset.rfl
  | cons op a ih =>
    simp only [applyActionAux_cons, Option.bind_eq_some_iff] at h
    rcases h with ⟨s', hs', ha⟩
    exact (orSetStep_removed_subset hs').trans (ih ha)

private theorem applyActionAux_orSet_addList {α : Type u} {ι : Type v}
    [DecidableEq α] [DecidableEq ι] (s : ORSetState α ι) (l : List (α × ι)) :
    ∃ t : ORSetState α ι,
      applyActionAux orSetStep s (l.map fun x ↦ ORSetOp.add x.1 x.2) = some t ∧
      t.added = l.foldl (fun acc x ↦ insert x acc) s.added ∧
      t.removed = s.removed := by
  induction l generalizing s with
  | nil => exact ⟨s, rfl, rfl, rfl⟩
  | cons x l ih =>
    rcases x with ⟨a, i⟩
    let s₁ : ORSetState α ι :=
      ⟨insert (a, i) s.added, s.removed, s.removed_subset.trans (Finset.subset_insert _ _)⟩
    rcases ih s₁ with ⟨t, ht, hadd, hrem⟩
    refine ⟨t, ?_, hadd, hrem⟩
    simp only [List.map_cons, applyActionAux_cons, orSetStep, Option.bind_some]
    exact ht

private theorem applyActionAux_orSet_removeList {α : Type u} {ι : Type v}
    [DecidableEq α] [DecidableEq ι] (s : ORSetState α ι) (l : List (α × ι))
    (hl : ∀ x ∈ l, x ∈ s.added) :
    ∃ t : ORSetState α ι,
      applyActionAux orSetStep s (l.map fun x ↦ ORSetOp.remove x.1 x.2) = some t ∧
      t.added = s.added ∧
      t.removed = l.foldl (fun acc x ↦ insert x acc) s.removed := by
  induction l generalizing s with
  | nil => exact ⟨s, rfl, rfl, rfl⟩
  | cons x l ih =>
    rcases x with ⟨a, i⟩
    have hx : (a, i) ∈ s.added := hl (a, i) (by simp)
    let s₁ : ORSetState α ι :=
      ⟨s.added, insert (a, i) s.removed, Finset.insert_subset hx s.removed_subset⟩
    rcases ih s₁ (fun y hy ↦ hl y (by simp [hy])) with ⟨t, ht, hadd, hrem⟩
    refine ⟨t, ?_, hadd, hrem⟩
    simp only [List.map_cons, applyActionAux_cons, orSetStep, hx, ↓reduceDIte, Option.bind_some]
    exact ht

/-- The OR-Set CRDT over finite element type `α` and finite tag type `ι` (Section 1.3). -/
@[expose]
def orSetCRDT (α : Type u) (ι : Type v) [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] : CRDT.{max u v, max u v} where
  State := ORSetState α ι
  init := ⟨∅, ∅, Finset.empty_subset _⟩
  Op := ORSetOp α ι
  finiteOps := inferInstance
  step := orSetStep
  reachable s := by
    rcases applyActionAux_orSet_addList ⟨∅, ∅, Finset.empty_subset _⟩ s.added.toList with
      ⟨s₁, hs₁, hadd₁, hrem₁⟩
    have hs₁_add : s₁.added = s.added := by
      rw [hadd₁]
      ext x
      rw [mem_foldl_insert_iff]
      simp
    rcases applyActionAux_orSet_removeList s₁ s.removed.toList
      (fun x hx ↦ hs₁_add.symm ▸ s.removed_subset (Finset.mem_toList.1 hx)) with
      ⟨s₂, hs₂, hadd₂, hrem₂⟩
    have hs₂_eq : s₂ = s := by
      ext x
      · rw [hadd₂, hs₁_add]
      · rw [hrem₂, hrem₁, mem_foldl_insert_iff]
        simp
    refine ⟨(s.added.toList.map fun x ↦ ORSetOp.add x.1 x.2) ++
        (s.removed.toList.map fun x ↦ ORSetOp.remove x.1 x.2), ?_⟩
    rw [applyActionAux_append, hs₁, Option.bind_some, hs₂, hs₂_eq]
  commute := by
    intro s s₁ s₂ p q hp hq
    cases p with
    | add a i =>
      cases q with
      | add b j =>
        simp only [orSetStep, Option.some.injEq] at hp hq
        subst hp; subst hq
        refine ⟨⟨insert (b, j) (insert (a, i) s.added), s.removed,
          s.removed_subset.trans
            ((Finset.subset_insert _ _).trans (Finset.subset_insert _ _))⟩, rfl, ?_⟩
        simp only [orSetStep, Option.some.injEq]
        ext x <;> simp [Finset.insert_comm]
      | remove b j =>
        simp only [orSetStep, Option.some.injEq] at hp
        subst hp
        simp only [orSetStep] at hq
        split_ifs at hq with hbj
        simp only [Option.some.injEq] at hq
        subst hq
        have hbj' : (b, j) ∈ insert (a, i) s.added := Finset.mem_insert_of_mem hbj
        refine ⟨⟨insert (a, i) s.added, insert (b, j) s.removed,
          Finset.insert_subset hbj'
            (s.removed_subset.trans (Finset.subset_insert _ _))⟩, ?_, ?_⟩
        · simp [orSetStep, hbj']
        · simp [orSetStep]
    | remove a i =>
      cases q with
      | add b j =>
        simp only [orSetStep] at hp
        split_ifs at hp with hai
        simp only [Option.some.injEq] at hp
        subst hp
        simp only [orSetStep, Option.some.injEq] at hq
        subst hq
        have hai' : (a, i) ∈ insert (b, j) s.added := Finset.mem_insert_of_mem hai
        refine ⟨⟨insert (b, j) s.added, insert (a, i) s.removed,
          Finset.insert_subset hai'
            (s.removed_subset.trans (Finset.subset_insert _ _))⟩, ?_, ?_⟩
        · simp [orSetStep]
        · simp [orSetStep, hai']
      | remove b j =>
        simp only [orSetStep] at hp hq
        split_ifs at hp with hai
        split_ifs at hq with hbj
        simp only [Option.some.injEq] at hp hq
        subst hp; subst hq
        refine ⟨⟨s.added, insert (b, j) (insert (a, i) s.removed),
          Finset.insert_subset hbj (Finset.insert_subset hai s.removed_subset)⟩, ?_, ?_⟩
        · simp [orSetStep, hbj]
        · simp only [orSetStep, hai, ↓reduceDIte, Option.some.injEq]
          ext x <;> simp [Finset.insert_comm]

/-- Figure 1: for distinct IDs
`i ≠ j`, the two merged sequences `S₁ = [add_i a, remove_i a, add_j a, remove_i a]` and
`S₂ = [add_i a, remove_i a, remove_i a, add_j a]` yield the same OR-Set state `s` in which `a`
is present, whereas `S₁' = [add_i a, remove_i a]` yields a state `s'` in which `a` is absent. -/
theorem orSet_fig1_traces {α : Type u} {ι : Type v} [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] (a : α) {i j : ι} (hij : i ≠ j) :
    ∃ s s' : ORSetState α ι,
      (orSetCRDT α ι).applyAction (orSetCRDT α ι).init
        [.add a i, .remove a i, .add a j, .remove a i] = some s ∧
      (orSetCRDT α ι).applyAction (orSetCRDT α ι).init
        [.add a i, .remove a i, .remove a i, .add a j] = some s ∧
      (orSetCRDT α ι).applyAction (orSetCRDT α ι).init
        [.add a i, .remove a i] = some s' ∧
      s.mem a ∧ ¬ s'.mem a := by
  let s : ORSetState α ι :=
    ⟨{(a, j), (a, i)}, {(a, i)}, by intro x hx; simp_all⟩
  let s' : ORSetState α ι :=
    ⟨{(a, i)}, {(a, i)}, Finset.Subset.rfl⟩
  refine ⟨s, s', ?_, ?_, ?_, ?_, ?_⟩
  · change applyActionAux orSetStep ⟨∅, ∅, Finset.empty_subset _⟩
      [.add a i, .remove a i, .add a j, .remove a i] = some s
    simp only [applyActionAux_cons, applyActionAux_nil, orSetStep,
      Finset.mem_insert, true_or, or_true, ↓reduceDIte, Option.bind_some, Option.some.injEq]
    ext x <;> simp [s]
  · change applyActionAux orSetStep ⟨∅, ∅, Finset.empty_subset _⟩
      [.add a i, .remove a i, .remove a i, .add a j] = some s
    simp only [applyActionAux_cons, applyActionAux_nil, orSetStep,
      Finset.mem_insert, true_or, ↓reduceDIte, Option.bind_some, Option.some.injEq]
    ext x <;> simp [s]
  · change applyActionAux orSetStep ⟨∅, ∅, Finset.empty_subset _⟩
      [.add a i, .remove a i] = some s'
    simp only [applyActionAux_cons, applyActionAux_nil, orSetStep,
      Finset.mem_insert, true_or, ↓reduceDIte, Option.bind_some, Option.some.injEq]
    ext x <;> simp [s']
  · refine ⟨j, ?_, ?_⟩
    · simp [s]
    · simp [s, hij.symm]
  · rintro ⟨k, hk_add, hk_rem⟩
    exact hk_rem hk_add

/-- Section 1.3: an OR-Set over nonempty element and tag types is not undoable. -/
theorem orSetCRDT_not_undoable (α : Type u) (ι : Type v) [Fintype α] [Fintype ι]
    [DecidableEq α] [DecidableEq ι] [Nonempty α] [Nonempty ι] :
    ¬ (orSetCRDT α ι).IsUndoable := by
  intro hundo
  obtain ⟨a⟩ := ‹Nonempty α›
  obtain ⟨i⟩ := ‹Nonempty ι›
  let s₁ : ORSetState α ι := ⟨{(a, i)}, ∅, Finset.empty_subset _⟩
  let s₂ : ORSetState α ι := ⟨{(a, i)}, {(a, i)}, Finset.Subset.rfl⟩
  have hstep : orSetStep s₁ (.remove a i) = some s₂ := by
    simp [orSetStep, s₁, s₂]
  have hok : (orSetCRDT α ι).opOk s₁ (.remove a i) := by
    change (orSetStep s₁ (.remove a i)).isSome = true
    rw [hstep]
    rfl
  rcases hundo hok with ⟨q, hq⟩
  let q' : List (ORSetOp α ι) := q
  change applyActionAux orSetStep s₁ (.remove a i :: q') = some s₁ at hq
  rw [applyActionAux_cons, hstep, Option.bind_some] at hq
  have hsub := applyActionAux_orSetStep_removed_subset hq
  have hmem : (a, i) ∈ s₁.removed := hsub (by simp [s₂])
  exact Finset.notMem_empty _ hmem

/-! ### Section 1.4 and Section 2.2: The PN-Set CRDT -/

/-- Primitive set operations `add a` and `remove a` for PN-Set and T-Set CRDTs. -/
inductive SetOp (α : Type u) : Type u
  | add (a : α)
  | remove (a : α)
  deriving DecidableEq

instance {α : Type u} [Finite α] : Finite (SetOp α) :=
  Finite.of_equiv (α ⊕ α)
    { toFun := fun | Sum.inl a => .add a | Sum.inr a => .remove a
      invFun := fun | .add a => Sum.inl a | .remove a => Sum.inr a
      left_inv := fun | Sum.inl _ => rfl | Sum.inr _ => rfl
      right_inv := fun | .add _ => rfl | .remove _ => rfl }

/-- Net count contribution of a `SetOp α` at element `x`. -/
@[expose]
def SetOp.deltaAt {α : Type u} [DecidableEq α] (x : α) : SetOp α → ℤ
  | .add a => if a = x then 1 else 0
  | .remove a => if a = x then -1 else 0

/-- Membership predicate for a PN-Set state `s : α → ℤ`: element `a` is present iff it has been
added strictly more times than removed (`0 < s a`). -/
@[expose]
def pnSetMem {α : Type u} (s : α → ℤ) (a : α) : Prop :=
  0 < s a

/-- Transition function for the per-element counter representation of the PN-Set CRDT. -/
@[expose]
def pnSetStep {α : Type u} [DecidableEq α] (s : α → ℤ) : SetOp α → Option (α → ℤ)
  | .add a => some (Function.update s a (s a + 1))
  | .remove a => some (Function.update s a (s a - 1))

private theorem applyActionAux_pnSetStep {α : Type u} [DecidableEq α]
    (s : α → ℤ) (l : List (SetOp α)) :
    applyActionAux pnSetStep s l =
      some (fun x ↦ s x + (l.map (SetOp.deltaAt x)).sum) := by
  induction l generalizing s with
  | nil => simp
  | cons op l ih =>
    cases op with
    | add a =>
      simp only [applyActionAux_cons, pnSetStep, Option.bind_some, ih, List.map_cons,
        List.sum_cons, SetOp.deltaAt]
      congr 1
      ext x
      by_cases hax : a = x
      · subst hax
        simp only [Function.update_self, ↓reduceIte]
        ring
      · simp [Function.update_of_ne (Ne.symm hax), hax]
    | remove a =>
      simp only [applyActionAux_cons, pnSetStep, Option.bind_some, ih, List.map_cons,
        List.sum_cons, SetOp.deltaAt]
      congr 1
      ext x
      by_cases hax : a = x
      · subst hax
        simp only [Function.update_self, ↓reduceIte]
        ring
      · simp [Function.update_of_ne (Ne.symm hax), hax]

private def pnSetReplicateElem {α : Type u} (a : α) (z : ℤ) : List (SetOp α) :=
  if 0 ≤ z then List.replicate z.toNat (.add a)
  else List.replicate (-z).toNat (.remove a)

private theorem sum_deltaAt_pnSetReplicateElem {α : Type u} [DecidableEq α]
    (a x : α) (z : ℤ) :
    ((pnSetReplicateElem a z).map (SetOp.deltaAt x)).sum = if a = x then z else 0 := by
  dsimp only [pnSetReplicateElem]
  split_ifs with hz hax hax
  · simp [SetOp.deltaAt, hax, Int.toNat_of_nonneg hz]
  · simp [SetOp.deltaAt, hax]
  · have hneg : 0 ≤ -z := by omega
    simp only [List.map_replicate, List.sum_replicate, SetOp.deltaAt, hax, ↓reduceIte, nsmul_eq_mul,
      mul_neg, mul_one, Int.toNat_of_nonneg hneg, neg_neg]
  · simp [SetOp.deltaAt, hax]

/-- The PN-Set CRDT on a finite universe of elements `α` (Section 1.4): states record the integer
net count of additions minus removals for each element. -/
@[expose]
def pnSetCRDT (α : Type u) [Fintype α] [DecidableEq α] : CRDT.{u, u} where
  State := α → ℤ
  init _ := 0
  Op := SetOp α
  finiteOps := inferInstance
  step := pnSetStep
  reachable s := by
    let l : List (SetOp α) := (Finset.univ : Finset α).toList.flatMap fun a ↦
      pnSetReplicateElem a (s a)
    refine ⟨l, ?_⟩
    rw [applyActionAux_pnSetStep]
    congr 1
    ext x
    have hgen : ∀ (xs : List α), xs.Nodup →
        ((xs.flatMap fun a ↦ pnSetReplicateElem a (s a)).map (SetOp.deltaAt x)).sum =
          if x ∈ xs then s x else 0 := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons a xs ih =>
        rcases List.nodup_cons.1 hxs with ⟨hax, hxs'⟩
        simp only [List.flatMap_cons, List.map_append, List.sum_append,
          sum_deltaAt_pnSetReplicateElem, ih hxs', List.mem_cons]
        by_cases h : a = x
        · subst h
          simp [hax]
        · have hne : x ≠ a := Ne.symm h
          simp [h, hne]
    have h := hgen (Finset.univ : Finset α).toList (Finset.nodup_toList _)
    simpa [l] using h
  commute := by
    intro s s₁ s₂ p q hp hq
    cases p with
    | add a =>
      cases q with
      | add b =>
        simp only [pnSetStep, Option.some.injEq] at hp hq
        subst hp; subst hq
        refine ⟨fun x ↦ s x + (if a = x then 1 else 0) + (if b = x then 1 else 0), ?_, ?_⟩
        · simp only [pnSetStep, Option.some.injEq]
          ext x
          by_cases hbx : b = x <;> by_cases hax : a = x <;>
            simp [Function.update, hbx, hax, Ne.symm]
        · simp only [pnSetStep, Option.some.injEq]
          ext x
          by_cases hbx : b = x <;> by_cases hax : a = x <;>
            simp [Function.update, hbx, hax, Ne.symm]
      | remove b =>
        simp only [pnSetStep, Option.some.injEq] at hp hq
        subst hp; subst hq
        refine ⟨fun x ↦ s x + (if a = x then 1 else 0) - (if b = x then 1 else 0), ?_, ?_⟩
        · simp only [pnSetStep, Option.some.injEq]
          ext x
          by_cases hbx : b = x <;> by_cases hax : a = x <;>
            simp [Function.update, hbx, hax, Ne.symm]
        · simp only [pnSetStep, Option.some.injEq]
          ext x
          by_cases hbx : b = x <;> by_cases hax : a = x <;>
            simp [Function.update, hbx, hax, Ne.symm]
    | remove a =>
      cases q with
      | add b =>
        simp only [pnSetStep, Option.some.injEq] at hp hq
        subst hp; subst hq
        refine ⟨fun x ↦ s x - (if a = x then 1 else 0) + (if b = x then 1 else 0), ?_, ?_⟩
        · simp only [pnSetStep, Option.some.injEq]
          ext x
          by_cases hbx : b = x <;> by_cases hax : a = x <;>
            simp [Function.update, hbx, hax, Ne.symm]
        · simp only [pnSetStep, Option.some.injEq]
          ext x
          by_cases hbx : b = x <;> by_cases hax : a = x <;>
            simp [Function.update, hbx, hax, Ne.symm]
      | remove b =>
        simp only [pnSetStep, Option.some.injEq] at hp hq
        subst hp; subst hq
        refine ⟨fun x ↦ s x - (if a = x then 1 else 0) - (if b = x then 1 else 0), ?_, ?_⟩
        · simp only [pnSetStep, Option.some.injEq]
          ext x
          by_cases hbx : b = x <;> by_cases hax : a = x <;>
            simp [Function.update, hbx, hax, Ne.symm]
        · simp only [pnSetStep, Option.some.injEq]
          ext x
          by_cases hbx : b = x <;> by_cases hax : a = x <;>
            simp [Function.update, hbx, hax, Ne.symm]

/-- The PN-Set CRDT is undoable (`add a` and `remove a` cancel each other). -/
@[expose]
def pnSetUndoableCRDT (α : Type u) [Fintype α] [DecidableEq α] : UndoableCRDT.{u, u} where
  toCRDT := pnSetCRDT α
  undo := by
    intro (s : α → ℤ) (op : SetOp α) _
    cases op with
    | add a =>
      refine ⟨[.remove a], (applyActionAux_pnSetStep s [.add a, .remove a]).trans ?_⟩
      congr 1
      ext x
      by_cases hax : a = x <;> simp [SetOp.deltaAt, hax]
    | remove a =>
      refine ⟨[.add a], (applyActionAux_pnSetStep s [.remove a, .add a]).trans ?_⟩
      congr 1
      ext x
      by_cases hax : a = x <;> simp [SetOp.deltaAt, hax]

/-- Section 1.4: executing `add a; remove a; remove a` from the empty PN-Set reaches a state where
`a` has count `-1` (absent), so a subsequent `add a` brings the count to `0` (still empty). -/
theorem pnSet_negative_state {α : Type u} [Fintype α] [DecidableEq α] (a : α) :
    ∃ s : α → ℤ,
      (pnSetCRDT α).applyAction (pnSetCRDT α).init [.add a, .remove a, .remove a] = some s ∧
      s a = -1 ∧ ¬ pnSetMem s a ∧
      (pnSetCRDT α).step s (.add a) = some (pnSetCRDT α).init := by
  let s : α → ℤ := fun x ↦ if a = x then -1 else 0
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · change applyActionAux pnSetStep (fun _ ↦ 0) [.add a, .remove a, .remove a] = some s
    rw [applyActionAux_pnSetStep]
    congr 1
    ext x
    by_cases hax : a = x <;> simp [SetOp.deltaAt, s, hax]
  · simp [s]
  · simp [pnSetMem, s]
  · change pnSetStep s (.add a) = some (fun _ ↦ 0)
    simp only [pnSetStep, Option.some.injEq]
    ext x
    by_cases hax : a = x
    · subst hax; simp [s]
    · simp [Function.update_of_ne (Ne.symm hax), s, hax]

/-- Net integer count of element `a` in an unordered operation log `Multiset (SetOp α)`. -/
@[expose]
def pnLogNetCount {α : Type u} [DecidableEq α] (m : Multiset (SetOp α)) (a : α) : ℤ :=
  (m.count (.add a) : ℤ) - (m.count (.remove a) : ℤ)

private theorem pnLogNetCount_cons {α : Type u} [DecidableEq α]
    (op : SetOp α) (m : Multiset (SetOp α)) (a : α) :
    pnLogNetCount (op ::ₘ m) a = pnLogNetCount m a + op.deltaAt a := by
  cases op with
  | add b =>
    have hne_rem : SetOp.remove a ≠ SetOp.add b := fun h ↦ by cases h
    by_cases hba : b = a
    · subst hba
      simp only [pnLogNetCount, SetOp.deltaAt, ↓reduceIte, Multiset.count_cons_self,
        Multiset.count_cons_of_ne hne_rem, Nat.cast_add, Nat.cast_one]
      ring
    · have hne_add : SetOp.add a ≠ SetOp.add b := fun h ↦ hba (SetOp.add.inj h).symm
      simp [pnLogNetCount, SetOp.deltaAt, hba, Multiset.count_cons_of_ne hne_add,
        Multiset.count_cons_of_ne hne_rem]
  | remove b =>
    have hne_add : SetOp.add a ≠ SetOp.remove b := fun h ↦ by cases h
    by_cases hba : b = a
    · subst hba
      simp only [pnLogNetCount, SetOp.deltaAt, ↓reduceIte, Multiset.count_cons_self,
        Multiset.count_cons_of_ne hne_add, Nat.cast_add, Nat.cast_one]
      ring
    · have hne_rem : SetOp.remove a ≠ SetOp.remove b := fun h ↦ hba (SetOp.remove.inj h).symm
      simp [pnLogNetCount, SetOp.deltaAt, hba, Multiset.count_cons_of_ne hne_add,
        Multiset.count_cons_of_ne hne_rem]

/-- Logical equivalence of unordered PN-Set operation logs: identical net counts for all `a : α`. -/
@[expose]
def pnLogSetoid (α : Type u) [DecidableEq α] : Setoid (Multiset (SetOp α)) where
  r m₁ m₂ := ∀ a : α, pnLogNetCount m₁ a = pnLogNetCount m₂ a
  iseqv :=
    { refl := fun _ _ ↦ rfl
      symm := fun h a ↦ (h a).symm
      trans := fun h₁ h₂ a ↦ (h₁ a).trans (h₂ a) }

/-- Abstract state of the unordered-log PN-Set representation (Section 1.4): unordered logs of
`add`/`remove` operations quotiented by logical equivalence (net count). -/
abbrev PNLogState (α : Type u) [DecidableEq α] : Type u :=
  Quotient (pnLogSetoid α)

/-- Unordered-log representation of the PN-Set CRDT (Section 1.4, Section 2.2): operations append
to the unordered log `Multiset (SetOp α)` modulo logical equivalence. -/
def pnSetLogCRDT (α : Type u) [Fintype α] [DecidableEq α] : CRDT.{u, u} where
  State := PNLogState α
  init := Quotient.mk (pnLogSetoid α) 0
  Op := SetOp α
  finiteOps := inferInstance
  step s op :=
    some <| Quotient.liftOn s (fun m ↦ Quotient.mk (pnLogSetoid α) (op ::ₘ m))
      (fun m₁ m₂ h ↦ by
        apply Quotient.sound
        intro a
        rw [pnLogNetCount_cons, pnLogNetCount_cons, h a])
  reachable s := by
    refine Quotient.inductionOn s fun m ↦ ?_
    induction m using Multiset.induction_on with
    | empty => exact ⟨[], rfl⟩
    | cons op m ih =>
      rcases ih with ⟨a, ha⟩
      refine ⟨a ++ [op], ?_⟩
      rw [applyActionAux_append, ha, Option.bind_some, applyActionAux_singleton]
      rfl
  commute := by
    intro s s₁ s₂ p q hp hq
    refine Quotient.inductionOn s (fun m hp hq ↦ ?_) hp hq
    cases hp; cases hq
    refine ⟨Quotient.mk (pnLogSetoid α) (q ::ₘ p ::ₘ m), rfl, ?_⟩
    congr 1
    apply Quotient.sound
    intro a
    rw [Multiset.cons_swap]

/-- Section 2.2: the unordered-log PN-Set representation is equivalent to the per-element integer
counter PN-Set representation. -/
noncomputable def pnSetLog_equiv_pnSet (α : Type u) [Fintype α] [DecidableEq α] :
    CRDTEquiv (pnSetLogCRDT α) (pnSetCRDT α) := by
  let toCount : PNLogState α → (α → ℤ) :=
    Quotient.lift (fun m a ↦ pnLogNetCount m a) (fun _ _ h ↦ funext h)
  let fromCount : (α → ℤ) → PNLogState α := fun s ↦
    Quotient.mk (pnLogSetoid α)
      ((Finset.univ : Finset α).toList.flatMap (fun a ↦ pnSetReplicateElem a (s a)) :
        Multiset (SetOp α))
  have hnet_list : ∀ (l : List (SetOp α)) (a : α),
      pnLogNetCount (l : Multiset (SetOp α)) a = (l.map (SetOp.deltaAt a)).sum := by
    intro l a
    induction l with
    | nil => simp [pnLogNetCount]
    | cons op l ih =>
      change pnLogNetCount (op ::ₘ (l : Multiset (SetOp α))) a = _
      rw [pnLogNetCount_cons, ih, List.map_cons, List.sum_cons, add_comm]
  have hright : Function.RightInverse fromCount toCount := by
    intro s
    ext x
    change pnLogNetCount _ x = s x
    rw [hnet_list]
    have hgen : ∀ (xs : List α), xs.Nodup →
        ((xs.flatMap fun a ↦ pnSetReplicateElem a (s a)).map (SetOp.deltaAt x)).sum =
          if x ∈ xs then s x else 0 := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons a xs ih =>
        rcases List.nodup_cons.1 hxs with ⟨hax, hxs'⟩
        simp only [List.flatMap_cons, List.map_append, List.sum_append,
          sum_deltaAt_pnSetReplicateElem, ih hxs', List.mem_cons]
        by_cases h : a = x
        · subst h; simp [hax]
        · have hne : x ≠ a := Ne.symm h
          simp [h, hne]
    have h := hgen (Finset.univ : Finset α).toList (Finset.nodup_toList _)
    simpa using h
  have hleft : Function.LeftInverse fromCount toCount := by
    intro q
    refine Quotient.inductionOn q fun m ↦ ?_
    apply Quotient.sound
    intro a
    exact congrFun (hright (pnLogNetCount m)) a
  refine
    { stateEquiv := ⟨toCount, fromCount, hleft, hright⟩
      mapOp := fun op ↦ [op]
      invMapOp := fun op ↦ [op]
      map_init := funext fun a ↦ by
        change pnLogNetCount 0 a = 0
        simp [pnLogNetCount]
      map_step := ?_
      invMap_step := ?_ }
  · intro (s : PNLogState α) (t : PNLogState α) (op : SetOp α) hstep
    refine Quotient.inductionOn s (fun m hstep ↦ ?_) hstep
    change some (Quotient.mk (pnLogSetoid α) (op ::ₘ m)) = some t at hstep
    cases hstep
    cases op with
    | add b =>
      change some (Function.update (pnLogNetCount m) b (pnLogNetCount m b + 1)) =
        some (pnLogNetCount (SetOp.add b ::ₘ m))
      congr 1
      ext a
      rw [pnLogNetCount_cons]
      by_cases hba : b = a
      · subst hba; simp [SetOp.deltaAt]
      · simp [Function.update_of_ne (Ne.symm hba), SetOp.deltaAt, hba]
    | remove b =>
      change some (Function.update (pnLogNetCount m) b (pnLogNetCount m b - 1)) =
        some (pnLogNetCount (SetOp.remove b ::ₘ m))
      congr 1
      ext a
      rw [pnLogNetCount_cons]
      by_cases hba : b = a
      · subst hba; simp [SetOp.deltaAt, sub_eq_add_neg]
      · simp [Function.update_of_ne (Ne.symm hba), SetOp.deltaAt, hba]
  · intro (s' : α → ℤ) (t' : α → ℤ) (op : SetOp α) hstep
    change pnSetStep s' op = some t' at hstep
    have hpre : ∀ a : α, toCount (fromCount s') a = s' a := congrFun (hright s')
    cases op with
    | add b =>
      simp only [pnSetStep, Option.some.injEq] at hstep
      cases hstep
      change some _ = some (fromCount (Function.update s' b (s' b + 1)))
      congr 1
      apply Quotient.sound
      intro a
      have h1 : pnLogNetCount _ a = Function.update s' b (s' b + 1) a :=
        congrFun (hright (Function.update s' b (s' b + 1))) a
      have ha : pnLogNetCount _ a = s' a := hpre a
      rw [pnLogNetCount_cons, ha, h1]
      by_cases hba : b = a
      · subst hba; simp [SetOp.deltaAt]
      · simp [Function.update_of_ne (Ne.symm hba), SetOp.deltaAt, hba]
    | remove b =>
      simp only [pnSetStep, Option.some.injEq] at hstep
      cases hstep
      change some _ = some (fromCount (Function.update s' b (s' b - 1)))
      congr 1
      apply Quotient.sound
      intro a
      have h1 : pnLogNetCount _ a = Function.update s' b (s' b - 1) a :=
        congrFun (hright (Function.update s' b (s' b - 1))) a
      have ha : pnLogNetCount _ a = s' a := hpre a
      rw [pnLogNetCount_cons, ha, h1]
      by_cases hba : b = a
      · subst hba; simp [SetOp.deltaAt, sub_eq_add_neg]
      · simp [Function.update_of_ne (Ne.symm hba), SetOp.deltaAt, hba]

/-- Section 1.4 & 2.2: the PN-Set CRDT on a finite element type `α` is equivalent to a tuple of
`Fintype.card α` unbounded counter CRDTs. -/
noncomputable def pnSet_equiv_counterTuple (α : Type u) [Fintype α] [DecidableEq α] :
    CRDTEquiv (pnSetCRDT α)
      (counterTupleCRDT (fun _ : Fin (Fintype.card α) ↦ CounterSpec.unbounded)) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  refine
    { stateEquiv := Equiv.arrowCongr e (Equiv.refl ℤ)
      mapOp := fun
        | .add a => [⟨e a, .inc⟩]
        | .remove a => [⟨e a, .dec⟩]
      invMapOp := fun
        | ⟨i, .inc⟩ => [.add (e.symm i)]
        | ⟨i, .dec⟩ => [.remove (e.symm i)]
      map_init := rfl
      map_step := ?_
      invMap_step := ?_ }
  · intro (s : α → ℤ) (t : α → ℤ) (op : SetOp α) hstep
    change pnSetStep s op = some t at hstep
    cases op with
    | add a =>
      simp only [pnSetStep, Option.some.injEq] at hstep
      cases hstep
      change some (Function.update (fun i ↦ s (e.symm i)) (e a) (s (e.symm (e a)) + 1)) =
        some (fun i ↦ Function.update s a (s a + 1) (e.symm i))
      congr 1
      ext i
      by_cases hi : i = e a
      · subst hi; simp
      · have hne : e.symm i ≠ a := fun h ↦ hi (by rw [← h, Equiv.apply_symm_apply])
        simp [Function.update_of_ne hi, Function.update_of_ne hne]
    | remove a =>
      simp only [pnSetStep, Option.some.injEq] at hstep
      cases hstep
      change some (Function.update (fun i ↦ s (e.symm i)) (e a) (s (e.symm (e a)) + (-1))) =
        some (fun i ↦ Function.update s a (s a - 1) (e.symm i))
      congr 1
      ext i
      by_cases hi : i = e a
      · subst hi; simp [sub_eq_add_neg]
      · have hne : e.symm i ≠ a := fun h ↦ hi (by rw [← h, Equiv.apply_symm_apply])
        simp [Function.update_of_ne hi, Function.update_of_ne hne]
  · intro (s' : Fin (Fintype.card α) → ℤ) (t' : Fin (Fintype.card α) → ℤ)
      (op : (i : Fin (Fintype.card α)) × CounterOp) hstep
    rcases op with ⟨i, op⟩
    cases op with
    | inc =>
      change some (Function.update s' i (s' i + 1)) = some t' at hstep
      cases hstep
      change some (Function.update (fun a ↦ s' (e a)) (e.symm i) (s' (e (e.symm i)) + 1)) =
        some (fun a ↦ Function.update s' i (s' i + 1) (e a))
      congr 1
      ext a
      by_cases ha : a = e.symm i
      · subst ha; simp
      · have hne : e a ≠ i := fun h ↦ ha (by rw [← h, Equiv.symm_apply_apply])
        simp [Function.update_of_ne ha, Function.update_of_ne hne]
    | dec =>
      change some (Function.update s' i (s' i + (-1))) = some t' at hstep
      cases hstep
      change some (Function.update (fun a ↦ s' (e a)) (e.symm i) (s' (e (e.symm i)) - 1)) =
        some (fun a ↦ Function.update s' i (s' i + (-1)) (e a))
      congr 1
      ext a
      by_cases ha : a = e.symm i
      · subst ha; simp [sub_eq_add_neg]
      · have hne : e a ≠ i := fun h ↦ ha (by rw [← h, Equiv.symm_apply_apply])
        simp [Function.update_of_ne ha, Function.update_of_ne hne]

/-! ### Section 1.5: The T-Set CRDT -/

/-- Transition function for the T-Set CRDT (Section 1.5): both `add a` and `remove a` toggle the
modulo-2 counter at element `a`. -/
@[expose]
def tSetStep {α : Type u} [DecidableEq α] (s : α → ZMod 2) : SetOp α → Option (α → ZMod 2)
  | .add a => some (Function.update s a (s a + 1))
  | .remove a => some (Function.update s a (s a + 1))

private theorem applyActionAux_tSetStep {α : Type u} [DecidableEq α]
    (s : α → ZMod 2) (l : List (SetOp α)) :
    applyActionAux tSetStep s l =
      some (fun x ↦ s x + (l.map fun
        | .add a => if a = x then (1 : ZMod 2) else 0
        | .remove a => if a = x then (1 : ZMod 2) else 0).sum) := by
  induction l generalizing s with
  | nil => simp
  | cons op l ih =>
    cases op with
    | add a =>
      simp only [applyActionAux_cons, tSetStep, Option.bind_some, ih, List.map_cons,
        List.sum_cons]
      congr 1
      ext x
      by_cases hax : a = x
      · subst hax
        simp only [Function.update_self, ↓reduceIte]
        ring
      · simp [Function.update_of_ne (Ne.symm hax), hax]
    | remove a =>
      simp only [applyActionAux_cons, tSetStep, Option.bind_some, ih, List.map_cons,
        List.sum_cons]
      congr 1
      ext x
      by_cases hax : a = x
      · subst hax
        simp only [Function.update_self, ↓reduceIte]
        ring
      · simp [Function.update_of_ne (Ne.symm hax), hax]

/-- The T-Set CRDT on a finite element type `α` (Section 1.5): one modulo-2 counter per element. -/
@[expose]
def tSetCRDT (α : Type u) [Fintype α] [DecidableEq α] : CRDT.{u, u} where
  State := α → ZMod 2
  init _ := 0
  Op := SetOp α
  finiteOps := inferInstance
  step := tSetStep
  reachable s := by
    let l : List (SetOp α) :=
      ((Finset.univ : Finset α).filter (fun a ↦ s a = 1)).toList.map SetOp.add
    refine ⟨l, ?_⟩
    rw [applyActionAux_tSetStep]
    congr 1
    ext x
    have hgen : ∀ (xs : List α), xs.Nodup →
        ((xs.map SetOp.add).map fun
          | .add a => if a = x then (1 : ZMod 2) else 0
          | .remove a => if a = x then (1 : ZMod 2) else 0).sum =
          if x ∈ xs then (1 : ZMod 2) else 0 := by
      intro xs hxs
      induction xs with
      | nil => simp
      | cons a xs ih =>
        rcases List.nodup_cons.1 hxs with ⟨hax, hxs'⟩
        simp only [List.map_cons, List.sum_cons, ih hxs', List.mem_cons]
        by_cases h : a = x
        · subst h; simp [hax]
        · have hne : x ≠ a := Ne.symm h
          simp [h, hne]
    have h := hgen ((Finset.univ : Finset α).filter (fun a ↦ s a = 1)).toList
      (Finset.nodup_toList _)
    simp only [l, zero_add, h, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]
    have hval : s x = 0 ∨ s x = 1 := by
      have : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
      exact this (s x)
    rcases hval with h0 | h1
    · simp [h0]
    · simp [h1]
  commute := by
    intro s s₁ s₂ p q hp hq
    have hstep_eq : ∀ (r : SetOp α),
        ∃ a : α, tSetStep s r = some (Function.update s a (s a + 1)) ∧
          ∀ t, tSetStep t r = some (Function.update t a (t a + 1)) := by
      intro r
      cases r with
      | add a => exact ⟨a, rfl, fun _ ↦ rfl⟩
      | remove a => exact ⟨a, rfl, fun _ ↦ rfl⟩
    rcases hstep_eq p with ⟨a, hpa, hpa_all⟩
    rcases hstep_eq q with ⟨b, hqb, hqb_all⟩
    rw [hpa] at hp
    rw [hqb] at hq
    cases hp; cases hq
    refine ⟨fun x ↦ s x + (if a = x then 1 else 0) + (if b = x then 1 else 0), ?_, ?_⟩
    · rw [hqb_all]
      congr 1
      ext x
      by_cases hbx : b = x <;> by_cases hax : a = x <;>
        simp [Function.update, hbx, hax, Ne.symm]
    · rw [hpa_all]
      congr 1
      ext x
      by_cases hbx : b = x <;> by_cases hax : a = x <;>
        simp [Function.update, hbx, hax, Ne.symm]

/-- The T-Set CRDT is undoable (applying the same operation twice toggles back). -/
@[expose]
def tSetUndoableCRDT (α : Type u) [Fintype α] [DecidableEq α] : UndoableCRDT.{u, u} where
  toCRDT := tSetCRDT α
  undo := by
    intro (s : α → ZMod 2) (op : SetOp α) _
    have htwo : (1 : ZMod 2) + 1 = 0 := by decide
    cases op with
    | add a =>
      refine ⟨[.add a], (applyActionAux_tSetStep s [.add a, .add a]).trans ?_⟩
      congr 1
      ext x
      by_cases hax : a = x
      · subst hax; simp [htwo]
      · simp [hax]
    | remove a =>
      refine ⟨[.remove a], (applyActionAux_tSetStep s [.remove a, .remove a]).trans ?_⟩
      congr 1
      ext x
      by_cases hax : a = x
      · subst hax; simp [htwo]
      · simp [hax]

/-- Section 1.5: in a T-Set, `add a` and `remove a` have the exact same state-transition effect. -/
theorem tSet_add_eq_remove {α : Type u} [Fintype α] [DecidableEq α] (s : α → ZMod 2) (a : α) :
    (tSetCRDT α).step s (.add a) = (tSetCRDT α).step s (.remove a) := rfl

/-- Section 1.5: the T-Set CRDT on a finite element type `α` is equivalent to a tuple of
`Fintype.card α` modulo-2 counter CRDTs. -/
noncomputable def tSet_equiv_mod2CounterTuple (α : Type u) [Fintype α] [DecidableEq α] :
    CRDTEquiv (tSetCRDT α)
      (counterTupleCRDT (fun _ : Fin (Fintype.card α) ↦ CounterSpec.modulo 2 (by decide))) := by
  let e : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
  have hneg1 : ((-1 : ℤ) : ZMod 2) = 1 := by decide
  refine
    { stateEquiv := Equiv.arrowCongr e (Equiv.refl (ZMod 2))
      mapOp := fun
        | .add a => [⟨e a, .inc⟩]
        | .remove a => [⟨e a, .dec⟩]
      invMapOp := fun
        | ⟨i, .inc⟩ => [.add (e.symm i)]
        | ⟨i, .dec⟩ => [.remove (e.symm i)]
      map_init := rfl
      map_step := ?_
      invMap_step := ?_ }
  · intro (s : α → ZMod 2) (t : α → ZMod 2) (op : SetOp α) hstep
    change tSetStep s op = some t at hstep
    cases op with
    | add a =>
      simp only [tSetStep, Option.some.injEq] at hstep
      cases hstep
      change some (Function.update (fun i ↦ s (e.symm i)) (e a)
          (s (e.symm (e a)) + ((1 : ℤ) : ZMod 2))) =
        some (fun i ↦ Function.update s a (s a + 1) (e.symm i))
      congr 1
      ext i
      by_cases hi : i = e a
      · subst hi; simp
      · have hne : e.symm i ≠ a := fun h ↦ hi (by rw [← h, Equiv.apply_symm_apply])
        simp [Function.update_of_ne hi, Function.update_of_ne hne]
    | remove a =>
      simp only [tSetStep, Option.some.injEq] at hstep
      cases hstep
      change some (Function.update (fun i ↦ s (e.symm i)) (e a)
          (s (e.symm (e a)) + ((-1 : ℤ) : ZMod 2))) =
        some (fun i ↦ Function.update s a (s a + 1) (e.symm i))
      congr 1
      ext i
      by_cases hi : i = e a
      · subst hi; simp [hneg1]
      · have hne : e.symm i ≠ a := fun h ↦ hi (by rw [← h, Equiv.apply_symm_apply])
        simp [Function.update_of_ne hi, Function.update_of_ne hne]
  · intro (s' : Fin (Fintype.card α) → ZMod 2) (t' : Fin (Fintype.card α) → ZMod 2)
      (op : (i : Fin (Fintype.card α)) × CounterOp) hstep
    rcases op with ⟨i, op⟩
    cases op with
    | inc =>
      change some (Function.update s' i (s' i + ((1 : ℤ) : ZMod 2))) = some t' at hstep
      cases hstep
      change some (Function.update (fun a ↦ s' (e a)) (e.symm i) (s' (e (e.symm i)) + 1)) =
        some (fun a ↦ Function.update s' i (s' i + ((1 : ℤ) : ZMod 2)) (e a))
      congr 1
      ext a
      by_cases ha : a = e.symm i
      · subst ha; simp
      · have hne : e a ≠ i := fun h ↦ ha (by rw [← h, Equiv.symm_apply_apply])
        simp [Function.update_of_ne ha, Function.update_of_ne hne]
    | dec =>
      change some (Function.update s' i (s' i + ((-1 : ℤ) : ZMod 2))) = some t' at hstep
      cases hstep
      change some (Function.update (fun a ↦ s' (e a)) (e.symm i) (s' (e (e.symm i)) + 1)) =
        some (fun a ↦ Function.update s' i (s' i + ((-1 : ℤ) : ZMod 2)) (e a))
      congr 1
      ext a
      by_cases ha : a = e.symm i
      · subst ha; simp [hneg1]
      · have hne : e a ≠ i := fun h ↦ ha (by rw [← h, Equiv.symm_apply_apply])
        simp [Function.update_of_ne ha, Function.update_of_ne hne]

/-! ### Section 2.2 Example: Counter CRDT with "Increment Twice" -/

/-- Primitive operations for a counter CRDT exposing `inc`, `dec`, and `inc2` (Section 2.2). -/
inductive CounterInc2Op : Type
  | inc
  | dec
  | inc2
  deriving DecidableEq

instance : Finite CounterInc2Op :=
  Finite.of_equiv (Fin 3)
    { toFun := fun
        | ⟨0, _⟩ => .inc
        | ⟨1, _⟩ => .dec
        | ⟨2, _⟩ => .inc2
      invFun := fun
        | .inc => ⟨0, by decide⟩
        | .dec => ⟨1, by decide⟩
        | .inc2 => ⟨2, by decide⟩
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun | .inc => rfl | .dec => rfl | .inc2 => rfl }

/-- Delta of a `CounterInc2Op`. -/
@[expose]
def CounterInc2Op.delta : CounterInc2Op → ℤ
  | .inc => 1
  | .dec => -1
  | .inc2 => 2

private theorem applyActionAux_counterInc2 (s : ℤ) (a : List CounterInc2Op) :
    applyActionAux (fun x p ↦ some (x + p.delta)) s a =
      some (s + (a.map CounterInc2Op.delta).sum) := by
  induction a generalizing s with
  | nil => simp
  | cons p a ih =>
    simp only [applyActionAux_cons, Option.bind_some, ih, List.map_cons, List.sum_cons]
    ring_nf

/-- Counter CRDT exposing `inc`, `dec`, and `inc2` ("increment twice", Section 2.2). -/
@[expose]
def counterWithInc2CRDT : CRDT.{0, 0} where
  State := ℤ
  init := 0
  Op := CounterInc2Op
  finiteOps := inferInstance
  step s p := some (s + p.delta)
  reachable s := by
    rcases Int.eq_nat_or_neg s with ⟨n, rfl | rfl⟩
    · refine ⟨List.replicate n .inc, ?_⟩
      rw [applyActionAux_counterInc2]
      simp [CounterInc2Op.delta]
    · refine ⟨List.replicate n .dec, ?_⟩
      rw [applyActionAux_counterInc2]
      simp [CounterInc2Op.delta]
  commute := by
    intro s s₁ s₂ p q hs₁ hs₂
    cases hs₁; cases hs₂
    exact ⟨s + p.delta + q.delta, rfl, by congr 1; ring⟩

/-- Section 2.2: the standard counter CRDT is equivalent to the counter CRDT with an additional
"increment twice" operation. -/
@[expose]
def counter_equiv_counterWithInc2 : CRDTEquiv counterCRDT counterWithInc2CRDT where
  stateEquiv := Equiv.refl ℤ
  mapOp := fun | .inc => [.inc] | .dec => [.dec]
  invMapOp := fun | .inc => [.inc] | .dec => [.dec] | .inc2 => [.inc, .inc]
  map_init := rfl
  map_step := by
    intro (s : ℤ) (t : ℤ) (p : CounterOp) h
    change some (s + p.delta) = some t at h
    cases h
    cases p <;> rfl
  invMap_step := by
    intro (s : ℤ) (t : ℤ) (p : CounterInc2Op) h
    change some (s + p.delta) = some t at h
    cases h
    cases p with
    | inc => rfl
    | dec => rfl
    | inc2 =>
      change applyActionAux counterCRDT.step s [.inc, .inc] = some (s + 2)
      exact (applyAction_counterCRDT s [.inc, .inc]).trans (congrArg some (by
        rw [CounterOp.sumDelta_cons, CounterOp.sumDelta_cons, CounterOp.sumDelta_nil,
          CounterOp.delta_inc]
        ring))

/-! ### Section 3: Nonnegative Counter Impossibility and Intended-Domain Witnesses -/

/-- Partial transition of the nonnegative counter (Section 3): `inc` adds 1 and `dec` subtracts 1
only on strictly positive states. -/
@[expose]
def nonnegCounterStep : ℕ → CounterOp → Option ℕ
  | n, .inc => some (n + 1)
  | 0, .dec => none
  | n + 1, .dec => some n

/-- Section 3: the nonnegative counter fails Axiom 1 (Commutativity) at state `1` with
`p = q = dec`, since `1 ⋅ dec = 0` is valid while `1 ⋅ dec ⋅ dec` is undefined. -/
theorem nonnegCounter_not_commute :
    ¬ (∀ {s s₁ s₂ : ℕ} {p q : CounterOp},
        nonnegCounterStep s p = some s₁ → nonnegCounterStep s q = some s₂ →
        ∃ t : ℕ, nonnegCounterStep s₁ q = some t ∧ nonnegCounterStep s₂ p = some t) := by
  intro hcomm
  rcases hcomm (s := 1) (p := .dec) (q := .dec) rfl rfl with ⟨t, ht, _⟩
  cases ht

/-- Section 3: no undoable CRDT can have an operation valid in some state and invalid in another. -/
theorem no_undoable_crdt_with_partial_op (C : UndoableCRDT.{u, v}) {s t : C.State} {p : C.Op}
    (hs : C.toCRDT.opOk s p) (ht : ¬ C.toCRDT.opOk t p) : False :=
  ht (C.opOk_of_opOk hs)

/-- Primitive operations for a counter CRDT extended with a dead (never-enabled) operation. -/
inductive DeadCounterOp : Type
  | inc
  | dec
  | dead
  deriving DecidableEq

instance : Finite DeadCounterOp :=
  Finite.of_equiv (Fin 3)
    { toFun := fun
        | ⟨0, _⟩ => .inc
        | ⟨1, _⟩ => .dec
        | ⟨2, _⟩ => .dead
      invFun := fun
        | .inc => ⟨0, by decide⟩
        | .dec => ⟨1, by decide⟩
        | .dead => ⟨2, by decide⟩
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := fun | .inc => rfl | .dec => rfl | .dead => rfl }

/-- Partial transition for a counter with an additional never-valid operation `dead`. -/
@[expose]
def deadCounterStep (s : ℤ) : DeadCounterOp → Option ℤ
  | .inc => some (s + 1)
  | .dec => some (s - 1)
  | .dead => none

/-- An undoable CRDT satisfying all Section 2 axioms that includes a never-valid primitive
operation `dead`, illustrating why Section 3's consequences apply to operations valid in at least
one state. -/
@[expose]
def counterWithDeadOpUndoableCRDT : UndoableCRDT.{0, 0} where
  State := ℤ
  init := 0
  Op := DeadCounterOp
  finiteOps := inferInstance
  step := deadCounterStep
  reachable s := by
    have hinc : ∀ (k : ℕ) (x : ℤ),
        applyActionAux deadCounterStep x (List.replicate k .inc) = some (x + k) := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        simp only [List.replicate_succ, applyActionAux_cons, deadCounterStep, Option.bind_some, ih]
        congr 1; push_cast; ring
    have hdec : ∀ (k : ℕ) (x : ℤ),
        applyActionAux deadCounterStep x (List.replicate k .dec) = some (x - k) := by
      intro k
      induction k with
      | zero => intro x; simp
      | succ k ih =>
        intro x
        simp only [List.replicate_succ, applyActionAux_cons, deadCounterStep, Option.bind_some, ih]
        congr 1; push_cast; ring
    rcases Int.eq_nat_or_neg s with ⟨n, rfl | rfl⟩
    · refine ⟨List.replicate n .inc, ?_⟩
      simpa using hinc n 0
    · refine ⟨List.replicate n .dec, ?_⟩
      simpa using hdec n 0
  commute := by
    intro s s₁ s₂ p q hp hq
    cases p <;> cases q <;> simp only [deadCounterStep, Option.some.injEq, reduceCtorEq] at hp hq
    · subst hp; subst hq; exact ⟨s + 1 + 1, rfl, rfl⟩
    · subst hp; subst hq
      exact ⟨s + 1 - 1, rfl, congrArg some (by omega)⟩
    · subst hp; subst hq
      exact ⟨s - 1 + 1, rfl, congrArg some (by omega)⟩
    · subst hp; subst hq; exact ⟨s - 1 - 1, rfl, rfl⟩
  undo := by
    intro s p hp
    cases p with
    | inc => exact ⟨[.dec], by simp [deadCounterStep]⟩
    | dec => exact ⟨[.inc], by simp [deadCounterStep]⟩
    | dead => cases hp

/-- Witness showing `DeadCounterOp.dead` is never valid in any state of
`counterWithDeadOpUndoableCRDT`. -/
theorem counterWithDeadOp_dead_not_ok (s : ℤ) :
    ¬ counterWithDeadOpUndoableCRDT.toCRDT.opOk s .dead := by
  intro h
  rcases (counterWithDeadOpUndoableCRDT.toCRDT.opOk_iff_exists).1 h with ⟨t, ht⟩
  cases ht

/-- Specification of the mixed counter witness: coordinate `0` is an unbounded counter (`ℤ`) and
coordinate `1` is a modulo-3 counter (`ZMod 3`). -/
@[expose]
def mixedCounterSpec : Fin 2 → CounterSpec
  | ⟨0, _⟩ => .unbounded
  | ⟨1, _⟩ => .modulo 3 (by decide)

/-- Non-degenerate intended-domain witness for the Main Theorem: a mixed tuple of an unbounded
counter (`ℤ`) and a modulo-3 counter (`ZMod 3`), having an infinite, non-cyclic, nontrivial-torsion
state space. -/
@[expose]
def mixedCounterWitness : UndoableCRDT.{0, 0} :=
  counterTupleUndoableCRDT mixedCounterSpec

/-- Joint non-vacuity witness confirming `mixedCounterWitness` has infinite state space and
satisfies the Main Theorem's equivalence conclusion. -/
theorem mixedCounterWitness_nonvacuous :
    Infinite mixedCounterWitness.State ∧
      ∃ (k : ℕ) (spec : Fin k → CounterSpec),
        (∀ i : Fin k, (spec i).IsNontrivial) ∧
        Nonempty (CRDTEquiv mixedCounterWitness.toCRDT (counterTupleCRDT spec)) := by
  refine ⟨?_, undoable_crdt_equiv_counter_tuple mixedCounterWitness⟩
  let embed : ℤ → mixedCounterWitness.State := fun n i ↦
    match i with
    | ⟨0, _⟩ => n
    | ⟨1, _⟩ => (0 : ZMod 3)
  have hinj : Function.Injective embed := fun a b h ↦ congrFun h ⟨0, by decide⟩
  exact Infinite.of_injective embed hinj

end Papers.arxiv_2006_10494
