module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Esparza, Vincent Fischer, "Runtime
   Verification for LTL in Stochastic Systems", arXiv:2508.07963,
   https://arxiv.org/abs/2508.07963. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07963.LTL
public import Cslib.Computability.Automata.NA.Basic
public import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod

/-!
# Vardi–Wolper LTL to Nondeterministic Büchi Automaton Translation

This module constructs, for every LTL formula `φ`, a finite-state nondeterministic Büchi automaton
`vwNBA φ` (`Cslib.Automata.NA.Buchi`) over the alphabet `Set AP` with at most
`(φ.length + 1) * 2 ^ φ.length` states recognizing `φ.wordLanguage`. Together with
`SafraDeterminization`, this proves Theorem 1 (`main.tex:397-399`) unconditionally under standard
Lean axioms.

## Main definitions

* `Papers.arxiv_2508_07963.LTLFormula.subformulas`: finite set of subformulas of `φ`.
* `Papers.arxiv_2508_07963.VWState`: states of the degeneralized Vardi–Wolper Büchi automaton.
* `Papers.arxiv_2508_07963.vwNBA`: the Vardi–Wolper nondeterministic Büchi automaton for `φ`.

## Main results

* `Papers.arxiv_2508_07963.card_vwState_le`:
  `Fintype.card (VWState φ) ≤ (φ.length + 1) * 2 ^ φ.length`.
* `Papers.arxiv_2508_07963.vwNBA_language_eq`: `ωAcceptor.language (vwNBA φ) = φ.wordLanguage`.
-/

public section

namespace Papers.arxiv_2508_07963

open Filter Set Cslib Cslib.Automata Cslib.ωSequence

private lemma drop_drop_eq {α : Type*} (w : ωSequence α) (a b : ℕ) :
    (w.drop a).drop b = w.drop (a + b) := by
  ext n
  change w (n + b + a) = w (n + (a + b))
  congr 1
  omega

namespace LTLFormula

section Subformulas

variable {AP : Type*} [DecidableEq AP]

/-- The finite set of all subformulas of an LTL formula `φ`. -/
@[expose] def subformulas : LTLFormula AP → Finset (LTLFormula AP)
  | atom p => {atom p}
  | not φ => insert (not φ) φ.subformulas
  | and φ ψ => insert (and φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | or φ ψ => insert (or φ ψ) (φ.subformulas ∪ ψ.subformulas)
  | next φ => insert (next φ) φ.subformulas
  | strongUntil φ ψ => insert (strongUntil φ ψ) (φ.subformulas ∪ ψ.subformulas)

/-- Every formula belongs to its own subformula set. -/
theorem mem_subformulas_self (φ : LTLFormula AP) : φ ∈ φ.subformulas := by
  cases φ <;> simp [subformulas]

/-- Subformula membership is transitive: `ψ ∈ φ.subformulas` implies
`ψ.subformulas ⊆ φ.subformulas`. -/
private lemma subformulas_subset_of_mem {φ ψ : LTLFormula AP} (h : ψ ∈ φ.subformulas) :
    ψ.subformulas ⊆ φ.subformulas := by
  induction φ with
  | atom p =>
    simp only [subformulas, Finset.mem_singleton] at h
    subst h
    exact Finset.Subset.refl _
  | not χ ih =>
    simp only [subformulas, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.refl _
    · exact (ih h).trans (Finset.subset_insert _ _)
  | and χ₁ χ₂ ih₁ ih₂ =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.refl _
    · exact (ih₁ h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ih₂ h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | or χ₁ χ₂ ih₁ ih₂ =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.refl _
    · exact (ih₁ h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ih₂ h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
  | next χ ih =>
    simp only [subformulas, Finset.mem_insert] at h
    rcases h with rfl | h
    · exact Finset.Subset.refl _
    · exact (ih h).trans (Finset.subset_insert _ _)
  | strongUntil χ₁ χ₂ ih₁ ih₂ =>
    simp only [subformulas, Finset.mem_insert, Finset.mem_union] at h
    rcases h with rfl | h | h
    · exact Finset.Subset.refl _
    · exact (ih₁ h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
    · exact (ih₂ h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))

/-- Subformula membership is downward closed under `not`. -/
theorem subformulas_not_mem {φ ψ : LTLFormula AP} (h : not ψ ∈ φ.subformulas) :
    ψ ∈ φ.subformulas :=
  subformulas_subset_of_mem h (by simp [subformulas, mem_subformulas_self])

/-- Subformula membership is downward closed under `and` (left and right). -/
theorem subformulas_and_mem {φ ψ₁ ψ₂ : LTLFormula AP} (h : and ψ₁ ψ₂ ∈ φ.subformulas) :
    ψ₁ ∈ φ.subformulas ∧ ψ₂ ∈ φ.subformulas :=
  ⟨subformulas_subset_of_mem h (by simp [subformulas, mem_subformulas_self]),
   subformulas_subset_of_mem h (by simp [subformulas, mem_subformulas_self])⟩

/-- Subformula membership is downward closed under `or` (left and right). -/
theorem subformulas_or_mem {φ ψ₁ ψ₂ : LTLFormula AP} (h : or ψ₁ ψ₂ ∈ φ.subformulas) :
    ψ₁ ∈ φ.subformulas ∧ ψ₂ ∈ φ.subformulas :=
  ⟨subformulas_subset_of_mem h (by simp [subformulas, mem_subformulas_self]),
   subformulas_subset_of_mem h (by simp [subformulas, mem_subformulas_self])⟩

/-- Subformula membership is downward closed under `next`. -/
theorem subformulas_next_mem {φ ψ : LTLFormula AP} (h : next ψ ∈ φ.subformulas) :
    ψ ∈ φ.subformulas :=
  subformulas_subset_of_mem h (by simp [subformulas, mem_subformulas_self])

/-- Subformula membership is downward closed under `strongUntil` (left and right). -/
theorem subformulas_strongUntil_mem {φ ψ₁ ψ₂ : LTLFormula AP}
    (h : strongUntil ψ₁ ψ₂ ∈ φ.subformulas) :
    ψ₁ ∈ φ.subformulas ∧ ψ₂ ∈ φ.subformulas :=
  ⟨subformulas_subset_of_mem h (by simp [subformulas, mem_subformulas_self]),
   subformulas_subset_of_mem h (by simp [subformulas, mem_subformulas_self])⟩

/-- The number of subformulas of `φ` is at most `φ.length`. -/
theorem card_subformulas_le (φ : LTLFormula AP) : φ.subformulas.card ≤ φ.length := by
  induction φ with
  | atom p => simp [subformulas]
  | not ψ ih =>
    calc (insert (not ψ) ψ.subformulas).card ≤ ψ.subformulas.card + 1 := Finset.card_insert_le _ _
      _ ≤ 1 + ψ.length := by omega
  | and ψ₁ ψ₂ ih₁ ih₂ =>
    calc (insert (and ψ₁ ψ₂) (ψ₁.subformulas ∪ ψ₂.subformulas)).card
        ≤ (ψ₁.subformulas ∪ ψ₂.subformulas).card + 1 := Finset.card_insert_le _ _
      _ ≤ ψ₁.subformulas.card + ψ₂.subformulas.card + 1 := by
          have := Finset.card_union_le ψ₁.subformulas ψ₂.subformulas; omega
      _ ≤ 1 + ψ₁.length + ψ₂.length := by omega
  | or ψ₁ ψ₂ ih₁ ih₂ =>
    calc (insert (or ψ₁ ψ₂) (ψ₁.subformulas ∪ ψ₂.subformulas)).card
        ≤ (ψ₁.subformulas ∪ ψ₂.subformulas).card + 1 := Finset.card_insert_le _ _
      _ ≤ ψ₁.subformulas.card + ψ₂.subformulas.card + 1 := by
          have := Finset.card_union_le ψ₁.subformulas ψ₂.subformulas; omega
      _ ≤ 1 + ψ₁.length + ψ₂.length := by omega
  | next ψ ih =>
    calc (insert (next ψ) ψ.subformulas).card ≤ ψ.subformulas.card + 1 := Finset.card_insert_le _ _
      _ ≤ 1 + ψ.length := by omega
  | strongUntil ψ₁ ψ₂ ih₁ ih₂ =>
    calc (insert (strongUntil ψ₁ ψ₂) (ψ₁.subformulas ∪ ψ₂.subformulas)).card
        ≤ (ψ₁.subformulas ∪ ψ₂.subformulas).card + 1 := Finset.card_insert_le _ _
      _ ≤ ψ₁.subformulas.card + ψ₂.subformulas.card + 1 := by
          have := Finset.card_union_le ψ₁.subformulas ψ₂.subformulas; omega
      _ ≤ 1 + ψ₁.length + ψ₂.length := by omega

end Subformulas

section UntilList

variable {AP : Type*}

/-- List of all `(ψ₁, ψ₂)` such that `strongUntil ψ₁ ψ₂` occurs as a subformula of `φ`. -/
@[expose] def untilList : LTLFormula AP → List (LTLFormula AP × LTLFormula AP)
  | atom _ => []
  | not ψ => ψ.untilList
  | and ψ₁ ψ₂ => ψ₁.untilList ++ ψ₂.untilList
  | or ψ₁ ψ₂ => ψ₁.untilList ++ ψ₂.untilList
  | next ψ => ψ.untilList
  | strongUntil ψ₁ ψ₂ => (ψ₁, ψ₂) :: (ψ₁.untilList ++ ψ₂.untilList)

/-- The length of `untilList φ` is at most `φ.length`. -/
theorem length_untilList_le (φ : LTLFormula AP) : φ.untilList.length ≤ φ.length := by
  induction φ with
  | atom _ => simp [untilList]
  | not ψ ih => simp only [untilList, length_not]; omega
  | and ψ₁ ψ₂ ih₁ ih₂ => simp only [untilList, List.length_append, length_and]; omega
  | or ψ₁ ψ₂ ih₁ ih₂ => simp only [untilList, List.length_append, length_or]; omega
  | next ψ ih => simp only [untilList, length_next]; omega
  | strongUntil ψ₁ ψ₂ ih₁ ih₂ =>
    simp only [untilList, List.length_cons, List.length_append, length_strongUntil]; omega

/-- `(ψ₁, ψ₂)` belongs to `φ.untilList` iff `strongUntil ψ₁ ψ₂` is a subformula of `φ`. -/
theorem mem_untilList_iff [DecidableEq AP] {φ ψ₁ ψ₂ : LTLFormula AP} :
    (ψ₁, ψ₂) ∈ φ.untilList ↔ strongUntil ψ₁ ψ₂ ∈ φ.subformulas := by
  induction φ with
  | atom _ => simp [untilList, subformulas]
  | not χ ih => simp [untilList, subformulas, ih]
  | and χ₁ χ₂ ih₁ ih₂ => simp [untilList, subformulas, ih₁, ih₂]
  | or χ₁ χ₂ ih₁ ih₂ => simp [untilList, subformulas, ih₁, ih₂]
  | next χ ih => simp [untilList, subformulas, ih]
  | strongUntil χ₁ χ₂ ih₁ ih₂ =>
    simp only [untilList, List.mem_cons, List.mem_append, subformulas, Finset.mem_insert,
      Finset.mem_union, ih₁, ih₂, Prod.mk.injEq, strongUntil.injEq]

end UntilList

end LTLFormula

section VardiWolper

variable {AP : Type*} [DecidableEq AP]

/-- Truth valuations on the subformulas of `φ`. -/
abbrev SubVal (φ : LTLFormula AP) := { ψ : LTLFormula AP // ψ ∈ φ.subformulas } → Bool

/-- States of the degeneralized Vardi–Wolper nondeterministic Büchi automaton for `φ`:
a Boolean assignment to all subformulas paired with a cyclic counter tracking until obligations. -/
abbrev VWState (φ : LTLFormula AP) := SubVal φ × Fin (φ.untilList.length + 1)

/-- Cardinality bound for the Vardi–Wolper state space: at most `(φ.length + 1) * 2 ^ φ.length`. -/
theorem card_vwState_le (φ : LTLFormula AP) :
    Fintype.card (VWState φ) ≤ (φ.length + 1) * 2 ^ φ.length := by
  have hcard : Fintype.card (VWState φ) =
      2 ^ φ.subformulas.card * (φ.untilList.length + 1) := by
    simp [VWState, SubVal, Fintype.card_prod]
  rw [hcard, mul_comm]
  have h1 : φ.untilList.length + 1 ≤ φ.length + 1 := Nat.add_le_add_right φ.length_untilList_le 1
  have h2 : 2 ^ φ.subformulas.card ≤ 2 ^ φ.length :=
    Nat.pow_le_pow_right (by omega) φ.card_subformulas_le
  exact Nat.mul_le_mul h1 h2

/-- Local propositional consistency of a valuation `v` with letter `σ : Set AP`. -/
def IsLocallyConsistent (φ : LTLFormula AP) (v : SubVal φ) (σ : Set AP) : Prop :=
  (∀ (p : AP) (h : LTLFormula.atom p ∈ φ.subformulas), v ⟨.atom p, h⟩ = true ↔ p ∈ σ) ∧
  (∀ (ψ : LTLFormula AP) (h : LTLFormula.not ψ ∈ φ.subformulas),
    v ⟨.not ψ, h⟩ = !v ⟨ψ, LTLFormula.subformulas_not_mem h⟩) ∧
  (∀ (ψ₁ ψ₂ : LTLFormula AP) (h : LTLFormula.and ψ₁ ψ₂ ∈ φ.subformulas),
    v ⟨.and ψ₁ ψ₂, h⟩ =
      (v ⟨ψ₁, (LTLFormula.subformulas_and_mem h).1⟩ &&
       v ⟨ψ₂, (LTLFormula.subformulas_and_mem h).2⟩)) ∧
  (∀ (ψ₁ ψ₂ : LTLFormula AP) (h : LTLFormula.or ψ₁ ψ₂ ∈ φ.subformulas),
    v ⟨.or ψ₁ ψ₂, h⟩ =
      (v ⟨ψ₁, (LTLFormula.subformulas_or_mem h).1⟩ ||
       v ⟨ψ₂, (LTLFormula.subformulas_or_mem h).2⟩))

/-- Temporal step consistency between consecutive subformula valuations `v` and `v'`. -/
def IsStepConsistent (φ : LTLFormula AP) (v v' : SubVal φ) : Prop :=
  (∀ (ψ : LTLFormula AP) (h : LTLFormula.next ψ ∈ φ.subformulas),
    v ⟨.next ψ, h⟩ = v' ⟨ψ, LTLFormula.subformulas_next_mem h⟩) ∧
  (∀ (ψ₁ ψ₂ : LTLFormula AP) (h : LTLFormula.strongUntil ψ₁ ψ₂ ∈ φ.subformulas),
    v ⟨.strongUntil ψ₁ ψ₂, h⟩ =
      (v ⟨ψ₂, (LTLFormula.subformulas_strongUntil_mem h).2⟩ ||
       (v ⟨ψ₁, (LTLFormula.subformulas_strongUntil_mem h).1⟩ &&
        v' ⟨.strongUntil ψ₁ ψ₂, h⟩)))

/-- Whether valuation `v` fulfills the `i`-th until obligation `(ψ₁, ψ₂)` in `φ.untilList`. -/
def UntilObligationMet (φ : LTLFormula AP) (v : SubVal φ) (i : Fin φ.untilList.length) : Bool :=
  let pair := φ.untilList[i]
  have hmem : LTLFormula.strongUntil pair.1 pair.2 ∈ φ.subformulas :=
    LTLFormula.mem_untilList_iff.mp (List.getElem_mem i.isLt)
  v ⟨pair.2, (LTLFormula.subformulas_strongUntil_mem hmem).2⟩ ||
    !v ⟨.strongUntil pair.1 pair.2, hmem⟩

/-- Deterministic update of the degeneralization counter given current valuation `v`. -/
def nextCounter (φ : LTLFormula AP) (v : SubVal φ) (c : Fin (φ.untilList.length + 1)) :
    Fin (φ.untilList.length + 1) :=
  if h : c.val < φ.untilList.length then
    if UntilObligationMet φ v ⟨c.val, h⟩ then ⟨c.val + 1, by omega⟩ else c
  else
    ⟨0, Nat.zero_lt_succ _⟩

/-- The Vardi–Wolper nondeterministic Büchi automaton for an LTL formula `φ`. -/
def vwNBA (φ : LTLFormula AP) : NA.Buchi (VWState φ) (Set AP) where
  Tr s σ s' :=
    IsLocallyConsistent φ s.1 σ ∧
    IsStepConsistent φ s.1 s'.1 ∧
    s'.2 = nextCounter φ s.1 s.2
  start := { s | s.1 ⟨φ, LTLFormula.mem_subformulas_self φ⟩ = true ∧ s.2.val = 0 }
  accept := { s | s.2.val = φ.untilList.length }

private lemma counter_le_nextCounter_add_one (φ : LTLFormula AP) (v : SubVal φ)
    (c : Fin (φ.untilList.length + 1)) :
    (nextCounter φ v c).val ≤ c.val + 1 := by
  unfold nextCounter
  split_ifs
  · dsimp only
    omega
  · omega
  · dsimp only
    omega

private lemma counter_step_when_oblig_false (φ : LTLFormula AP) (v : SubVal φ)
    (c : Fin (φ.untilList.length + 1)) (h : c.val < φ.untilList.length)
    (hf : UntilObligationMet φ v ⟨c.val, h⟩ = false) :
    nextCounter φ v c = c := by
  simp [nextCounter, h, hf]

private lemma frequently_untilObligationMet {φ : LTLFormula AP} {w : ωSequence (Set AP)}
    {ss : ωSequence (VWState φ)} (hrun : (vwNBA φ).Run w ss)
    (hacc : ∃ᶠ k in atTop, ss k ∈ (vwNBA φ).accept) (i : Fin φ.untilList.length) :
    ∃ᶠ k in atTop, UntilObligationMet φ (ss k).1 i = true := by
  by_contra hnot
  rw [Filter.not_frequently, Filter.eventually_atTop] at hnot
  obtain ⟨K, hK⟩ := hnot
  have hK' : ∀ k ≥ K, UntilObligationMet φ (ss k).1 i = false := by
    intro k hk
    cases hval : UntilObligationMet φ (ss k).1 i
    · rfl
    · exact absurd hval (hK k hk)
  obtain ⟨k0, hk0, hk0acc⟩ := Filter.frequently_atTop.mp hacc K
  have htr0 := hrun.trans k0
  have hzero : (ss (k0 + 1)).2.val = 0 := by
    have hstep : (ss (k0 + 1)).2 = nextCounter φ (ss k0).1 (ss k0).2 := htr0.2.2
    have hcm : (ss k0).2.val = φ.untilList.length := hk0acc
    rw [hstep]
    unfold nextCounter
    have hnotlt : ¬ (ss k0).2.val < φ.untilList.length := by omega
    simp [hnotlt]
  have hle : ∀ d : ℕ, (ss (k0 + 1 + d)).2.val ≤ i.val := by
    intro d
    induction d with
    | zero => simp [hzero]
    | succ d ih =>
      have htr := hrun.trans (k0 + 1 + d)
      have hstep : (ss (k0 + 1 + d + 1)).2 =
          nextCounter φ (ss (k0 + 1 + d)).1 (ss (k0 + 1 + d)).2 := htr.2.2
      change (ss (k0 + 1 + d + 1)).2.val ≤ i.val
      rw [hstep]
      by_cases heq : (ss (k0 + 1 + d)).2.val = i.val
      · have hlt : (ss (k0 + 1 + d)).2.val < φ.untilList.length := by omega
        have hf : UntilObligationMet φ (ss (k0 + 1 + d)).1
            ⟨(ss (k0 + 1 + d)).2.val, hlt⟩ = false := by
          have : (⟨(ss (k0 + 1 + d)).2.val, hlt⟩ : Fin φ.untilList.length) = i := Fin.ext heq
          rw [this]
          exact hK' (k0 + 1 + d) (by omega)
        rw [counter_step_when_oblig_false φ _ _ hlt hf]
        omega
      · have := counter_le_nextCounter_add_one φ (ss (k0 + 1 + d)).1 (ss (k0 + 1 + d)).2
        omega
  obtain ⟨k1, hk1, hk1acc⟩ := Filter.frequently_atTop.mp hacc (k0 + 1)
  have hbound := hle (k1 - (k0 + 1))
  have hk1eq : k0 + 1 + (k1 - (k0 + 1)) = k1 := by omega
  rw [hk1eq] at hbound
  have hcm1 : (ss k1).2.val = φ.untilList.length := hk1acc
  omega

private lemma run_val_iff_satWord {φ : LTLFormula AP} {w : ωSequence (Set AP)}
    {ss : ωSequence (VWState φ)} (hrun : (vwNBA φ).Run w ss)
    (hacc : ∃ᶠ k in atTop, ss k ∈ (vwNBA φ).accept) :
    ∀ (ψ : LTLFormula AP) (hψ : ψ ∈ φ.subformulas) (k : ℕ),
      (ss k).1 ⟨ψ, hψ⟩ = true ↔ ψ.SatWord (w.drop k) := by
  intro ψ
  induction ψ with
  | atom p =>
    intro hψ k
    have hloc := (hrun.trans k).1.1 p hψ
    simpa [LTLFormula.satWord_atom, ωSequence.drop] using hloc
  | not χ ih =>
    intro hψ k
    have hloc := (hrun.trans k).1.2.1 χ hψ
    have hsub := LTLFormula.subformulas_not_mem hψ
    rw [hloc, Bool.not_eq_true', LTLFormula.satWord_not, ← ih hsub k]
    cases (ss k).1 ⟨χ, hsub⟩ <;> simp
  | and χ₁ χ₂ ih₁ ih₂ =>
    intro hψ k
    have hloc := (hrun.trans k).1.2.2.1 χ₁ χ₂ hψ
    have hsub := LTLFormula.subformulas_and_mem hψ
    rw [hloc, Bool.and_eq_true, LTLFormula.satWord_and, ih₁ hsub.1 k, ih₂ hsub.2 k]
  | or χ₁ χ₂ ih₁ ih₂ =>
    intro hψ k
    have hloc := (hrun.trans k).1.2.2.2 χ₁ χ₂ hψ
    have hsub := LTLFormula.subformulas_or_mem hψ
    rw [hloc, Bool.or_eq_true, LTLFormula.satWord_or, ih₁ hsub.1 k, ih₂ hsub.2 k]
  | next χ ih =>
    intro hψ k
    have hst := (hrun.trans k).2.1.1 χ hψ
    have hsub := LTLFormula.subformulas_next_mem hψ
    rw [hst, ih hsub (k + 1), LTLFormula.satWord_next, drop_drop_eq]
  | strongUntil χ₁ χ₂ ih₁ ih₂ =>
    intro hψ k
    have hsub := LTLFormula.subformulas_strongUntil_mem hψ
    constructor
    · intro hval
      have hmem : (χ₁, χ₂) ∈ φ.untilList := LTLFormula.mem_untilList_iff.mpr hψ
      obtain ⟨i, hi⟩ := List.mem_iff_getElem.mp hmem
      have hfreq := frequently_untilObligationMet hrun hacc ⟨i, hi.1⟩
      obtain ⟨m, hmk, hm⟩ := Filter.frequently_atTop.mp hfreq k
      have hm' : (ss m).1 ⟨χ₂, hsub.2⟩ = true ∨ (ss m).1 ⟨.strongUntil χ₁ χ₂, hψ⟩ = false := by
        simpa [UntilObligationMet, hi.2, Bool.or_eq_true, Bool.not_eq_true'] using hm
      have hex : ∃ d : ℕ,
          (ss (k + d)).1 ⟨χ₂, hsub.2⟩ = true ∨
            (ss (k + d)).1 ⟨.strongUntil χ₁ χ₂, hψ⟩ = false :=
        ⟨m - k, by rwa [Nat.add_sub_cancel' hmk]⟩
      classical
      let d := Nat.find hex
      have hd_spec : (ss (k + d)).1 ⟨χ₂, hsub.2⟩ = true ∨
          (ss (k + d)).1 ⟨.strongUntil χ₁ χ₂, hψ⟩ = false := Nat.find_spec hex
      have hd_min : ∀ j < d,
          (ss (k + j)).1 ⟨χ₂, hsub.2⟩ = false ∧
            (ss (k + j)).1 ⟨.strongUntil χ₁ χ₂, hψ⟩ = true := by
        intro j hj
        have hnj := Nat.find_min hex hj
        push Not at hnj
        constructor
        · cases hv : (ss (k + j)).1 ⟨χ₂, hsub.2⟩
          · rfl
          · exact absurd hv hnj.1
        · cases hv : (ss (k + j)).1 ⟨.strongUntil χ₁ χ₂, hψ⟩
          · exact absurd hv hnj.2
          · rfl
      have htop : (ss (k + d)).1 ⟨.strongUntil χ₁ χ₂, hψ⟩ = true := by
        cases hd_eq : d with
        | zero => simpa [hd_eq] using hval
        | succ d' =>
          have hprev := hd_min d' (by omega)
          have hst := ((hrun.trans (k + d')).2.1.2 χ₁ χ₂ hψ).symm
          rw [hprev.2, hprev.1, Bool.false_or, Bool.and_eq_true] at hst
          have heq : k + d' + 1 = k + (d' + 1) := by omega
          rw [← heq]
          exact hst.2
      have hlast2 : (ss (k + d)).1 ⟨χ₂, hsub.2⟩ = true := by
        rcases hd_spec with h2 | hf
        · exact h2
        · rw [htop] at hf; cases hf
      refine ⟨d, ?_, fun j hj => ?_⟩
      · rw [drop_drop_eq]
        exact (ih₂ hsub.2 (k + d)).mp hlast2
      · rw [drop_drop_eq]
        have hprev := hd_min j hj
        have hst := ((hrun.trans (k + j)).2.1.2 χ₁ χ₂ hψ).symm
        rw [hprev.2, hprev.1, Bool.false_or, Bool.and_eq_true] at hst
        exact (ih₁ hsub.1 (k + j)).mp hst.1
    · intro hsat
      rw [LTLFormula.satWord_strongUntil] at hsat
      obtain ⟨d, hd2, hd1⟩ := hsat
      induction d generalizing k with
      | zero =>
        have h2 : (ss k).1 ⟨χ₂, hsub.2⟩ = true := by
          apply (ih₂ hsub.2 k).mpr
          simpa [ωSequence.drop] using hd2
        have hst := (hrun.trans k).2.1.2 χ₁ χ₂ hψ
        rw [hst, h2, Bool.true_or]
      | succ d ihd =>
        have h1 : (ss k).1 ⟨χ₁, hsub.1⟩ = true := by
          apply (ih₁ hsub.1 k).mpr
          have := hd1 0 (Nat.zero_lt_succ d)
          simpa [ωSequence.drop] using this
        have hnext : (ss (k + 1)).1 ⟨.strongUntil χ₁ χ₂, hψ⟩ = true := by
          apply ihd (k + 1)
          · rw [drop_drop_eq] at hd2 ⊢
            have heq : k + 1 + d = k + (d + 1) := by omega
            rwa [heq]
          · intro j hj
            have h1j := hd1 (j + 1) (by omega)
            rw [drop_drop_eq] at h1j ⊢
            have heq : k + 1 + j = k + (j + 1) := by omega
            rwa [heq]
        have hst := (hrun.trans k).2.1.2 χ₁ χ₂ hψ
        rw [hst, h1, hnext]
        simp

/-- Canonical subformula valuation induced by an infinite word `w` at step `k`. -/
private noncomputable def canonVal (φ : LTLFormula AP) (w : ωSequence (Set AP)) (k : ℕ) :
    SubVal φ := by
  classical
  exact fun ψ => decide (ψ.1.SatWord (w.drop k))

private lemma canonVal_eq_true_iff (φ : LTLFormula AP) (w : ωSequence (Set AP)) (k : ℕ)
    (ψ : { χ : LTLFormula AP // χ ∈ φ.subformulas }) :
    canonVal φ w k ψ = true ↔ ψ.1.SatWord (w.drop k) := by
  classical
  simp [canonVal]

/-- Canonical counter trajectory driven by `canonVal`. -/
private noncomputable def canonCounter (φ : LTLFormula AP) (w : ωSequence (Set AP)) :
    ℕ → Fin (φ.untilList.length + 1)
  | 0 => ⟨0, Nat.zero_lt_succ _⟩
  | k + 1 => nextCounter φ (canonVal φ w k) (canonCounter φ w k)

private lemma canonCounter_reaches_accept (φ : LTLFormula AP) (w : ωSequence (Set AP))
    (k : ℕ) : ∃ m ≥ k, (canonCounter φ w m).val = φ.untilList.length := by
  suffices hstep : ∀ d : ℕ, ∀ k : ℕ, φ.untilList.length - (canonCounter φ w k).val ≤ d →
      ∃ m ≥ k, (canonCounter φ w m).val = φ.untilList.length by
    exact hstep φ.untilList.length k (Nat.sub_le _ _)
  intro d
  induction d with
  | zero =>
    intro k hk
    have hlt := (canonCounter φ w k).isLt
    exact ⟨k, le_refl k, by omega⟩
  | succ d ih =>
    intro k hk
    by_cases heq : (canonCounter φ w k).val = φ.untilList.length
    · exact ⟨k, le_refl k, heq⟩
    · have hlt : (canonCounter φ w k).val < φ.untilList.length := by
        have := (canonCounter φ w k).isLt; omega
      let i : Fin φ.untilList.length := ⟨(canonCounter φ w k).val, hlt⟩
      let pair := φ.untilList[i]
      have hmem : LTLFormula.strongUntil pair.1 pair.2 ∈ φ.subformulas :=
        LTLFormula.mem_untilList_iff.mp (List.getElem_mem i.isLt)
      have hex : ∃ t ≥ k, UntilObligationMet φ (canonVal φ w t) i = true := by
        by_cases hsat : (LTLFormula.strongUntil pair.1 pair.2).SatWord (w.drop k)
        · rw [LTLFormula.satWord_strongUntil] at hsat
          obtain ⟨r, hr2, _⟩ := hsat
          refine ⟨k + r, Nat.le_add_right k r, ?_⟩
          have hv2 : canonVal φ w (k + r)
              ⟨pair.2, (LTLFormula.subformulas_strongUntil_mem hmem).2⟩ = true := by
            rw [canonVal_eq_true_iff, ← drop_drop_eq]
            exact hr2
          simp only [UntilObligationMet, Bool.or_eq_true]
          exact Or.inl hv2
        · refine ⟨k, le_refl k, ?_⟩
          have hvf : canonVal φ w k ⟨.strongUntil pair.1 pair.2, hmem⟩ = false := by
            cases hv : canonVal φ w k ⟨.strongUntil pair.1 pair.2, hmem⟩
            · rfl
            · exact absurd ((canonVal_eq_true_iff φ w k _).mp hv) hsat
          simp only [UntilObligationMet, Bool.or_eq_true, Bool.not_eq_true']
          exact Or.inr hvf
      classical
      have hex' : ∃ r : ℕ, UntilObligationMet φ (canonVal φ w (k + r)) i = true := by
        obtain ⟨t, htk, ht⟩ := hex
        exact ⟨t - k, by rwa [Nat.add_sub_cancel' htk]⟩
      let r := Nat.find hex'
      have hr : UntilObligationMet φ (canonVal φ w (k + r)) i = true := Nat.find_spec hex'
      have hstay : ∀ j ≤ r, canonCounter φ w (k + j) = canonCounter φ w k := by
        intro j hj
        induction j with
        | zero => rfl
        | succ j ihj =>
          have hprev := ihj (by omega)
          have hmin := Nat.find_min hex' (show j < r by omega)
          have hf : UntilObligationMet φ (canonVal φ w (k + j)) i = false := by
            cases hv : UntilObligationMet φ (canonVal φ w (k + j)) i
            · rfl
            · exact absurd hv hmin
          change nextCounter φ (canonVal φ w (k + j)) (canonCounter φ w (k + j)) =
            canonCounter φ w k
          rw [hprev]
          exact counter_step_when_oblig_false φ _ _ hlt hf
      have hadv : (canonCounter φ w (k + r + 1)).val = (canonCounter φ w k).val + 1 := by
        change (nextCounter φ (canonVal φ w (k + r)) (canonCounter φ w (k + r))).val = _
        rw [hstay r (le_refl r)]
        simp [nextCounter, hlt, hr, i]
      obtain ⟨m, hm, hmacc⟩ := ih (k + r + 1) (by omega)
      exact ⟨m, by omega, hmacc⟩

/-- **Correctness of the Vardi–Wolper construction**: `vwNBA φ` recognizes `φ.wordLanguage`. -/
theorem vwNBA_language_eq (φ : LTLFormula AP) :
    ωAcceptor.language (vwNBA φ) = φ.wordLanguage := by
  apply ωLanguage.mem_ext
  intro w
  simp only [ωAcceptor.mem_language, LTLFormula.mem_wordLanguage]
  constructor
  · rintro ⟨ss, hrun, hacc⟩
    have h0 := hrun.start
    exact (run_val_iff_satWord hrun hacc φ (LTLFormula.mem_subformulas_self φ) 0).mp h0.1
  · intro hsat
    refine ⟨⟨fun k => (canonVal φ w k, canonCounter φ w k)⟩, ⟨?_, ?_⟩, ?_⟩
    · exact ⟨(canonVal_eq_true_iff φ w 0 ⟨φ, LTLFormula.mem_subformulas_self φ⟩).mpr hsat, rfl⟩
    · intro k
      refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_⟩, rfl⟩
      · intro p hp
        change canonVal φ w k ⟨.atom p, hp⟩ = true ↔ p ∈ w k
        rw [canonVal_eq_true_iff, LTLFormula.satWord_atom]
        change p ∈ w (0 + k) ↔ p ∈ w k
        rw [Nat.zero_add]
      · intro ψ hψ
        have hsub := LTLFormula.subformulas_not_mem hψ
        change canonVal φ w k ⟨.not ψ, hψ⟩ = !canonVal φ w k ⟨ψ, hsub⟩
        apply Bool.eq_iff_iff.mpr
        rw [Bool.not_eq_true', canonVal_eq_true_iff, LTLFormula.satWord_not]
        cases h2 : canonVal φ w k ⟨ψ, hsub⟩
        · exact ⟨fun _ => rfl, fun _ hsat2 => by
            rw [(canonVal_eq_true_iff φ w k _).mpr hsat2] at h2; cases h2⟩
        · simp only [Bool.true_eq_false, iff_false, not_not]
          exact (canonVal_eq_true_iff φ w k _).mp h2
      · intro ψ₁ ψ₂ hψ
        have hsub := LTLFormula.subformulas_and_mem hψ
        change canonVal φ w k ⟨.and ψ₁ ψ₂, hψ⟩ =
          (canonVal φ w k ⟨ψ₁, hsub.1⟩ && canonVal φ w k ⟨ψ₂, hsub.2⟩)
        apply Bool.eq_iff_iff.mpr
        rw [Bool.and_eq_true, canonVal_eq_true_iff, canonVal_eq_true_iff, canonVal_eq_true_iff,
          LTLFormula.satWord_and]
      · intro ψ₁ ψ₂ hψ
        have hsub := LTLFormula.subformulas_or_mem hψ
        change canonVal φ w k ⟨.or ψ₁ ψ₂, hψ⟩ =
          (canonVal φ w k ⟨ψ₁, hsub.1⟩ || canonVal φ w k ⟨ψ₂, hsub.2⟩)
        apply Bool.eq_iff_iff.mpr
        rw [Bool.or_eq_true, canonVal_eq_true_iff, canonVal_eq_true_iff, canonVal_eq_true_iff,
          LTLFormula.satWord_or]
      · intro ψ hψ
        have hsub := LTLFormula.subformulas_next_mem hψ
        change canonVal φ w k ⟨.next ψ, hψ⟩ = canonVal φ w (k + 1) ⟨ψ, hsub⟩
        apply Bool.eq_iff_iff.mpr
        rw [canonVal_eq_true_iff, canonVal_eq_true_iff, LTLFormula.satWord_next, drop_drop_eq]
      · intro ψ₁ ψ₂ hψ
        have hsub := LTLFormula.subformulas_strongUntil_mem hψ
        change canonVal φ w k ⟨.strongUntil ψ₁ ψ₂, hψ⟩ =
          (canonVal φ w k ⟨ψ₂, hsub.2⟩ ||
           (canonVal φ w k ⟨ψ₁, hsub.1⟩ && canonVal φ w (k + 1) ⟨.strongUntil ψ₁ ψ₂, hψ⟩))
        apply Bool.eq_iff_iff.mpr
        rw [Bool.or_eq_true, Bool.and_eq_true, canonVal_eq_true_iff, canonVal_eq_true_iff,
          canonVal_eq_true_iff, canonVal_eq_true_iff, LTLFormula.satWord_strongUntil]
        constructor
        · rintro ⟨d, hd2, hd1⟩
          cases d with
          | zero =>
            exact Or.inl (by simpa [ωSequence.drop] using hd2)
          | succ d =>
            refine Or.inr ⟨by simpa [ωSequence.drop] using hd1 0 (Nat.zero_lt_succ d), ?_⟩
            rw [LTLFormula.satWord_strongUntil]
            refine ⟨d, ?_, fun j hj => ?_⟩
            · rw [drop_drop_eq] at hd2 ⊢
              have heq : k + 1 + d = k + (d + 1) := by omega
              rwa [heq]
            · have h1j := hd1 (j + 1) (by omega)
              rw [drop_drop_eq] at h1j ⊢
              have heq : k + 1 + j = k + (j + 1) := by omega
              rwa [heq]
        · rintro (h2 | ⟨h1, hu⟩)
          · exact ⟨0, by simpa [ωSequence.drop] using h2, fun j hj => by omega⟩
          · rw [LTLFormula.satWord_strongUntil] at hu
            obtain ⟨d, hd2, hd1⟩ := hu
            refine ⟨d + 1, ?_, fun j hj => ?_⟩
            · rw [drop_drop_eq] at hd2 ⊢
              have heq : k + (d + 1) = k + 1 + d := by omega
              rwa [heq]
            · cases j with
              | zero => simpa [ωSequence.drop] using h1
              | succ j =>
                have h1j := hd1 j (by omega)
                rw [drop_drop_eq] at h1j ⊢
                have heq : k + (j + 1) = k + 1 + j := by omega
                rwa [heq]
    · rw [Filter.frequently_atTop]
      intro k
      obtain ⟨m, hm, hmacc⟩ := canonCounter_reaches_accept φ w k
      exact ⟨m, hm, hmacc⟩

end VardiWolper

end Papers.arxiv_2508_07963
