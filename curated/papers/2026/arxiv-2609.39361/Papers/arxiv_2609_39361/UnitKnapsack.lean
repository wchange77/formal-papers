module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stanislav Budzinskiy, Marian Gloser,
   Tolunay Yilmaz, Ying Hong Tham, Yuanyi Lin, Wenyi Fang, Fan Wu, Philipp Petersen,
   "LampAttention: Look-Ahead Mixed-Precision FlashAttention for Dedicated Accelerators",
   arXiv:2609.39361 (v1), https://arxiv.org/abs/2609.39361. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Greedy Optimality for Unit-Profit 0-1 Knapsack with Excluded Indices

This module develops the combinatorial optimization foundation for the online softmax look-ahead
mixed-precision (LAMP) knapsack problem in Subsection 2.4 of Budzinskiy et al., *LampAttention:
Look-Ahead Mixed-Precision FlashAttention for Dedicated Accelerators* (`arXiv:2609.39361v1`), in
standard Lean axioms:

1. **Feasibility predicate (`IsUnitZeroOneKnapsackFeasible`)**: binary selection `g : ι → Bool`
   assigning `false` to every index in `excluded : Finset ι` and satisfying
   `∑ i : ι, (if g i then w i else 0) ≤ τ`.
2. **Canonical weight-sorted greedy selector (`greedyUnitZeroOneKnapsack`)**: sorts `Finset.univ \
   excluded` in nondecreasing weight order and greedily selects a maximal prefix whose cumulative
   weight does not exceed `τ`.
3. **Feasibility and global optimality (`greedyUnitZeroOneKnapsack_feasible`,
   `card_filter_le_greedyUnitZeroOneKnapsack`, `sum_le_greedyUnitZeroOneKnapsack`)**: proof that for
   any nonnegative weight function `w : ι → ℝ` and budget `τ ≥ 0`, `greedyUnitZeroOneKnapsack` is
   feasible and maximizes both the selected cardinality and total unit profit over all feasible 0-1
   selections.

## Main declarations

- `Papers.«arxiv-2609.39361».IsUnitZeroOneKnapsackFeasible` (`_def`, `_iff`).
- `Papers.«arxiv-2609.39361».greedyUnitZeroOneKnapsack` (`_def`, `_feasible`).
- `Papers.«arxiv-2609.39361».card_filter_le_greedyUnitZeroOneKnapsack`,
  `Papers.«arxiv-2609.39361».sum_le_greedyUnitZeroOneKnapsack`.

## Source correspondence

- `main.tex` (`arXiv:2609.39361v1`), Subsection 2.4, Equation
  `\eqref{eq:lamp_final}` and the greedy knapsack optimality argument.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_39361

section UnitZeroOneKnapsack

/-- Feasibility predicate for the unit-profit 0-1 knapsack problem: `g : ι → Bool` assigns `false`
to every `i ∈ excluded` and satisfies `∑ i, (if g i then w i else 0) ≤ τ`. -/
def IsUnitZeroOneKnapsackFeasible {ι : Type*} [Fintype ι] (w : ι → ℝ) (τ : ℝ)
    (excluded : Finset ι) (g : ι → Bool) : Prop :=
  (∀ i ∈ excluded, g i = false) ∧ (∑ i : ι, if g i then w i else 0) ≤ τ

/-- Definitional expansion of `IsUnitZeroOneKnapsackFeasible`. -/
theorem isUnitZeroOneKnapsackFeasible_def {ι : Type*} [Fintype ι] (w : ι → ℝ) (τ : ℝ)
    (excluded : Finset ι) (g : ι → Bool) :
    IsUnitZeroOneKnapsackFeasible w τ excluded g =
      ((∀ i ∈ excluded, g i = false) ∧ (∑ i : ι, if g i then w i else 0) ≤ τ) := rfl

/-- Characterization of `IsUnitZeroOneKnapsackFeasible`. -/
@[simp, grind =]
theorem isUnitZeroOneKnapsackFeasible_iff {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (τ : ℝ) (excluded : Finset ι) (g : ι → Bool) :
    IsUnitZeroOneKnapsackFeasible w τ excluded g ↔
      (∀ i ∈ excluded, g i = false) ∧ (∑ i : ι, if g i then w i else 0) ≤ τ := by rfl

private noncomputable def greedyPrefixList {ι : Type*} (w : ι → ℝ) (τ : ℝ) :
    ℝ → List ι → List ι
  | _, [] => []
  | acc, a :: as => by
      classical
      exact if acc + w a ≤ τ then a :: greedyPrefixList w τ (acc + w a) as else []

private lemma greedyPrefixList_cons_of_le {ι : Type*} (w : ι → ℝ) (τ acc : ℝ)
    {a : ι} (as : List ι) (h : acc + w a ≤ τ) :
    greedyPrefixList w τ acc (a :: as) = a :: greedyPrefixList w τ (acc + w a) as := by
  dsimp [greedyPrefixList]
  split_ifs
  rfl

private lemma greedyPrefixList_cons_of_not_le {ι : Type*} (w : ι → ℝ) (τ acc : ℝ)
    {a : ι} (as : List ι) (h : ¬ acc + w a ≤ τ) :
    greedyPrefixList w τ acc (a :: as) = [] := by
  dsimp [greedyPrefixList]
  split_ifs
  rfl

private lemma greedyPrefixList_eq_take {ι : Type*} (w : ι → ℝ) (τ : ℝ) :
    ∀ (L : List ι) (acc : ℝ),
      greedyPrefixList w τ acc L = L.take (greedyPrefixList w τ acc L).length
  | [], _ => rfl
  | a :: as, acc => by
    by_cases h : acc + w a ≤ τ
    · rw [greedyPrefixList_cons_of_le w τ acc as h, List.length_cons, List.take_succ_cons,
        ← greedyPrefixList_eq_take w τ as (acc + w a)]
    · rw [greedyPrefixList_cons_of_not_le w τ acc as h, List.length_nil, List.take_zero]

private lemma greedyPrefixList_weight_le {ι : Type*} (w : ι → ℝ) (τ : ℝ) :
    ∀ (L : List ι) (acc : ℝ), (∀ x ∈ L, 0 ≤ w x) → acc ≤ τ →
      acc + ((greedyPrefixList w τ acc L).map w).sum ≤ τ
  | [], acc, _, hacc => by simpa [greedyPrefixList] using hacc
  | a :: as, acc, hw, hacc => by
    by_cases h : acc + w a ≤ τ
    · rw [greedyPrefixList_cons_of_le w τ acc as h, List.map_cons, List.sum_cons]
      have ih := greedyPrefixList_weight_le w τ as (acc + w a)
        (fun x hx ↦ hw x (List.mem_cons_of_mem a hx)) h
      linarith
    · rw [greedyPrefixList_cons_of_not_le w τ acc as h, List.map_nil, List.sum_nil, add_zero]
      exact hacc

private lemma lt_greedyPrefixList_take_succ_weight {ι : Type*} (w : ι → ℝ) (τ : ℝ) :
    ∀ (L : List ι) (acc : ℝ), acc ≤ τ →
      (greedyPrefixList w τ acc L).length < L.length →
      τ < acc + ((L.take ((greedyPrefixList w τ acc L).length + 1)).map w).sum
  | [], _, _, hlen => by simp at hlen
  | a :: as, acc, _, hlen => by
    by_cases h : acc + w a ≤ τ
    · rw [greedyPrefixList_cons_of_le w τ acc as h] at hlen ⊢
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hlen ⊢
      rw [List.take_succ_cons, List.map_cons, List.sum_cons]
      have ih := lt_greedyPrefixList_take_succ_weight w τ as (acc + w a) h hlen
      linarith
    · rw [greedyPrefixList_cons_of_not_le w τ acc as h]
      simp only [List.length_nil, zero_add, List.take_succ_cons, List.take_zero, List.map_cons,
        List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact lt_of_not_ge h

/-- Greedy 0-1 knapsack selector for unit profits: sorts all non-excluded items in nondecreasing
weight order and greedily selects a maximal prefix whose cumulative weight does not exceed `τ`. -/
noncomputable def greedyUnitZeroOneKnapsack {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (τ : ℝ) (excluded : Finset ι) : ι → Bool := by
  classical
  let sorted : List ι := ((Finset.univ \ excluded).toList).mergeSort
    (fun a b ↦ decide (w a ≤ w b))
  let prefixScan : ℝ → List ι → List ι := fun acc xs ↦
    List.rec (motive := fun _ ↦ ℝ → List ι)
      (fun _ ↦ [])
      (fun a _ ih acc' ↦ if acc' + w a ≤ τ then a :: ih (acc' + w a) else [])
      xs acc
  exact fun i ↦ decide (i ∈ prefixScan 0 sorted)

/-- Definitional expansion of `greedyUnitZeroOneKnapsack`. -/
theorem greedyUnitZeroOneKnapsack_def {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (τ : ℝ) (excluded : Finset ι) :
    greedyUnitZeroOneKnapsack w τ excluded = by
      classical
      let sorted : List ι := ((Finset.univ \ excluded).toList).mergeSort
        (fun a b ↦ decide (w a ≤ w b))
      let prefixScan : ℝ → List ι → List ι := fun acc xs ↦
        List.rec (motive := fun _ ↦ ℝ → List ι)
          (fun _ ↦ [])
          (fun a _ ih acc' ↦ if acc' + w a ≤ τ then a :: ih (acc' + w a) else [])
          xs acc
      exact fun i ↦ decide (i ∈ prefixScan 0 sorted) := rfl

private noncomputable def greedySortedList {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (excluded : Finset ι) : List ι := by
  classical
  exact ((Finset.univ \ excluded).toList).mergeSort (fun a b ↦ decide (w a ≤ w b))

private lemma prefixScan_eq_greedyPrefixList {ι : Type*} (w : ι → ℝ) (τ : ℝ)
    (dec : ∀ x y : ℝ, Decidable (x ≤ y)) :
    ∀ (xs : List ι) (acc : ℝ),
      List.rec (motive := fun _ ↦ ℝ → List ι) (fun _ ↦ [])
        (fun a _ ih acc' ↦ @ite (List ι) (acc' + w a ≤ τ) (dec _ _)
          (a :: ih (acc' + w a)) [])
        xs acc = greedyPrefixList w τ acc xs
  | [], _ => rfl
  | a :: as, acc => by
    by_cases h : acc + w a ≤ τ
    · rw [greedyPrefixList_cons_of_le w τ acc as h]
      change (@ite (List ι) (acc + w a ≤ τ) (dec _ _) _ _) = _
      split_ifs
      exact congrArg (a :: ·) (prefixScan_eq_greedyPrefixList w τ dec as (acc + w a))
    · rw [greedyPrefixList_cons_of_not_le w τ acc as h]
      change (@ite (List ι) (acc + w a ≤ τ) (dec _ _) _ _) = _
      split_ifs
      rfl

private lemma greedyUnitZeroOneKnapsack_eq_true_iff {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (τ : ℝ) (excluded : Finset ι) (i : ι) :
    greedyUnitZeroOneKnapsack w τ excluded i = true ↔
      i ∈ greedyPrefixList w τ 0 (greedySortedList w excluded) := by
  classical
  dsimp [greedyUnitZeroOneKnapsack, greedySortedList]
  rw [decide_eq_true_eq, prefixScan_eq_greedyPrefixList]

private lemma greedySortedList_nodup {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (excluded : Finset ι) :
    (greedySortedList w excluded).Nodup := by
  classical
  dsimp [greedySortedList]
  exact (List.mergeSort_perm _ _).nodup_iff.mpr (Finset.nodup_toList _)

private lemma mem_greedySortedList {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (excluded : Finset ι) (i : ι) :
    i ∈ greedySortedList w excluded ↔ i ∉ excluded := by
  classical
  dsimp [greedySortedList]
  rw [(List.mergeSort_perm _ _).mem_iff, Finset.mem_toList, Finset.mem_sdiff]
  simp

private lemma pairwise_greedySortedList {ι : Type*} [Fintype ι]
    (w : ι → ℝ) (excluded : Finset ι) :
    (greedySortedList w excluded).Pairwise (fun a b ↦ w a ≤ w b) := by
  classical
  dsimp [greedySortedList]
  have h := List.pairwise_mergeSort
    (le := fun a b ↦ decide (w a ≤ w b))
    (fun _ _ _ hab hbc ↦ by
      simp only [decide_eq_true_eq] at hab hbc ⊢
      exact le_trans hab hbc)
    (fun a b ↦ by
      simp only [Bool.or_eq_true, decide_eq_true_eq]
      exact le_total (w a) (w b))
    (Finset.univ \ excluded).toList
  exact h.imp fun {a b} hab ↦ by simpa [decide_eq_true_eq] using hab

private lemma sum_ite_eq_list_map_sum {ι : Type*} [Fintype ι]
    {L : List ι} (hL : L.Nodup) {p : ι → Bool} (hmem : ∀ i, i ∈ L ↔ p i = true) (f : ι → ℝ) :
    (∑ i : ι, if p i then f i else 0) = (L.map f).sum := by
  classical
  let s : Finset ι := ⟨(L : Multiset ι), hL⟩
  have hs_eq : Finset.univ.filter (fun i ↦ p i = true) = s := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hmem i).symm
  calc
    (∑ i : ι, if p i then f i else 0)
      = ∑ i ∈ Finset.univ.filter (fun i ↦ p i = true), f i := by
          rw [Finset.sum_filter]
    _ = ∑ i ∈ s, f i := by rw [hs_eq]
    _ = (L.map f).sum := rfl

private lemma card_filter_eq_length {ι : Type*} [Fintype ι]
    {L : List ι} (hL : L.Nodup) {p : ι → Bool} (hmem : ∀ i, i ∈ L ↔ p i = true) :
    (Finset.univ.filter fun i ↦ p i = true).card = L.length := by
  classical
  let s : Finset ι := ⟨(L : Multiset ι), hL⟩
  have hs_eq : Finset.univ.filter (fun i ↦ p i = true) = s := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (hmem i).symm
  rw [hs_eq]
  rfl

private lemma sum_take_le_of_sublist {ι : Type*} (w : ι → ℝ) {L₁ L₂ : List ι}
    (hsub : L₁.Sublist L₂) (hpw : L₂.Pairwise (fun a b ↦ w a ≤ w b)) :
    ∀ r : ℕ, r ≤ L₁.length → ((L₂.take r).map w).sum ≤ ((L₁.take r).map w).sum := by
  induction hsub with
  | slnil =>
    intro r hr
    have hr0 : r = 0 := Nat.eq_zero_of_le_zero hr
    subst hr0
    simp
  | @cons L₁ L₂ a hsub ih =>
    rw [List.pairwise_cons] at hpw
    intro r hr
    cases r with
    | zero => simp
    | succ k =>
      have hk : k < L₁.length := hr
      have htake1 : L₁.take (k + 1) = L₁.take k ++ [L₁[k]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some]
      have hmem2 : L₁[k] ∈ L₂ := hsub.subset (List.getElem_mem hk)
      have ha_le : w a ≤ w L₁[k] := hpw.1 L₁[k] hmem2
      have ihk := ih hpw.2 k (Nat.le_of_succ_le hr)
      rw [List.take_succ_cons, List.map_cons, List.sum_cons, htake1, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton]
      linarith
  | @cons_cons L₁ L₂ a hsub ih =>
    rw [List.pairwise_cons] at hpw
    intro r hr
    cases r with
    | zero => simp
    | succ k =>
      have ihk := ih hpw.2 k (Nat.le_of_succ_le_succ hr)
      rw [List.take_succ_cons, List.take_succ_cons, List.map_cons, List.map_cons,
        List.sum_cons, List.sum_cons]
      linarith

private lemma sum_take_le_sum_of_nonneg {ι : Type*} (w : ι → ℝ) {L : List ι}
    (hw : ∀ x ∈ L, 0 ≤ w x) (r : ℕ) :
    ((L.take r).map w).sum ≤ (L.map w).sum := by
  have hsplit : (L.map w).sum = ((L.take r).map w).sum + ((L.drop r).map w).sum := by
    conv_rhs => rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  have hdrop : 0 ≤ ((L.drop r).map w).sum :=
    List.sum_nonneg fun y hy ↦ by
      rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
      exact hw x (List.mem_of_mem_drop hx)
  linarith

/-- Feasibility of `greedyUnitZeroOneKnapsack`: when all weights `w i` are nonnegative and `0 ≤ τ`,
`greedyUnitZeroOneKnapsack w τ excluded` satisfies
`IsUnitZeroOneKnapsackFeasible w τ excluded`. -/
theorem greedyUnitZeroOneKnapsack_feasible {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {τ : ℝ} (hτ : 0 ≤ τ) (excluded : Finset ι) :
    IsUnitZeroOneKnapsackFeasible w τ excluded (greedyUnitZeroOneKnapsack w τ excluded) := by
  let L := greedySortedList w excluded
  let S := greedyPrefixList w τ 0 L
  have hS_sub : S.Sublist L := by
    dsimp [S]
    rw [greedyPrefixList_eq_take]
    exact List.take_sublist _ _
  have hS_nodup : S.Nodup := (greedySortedList_nodup w excluded).sublist hS_sub
  have hmem : ∀ i, i ∈ S ↔ greedyUnitZeroOneKnapsack w τ excluded i = true :=
    fun i ↦ (greedyUnitZeroOneKnapsack_eq_true_iff w τ excluded i).symm
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · rw [Bool.eq_false_iff, ne_eq, greedyUnitZeroOneKnapsack_eq_true_iff]
    intro hiS
    exact (mem_greedySortedList w excluded i).mp (hS_sub.subset hiS) hi
  · rw [sum_ite_eq_list_map_sum hS_nodup hmem w]
    have hw_le := greedyPrefixList_weight_le w τ L 0 (fun x _ ↦ hw x) hτ
    linarith

/-- Cardinality optimality of `greedyUnitZeroOneKnapsack`: for nonnegative weights `w`, `0 ≤ τ`,
and any feasible selection `g`, the number of items selected by `g` is at most the number selected
by `greedyUnitZeroOneKnapsack w τ excluded`. -/
theorem card_filter_le_greedyUnitZeroOneKnapsack {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {τ : ℝ} (hτ : 0 ≤ τ) (excluded : Finset ι) {g : ι → Bool}
    (hg : IsUnitZeroOneKnapsackFeasible w τ excluded g) :
    (Finset.univ.filter fun i ↦ g i = true).card ≤
      (Finset.univ.filter fun i ↦ greedyUnitZeroOneKnapsack w τ excluded i = true).card := by
  let L := greedySortedList w excluded
  let S := greedyPrefixList w τ 0 L
  let Lg := L.filter g
  have hL_nodup : L.Nodup := greedySortedList_nodup w excluded
  have hL_pw : L.Pairwise (fun a b ↦ w a ≤ w b) := pairwise_greedySortedList w excluded
  have hS_sub : S.Sublist L := by
    dsimp [S]
    rw [greedyPrefixList_eq_take]
    exact List.take_sublist _ _
  have hS_nodup : S.Nodup := hL_nodup.sublist hS_sub
  have hS_mem : ∀ i, i ∈ S ↔ greedyUnitZeroOneKnapsack w τ excluded i = true :=
    fun i ↦ (greedyUnitZeroOneKnapsack_eq_true_iff w τ excluded i).symm
  have hLg_sub : Lg.Sublist L := List.filter_sublist
  have hLg_nodup : Lg.Nodup := hL_nodup.filter g
  have hLg_mem : ∀ i, i ∈ Lg ↔ g i = true := by
    intro i
    simp only [Lg, List.mem_filter]
    refine ⟨fun h ↦ h.2, fun hgi ↦ ⟨?_, hgi⟩⟩
    rw [mem_greedySortedList]
    intro hi_excl
    have hfalse : g i = false := hg.1 i hi_excl
    rw [hfalse] at hgi
    exact Bool.false_ne_true hgi
  rw [card_filter_eq_length hLg_nodup hLg_mem, card_filter_eq_length hS_nodup hS_mem]
  by_contra hnot
  have hlt : S.length < Lg.length := Nat.lt_of_not_ge hnot
  have hS_lt_L : S.length < L.length := lt_of_lt_of_le hlt hLg_sub.length_le
  have hτ_lt : τ < ((L.take (S.length + 1)).map w).sum := by
    have h1 := lt_greedyPrefixList_take_succ_weight w τ L 0 hτ hS_lt_L
    linarith
  have htake_le : ((L.take (S.length + 1)).map w).sum ≤ ((Lg.take (S.length + 1)).map w).sum :=
    sum_take_le_of_sublist w hLg_sub hL_pw (S.length + 1) hlt
  have hsub_le : ((Lg.take (S.length + 1)).map w).sum ≤ (Lg.map w).sum :=
    sum_take_le_sum_of_nonneg w (fun x _ ↦ hw x) (S.length + 1)
  have hLg_le : (Lg.map w).sum ≤ τ := by
    rw [← sum_ite_eq_list_map_sum hLg_nodup hLg_mem w]
    exact hg.2
  linarith

/-- Unit-profit objective optimality of `greedyUnitZeroOneKnapsack`: for nonnegative weights `w`,
`0 ≤ τ`, and any feasible selection `g`, the total profit `∑ i, (if g i then 1 else 0)` is at most
that of `greedyUnitZeroOneKnapsack w τ excluded`. -/
theorem sum_le_greedyUnitZeroOneKnapsack {ι : Type*} [Fintype ι] {w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) {τ : ℝ} (hτ : 0 ≤ τ) (excluded : Finset ι) {g : ι → Bool}
    (hg : IsUnitZeroOneKnapsackFeasible w τ excluded g) :
    (∑ i : ι, if g i then (1 : ℝ) else 0) ≤
      ∑ i : ι, if greedyUnitZeroOneKnapsack w τ excluded i then (1 : ℝ) else 0 := by
  classical
  have hsum : ∀ p : ι → Bool,
      (∑ i : ι, if p i then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun i ↦ p i = true).card : ℝ) := by
    intro p
    simp
  rw [hsum g, hsum (greedyUnitZeroOneKnapsack w τ excluded)]
  exact Nat.cast_le.mpr (card_filter_le_greedyUnitZeroOneKnapsack hw hτ excluded hg)

end UnitZeroOneKnapsack

end Papers.arxiv_2609_39361
