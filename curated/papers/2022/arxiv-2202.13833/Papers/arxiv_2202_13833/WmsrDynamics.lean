module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohit Tekriwal, Avi Tachna-Fram,
   Jean-Baptiste Jeannin, Manos Kapritsos, Dimitra Panagou, "Formally verified asymptotic
   consensus in robust networks", arXiv:2202.13833 (v1), https://arxiv.org/abs/2202.13833.
   Original paper copyright (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2202_13833.NetworkDefs
public import Mathlib.Analysis.Normed.Order.Lattice
public import Mathlib.Data.List.Sort
public import Mathlib.Topology.Order.Basic

/-!
# W-MSR Update Dynamics, Safety Condition, and Interval Bounds

This module formalizes the Weighted-Mean Subsequence Reduced (W-MSR) sorting and extreme-value
filtering procedure, state trajectory, weight well-behavedness, malicious agent predicate,
resilient asymptotic consensus specification, Lemma 1 (safety condition), and invariant interval
bounds from Tekriwal, Tachna-Fram, Jeannin, Kapritsos, and Panagou,
*Formally verified asymptotic consensus in robust networks* (`arXiv:2202.13833v1`).

## Main declarations

- `Papers.arxiv_2202_13833.sortedIncl`, `Papers.arxiv_2202_13833.removedBelow`,
  `Papers.arxiv_2202_13833.removedAbove`, `Papers.arxiv_2202_13833.retainedNeighbors`
- `Papers.arxiv_2202_13833.partition_inclusiveNeighbors`,
  `Papers.arxiv_2202_13833.exists_lower_normal_bound`,
  `Papers.arxiv_2202_13833.exists_upper_normal_bound`
- `Papers.arxiv_2202_13833.state`, `Papers.arxiv_2202_13833.WeightsWellBehaved`,
  `Papers.arxiv_2202_13833.IsMaliciousAt`, `Papers.arxiv_2202_13833.IsMalicious`,
  `Papers.arxiv_2202_13833.FTotalMalicious`
- `Papers.arxiv_2202_13833.normalMin`, `Papers.arxiv_2202_13833.normalMax`,
  `Papers.arxiv_2202_13833.ResilientAsymptoticConsensus`
- `Papers.arxiv_2202_13833.safety_condition`, `Papers.arxiv_2202_13833.interval_bound`

## Source correspondence

- `samplepaper.tex`:
  - Section 2.2 (Definition 1) and Section 3.1 (`malicious_at_i_t`, `malicious`,
    `F_total_malicious`): `IsMaliciousAt`, `IsMalicious`, `FTotalMalicious`.
  - Section 2.4 and Section 3.1 (`remove_extremes`,
    `incl_neigh_minus_extremes`, `partition_incl`): `sortedIncl`, `removedBelow`,
    `removedAbove`, `retainedNeighbors`, `partition_inclusiveNeighbors`.
  - Section 3.1 (, Lemma 1 / `lem_1`, Appendix A):
    `exists_lower_normal_bound`, `exists_upper_normal_bound`, `safety_condition`.
  - Section 3.2 (`Resilient_asymptotic_consensus`, `interval_bound`):
    `normalMin`, `normalMax`, `ResilientAsymptoticConsensus`, `interval_bound`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2202_13833

open Finset Filter

section ListPartitionHelpers

private lemma pairwise_eq_filter_append_filter {α : Type*} {R : α → α → Prop} {L : List α}
    (hL : L.Pairwise R) (p : α → Bool)
    (hp : ∀ a ∈ L, ∀ b ∈ L, R a b → p b = true → p a = true) :
    L = L.filter p ++ L.filter (fun a ↦ !p a) := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    rw [List.pairwise_cons] at hL
    rcases hL with ⟨ha, htl⟩
    have hp_tl : ∀ u ∈ tl, ∀ v ∈ tl, R u v → p v = true → p u = true :=
      fun u hu v hv huv hpv ↦ hp u (List.mem_cons_of_mem a hu) v (List.mem_cons_of_mem a hv) huv hpv
    cases hpa : p a
    · have htl_nil : tl.filter p = [] := by
        rw [List.filter_eq_nil_iff]
        intro b hb hpb
        have hpa' := hp a List.mem_cons_self b (List.mem_cons_of_mem a hb) (ha b hb) hpb
        rw [hpa] at hpa'
        cases hpa'
      have htl_all : tl.filter (fun x ↦ !p x) = tl := by
        rw [List.filter_eq_self]
        intro b hb
        by_cases hpb : p b = true
        · have hpa' := hp a List.mem_cons_self b (List.mem_cons_of_mem a hb) (ha b hb) hpb
          rw [hpa] at hpa'
          cases hpa'
        · simp only [Bool.not_eq_true] at hpb
          simp [hpb]
      simp [hpa, htl_nil, htl_all]
    · have hnotpa : (!p a) = false := by simp [hpa]
      rw [List.filter_cons_of_pos hpa, List.filter_cons_of_neg (by simp [hnotpa]),
        List.cons_append]
      congr 1
      exact ih htl hp_tl

private lemma filter_take_of_forall_of_forall_not {α : Type*} (p : α → Bool)
    {L₁ L₂ : List α} (h₁ : ∀ a ∈ L₁, p a = true) (h₂ : ∀ b ∈ L₂, p b = false) (F : ℕ) :
    ((L₁ ++ L₂).take F).filter p = L₁.take F := by
  by_cases hF : F ≤ L₁.length
  · rw [List.take_append_of_le_length hF, List.filter_eq_self]
    intro a ha
    exact h₁ a (List.mem_of_mem_take ha)
  · push Not at hF
    rw [List.take_append, List.filter_append, List.take_of_length_le hF.le]
    have hf₁ : L₁.filter p = L₁ := List.filter_eq_self.mpr h₁
    have hf₂ : (L₂.take (F - L₁.length)).filter p = [] := by
      rw [List.filter_eq_nil_iff]
      intro b hb
      rw [h₂ b (List.mem_of_mem_take hb)]
      decide
    rw [hf₁, hf₂, List.append_nil]

end ListPartitionHelpers

section WmsrSorting

variable {V : Type*} [Fintype V]

/-- Canonical linear ordering on a finite vertex type `V` induced by `Fintype.equivFin V`. -/
@[instance_reducible] noncomputable def canonLinearOrder : LinearOrder V :=
  LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective

/-- Total preorder comparator sorting vertices by ascending `x`-value with deterministic
tie-breaking via `canonLinearOrder`. -/
noncomputable def wmsrRel (x : V → ℝ) (j k : V) : Bool := by
  classical
  let _ := canonLinearOrder (V := V)
  exact decide (x j < x k ∨ (x j = x k ∧ j ≤ k))

private lemma wmsrRel_trans (x : V → ℝ) :
    ∀ a b c : V, wmsrRel x a b = true → wmsrRel x b c = true → wmsrRel x a c = true := by
  classical
  let _ := canonLinearOrder (V := V)
  intro a b c hab hbc
  simp only [wmsrRel, decide_eq_true_eq] at hab hbc ⊢
  rcases hab with hlt1 | ⟨heq1, hle1⟩ <;> rcases hbc with hlt2 | ⟨heq2, hle2⟩
  · exact Or.inl (lt_trans hlt1 hlt2)
  · exact Or.inl (heq2 ▸ hlt1)
  · exact Or.inl (heq1.symm ▸ hlt2)
  · exact Or.inr ⟨heq1.trans heq2, le_trans hle1 hle2⟩

private lemma wmsrRel_total (x : V → ℝ) :
    ∀ a b : V, (wmsrRel x a b || wmsrRel x b a) = true := by
  classical
  let _ := canonLinearOrder (V := V)
  intro a b
  simp only [wmsrRel, Bool.or_eq_true, decide_eq_true_eq]
  rcases lt_trichotomy (x a) (x b) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases le_total a b with hle | hge
    · exact Or.inl (Or.inr ⟨heq, hle⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hge⟩)
  · exact Or.inr (Or.inl hgt)

/-- The sorted list of inclusive neighbors $\mathcal{J}_i$ ordered by ascending node value `x`
with deterministic tie-breaking on vertices. -/
noncomputable def sortedIncl (D : Digraph V) (x : V → ℝ) (i : V) : List V :=
  (inclusiveNeighbors D i).toList.mergeSort (wmsrRel x)

/-- `sortedIncl D x i` is a permutation of `(inclusiveNeighbors D i).toList`. -/
theorem sortedIncl_perm (D : Digraph V) (x : V → ℝ) (i : V) :
    (sortedIncl D x i).Perm (inclusiveNeighbors D i).toList :=
  List.mergeSort_perm _ _

/-- `sortedIncl D x i` has no duplicate vertices. -/
theorem sortedIncl_nodup (D : Digraph V) (x : V → ℝ) (i : V) :
    (sortedIncl D x i).Nodup :=
  (sortedIncl_perm D x i).nodup_iff.mpr (Finset.nodup_toList _)

/-- Membership in `sortedIncl D x i` is equivalent to membership in `inclusiveNeighbors D i`. -/
@[simp, grind =] theorem mem_sortedIncl_iff {D : Digraph V} {x : V → ℝ} {i j : V} :
    j ∈ sortedIncl D x i ↔ j ∈ inclusiveNeighbors D i := by
  rw [(sortedIncl_perm D x i).mem_iff, Finset.mem_toList]

/-- `sortedIncl D x i` is sorted in non-decreasing order of `x`. -/
theorem sortedIncl_pairwise_le (D : Digraph V) (x : V → ℝ) (i : V) :
    (sortedIncl D x i).Pairwise (fun j k ↦ x j ≤ x k) := by
  have hp := List.pairwise_mergeSort (wmsrRel_trans x) (wmsrRel_total x)
    (inclusiveNeighbors D i).toList
  rw [sortedIncl]
  refine hp.imp ?_
  intro a b hab
  classical
  let _ := canonLinearOrder (V := V)
  simp only [wmsrRel, decide_eq_true_eq] at hab
  rcases hab with hlt | ⟨heq, _⟩
  · exact hlt.le
  · exact heq.le

/-- The list of up to $F$ smallest inclusive neighbors of `i` whose values are strictly less
than `x i`, removed from the lower end by the W-MSR algorithm. -/
noncomputable def removedBelow (D : Digraph V) (F : ℕ) (x : V → ℝ) (i : V) : List V := by
  classical exact ((sortedIncl D x i).take F).filter (fun j ↦ decide (x j < x i))

/-- The list of up to $F$ largest inclusive neighbors of `i` whose values are strictly greater
than `x i`, removed from the upper end by the W-MSR algorithm. -/
noncomputable def removedAbove (D : Digraph V) (F : ℕ) (x : V → ℝ) (i : V) : List V := by
  classical exact ((sortedIncl D x i).reverse.take F).filter (fun j ↦ decide (x i < x j))

/-- The set of retained inclusive neighbors $\mathcal{J}_i \setminus \mathcal{R}_i(t)$ after
removing the extreme lower and upper neighbors. -/
noncomputable def retainedNeighbors (D : Digraph V) (F : ℕ) (x : V → ℝ) (i : V) : Finset V := by
  classical
  exact (inclusiveNeighbors D i).filter
    (fun j ↦ j ∉ removedBelow D F x i ∧ j ∉ removedAbove D F x i)

/-- Definitional characterization of `retainedNeighbors`. -/
lemma retainedNeighbors_def (D : Digraph V) (F : ℕ) (x : V → ℝ) (i : V) :
    retainedNeighbors D F x i = (by
      classical
      exact (inclusiveNeighbors D i).filter
        (fun j ↦ j ∉ removedBelow D F x i ∧ j ∉ removedAbove D F x i)) := rfl

/-- Membership characterization for `retainedNeighbors D F x i`. -/
@[simp, grind =] theorem mem_retainedNeighbors_iff {D : Digraph V} {F : ℕ} {x : V → ℝ} {i j : V} :
    j ∈ retainedNeighbors D F x i ↔
      j ∈ inclusiveNeighbors D i ∧ j ∉ removedBelow D F x i ∧ j ∉ removedAbove D F x i := by
  classical simp [retainedNeighbors]

/-- `retainedNeighbors D F x i` is a subset of `inclusiveNeighbors D i`. -/
theorem retainedNeighbors_subset (D : Digraph V) (F : ℕ) (x : V → ℝ) (i : V) :
    retainedNeighbors D F x i ⊆ inclusiveNeighbors D i := by
  intro j hj
  exact (mem_retainedNeighbors_iff.mp hj).1

/-- Every element in `removedBelow D F x i` is an inclusive neighbor with value `< x i`. -/
theorem mem_removedBelow_imp {D : Digraph V} {F : ℕ} {x : V → ℝ} {i j : V}
    (hj : j ∈ removedBelow D F x i) :
    j ∈ inclusiveNeighbors D i ∧ x j < x i := by
  classical
  simp only [removedBelow, List.mem_filter, decide_eq_true_eq] at hj
  exact ⟨mem_sortedIncl_iff.mp (List.mem_of_mem_take hj.1), hj.2⟩

/-- Every element in `removedAbove D F x i` is an inclusive neighbor with value `> x i`. -/
theorem mem_removedAbove_imp {D : Digraph V} {F : ℕ} {x : V → ℝ} {i j : V}
    (hj : j ∈ removedAbove D F x i) :
    j ∈ inclusiveNeighbors D i ∧ x i < x j := by
  classical
  simp only [removedAbove, List.mem_filter, decide_eq_true_eq] at hj
  have hmem : j ∈ (sortedIncl D x i).reverse := List.mem_of_mem_take hj.1
  rw [List.mem_reverse, mem_sortedIncl_iff] at hmem
  exact ⟨hmem, hj.2⟩

/-- At most $F$ nodes are removed from below. -/
theorem length_removedBelow_le (D : Digraph V) (F : ℕ) (x : V → ℝ) (i : V) :
    (removedBelow D F x i).length ≤ F := by
  classical
  calc
    (removedBelow D F x i).length ≤ ((sortedIncl D x i).take F).length :=
      List.length_filter_le _ _
    _ ≤ F := List.length_take_le _ _

/-- At most $F$ nodes are removed from above. -/
theorem length_removedAbove_le (D : Digraph V) (F : ℕ) (x : V → ℝ) (i : V) :
    (removedAbove D F x i).length ≤ F := by
  classical
  calc
    (removedAbove D F x i).length ≤ ((sortedIncl D x i).reverse.take F).length :=
      List.length_filter_le _ _
    _ ≤ F := List.length_take_le _ _

/-- Every node `i` is always retained in its own W-MSR update set. -/
theorem mem_retainedNeighbors_self (D : Digraph V) (F : ℕ) (x : V → ℝ) (i : V) :
    i ∈ retainedNeighbors D F x i := by
  rw [mem_retainedNeighbors_iff]
  refine ⟨mem_inclusiveNeighbors_self D i, ?_, ?_⟩
  · intro hi
    exact lt_irrefl (x i) (mem_removedBelow_imp hi).2
  · intro hi
    exact lt_irrefl (x i) (mem_removedAbove_imp hi).2

/-- The retained neighbor set `retainedNeighbors D F x i` is always nonempty. -/
theorem retainedNeighbors_nonempty (D : Digraph V) (F : ℕ) (x : V → ℝ) (i : V) :
    (retainedNeighbors D F x i).Nonempty :=
  ⟨i, mem_retainedNeighbors_self D F x i⟩

/-- Sublist of `sortedIncl D x i` containing nodes with value strictly less than `x i`. -/
noncomputable def lowerIncl (D : Digraph V) (x : V → ℝ) (i : V) : List V := by
  classical exact (sortedIncl D x i).filter (fun j ↦ decide (x j < x i))

/-- Sublist of `sortedIncl D x i` containing nodes with value equal to `x i`. -/
noncomputable def equalIncl (D : Digraph V) (x : V → ℝ) (i : V) : List V := by
  classical exact (sortedIncl D x i).filter (fun j ↦ decide (x j = x i))

/-- Sublist of `sortedIncl D x i` containing nodes with value strictly greater than `x i`. -/
noncomputable def upperIncl (D : Digraph V) (x : V → ℝ) (i : V) : List V := by
  classical exact (sortedIncl D x i).filter (fun j ↦ decide (x i < x j))

private lemma sortedIncl_split_three (D : Digraph V) (x : V → ℝ) (i : V) :
    sortedIncl D x i = lowerIncl D x i ++ equalIncl D x i ++ upperIncl D x i := by
  classical
  have hL : (sortedIncl D x i).Pairwise (fun a b ↦ x a ≤ x b) := sortedIncl_pairwise_le D x i
  have h1 := pairwise_eq_filter_append_filter hL (fun j ↦ decide (x j < x i)) (by
    intro a _ b _ hab hpb
    simp only [decide_eq_true_eq] at hpb ⊢
    exact lt_of_le_of_lt hab hpb)
  let R := (sortedIncl D x i).filter (fun a ↦ !decide (x a < x i))
  have hR : R.Pairwise (fun a b ↦ x a ≤ x b) := hL.filter _
  have h2 := pairwise_eq_filter_append_filter hR (fun j ↦ decide (x j = x i)) (by
    intro a ha b _ hab hpb
    simp only [decide_eq_true_eq] at hpb ⊢
    have ha_not_lt : ¬ x a < x i := by
      have ha' := (List.mem_filter.mp ha).2
      simpa using ha'
    linarith)
  have heq : R.filter (fun j ↦ decide (x j = x i)) = equalIncl D x i := by
    dsimp only [R]
    rw [equalIncl, List.filter_filter]
    congr 1; ext j
    rcases lt_trichotomy (x j) (x i) with h | h | h <;>
      simp [h, ne_of_lt, ne_of_gt, lt_asymm]
  have hgt : R.filter (fun a ↦ !decide (x a = x i)) = upperIncl D x i := by
    dsimp only [R]
    rw [upperIncl, List.filter_filter]
    congr 1; ext j
    rcases lt_trichotomy (x j) (x i) with h | h | h <;>
      simp [h, ne_of_lt, ne_of_gt, lt_asymm]
  calc
    sortedIncl D x i = lowerIncl D x i ++ R := h1
    _ = lowerIncl D x i ++ (equalIncl D x i ++ upperIncl D x i) := by rw [h2, heq, hgt]
    _ = lowerIncl D x i ++ equalIncl D x i ++ upperIncl D x i := (List.append_assoc _ _ _).symm

private lemma removedBelow_eq_take_lowerIncl (D : Digraph V) (F : ℕ) (x : V → ℝ) (i : V) :
    removedBelow D F x i = (lowerIncl D x i).take F := by
  classical
  have hsplit := sortedIncl_split_three D x i
  rw [removedBelow, hsplit, List.append_assoc]
  refine filter_take_of_forall_of_forall_not (fun j ↦ decide (x j < x i)) ?_ ?_ F
  · intro a ha
    exact (List.mem_filter.mp ha).2
  · intro b hb
    rw [List.mem_append] at hb
    simp only [decide_eq_false_iff_not]
    rcases hb with hb | hb
    · have h := decide_eq_true_eq.mp (List.mem_filter.mp hb).2
      linarith
    · have h := decide_eq_true_eq.mp (List.mem_filter.mp hb).2
      linarith

private lemma removedAbove_eq_take_reverse_upperIncl (D : Digraph V) (F : ℕ) (x : V → ℝ) (i : V) :
    removedAbove D F x i = (upperIncl D x i).reverse.take F := by
  classical
  have hsplit := sortedIncl_split_three D x i
  have hrev : (sortedIncl D x i).reverse =
      (upperIncl D x i).reverse ++ ((equalIncl D x i).reverse ++ (lowerIncl D x i).reverse) := by
    rw [hsplit, List.reverse_append, List.reverse_append]
  rw [removedAbove, hrev]
  refine filter_take_of_forall_of_forall_not (fun j ↦ decide (x i < x j)) ?_ ?_ F
  · intro a ha
    rw [List.mem_reverse] at ha
    exact (List.mem_filter.mp ha).2
  · intro b hb
    rw [List.mem_append, List.mem_reverse, List.mem_reverse] at hb
    simp only [decide_eq_false_iff_not]
    rcases hb with hb | hb
    · have h := decide_eq_true_eq.mp (List.mem_filter.mp hb).2
      linarith
    · have h := decide_eq_true_eq.mp (List.mem_filter.mp hb).2
      linarith

/-- The sorted list of retained inclusive neighbors between the removed lower and upper lists. -/
noncomputable def retainedSorted (D : Digraph V) (F : ℕ) (x : V → ℝ) (i : V) : List V :=
  (lowerIncl D x i).drop F ++ equalIncl D x i ++ ((upperIncl D x i).reverse.drop F).reverse

/-- **Partition of inclusive neighbors** (`partition_incl`): the sorted inclusive neighbor list
splits as `removedBelow ++ retainedSorted ++ (removedAbove).reverse`. -/
theorem partition_inclusiveNeighbors (D : Digraph V) (F : ℕ) (x : V → ℝ) (i : V) :
    sortedIncl D x i =
      removedBelow D F x i ++ retainedSorted D F x i ++ (removedAbove D F x i).reverse := by
  have hsplit := sortedIncl_split_three D x i
  have hlow : lowerIncl D x i = removedBelow D F x i ++ (lowerIncl D x i).drop F := by
    rw [removedBelow_eq_take_lowerIncl, List.take_append_drop]
  have hup : upperIncl D x i =
      ((upperIncl D x i).reverse.drop F).reverse ++ (removedAbove D F x i).reverse := by
    rw [removedAbove_eq_take_reverse_upperIncl, ← List.reverse_append,
      List.take_append_drop, List.reverse_reverse]
  rw [hsplit, hlow, hup, retainedSorted]
  simp only [List.append_assoc]

/-- Membership in `retainedSorted` coincides with membership in `retainedNeighbors`. -/
@[simp] theorem mem_retainedSorted_iff {D : Digraph V} {F : ℕ} {x : V → ℝ} {i j : V} :
    j ∈ retainedSorted D F x i ↔ j ∈ retainedNeighbors D F x i := by
  have hpart := partition_inclusiveNeighbors D F x i
  have hnodup := sortedIncl_nodup D x i
  rw [hpart] at hnodup
  rw [mem_retainedNeighbors_iff, ← mem_sortedIncl_iff, hpart]
  simp only [List.mem_append, List.mem_reverse]
  constructor
  · intro hj
    refine ⟨Or.inl (Or.inr hj), ?_, ?_⟩
    · intro hbel
      have hd := (List.nodup_append.mp (List.nodup_append.mp hnodup).1).2.2
      exact hd j hbel j hj rfl
    · intro habv
      have hd := (List.nodup_append.mp hnodup).2.2
      exact hd j (List.mem_append.mpr (Or.inr hj)) j (List.mem_reverse.mpr habv) rfl
  · rintro ⟨(h1 | habv), hnbel, hnabv⟩
    · rcases h1 with hbel | hret
      · exact False.elim (hnbel hbel)
      · exact hret
    · exact False.elim (hnabv habv)

/-- Every removed lower neighbor has value `≤` every retained neighbor. -/
theorem le_of_mem_removedBelow_of_mem_retained {D : Digraph V} {F : ℕ} {x : V → ℝ} {i j k : V}
    (hj : j ∈ removedBelow D F x i) (hk : k ∈ retainedNeighbors D F x i) :
    x j ≤ x k := by
  have hpw := sortedIncl_pairwise_le D x i
  rw [partition_inclusiveNeighbors D F x i] at hpw
  have hpw1 := (List.pairwise_append.mp (List.pairwise_append.mp hpw).1).2.2
  exact hpw1 j hj k (mem_retainedSorted_iff.mpr hk)

/-- Every retained neighbor has value `≤` every removed upper neighbor. -/
theorem le_of_mem_retained_of_mem_removedAbove {D : Digraph V} {F : ℕ} {x : V → ℝ} {i k j : V}
    (hk : k ∈ retainedNeighbors D F x i) (hj : j ∈ removedAbove D F x i) :
    x k ≤ x j := by
  have hpw := sortedIncl_pairwise_le D x i
  rw [partition_inclusiveNeighbors D F x i] at hpw
  have hpw2 := (List.pairwise_append.mp hpw).2.2
  exact hpw2 k (List.mem_append.mpr (Or.inr (mem_retainedSorted_iff.mpr hk))) j
    (List.mem_reverse.mpr hj)

/-- When strictly fewer than $F$ neighbors are removed from below, every retained neighbor has
value `≥ x i`. -/
theorem ge_of_mem_retained_of_length_removedBelow_lt {D : Digraph V} {F : ℕ} {x : V → ℝ} {i k : V}
    (hlt : (removedBelow D F x i).length < F) (hk : k ∈ retainedNeighbors D F x i) :
    x i ≤ x k := by
  classical
  rw [removedBelow_eq_take_lowerIncl, List.length_take] at hlt
  have hlow_lt : (lowerIncl D x i).length < F := by omega
  have hdrop : (lowerIncl D x i).drop F = [] := List.drop_eq_nil_of_le hlow_lt.le
  rw [← mem_retainedSorted_iff, retainedSorted, hdrop, List.nil_append, List.mem_append] at hk
  rcases hk with heq | hup
  · exact (decide_eq_true_eq.mp (List.mem_filter.mp heq).2).ge
  · have hup' : k ∈ upperIncl D x i := by
      have := List.mem_of_mem_drop (List.mem_reverse.mp hup)
      rwa [List.mem_reverse] at this
    exact (decide_eq_true_eq.mp (List.mem_filter.mp hup').2).le

/-- When strictly fewer than $F$ neighbors are removed from above, every retained neighbor has
value `≤ x i`. -/
theorem le_of_mem_retained_of_length_removedAbove_lt {D : Digraph V} {F : ℕ} {x : V → ℝ} {i k : V}
    (hlt : (removedAbove D F x i).length < F) (hk : k ∈ retainedNeighbors D F x i) :
    x k ≤ x i := by
  classical
  rw [removedAbove_eq_take_reverse_upperIncl, List.length_take, List.length_reverse] at hlt
  have hup_lt : (upperIncl D x i).length < F := by omega
  have hdrop : ((upperIncl D x i).reverse.drop F).reverse = [] := by
    rw [List.drop_eq_nil_of_le (by simpa using hup_lt.le), List.reverse_nil]
  rw [← mem_retainedSorted_iff, retainedSorted, hdrop, List.append_nil, List.mem_append] at hk
  rcases hk with hlow | heq
  · exact (decide_eq_true_eq.mp (List.mem_filter.mp (List.mem_of_mem_drop hlow)).2).le
  · exact (decide_eq_true_eq.mp (List.mem_filter.mp heq).2).le

/-- **Existence of a lower normal bound** (Appendix A, proof of Lemma 1): for any normal node
`i ∈ normalNodes adv`, there exists a normal inclusive neighbor `j₁ ∈ inclusiveNeighbors D i ∩
normalNodes adv` whose value bounds all retained neighbors from below (`x j₁ ≤ x k`). -/
theorem exists_lower_normal_bound {D : Digraph V} {F : ℕ} {adv : Finset V}
    (hadv : adv.card ≤ F) (i : V) (hi : i ∈ normalNodes adv) (x : V → ℝ) :
    ∃ j₁, j₁ ∈ inclusiveNeighbors D i ∧ j₁ ∈ normalNodes adv ∧
      ∀ k ∈ retainedNeighbors D F x i, x j₁ ≤ x k := by
  classical
  by_cases hlt : (removedBelow D F x i).length < F
  · exact ⟨i, mem_inclusiveNeighbors_self D i, hi,
      fun k hk ↦ ge_of_mem_retained_of_length_removedBelow_lt hlt hk⟩
  · have hlen : (removedBelow D F x i).length = F :=
      le_antisymm (length_removedBelow_le D F x i) (not_lt.mp hlt)
    have hnodup : (removedBelow D F x i).Nodup := by
      rw [removedBelow]; exact ((sortedIncl_nodup D x i).take).filter _
    have hcard : (removedBelow D F x i).toFinset.card = F := by
      rw [List.toFinset_card_of_nodup hnodup, hlen]
    by_cases hex : ∃ j₁ ∈ (removedBelow D F x i).toFinset, j₁ ∉ adv
    · obtain ⟨j₁, hj₁_mem, hj₁_norm⟩ := hex
      rw [List.mem_toFinset] at hj₁_mem
      exact ⟨j₁, (mem_removedBelow_imp hj₁_mem).1, mem_normalNodes_iff.mpr hj₁_norm,
        fun k hk ↦ le_of_mem_removedBelow_of_mem_retained hj₁_mem hk⟩
    · push Not at hex
      have heq_adv : (removedBelow D F x i).toFinset = adv :=
        Finset.eq_of_subset_of_card_le hex (by omega)
      have hne := retainedNeighbors_nonempty D F x i
      obtain ⟨j₁, hj₁_mem, hj₁_min⟩ := Finset.exists_min_image (retainedNeighbors D F x i) x hne
      have hj₁_not_adv : j₁ ∉ adv := by
        rw [← heq_adv, List.mem_toFinset]
        exact (mem_retainedNeighbors_iff.mp hj₁_mem).2.1
      exact ⟨j₁, retainedNeighbors_subset D F x i hj₁_mem,
        mem_normalNodes_iff.mpr hj₁_not_adv, hj₁_min⟩

/-- **Existence of an upper normal bound** (Appendix A and Appendix C): for any normal node
`i ∈ normalNodes adv`, there exists a normal inclusive neighbor `j₂ ∈ inclusiveNeighbors D i ∩
normalNodes adv` whose value bounds all retained neighbors from above (`x k ≤ x j₂`). -/
theorem exists_upper_normal_bound {D : Digraph V} {F : ℕ} {adv : Finset V}
    (hadv : adv.card ≤ F) (i : V) (hi : i ∈ normalNodes adv) (x : V → ℝ) :
    ∃ j₂, j₂ ∈ inclusiveNeighbors D i ∧ j₂ ∈ normalNodes adv ∧
      ∀ k ∈ retainedNeighbors D F x i, x k ≤ x j₂ := by
  classical
  by_cases hlt : (removedAbove D F x i).length < F
  · exact ⟨i, mem_inclusiveNeighbors_self D i, hi,
      fun k hk ↦ le_of_mem_retained_of_length_removedAbove_lt hlt hk⟩
  · have hlen : (removedAbove D F x i).length = F :=
      le_antisymm (length_removedAbove_le D F x i) (not_lt.mp hlt)
    have hnodup : (removedAbove D F x i).Nodup := by
      rw [removedAbove]; exact ((List.nodup_reverse.mpr (sortedIncl_nodup D x i)).take).filter _
    have hcard : (removedAbove D F x i).toFinset.card = F := by
      rw [List.toFinset_card_of_nodup hnodup, hlen]
    by_cases hex : ∃ j₂ ∈ (removedAbove D F x i).toFinset, j₂ ∉ adv
    · obtain ⟨j₂, hj₂_mem, hj₂_norm⟩ := hex
      rw [List.mem_toFinset] at hj₂_mem
      exact ⟨j₂, (mem_removedAbove_imp hj₂_mem).1, mem_normalNodes_iff.mpr hj₂_norm,
        fun k hk ↦ le_of_mem_retained_of_mem_removedAbove hk hj₂_mem⟩
    · push Not at hex
      have heq_adv : (removedAbove D F x i).toFinset = adv :=
        Finset.eq_of_subset_of_card_le hex (by omega)
      have hne := retainedNeighbors_nonempty D F x i
      obtain ⟨j₂, hj₂_mem, hj₂_max⟩ := Finset.exists_max_image (retainedNeighbors D F x i) x hne
      have hj₂_not_adv : j₂ ∉ adv := by
        rw [← heq_adv, List.mem_toFinset]
        exact (mem_retainedNeighbors_iff.mp hj₂_mem).2.2
      exact ⟨j₂, retainedNeighbors_subset D F x i hj₂_mem,
        mem_normalNodes_iff.mpr hj₂_not_adv, hj₂_max⟩

/-- When `x u = c` on `S`, `x u ≤ c` everywhere, `i ∈ S`, and `i` has at most $F$ in-neighbors
outside `S`, every retained neighbor of `i` has value `c`. -/
theorem retainedNeighbors_all_eq_of_outside_le {D : Digraph V} {F : ℕ} {S : Finset V}
    {x : V → ℝ} {c : ℝ} (hS : ∀ u ∈ S, x u = c)
    (hother : ∀ u, x u ≤ c)
    {i : V} (hi : i ∈ S)
    (hbnd : ((inNeighbors D i : Set V) \ (S : Set V)).ncard ≤ F) :
    ∀ j ∈ retainedNeighbors D F x i, x j = c := by
  classical
  have hlen_le : (lowerIncl D x i).length ≤ F := by
    have hnodup : (lowerIncl D x i).Nodup := (sortedIncl_nodup D x i).filter _
    have hsub : ((lowerIncl D x i).toFinset : Set V) ⊆
        (inNeighbors D i : Set V) \ (S : Set V) := by
      intro u hu
      rw [Finset.mem_coe, List.mem_toFinset, lowerIncl, List.mem_filter,
        mem_sortedIncl_iff, mem_inclusiveNeighbors_iff, decide_eq_true_eq] at hu
      rw [Set.mem_sdiff, Finset.mem_coe, mem_inNeighbors_iff, Finset.mem_coe]
      have hxi : x i = c := hS i hi
      refine ⟨?_, fun huS ↦ ?_⟩
      · rcases hu.1 with rfl | hadj
        · exact False.elim (lt_irrefl _ hu.2)
        · exact hadj
      · have hxu : x u = c := hS u huS
        linarith
    have hnc := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup] at hnc
    omega
  intro j hj
  have hj_sort : j ∈ retainedSorted D F x i := mem_retainedSorted_iff.mpr hj
  have hdrop : (lowerIncl D x i).drop F = [] := List.drop_eq_nil_of_le hlen_le
  rw [retainedSorted, hdrop, List.nil_append, List.mem_append] at hj_sort
  have hxi : x i = c := hS i hi
  rcases hj_sort with heq | hup
  · rw [equalIncl, List.mem_filter, decide_eq_true_eq] at heq
    linarith
  · have hup' : j ∈ upperIncl D x i := by
      have := List.mem_of_mem_drop (List.mem_reverse.mp hup)
      rwa [List.mem_reverse] at this
    rw [upperIncl, List.mem_filter, decide_eq_true_eq] at hup'
    have hj_le := hother j
    linarith

/-- When `x u = c` on `S`, `c ≤ x u` everywhere, `i ∈ S`, and `i` has at most $F$ in-neighbors
outside `S`, every retained neighbor of `i` has value `c`. -/
theorem retainedNeighbors_all_eq_of_outside_ge {D : Digraph V} {F : ℕ} {S : Finset V}
    {x : V → ℝ} {c : ℝ} (hS : ∀ u ∈ S, x u = c)
    (hother : ∀ u, c ≤ x u)
    {i : V} (hi : i ∈ S)
    (hbnd : ((inNeighbors D i : Set V) \ (S : Set V)).ncard ≤ F) :
    ∀ j ∈ retainedNeighbors D F x i, x j = c := by
  classical
  have hlen_le : (upperIncl D x i).length ≤ F := by
    have hnodup : (upperIncl D x i).Nodup := (sortedIncl_nodup D x i).filter _
    have hsub : ((upperIncl D x i).toFinset : Set V) ⊆
        (inNeighbors D i : Set V) \ (S : Set V) := by
      intro u hu
      rw [Finset.mem_coe, List.mem_toFinset, upperIncl, List.mem_filter,
        mem_sortedIncl_iff, mem_inclusiveNeighbors_iff, decide_eq_true_eq] at hu
      rw [Set.mem_sdiff, Finset.mem_coe, mem_inNeighbors_iff, Finset.mem_coe]
      have hxi : x i = c := hS i hi
      refine ⟨?_, fun huS ↦ ?_⟩
      · rcases hu.1 with rfl | hadj
        · exact False.elim (lt_irrefl _ hu.2)
        · exact hadj
      · have hxu : x u = c := hS u huS
        linarith
    have hnc := Set.ncard_le_ncard hsub (Set.toFinite _)
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup] at hnc
    omega
  intro j hj
  have hj_sort : j ∈ retainedSorted D F x i := mem_retainedSorted_iff.mpr hj
  have hdrop : ((upperIncl D x i).reverse.drop F).reverse = [] := by
    rw [List.drop_eq_nil_of_le (by simpa using hlen_le), List.reverse_nil]
  rw [retainedSorted, hdrop, List.append_nil, List.mem_append] at hj_sort
  have hxi : x i = c := hS i hi
  rcases hj_sort with hlow | heq
  · have hlow' := List.mem_of_mem_drop hlow
    rw [lowerIncl, List.mem_filter, decide_eq_true_eq] at hlow'
    have hj_ge := hother j
    linarith
  · rw [equalIncl, List.mem_filter, decide_eq_true_eq] at heq
    linarith

end WmsrSorting

section TrajectoryAndConsensus

variable {V : Type*} [Fintype V]

/-- The W-MSR state trajectory $x_i(t)$ over discrete time $t \in \mathbb{N}$: normal nodes
update via the weighted average of their retained inclusive neighbors, while adversary nodes
follow `mal t i`. -/
noncomputable def state (D : Digraph V) (F : ℕ) (adv : Finset V) (mal : ℕ → V → ℝ)
    (init : V → ℝ) (w : ℕ → V → V → ℝ) : ℕ → V → ℝ
  | 0, i => init i
  | t + 1, i => by
    classical
    exact if i ∈ adv then mal t i
      else ∑ j ∈ retainedNeighbors D F (state D F adv mal init w t) i,
        w t i j * state D F adv mal init w t j

/-- Initial state at $t = 0$. -/
@[simp] theorem state_zero (D : Digraph V) (F : ℕ) (adv : Finset V) (mal : ℕ → V → ℝ)
    (init : V → ℝ) (w : ℕ → V → V → ℝ) (i : V) :
    state D F adv mal init w 0 i = init i := rfl

/-- State update at $t + 1$ for an adversary node `i ∈ adv`. -/
@[simp] theorem state_succ_of_mem_adv {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ} {i : V} (hi : i ∈ adv) (t : ℕ) :
    state D F adv mal init w (t + 1) i = mal t i := by
  classical simp [state, hi]

/-- State update at $t + 1$ for a normal node `i ∈ normalNodes adv`. -/
theorem state_succ_of_mem_normalNodes {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ} {i : V}
    (hi : i ∈ normalNodes adv) (t : ℕ) :
    state D F adv mal init w (t + 1) i =
      ∑ j ∈ retainedNeighbors D F (state D F adv mal init w t) i,
        w t i j * state D F adv mal init w t j := by
  classical
  have hnot : i ∉ adv := mem_normalNodes_iff.mp hi
  simp [state, hnot]

/-- Well-behavedness of the time-varying W-MSR weights (`wts_well_behaved`): there exists a
uniform lower bound $\alpha \in (0, 1)$ such that at every step `t` and node `i`, weights
vanish outside $\mathcal{J}_i \setminus \mathcal{R}_i(t)$, are at least $\alpha$ on
$\mathcal{J}_i \setminus \mathcal{R}_i(t)$, and sum to $1$. -/
def WeightsWellBehaved (D : Digraph V) (F : ℕ) (adv : Finset V) (mal : ℕ → V → ℝ)
    (init : V → ℝ) (w : ℕ → V → V → ℝ) : Prop :=
  ∃ α : ℝ, 0 < α ∧ α < 1 ∧ ∀ (t : ℕ) (i : V),
    let incl := retainedNeighbors D F (state D F adv mal init w t) i
    (∀ j : V, j ∉ incl → w t i j = 0) ∧
    (∀ j : V, j ∈ incl → α ≤ w t i j) ∧
    (∑ j ∈ incl, w t i j = 1)

/-- Node `i` exhibits malicious behavior at time step `t` (`malicious_at_i_t`) when its next
state deviates from the nominal W-MSR weighted average. -/
def IsMaliciousAt (D : Digraph V) (F : ℕ) (adv : Finset V) (mal : ℕ → V → ℝ)
    (init : V → ℝ) (w : ℕ → V → V → ℝ) (i : V) (t : ℕ) : Prop :=
  state D F adv mal init w (t + 1) i ≠
    ∑ j ∈ retainedNeighbors D F (state D F adv mal init w t) i,
      w t i j * state D F adv mal init w t j

/-- Characterization of `IsMaliciousAt`. -/
@[simp, grind =] theorem isMaliciousAt_iff {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ} {i : V} {t : ℕ} :
    IsMaliciousAt D F adv mal init w i t ↔
      state D F adv mal init w (t + 1) i ≠
        ∑ j ∈ retainedNeighbors D F (state D F adv mal init w t) i,
          w t i j * state D F adv mal init w t j := .rfl

/-- Node `i` is malicious (`malicious`) if it deviates from the W-MSR update at some time `t`. -/
def IsMalicious (D : Digraph V) (F : ℕ) (adv : Finset V) (mal : ℕ → V → ℝ)
    (init : V → ℝ) (w : ℕ → V → V → ℝ) (i : V) : Prop :=
  ∃ t : ℕ, IsMaliciousAt D F adv mal init w i t

/-- Characterization of `IsMalicious`. -/
@[simp, grind =] theorem isMalicious_iff {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ} {i : V} :
    IsMalicious D F adv mal init w i ↔ ∃ t : ℕ, IsMaliciousAt D F adv mal init w i t := .rfl

/-- The $F$-total malicious threat model (`F_total_malicious`): the adversary set is $F$-totally
bounded, every adversary node is malicious, and no normal node is malicious. -/
def FTotalMalicious (D : Digraph V) (F : ℕ) (adv : Finset V) (mal : ℕ → V → ℝ)
    (init : V → ℝ) (w : ℕ → V → V → ℝ) : Prop :=
  IsFTotallyBounded F adv ∧
    (∀ i ∈ adv, IsMalicious D F adv mal init w i) ∧
    (∀ j ∈ normalNodes adv, ¬ IsMalicious D F adv mal init w j)

/-- Minimum value $m(t) = \min_{i \in \mathcal{N}} x_i(t)$ among normal nodes at time `t`
(defaulting to `0` when $\mathcal{N} = \emptyset$). -/
noncomputable def normalMin (D : Digraph V) (F : ℕ) (adv : Finset V) (mal : ℕ → V → ℝ)
    (init : V → ℝ) (w : ℕ → V → V → ℝ) (t : ℕ) : ℝ :=
  if h : (normalNodes adv).Nonempty then
    (normalNodes adv).inf' h (state D F adv mal init w t)
  else 0

/-- Maximum value $M(t) = \max_{i \in \mathcal{N}} x_i(t)$ among normal nodes at time `t`
(defaulting to `0` when $\mathcal{N} = \emptyset$). -/
noncomputable def normalMax (D : Digraph V) (F : ℕ) (adv : Finset V) (mal : ℕ → V → ℝ)
    (init : V → ℝ) (w : ℕ → V → V → ℝ) (t : ℕ) : ℝ :=
  if h : (normalNodes adv).Nonempty then
    (normalNodes adv).sup' h (state D F adv mal init w t)
  else 0

/-- Lower bound property of `normalMin` on normal nodes. -/
theorem normalMin_le_of_mem {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ} {i : V}
    (hi : i ∈ normalNodes adv) (t : ℕ) :
    normalMin D F adv mal init w t ≤ state D F adv mal init w t i := by
  have hne : (normalNodes adv).Nonempty := ⟨i, hi⟩
  simp only [normalMin, hne, ↓reduceDIte]
  exact Finset.inf'_le _ hi

/-- Upper bound property of `normalMax` on normal nodes. -/
theorem le_normalMax_of_mem {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ} {i : V}
    (hi : i ∈ normalNodes adv) (t : ℕ) :
    state D F adv mal init w t i ≤ normalMax D F adv mal init w t := by
  have hne : (normalNodes adv).Nonempty := ⟨i, hi⟩
  simp only [normalMax, hne, ↓reduceDIte]
  exact Finset.le_sup' _ hi

/-- Attainment of `normalMin` at some normal node when `normalNodes adv` is nonempty. -/
theorem exists_eq_normalMin {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ}
    (hne : (normalNodes adv).Nonempty) (t : ℕ) :
    ∃ i ∈ normalNodes adv, state D F adv mal init w t i = normalMin D F adv mal init w t := by
  simp only [normalMin, hne, ↓reduceDIte]
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_inf' hne (state D F adv mal init w t)
  exact ⟨i, hi, heq.symm⟩

/-- Attainment of `normalMax` at some normal node when `normalNodes adv` is nonempty. -/
theorem exists_eq_normalMax {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ}
    (hne : (normalNodes adv).Nonempty) (t : ℕ) :
    ∃ i ∈ normalNodes adv, state D F adv mal init w t i = normalMax D F adv mal init w t := by
  simp only [normalMax, hne, ↓reduceDIte]
  obtain ⟨i, hi, heq⟩ := Finset.exists_mem_eq_sup' hne (state D F adv mal init w t)
  exact ⟨i, hi, heq.symm⟩

/-- `normalMin` never exceeds `normalMax`. -/
theorem normalMin_le_normalMax {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ}
    (hne : (normalNodes adv).Nonempty) (t : ℕ) :
    normalMin D F adv mal init w t ≤ normalMax D F adv mal init w t := by
  obtain ⟨i, hi, hmin⟩ := exists_eq_normalMin (D := D) (F := F) (mal := mal) (init := init)
    (w := w) hne t
  rw [← hmin]
  exact le_normalMax_of_mem hi t

/-- Resilient asymptotic consensus (`Resilient_asymptotic_consensus`): under the $F$-total
malicious threat model, all normal nodes converge to a common real limit $L$ and their values
remain confined within $[m(0), M(0)]$ for all time $t \in \mathbb{N}$. -/
def ResilientAsymptoticConsensus (D : Digraph V) (F : ℕ) (adv : Finset V) (mal : ℕ → V → ℝ)
    (init : V → ℝ) (w : ℕ → V → V → ℝ) : Prop :=
  FTotalMalicious D F adv mal init w →
    (∃ L : ℝ, ∀ i ∈ normalNodes adv,
      Tendsto (fun t ↦ state D F adv mal init w t i) atTop (nhds L)) ∧
    (∀ t : ℕ,
      normalMin D F adv mal init w 0 ≤ normalMin D F adv mal init w t ∧
      normalMax D F adv mal init w t ≤ normalMax D F adv mal init w 0)

/-- **Lemma 1 (Safety condition, `lem_1`)**: under the $F$-total malicious model and
well-behaved weights, for every normal node `i ∈ normalNodes adv` and time step `t`, the next
value $x_i(t + 1)$ lies inside $[m(t), M(t)]$. -/
theorem safety_condition {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ}
    (hmal : FTotalMalicious D F adv mal init w)
    (hwts : WeightsWellBehaved D F adv mal init w)
    {i : V} (hi : i ∈ normalNodes adv) (t : ℕ) :
    normalMin D F adv mal init w t ≤ state D F adv mal init w (t + 1) i ∧
    state D F adv mal init w (t + 1) i ≤ normalMax D F adv mal init w t := by
  have hadv : adv.card ≤ F := isFTotallyBounded_iff.mp hmal.1
  obtain ⟨α, hα0, _, hw⟩ := hwts
  obtain ⟨_, hw_pos, hw_sum⟩ := hw t i
  let x := state D F adv mal init w t
  let incl := retainedNeighbors D F x i
  have hw_nonneg : ∀ k ∈ incl, 0 ≤ w t i k := fun k hk ↦ le_trans hα0.le (hw_pos k hk)
  obtain ⟨j₁, _, hj₁_norm, hj₁_le⟩ := exists_lower_normal_bound (D := D) hadv i hi x
  obtain ⟨j₂, _, hj₂_norm, hj₂_ge⟩ := exists_upper_normal_bound (D := D) hadv i hi x
  rw [state_succ_of_mem_normalNodes hi t]
  constructor
  · calc
      normalMin D F adv mal init w t ≤ x j₁ := normalMin_le_of_mem hj₁_norm t
      _ = (∑ k ∈ incl, w t i k) * x j₁ := by rw [hw_sum, one_mul]
      _ = ∑ k ∈ incl, w t i k * x j₁ := Finset.sum_mul _ _ _
      _ ≤ ∑ k ∈ incl, w t i k * x k := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        exact mul_le_mul_of_nonneg_left (hj₁_le k hk) (hw_nonneg k hk)
  · calc
      ∑ k ∈ incl, w t i k * x k ≤ ∑ k ∈ incl, w t i k * x j₂ := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        exact mul_le_mul_of_nonneg_left (hj₂_ge k hk) (hw_nonneg k hk)
      _ = (∑ k ∈ incl, w t i k) * x j₂ := (Finset.sum_mul _ _ _).symm
      _ = x j₂ := by rw [hw_sum, one_mul]
      _ ≤ normalMax D F adv mal init w t := le_normalMax_of_mem hj₂_norm t

/-- One-step monotonicity of `normalMin`: $m(t) \leq m(t + 1)$. -/
theorem normalMin_le_succ {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ}
    (hcard : F + 1 ≤ Fintype.card V)
    (hmal : FTotalMalicious D F adv mal init w)
    (hwts : WeightsWellBehaved D F adv mal init w) (t : ℕ) :
    normalMin D F adv mal init w t ≤ normalMin D F adv mal init w (t + 1) := by
  have hadv : adv.card ≤ F := isFTotallyBounded_iff.mp hmal.1
  have hne : (normalNodes adv).Nonempty := normalNodes_nonempty hadv hcard
  obtain ⟨i, hi, hmin⟩ := exists_eq_normalMin (D := D) (F := F) (mal := mal) (init := init)
    (w := w) hne (t + 1)
  rw [← hmin]
  exact (safety_condition hmal hwts hi t).1

/-- One-step antitonicity of `normalMax`: $M(t + 1) \leq M(t)$. -/
theorem succ_le_normalMax {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ}
    (hcard : F + 1 ≤ Fintype.card V)
    (hmal : FTotalMalicious D F adv mal init w)
    (hwts : WeightsWellBehaved D F adv mal init w) (t : ℕ) :
    normalMax D F adv mal init w (t + 1) ≤ normalMax D F adv mal init w t := by
  have hadv : adv.card ≤ F := isFTotallyBounded_iff.mp hmal.1
  have hne : (normalNodes adv).Nonempty := normalNodes_nonempty hadv hcard
  obtain ⟨i, hi, hmax⟩ := exists_eq_normalMax (D := D) (F := F) (mal := mal) (init := init)
    (w := w) hne (t + 1)
  rw [← hmax]
  exact (safety_condition hmal hwts hi t).2

/-- Global monotonicity of `normalMin` in time $t$. -/
theorem normalMin_mono {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ}
    (hcard : F + 1 ≤ Fintype.card V)
    (hmal : FTotalMalicious D F adv mal init w)
    (hwts : WeightsWellBehaved D F adv mal init w) :
    Monotone (normalMin D F adv mal init w) :=
  monotone_nat_of_le_succ (normalMin_le_succ hcard hmal hwts)

/-- Global antitonicity of `normalMax` in time $t$. -/
theorem normalMax_antitone {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ}
    (hcard : F + 1 ≤ Fintype.card V)
    (hmal : FTotalMalicious D F adv mal init w)
    (hwts : WeightsWellBehaved D F adv mal init w) :
    Antitone (normalMax D F adv mal init w) :=
  antitone_nat_of_succ_le (succ_le_normalMax hcard hmal hwts)

/-- **Interval bound (`interval_bound`)**: for every time step $t \in \mathbb{N}$, the normal
minimum and maximum stay within the initial interval $[m(0), M(0)]$. -/
theorem interval_bound {D : Digraph V} {F : ℕ} {adv : Finset V}
    {mal : ℕ → V → ℝ} {init : V → ℝ} {w : ℕ → V → V → ℝ}
    (hcard : F + 1 ≤ Fintype.card V)
    (hmal : FTotalMalicious D F adv mal init w)
    (hwts : WeightsWellBehaved D F adv mal init w) (t : ℕ) :
    normalMin D F adv mal init w 0 ≤ normalMin D F adv mal init w t ∧
    normalMax D F adv mal init w t ≤ normalMax D F adv mal init w 0 :=
  ⟨normalMin_mono hcard hmal hwts (Nat.zero_le t),
   normalMax_antitone hcard hmal hwts (Nat.zero_le t)⟩

end TrajectoryAndConsensus

end Papers.arxiv_2202_13833
