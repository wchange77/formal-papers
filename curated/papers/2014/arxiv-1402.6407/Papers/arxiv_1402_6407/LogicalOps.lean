module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samy Chambi, Daniel Lemire, Owen Kaser,
   Robert Godin, "Better bitmap performance with Roaring bitmaps", arXiv:1402.6407,
   https://arxiv.org/abs/1402.6407, DOI: https://doi.org/10.1002/spe.2325. Original paper
   copyright (c) 2014 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_1402_6407.ContainerOps
public import Papers.arxiv_1402_6407.Defs

import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith

/-!
# First-Level Logical Operations and In-Place Variants (`arXiv:1402.6407`, Section 4)

This module formalizes the first-level two-pointer merge algorithms for Roaring bitmap union
(`roaringOr`) and intersection (`roaringAnd`) (`sec:logicalOp`, `main.tex:320-324`), proves their
exactness, invariant preservation, and `O(n₁ + n₂)` first-level iteration bounds (`main.tex:323`),
and verifies the in-place container operation variants (`main.tex:434-441`) under standard Lean
axioms.

## Main definitions

* `Papers.arxiv_1402_6407.roaringOr`, `roaringOrSteps`: first-level sorted union merge and its
  iteration count (`main.tex:321-323`).
* `Papers.arxiv_1402_6407.roaringAnd`, `roaringAndSteps`: first-level sorted intersection merge
  with early termination when either index is exhausted (`main.tex:321-323`).
* `Papers.arxiv_1402_6407.bitmapOrInPlace`, `bitmapAndInPlace`, `bitmapArrayOrInPlace`:
  word-by-word in-place update specifications (`main.tex:434-441`).

## Main results

* `Papers.arxiv_1402_6407.roaringOr_wellFormed`, `toFinset_roaringOr`, `roaringOrSteps_le`:
  union correctness, well-formedness, and `≤ n₁ + n₂` first-level comparisons.
* `Papers.arxiv_1402_6407.roaringAnd_wellFormed`, `toFinset_roaringAnd`, `roaringAndSteps_le`:
  intersection correctness, well-formedness, and `≤ n₁ + n₂` first-level comparisons.
* `Papers.arxiv_1402_6407.bitmapOrInPlace_eq_bitmapOr`,
  `bitmapAndInPlace_eq_bitmapAnd_of_gt`, `bitmapArrayOrInPlace_eq_bitmapArrayOr`: functional
  equivalence of the in-place container routines (`main.tex:436-440`).
-/

public section

namespace Papers.arxiv_1402_6407

/-! ### First-Level Two-Pointer Merge: Union (`roaringOr`) and Intersection (`roaringAnd`) -/

/-- Two-pointer first-level merge for Roaring bitmap union (`main.tex:321`). -/
def roaringOrList : List ContainerEntry → List ContainerEntry → List ContainerEntry
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x.key < y.key then
      x :: roaringOrList xs (y :: ys)
    else if y.key < x.key then
      y :: roaringOrList (x :: xs) ys
    else
      ⟨x.key, containerOr x.container y.container⟩ :: roaringOrList xs ys

/-- Exact number of first-level loop iterations executed by `roaringOrList`. -/
def roaringOrListSteps : List ContainerEntry → List ContainerEntry → ℕ
  | [], ys => ys.length
  | xs, [] => xs.length
  | x :: xs, y :: ys =>
    if x.key < y.key then
      1 + roaringOrListSteps xs (y :: ys)
    else if y.key < x.key then
      1 + roaringOrListSteps (x :: xs) ys
    else
      1 + roaringOrListSteps xs ys

/-- Two-pointer first-level merge for Roaring bitmap intersection, terminating immediately as
soon as either array is exhausted and omitting empty container results (`main.tex:321`). -/
def roaringAndList : List ContainerEntry → List ContainerEntry → List ContainerEntry
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys =>
    if x.key < y.key then
      roaringAndList xs (y :: ys)
    else if y.key < x.key then
      roaringAndList (x :: xs) ys
    else
      match containerAnd x.container y.container with
      | none => roaringAndList xs ys
      | some c => ⟨x.key, c⟩ :: roaringAndList xs ys

/-- Exact number of first-level loop iterations executed by `roaringAndList`. -/
def roaringAndListSteps : List ContainerEntry → List ContainerEntry → ℕ
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys =>
    if x.key < y.key then
      1 + roaringAndListSteps xs (y :: ys)
    else if y.key < x.key then
      1 + roaringAndListSteps (x :: xs) ys
    else
      1 + roaringAndListSteps xs ys

/-- Section 4 Roaring Bitmap Union (`main.tex:321`): two-pointer merge over sorted first-level
container arrays. -/
def roaringOr (A B : RoaringBitmap) : RoaringBitmap :=
  ⟨(roaringOrList A.entries.toList B.entries.toList).toArray⟩

/-- First-level step count of `roaringOr`. -/
def roaringOrSteps (A B : RoaringBitmap) : ℕ :=
  roaringOrListSteps A.entries.toList B.entries.toList

/-- Section 4 Roaring Bitmap Intersection (`main.tex:321`): two-pointer merge over sorted
first-level container arrays, omitting empty resulting containers. -/
def roaringAnd (A B : RoaringBitmap) : RoaringBitmap :=
  ⟨(roaringAndList A.entries.toList B.entries.toList).toArray⟩

/-- First-level step count of `roaringAnd`. -/
def roaringAndSteps (A B : RoaringBitmap) : ℕ :=
  roaringAndListSteps A.entries.toList B.entries.toList

private theorem roaringOrListSteps_le (xs ys : List ContainerEntry) :
    roaringOrListSteps xs ys ≤ xs.length + ys.length := by
  cases xs with
  | nil => unfold roaringOrListSteps; simp
  | cons x xs =>
    cases ys with
    | nil => unfold roaringOrListSteps; simp
    | cons y ys =>
      unfold roaringOrListSteps
      split_ifs
      · have h := roaringOrListSteps_le xs (y :: ys)
        simp only [List.length_cons] at h ⊢; omega
      · have h := roaringOrListSteps_le (x :: xs) ys
        simp only [List.length_cons] at h ⊢; omega
      · have h := roaringOrListSteps_le xs ys
        simp only [List.length_cons] at h ⊢; omega
termination_by xs.length + ys.length

private theorem roaringAndListSteps_le (xs ys : List ContainerEntry) :
    roaringAndListSteps xs ys ≤ xs.length + ys.length := by
  cases xs with
  | nil => unfold roaringAndListSteps; exact Nat.zero_le _
  | cons x xs =>
    cases ys with
    | nil => unfold roaringAndListSteps; exact Nat.zero_le _
    | cons y ys =>
      unfold roaringAndListSteps
      split_ifs
      · have h := roaringAndListSteps_le xs (y :: ys)
        simp only [List.length_cons] at h ⊢; omega
      · have h := roaringAndListSteps_le (x :: xs) ys
        simp only [List.length_cons] at h ⊢; omega
      · have h := roaringAndListSteps_le xs ys
        simp only [List.length_cons] at h ⊢; omega
termination_by xs.length + ys.length

/-- Section 4 First-Level Union Complexity (`main.tex:323`): `roaringOr` executes at most
`n₁ + n₂` first-level iterations. -/
theorem roaringOrSteps_le (A B : RoaringBitmap) :
    roaringOrSteps A B ≤ A.entries.size + B.entries.size := by
  simpa [roaringOrSteps] using roaringOrListSteps_le A.entries.toList B.entries.toList

/-- Section 4 First-Level Intersection Complexity (`main.tex:323`): `roaringAnd` executes at most
`n₁ + n₂` first-level iterations, and terminates in `0` steps if either bitmap is empty. -/
theorem roaringAndSteps_le (A B : RoaringBitmap) :
    roaringAndSteps A B ≤ A.entries.size + B.entries.size := by
  simpa [roaringAndSteps] using roaringAndListSteps_le A.entries.toList B.entries.toList

private theorem mem_map_key_roaringOrList (xs ys : List ContainerEntry) (k : Fin (2 ^ 16)) :
    k ∈ (roaringOrList xs ys).map ContainerEntry.key ↔
      k ∈ xs.map ContainerEntry.key ∨ k ∈ ys.map ContainerEntry.key := by
  cases xs with
  | nil => unfold roaringOrList; simp
  | cons x xs =>
    cases ys with
    | nil => unfold roaringOrList; simp
    | cons y ys =>
      unfold roaringOrList
      split_ifs with hlt hgt
      · simp only [List.map_cons, List.mem_cons, mem_map_key_roaringOrList xs (y :: ys) k]
        tauto
      · simp only [List.map_cons, List.mem_cons, mem_map_key_roaringOrList (x :: xs) ys k]
        tauto
      · have hkeq : x.key = y.key := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        simp only [List.map_cons, List.mem_cons, mem_map_key_roaringOrList xs ys k, hkeq]
        tauto
termination_by xs.length + ys.length

private theorem roaringOrList_spec {xs ys : List ContainerEntry}
    (hxk : (xs.map ContainerEntry.key).Pairwise (· < ·))
    (hyk : (ys.map ContainerEntry.key).Pairwise (· < ·))
    (hxw : ∀ e ∈ xs, e.container.WellFormed)
    (hyw : ∀ e ∈ ys, e.container.WellFormed) :
    ((roaringOrList xs ys).map ContainerEntry.key).Pairwise (· < ·) ∧
      (∀ e ∈ roaringOrList xs ys, e.container.WellFormed) ∧
      (∀ x : Fin (2 ^ 32),
        (∃ e ∈ roaringOrList xs ys, high16 x = e.key ∧ low16 x ∈ e.container.toFinset) ↔
          (∃ e ∈ xs, high16 x = e.key ∧ low16 x ∈ e.container.toFinset) ∨
          (∃ e ∈ ys, high16 x = e.key ∧ low16 x ∈ e.container.toFinset)) := by
  cases xs with
  | nil =>
    unfold roaringOrList
    exact ⟨hyk, hyw, fun _ ↦ by simp⟩
  | cons a xs =>
    cases ys with
    | nil =>
      unfold roaringOrList
      exact ⟨hxk, hxw, fun _ ↦ by simp⟩
    | cons b ys =>
      have hxk' := List.pairwise_cons.mp (by simpa only [List.map_cons] using hxk)
      have hyk' := List.pairwise_cons.mp (by simpa only [List.map_cons] using hyk)
      have ha_wf := hxw a (List.mem_cons_self ..)
      have hb_wf := hyw b (List.mem_cons_self ..)
      have hxs_wf : ∀ e ∈ xs, e.container.WellFormed :=
        fun e he ↦ hxw e (List.mem_cons_of_mem _ he)
      have hys_wf : ∀ e ∈ ys, e.container.WellFormed :=
        fun e he ↦ hyw e (List.mem_cons_of_mem _ he)
      unfold roaringOrList
      split_ifs with hlt hgt
      · have hrec := roaringOrList_spec hxk'.2 hyk hxs_wf hyw
        refine ⟨?_, ?_, ?_⟩
        · rw [List.map_cons, List.pairwise_cons]
          refine ⟨fun k hk ↦ ?_, hrec.1⟩
          rw [mem_map_key_roaringOrList] at hk
          rcases hk with h1 | h2
          · exact hxk'.1 k h1
          · rw [List.map_cons, List.mem_cons] at h2
            rcases h2 with rfl | h2
            · exact hlt
            · exact lt_trans hlt (hyk'.1 k h2)
        · intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact ha_wf
          · exact hrec.2.1 e he
        · intro x
          have hmem := hrec.2.2 x
          constructor
          · rintro ⟨e, he, hhi, hlo⟩
            rcases List.mem_cons.mp he with heq | he
            · exact Or.inl ⟨a, List.mem_cons_self .., heq ▸ hhi, heq ▸ hlo⟩
            · rcases hmem.mp ⟨e, he, hhi, hlo⟩ with ⟨e', he', h1, h2⟩ | h2
              · exact Or.inl ⟨e', List.mem_cons_of_mem _ he', h1, h2⟩
              · exact Or.inr h2
          · rintro (⟨e, he, hhi, hlo⟩ | h2)
            · rcases List.mem_cons.mp he with heq | he
              · exact ⟨a, List.mem_cons_self .., heq ▸ hhi, heq ▸ hlo⟩
              · rcases hmem.mpr (Or.inl ⟨e, he, hhi, hlo⟩) with ⟨e', he', h1, h2⟩
                exact ⟨e', List.mem_cons_of_mem _ he', h1, h2⟩
            · rcases hmem.mpr (Or.inr h2) with ⟨e', he', h1, h2⟩
              exact ⟨e', List.mem_cons_of_mem _ he', h1, h2⟩
      · have hrec := roaringOrList_spec hxk hyk'.2 hxw hys_wf
        refine ⟨?_, ?_, ?_⟩
        · rw [List.map_cons, List.pairwise_cons]
          refine ⟨fun k hk ↦ ?_, hrec.1⟩
          rw [mem_map_key_roaringOrList] at hk
          rcases hk with h1 | h2
          · rw [List.map_cons, List.mem_cons] at h1
            rcases h1 with rfl | h1
            · exact hgt
            · exact lt_trans hgt (hxk'.1 k h1)
          · exact hyk'.1 k h2
        · intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact hb_wf
          · exact hrec.2.1 e he
        · intro x
          have hmem := hrec.2.2 x
          constructor
          · rintro ⟨e, he, hhi, hlo⟩
            rcases List.mem_cons.mp he with heq | he
            · exact Or.inr ⟨b, List.mem_cons_self .., heq ▸ hhi, heq ▸ hlo⟩
            · rcases hmem.mp ⟨e, he, hhi, hlo⟩ with h1 | ⟨e', he', h1, h2⟩
              · exact Or.inl h1
              · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', h1, h2⟩
          · rintro (h1 | ⟨e, he, hhi, hlo⟩)
            · rcases hmem.mpr (Or.inl h1) with ⟨e', he', h1', h2'⟩
              exact ⟨e', List.mem_cons_of_mem _ he', h1', h2'⟩
            · rcases List.mem_cons.mp he with heq | he
              · exact ⟨b, List.mem_cons_self .., heq ▸ hhi, heq ▸ hlo⟩
              · rcases hmem.mpr (Or.inr ⟨e, he, hhi, hlo⟩) with ⟨e', he', h1, h2⟩
                exact ⟨e', List.mem_cons_of_mem _ he', h1, h2⟩
      · have hkeq : a.key = b.key := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        have hrec := roaringOrList_spec hxk'.2 hyk'.2 hxs_wf hys_wf
        refine ⟨?_, ?_, ?_⟩
        · rw [List.map_cons, List.pairwise_cons]
          refine ⟨fun k hk ↦ ?_, hrec.1⟩
          rw [mem_map_key_roaringOrList] at hk
          rcases hk with h1 | h2
          · exact hxk'.1 k h1
          · rw [hkeq]; exact hyk'.1 k h2
        · intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact containerOr_wellFormed ha_wf hb_wf
          · exact hrec.2.1 e he
        · intro x
          have hmem := hrec.2.2 x
          constructor
          · rintro ⟨e, he, hhi, hlo⟩
            rcases List.mem_cons.mp he with heq | he
            · rw [heq] at hhi hlo
              rw [containerOr_toFinset, Finset.mem_union] at hlo
              rcases hlo with hlo1 | hlo2
              · exact Or.inl ⟨a, List.mem_cons_self .., hhi, hlo1⟩
              · exact Or.inr ⟨b, List.mem_cons_self .., hhi.trans hkeq, hlo2⟩
            · rcases hmem.mp ⟨e, he, hhi, hlo⟩ with ⟨e', he', h1, h2⟩ | ⟨e', he', h1, h2⟩
              · exact Or.inl ⟨e', List.mem_cons_of_mem _ he', h1, h2⟩
              · exact Or.inr ⟨e', List.mem_cons_of_mem _ he', h1, h2⟩
          · rintro (⟨e, he, hhi, hlo⟩ | ⟨e, he, hhi, hlo⟩)
            · rcases List.mem_cons.mp he with heq | he
              · rw [heq] at hhi hlo
                refine ⟨⟨a.key, containerOr a.container b.container⟩, List.mem_cons_self ..,
                  hhi, ?_⟩
                rw [containerOr_toFinset]
                exact Finset.mem_union_left _ hlo
              · rcases hmem.mpr (Or.inl ⟨e, he, hhi, hlo⟩) with ⟨e', he', h1, h2⟩
                exact ⟨e', List.mem_cons_of_mem _ he', h1, h2⟩
            · rcases List.mem_cons.mp he with heq | he
              · rw [heq] at hhi hlo
                refine ⟨⟨a.key, containerOr a.container b.container⟩, List.mem_cons_self ..,
                  hhi.trans hkeq.symm, ?_⟩
                rw [containerOr_toFinset]
                exact Finset.mem_union_right _ hlo
              · rcases hmem.mpr (Or.inr ⟨e, he, hhi, hlo⟩) with ⟨e', he', h1, h2⟩
                exact ⟨e', List.mem_cons_of_mem _ he', h1, h2⟩
termination_by xs.length + ys.length

/-- Section 4 Roaring Union Invariant Preservation (`main.tex:321`). -/
theorem roaringOr_wellFormed {A B : RoaringBitmap} (hA : A.WellFormed) (hB : B.WellFormed) :
    (roaringOr A B).WellFormed := by
  rw [RoaringBitmap.wellFormed_iff] at hA hB ⊢
  have hspec := roaringOrList_spec hA.1 hB.1 hA.2 hB.2
  exact ⟨hspec.1, hspec.2.1⟩

/-- Section 4 Roaring Union Semantics (`main.tex:321`):
`(roaringOr A B).toFinset = A.toFinset ∪ B.toFinset`. -/
theorem toFinset_roaringOr {A B : RoaringBitmap} (hA : A.WellFormed) (hB : B.WellFormed) :
    (roaringOr A B).toFinset = A.toFinset ∪ B.toFinset := by
  rw [RoaringBitmap.wellFormed_iff] at hA hB
  have hspec := roaringOrList_spec hA.1 hB.1 hA.2 hB.2
  ext x
  rw [Finset.mem_union, RoaringBitmap.mem_toFinset_iff, RoaringBitmap.mem_toFinset_iff,
    RoaringBitmap.mem_toFinset_iff]
  exact hspec.2.2 x

private theorem mem_map_key_roaringAndList_imp (xs ys : List ContainerEntry) (k : Fin (2 ^ 16))
    (hk : k ∈ (roaringAndList xs ys).map ContainerEntry.key) :
    k ∈ xs.map ContainerEntry.key ∧ k ∈ ys.map ContainerEntry.key := by
  cases xs with
  | nil => unfold roaringAndList at hk; simp at hk
  | cons a xs =>
    cases ys with
    | nil => unfold roaringAndList at hk; simp at hk
    | cons b ys =>
      unfold roaringAndList at hk
      split_ifs at hk with hlt hgt
      · have h := mem_map_key_roaringAndList_imp xs (b :: ys) k hk
        exact ⟨List.mem_cons_of_mem _ h.1, h.2⟩
      · have h := mem_map_key_roaringAndList_imp (a :: xs) ys k hk
        exact ⟨h.1, List.mem_cons_of_mem _ h.2⟩
      · have hkeq : a.key = b.key := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        cases hc : containerAnd a.container b.container with
        | none =>
          rw [hc] at hk
          have h := mem_map_key_roaringAndList_imp xs ys k hk
          exact ⟨List.mem_cons_of_mem _ h.1, List.mem_cons_of_mem _ h.2⟩
        | some c =>
          rw [hc, List.map_cons, List.mem_cons] at hk
          rcases hk with rfl | hk
          · exact ⟨List.mem_cons_self .., hkeq ▸ List.mem_cons_self ..⟩
          · have h := mem_map_key_roaringAndList_imp xs ys k hk
            exact ⟨List.mem_cons_of_mem _ h.1, List.mem_cons_of_mem _ h.2⟩
termination_by xs.length + ys.length

private theorem roaringAndList_spec {xs ys : List ContainerEntry}
    (hxk : (xs.map ContainerEntry.key).Pairwise (· < ·))
    (hyk : (ys.map ContainerEntry.key).Pairwise (· < ·))
    (hxw : ∀ e ∈ xs, e.container.WellFormed)
    (hyw : ∀ e ∈ ys, e.container.WellFormed) :
    ((roaringAndList xs ys).map ContainerEntry.key).Pairwise (· < ·) ∧
      (∀ e ∈ roaringAndList xs ys, e.container.WellFormed) ∧
      (∀ x : Fin (2 ^ 32),
        (∃ e ∈ roaringAndList xs ys, high16 x = e.key ∧ low16 x ∈ e.container.toFinset) ↔
          (∃ e ∈ xs, high16 x = e.key ∧ low16 x ∈ e.container.toFinset) ∧
          (∃ e ∈ ys, high16 x = e.key ∧ low16 x ∈ e.container.toFinset)) := by
  cases xs with
  | nil =>
    unfold roaringAndList
    exact ⟨List.Pairwise.nil, fun _ h ↦ absurd h List.not_mem_nil, fun _ ↦ by simp⟩
  | cons a xs =>
    cases ys with
    | nil =>
      unfold roaringAndList
      exact ⟨List.Pairwise.nil, fun _ h ↦ absurd h List.not_mem_nil, fun _ ↦ by simp⟩
    | cons b ys =>
      have hxk' := List.pairwise_cons.mp (by simpa only [List.map_cons] using hxk)
      have hyk' := List.pairwise_cons.mp (by simpa only [List.map_cons] using hyk)
      have ha_wf := hxw a (List.mem_cons_self ..)
      have hb_wf := hyw b (List.mem_cons_self ..)
      have hxs_wf : ∀ e ∈ xs, e.container.WellFormed :=
        fun e he ↦ hxw e (List.mem_cons_of_mem _ he)
      have hys_wf : ∀ e ∈ ys, e.container.WellFormed :=
        fun e he ↦ hyw e (List.mem_cons_of_mem _ he)
      unfold roaringAndList
      split_ifs with hlt hgt
      · have hrec := roaringAndList_spec hxk'.2 hyk hxs_wf hyw
        refine ⟨hrec.1, hrec.2.1, fun x ↦ ?_⟩
        rw [hrec.2.2 x]
        constructor
        · rintro ⟨⟨e, he, hhi, hlo⟩, h2⟩
          exact ⟨⟨e, List.mem_cons_of_mem _ he, hhi, hlo⟩, h2⟩
        · rintro ⟨⟨e, he, hhi, hlo⟩, ⟨e', he', hhi', hlo'⟩⟩
          rcases List.mem_cons.mp he with heq | he
          · rw [heq] at hhi
            exfalso
            have hklt : a.key < e'.key := by
              rcases List.mem_cons.mp he' with heq' | he'
              · rw [heq']; exact hlt
              · exact lt_trans hlt (hyk'.1 e'.key (List.mem_map_of_mem he'))
            exact ne_of_lt hklt (hhi.symm.trans hhi')
          · exact ⟨⟨e, he, hhi, hlo⟩, ⟨e', he', hhi', hlo'⟩⟩
      · have hrec := roaringAndList_spec hxk hyk'.2 hxw hys_wf
        refine ⟨hrec.1, hrec.2.1, fun x ↦ ?_⟩
        rw [hrec.2.2 x]
        constructor
        · rintro ⟨h1, ⟨e, he, hhi, hlo⟩⟩
          exact ⟨h1, ⟨e, List.mem_cons_of_mem _ he, hhi, hlo⟩⟩
        · rintro ⟨⟨e, he, hhi, hlo⟩, ⟨e', he', hhi', hlo'⟩⟩
          rcases List.mem_cons.mp he' with heq' | he'
          · rw [heq'] at hhi'
            exfalso
            have hklt : b.key < e.key := by
              rcases List.mem_cons.mp he with heq | he
              · rw [heq]; exact hgt
              · exact lt_trans hgt (hxk'.1 e.key (List.mem_map_of_mem he))
            exact ne_of_lt hklt (hhi'.symm.trans hhi)
          · exact ⟨⟨e, he, hhi, hlo⟩, ⟨e', he', hhi', hlo'⟩⟩
      · have hkeq : a.key = b.key := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        have hrec := roaringAndList_spec hxk'.2 hyk'.2 hxs_wf hys_wf
        have hcspec := containerAnd_spec ha_wf hb_wf
        cases hc : containerAnd a.container b.container with
        | none =>
          rw [hc] at hcspec
          refine ⟨hrec.1, hrec.2.1, fun x ↦ ?_⟩
          rw [hrec.2.2 x]
          constructor
          · rintro ⟨⟨e, he, hhi, hlo⟩, ⟨e', he', hhi', hlo'⟩⟩
            exact ⟨⟨e, List.mem_cons_of_mem _ he, hhi, hlo⟩,
              ⟨e', List.mem_cons_of_mem _ he', hhi', hlo'⟩⟩
          · rintro ⟨⟨e, he, hhi, hlo⟩, ⟨e', he', hhi', hlo'⟩⟩
            rcases List.mem_cons.mp he with heq | he <;>
            rcases List.mem_cons.mp he' with heq' | he'
            · rw [heq] at hlo; rw [heq'] at hlo'
              have hm : low16 x ∈ a.container.toFinset ∩ b.container.toFinset :=
                Finset.mem_inter.mpr ⟨hlo, hlo'⟩
              rw [hcspec] at hm
              exact absurd hm (Finset.notMem_empty _)
            · rw [heq] at hhi
              exfalso
              have hklt : b.key < e'.key := hyk'.1 e'.key (List.mem_map_of_mem he')
              exact ne_of_lt hklt (hkeq.symm.trans (hhi.symm.trans hhi'))
            · rw [heq'] at hhi'
              exfalso
              have hklt : a.key < e.key := hxk'.1 e.key (List.mem_map_of_mem he)
              exact ne_of_lt hklt (hkeq.trans (hhi'.symm.trans hhi))
            · exact ⟨⟨e, he, hhi, hlo⟩, ⟨e', he', hhi', hlo'⟩⟩
        | some c =>
          rw [hc] at hcspec
          refine ⟨?_, ?_, fun x ↦ ?_⟩
          · rw [List.map_cons, List.pairwise_cons]
            refine ⟨fun k hk ↦ ?_, hrec.1⟩
            exact hxk'.1 k (mem_map_key_roaringAndList_imp xs ys k hk).1
          · intro e he
            rcases List.mem_cons.mp he with rfl | he
            · exact hcspec.1
            · exact hrec.2.1 e he
          · have hmem := hrec.2.2 x
            constructor
            · rintro ⟨e, he, hhi, hlo⟩
              rcases List.mem_cons.mp he with heq | he
              · rw [heq] at hhi hlo
                rw [hcspec.2, Finset.mem_inter] at hlo
                exact ⟨⟨a, List.mem_cons_self .., hhi, hlo.1⟩,
                  ⟨b, List.mem_cons_self .., hhi.trans hkeq, hlo.2⟩⟩
              · rcases hmem.mp ⟨e, he, hhi, hlo⟩ with
                  ⟨⟨e₁, he₁, h1, h2⟩, ⟨e₂, he₂, h3, h4⟩⟩
                exact ⟨⟨e₁, List.mem_cons_of_mem _ he₁, h1, h2⟩,
                  ⟨e₂, List.mem_cons_of_mem _ he₂, h3, h4⟩⟩
            · rintro ⟨⟨e, he, hhi, hlo⟩, ⟨e', he', hhi', hlo'⟩⟩
              rcases List.mem_cons.mp he with heq | he <;>
              rcases List.mem_cons.mp he' with heq' | he'
              · rw [heq] at hhi hlo; rw [heq'] at hlo'
                refine ⟨⟨a.key, c⟩, List.mem_cons_self .., hhi, ?_⟩
                rw [hcspec.2]
                exact Finset.mem_inter.mpr ⟨hlo, hlo'⟩
              · rw [heq] at hhi
                exfalso
                have hklt : b.key < e'.key := hyk'.1 e'.key (List.mem_map_of_mem he')
                exact ne_of_lt hklt (hkeq.symm.trans (hhi.symm.trans hhi'))
              · rw [heq'] at hhi'
                exfalso
                have hklt : a.key < e.key := hxk'.1 e.key (List.mem_map_of_mem he)
                exact ne_of_lt hklt (hkeq.trans (hhi'.symm.trans hhi))
              · rcases hmem.mpr ⟨⟨e, he, hhi, hlo⟩, ⟨e', he', hhi', hlo'⟩⟩ with
                  ⟨e₀, he₀, h1, h2⟩
                exact ⟨e₀, List.mem_cons_of_mem _ he₀, h1, h2⟩
termination_by xs.length + ys.length

/-- Section 4 Roaring Intersection Invariant Preservation (`main.tex:321`). -/
theorem roaringAnd_wellFormed {A B : RoaringBitmap} (hA : A.WellFormed) (hB : B.WellFormed) :
    (roaringAnd A B).WellFormed := by
  rw [RoaringBitmap.wellFormed_iff] at hA hB ⊢
  have hspec := roaringAndList_spec hA.1 hB.1 hA.2 hB.2
  exact ⟨hspec.1, hspec.2.1⟩

/-- Section 4 Roaring Intersection Semantics (`main.tex:321`):
`(roaringAnd A B).toFinset = A.toFinset ∩ B.toFinset`. -/
theorem toFinset_roaringAnd {A B : RoaringBitmap} (hA : A.WellFormed) (hB : B.WellFormed) :
    (roaringAnd A B).toFinset = A.toFinset ∩ B.toFinset := by
  rw [RoaringBitmap.wellFormed_iff] at hA hB
  have hspec := roaringAndList_spec hA.1 hB.1 hA.2 hB.2
  ext x
  rw [Finset.mem_inter, RoaringBitmap.mem_toFinset_iff, RoaringBitmap.mem_toFinset_iff,
    RoaringBitmap.mem_toFinset_iff]
  exact hspec.2.2 x

/-! ### In-Place Container Operation Equivalences (`main.tex:434-441`) -/

/-- In-place Bitmap OR Bitmap (`main.tex:436`): overwrite each of the 1024 words of `A` with
`A_i ||| B_i` and recompute the cardinality counter. -/
def bitmapOrInPlace (A B : BitmapContainer) : BitmapContainer :=
  let words' := (List.finRange 1024).foldl
    (fun w i ↦ Function.update w i (w i ||| B.words i)) A.words
  { words := words'
    card := ∑ i : Fin 1024, bitCount (words' i) }

/-- In-place Bitmap AND Bitmap (`main.tex:437`): when the intersection cardinality exceeds 4096,
overwrite each of the 1024 words of `A` with `A_i &&& B_i` and update `card`. -/
def bitmapAndInPlace (A B : BitmapContainer) : BitmapContainer :=
  let words' := (List.finRange 1024).foldl
    (fun w i ↦ Function.update w i (w i &&& B.words i)) A.words
  { words := words'
    card := ∑ i : Fin 1024, bitCount (words' i) }

/-- In-place Bitmap OR Array (`main.tex:439`): iterate over `a`, setting each bit in `b` and
incrementing `card` whenever the modified 64-bit word changes. -/
def bitmapArrayOrInPlace (b : BitmapContainer) (a : ArrayContainer) : BitmapContainer :=
  a.elems.toList.foldl BitmapContainer.setBit b

private theorem foldl_update_word_apply {α : Type*} [DecidableEq α]
    (op : BitVec 64 → BitVec 64 → BitVec 64)
    (l : List α) (hnd : l.Nodup) (init rhs : α → BitVec 64) (j : α) :
    (l.foldl (fun w i ↦ Function.update w i (op (w i) (rhs i))) init) j =
      if j ∈ l then op (init j) (rhs j) else init j := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    rw [List.foldl_cons, ih hnd.2]
    by_cases hjtl : j ∈ tl
    · have hne : j ≠ a := fun h ↦ hnd.1 (h ▸ hjtl)
      simp [hjtl, Function.update_of_ne hne]
    · by_cases hja : j = a
      · subst hja
        simp [hjtl]
      · simp [hjtl, hja]

/-- Functional Equivalence of In-Place Bitmap OR Bitmap (`main.tex:436`). -/
theorem bitmapOrInPlace_eq_bitmapOr (A B : BitmapContainer) :
    bitmapOrInPlace A B = bitmapOr A B := by
  have hwords :
      (List.finRange 1024).foldl
        (fun w i ↦ Function.update w i (w i ||| B.words i)) A.words =
      fun i ↦ A.words i ||| B.words i := by
    funext j
    rw [foldl_update_word_apply (· ||| ·) (List.finRange 1024) (List.nodup_finRange 1024)]
    simp
  have hbm_words : (bitmapOrInPlace A B).words = (bitmapOr A B).words := by
    funext i
    rw [bitmapOr_words]
    unfold bitmapOrInPlace
    dsimp only
    rw [hwords]
  apply BitmapContainer.ext hbm_words
  have hcc : (bitmapOrInPlace A B).CardConsistent := by
    rw [BitmapContainer.cardConsistent_iff, BitmapContainer.trueCard_eq_sum]
    dsimp only [bitmapOrInPlace]
  rw [BitmapContainer.cardConsistent_iff.mp hcc,
    BitmapContainer.cardConsistent_iff.mp (bitmapOr_cardConsistent A B),
    BitmapContainer.trueCard_eq_sum, BitmapContainer.trueCard_eq_sum, hbm_words]

/-- Functional Equivalence of In-Place Bitmap AND Bitmap when `|A ∩ B| > 4096`
(`main.tex:437`). -/
theorem bitmapAndInPlace_eq_bitmapAnd_of_gt {A B : BitmapContainer}
    (hgt : roaringThreshold < (A.toFinset ∩ B.toFinset).card) :
    Container.bitmap (bitmapAndInPlace A B) = bitmapAnd A B := by
  rw [bitmapAnd_of_card_gt hgt]
  apply congrArg Container.bitmap
  have hwords :
      (List.finRange 1024).foldl
        (fun w i ↦ Function.update w i (w i &&& B.words i)) A.words =
      fun i ↦ A.words i &&& B.words i := by
    funext j
    rw [foldl_update_word_apply (· &&& ·) (List.finRange 1024) (List.nodup_finRange 1024)]
    simp
  have hbm_words : (bitmapAndInPlace A B).words = (rawBitmapAnd A B).words := by
    funext i
    rw [rawBitmapAnd_words]
    unfold bitmapAndInPlace
    dsimp only
    rw [hwords]
  apply BitmapContainer.ext hbm_words
  have hcc : (bitmapAndInPlace A B).CardConsistent := by
    rw [BitmapContainer.cardConsistent_iff, BitmapContainer.trueCard_eq_sum]
    dsimp only [bitmapAndInPlace]
  rw [BitmapContainer.cardConsistent_iff.mp hcc, BitmapContainer.trueCard_eq_sum,
    rawBitmapAnd_card_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hbm_words, rawBitmapAnd_words]

/-- Functional Equivalence of In-Place Bitmap OR Array (`main.tex:439`). -/
theorem bitmapArrayOrInPlace_eq_bitmapArrayOr (b : BitmapContainer) (a : ArrayContainer) :
    bitmapArrayOrInPlace b a = bitmapArrayOr b a := by
  rw [bitmapArrayOr_eq_foldl]
  rfl

end Papers.arxiv_1402_6407
