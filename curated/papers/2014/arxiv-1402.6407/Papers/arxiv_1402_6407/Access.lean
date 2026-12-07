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

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_1402_6407.BinarySearch
public import Papers.arxiv_1402_6407.BitExtract
public import Papers.arxiv_1402_6407.Defs

import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith

/-!
# Access Operations, Rank, and Select (`arXiv:1402.6407`, Sections 2–3)

This module formalizes the Roaring bitmap access operations (`contains`, `insert`, `remove`)
including automatic array/bitmap container conversions at the 4096 threshold
(`main.tex:307-316`), together with container-accelerated `rank` and `select` queries
(`main.tex:297`), all proved unconditionally under standard Lean axioms.

## Main definitions

* `Papers.arxiv_1402_6407.RoaringBitmap.contains`, `insert`, `remove`: membership, insertion,
  and deletion operations preserving the Roaring invariants (`main.tex:310-315`).
* `Papers.arxiv_1402_6407.RoaringBitmap.rank`, `select`: rank (`|[0, x] ∩ S|`) and select
  (`i`-th smallest element) queries accelerated by cached container cardinalities (`main.tex:297`).

## Main results

* `Papers.arxiv_1402_6407.RoaringBitmap.contains_iff_mem`: membership correctness.
* `Papers.arxiv_1402_6407.RoaringBitmap.insert_wellFormed`, `toFinset_insert`,
  `remove_wellFormed`, `toFinset_remove`: invariant and set-semantics preservation of insertion
  and deletion across array/bitmap threshold conversions.
* `Papers.arxiv_1402_6407.RoaringBitmap.rank_eq_card_filter`, `select_eq_sort_getElem?`:
  exact correctness of rank and select queries.
-/

public section

namespace Papers.arxiv_1402_6407

open Cslib

private theorem finset_sort_pairwise_lt {α : Type*} [LinearOrder α] (s : Finset α) :
    (s.sort (· ≤ ·)).Pairwise (· < ·) := by
  have hle : (s.sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort s (· ≤ ·)
  have hnd : (s.sort (· ≤ ·)).Nodup := Finset.sort_nodup s (· ≤ ·)
  exact (hle.and hnd).imp fun h ↦ lt_of_le_of_ne h.1 h.2

/-! ### Container-Level Access, Rank, and Select -/

namespace ArrayContainer

/-- Check membership in a sorted array container using binary search (`main.tex:311`). -/
def contains (a : ArrayContainer) (v : Fin (2 ^ 16)) : Bool :=
  (binarySearch a.elems id v).isSome

/-- Insert `v` into an array container maintaining strict sortedness (`main.tex:313`). -/
def insertSorted (a : ArrayContainer) (v : Fin (2 ^ 16)) : ArrayContainer :=
  ⟨upsertSorted a.elems id v⟩

/-- Remove `v` from an array container maintaining strict sortedness (`main.tex:313`). -/
def removeSorted (a : ArrayContainer) (v : Fin (2 ^ 16)) : ArrayContainer :=
  ⟨eraseSorted a.elems id v⟩

/-- Rank query on a sorted array container: count of elements `≤ v` (`main.tex:297`). -/
def rank (a : ArrayContainer) (v : Fin (2 ^ 16)) : ℕ :=
  let idx := lowerBound a.elems id v
  if h : idx < a.elems.size then
    if a.elems[idx]'h = v then idx + 1 else idx
  else idx

/-- Select query on an array container: 0-indexed `i`-th smallest element (`main.tex:297`). -/
def select (a : ArrayContainer) (i : ℕ) : Option (Fin (2 ^ 16)) :=
  a.elems[i]?

/-- Binary-search membership correctness for sorted array containers (`main.tex:311`). -/
theorem contains_iff_mem {a : ArrayContainer} (hs : a.Sorted) (v : Fin (2 ^ 16)) :
    a.contains v = true ↔ v ∈ a.toFinset := by
  have hs' : (a.elems.toList.map id).Pairwise (· < ·) := by
    simpa [List.map_id] using (ArrayContainer.sorted_iff.mp hs)
  unfold contains
  rw [Option.isSome_iff_exists, ArrayContainer.mem_toFinset_iff]
  constructor
  · rintro ⟨e, he⟩
    have h := (binarySearch_eq_some_iff hs' v e).mp he
    rw [id_eq] at h
    exact h.2 ▸ h.1
  · intro hv
    exact ⟨v, (binarySearch_eq_some_iff hs' v v).mpr ⟨hv, rfl⟩⟩

/-- `insertSorted` preserves strict sortedness. -/
theorem insertSorted_sorted {a : ArrayContainer} (hs : a.Sorted) (v : Fin (2 ^ 16)) :
    (a.insertSorted v).Sorted := by
  rw [ArrayContainer.sorted_iff] at hs ⊢
  have hs' : (a.elems.toList.map id).Pairwise (· < ·) := by simpa using hs
  simpa [insertSorted] using upsertSorted_pairwise hs' v

/-- `insertSorted` inserts `v` into the represented set. -/
theorem toFinset_insertSorted {a : ArrayContainer} (hs : a.Sorted) (v : Fin (2 ^ 16)) :
    (a.insertSorted v).toFinset = insert v a.toFinset := by
  have hs' : (a.elems.toList.map id).Pairwise (· < ·) := by
    simpa using (ArrayContainer.sorted_iff.mp hs)
  ext u
  rw [ArrayContainer.mem_toFinset_iff, Finset.mem_insert, ArrayContainer.mem_toFinset_iff]
  have hm := mem_upsertSorted_iff hs' v u
  simp only [id_eq] at hm
  unfold insertSorted
  dsimp only
  rw [hm]
  by_cases huv : u = v
  · simp [huv]
  · simp [huv]

/-- `removeSorted` preserves strict sortedness. -/
theorem removeSorted_sorted {a : ArrayContainer} (hs : a.Sorted) (v : Fin (2 ^ 16)) :
    (a.removeSorted v).Sorted := by
  rw [ArrayContainer.sorted_iff] at hs ⊢
  have hs' : (a.elems.toList.map id).Pairwise (· < ·) := by simpa using hs
  simpa [removeSorted] using eraseSorted_pairwise hs' v

/-- `removeSorted` erases `v` from the represented set. -/
theorem toFinset_removeSorted {a : ArrayContainer} (hs : a.Sorted) (v : Fin (2 ^ 16)) :
    (a.removeSorted v).toFinset = a.toFinset.erase v := by
  have hs' : (a.elems.toList.map id).Pairwise (· < ·) := by
    simpa using (ArrayContainer.sorted_iff.mp hs)
  ext u
  rw [ArrayContainer.mem_toFinset_iff, Finset.mem_erase, ArrayContainer.mem_toFinset_iff]
  have hm := mem_eraseSorted_iff hs' v u
  simp only [id_eq] at hm
  unfold removeSorted
  dsimp only
  rw [hm]
  exact and_comm

/-- Exact rank correctness on sorted array containers (`main.tex:297`). -/
theorem rank_eq_card_filter {a : ArrayContainer} (hs : a.Sorted) (v : Fin (2 ^ 16)) :
    a.rank v = (a.toFinset.filter (· ≤ v)).card := by
  have hs' : (a.elems.toList.map id).Pairwise (· < ·) := by
    simpa using (ArrayContainer.sorted_iff.mp hs)
  have hspec := lowerBound_spec hs' v
  unfold rank
  dsimp only at hspec ⊢
  set idx := lowerBound a.elems id v
  have hbij : ∀ (k : ℕ), k ≤ a.elems.size →
      (∀ j (hj : j < a.elems.size), j < k → a.elems[j]'hj ≤ v) →
      (∀ j (hj : j < a.elems.size), k ≤ j → v < a.elems[j]'hj) →
      k = (a.toFinset.filter (· ≤ v)).card := by
    intro k hk hle hgt
    rw [← Finset.card_range k]
    refine Finset.card_bij (fun j hj ↦ a.elems[j]'(lt_of_lt_of_le (Finset.mem_range.mp hj) hk))
      ?_ ?_ ?_
    · intro j hj
      have hj' : j < a.elems.size := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
      rw [Finset.mem_filter, ArrayContainer.mem_toFinset_iff]
      exact ⟨Array.getElem_mem_toList hj', hle j hj' (Finset.mem_range.mp hj)⟩
    · intro i hi j hj heq
      have hi' : i < a.elems.size := lt_of_lt_of_le (Finset.mem_range.mp hi) hk
      have hj' : j < a.elems.size := lt_of_lt_of_le (Finset.mem_range.mp hj) hk
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · exact ne_of_lt (key_lt_of_index_lt hs' hi' hj' hlt) heq
      · exact ne_of_gt (key_lt_of_index_lt hs' hj' hi' hlt) heq
    · intro u hu
      rw [Finset.mem_filter, ArrayContainer.mem_toFinset_iff, List.mem_iff_getElem] at hu
      rcases hu with ⟨⟨j, hj, rfl⟩, hule⟩
      have hj' : j < a.elems.size := by simpa using hj
      have hjk : j < k := by
        by_contra hge
        push Not at hge
        exact not_lt_of_ge hule (by simpa using hgt j hj' hge)
      exact ⟨j, Finset.mem_range.mpr hjk, by simp⟩
  split_ifs with hlt heq
  · refine hbij (idx + 1) (by omega) ?_ ?_
    · intro j hj hjm
      by_cases hjeq : j = idx
      · subst hjeq; exact le_of_eq heq
      · exact le_of_lt (hspec.2.1 j hj (by omega))
    · intro j hj hge
      have hlt2 := key_lt_of_index_lt hs' hlt hj (by omega)
      simpa [heq] using hlt2
  · refine hbij idx hspec.1 (fun j hj hjlt ↦ le_of_lt (hspec.2.1 j hj hjlt)) ?_
    intro j hj hge
    have hle := hspec.2.2 j hj hge
    rcases lt_or_eq_of_le hle with hlt' | heq'
    · exact hlt'
    · exfalso
      have hne : j ≠ idx := fun h ↦ by subst h; exact heq heq'.symm
      have hlt2 := key_lt_of_index_lt hs' hlt hj (by omega)
      have hle2 := hspec.2.2 idx hlt le_rfl
      rw [id_eq] at hlt2 hle2
      rw [← heq'] at hlt2
      exact not_lt_of_ge hle2 hlt2
  · refine hbij idx hspec.1 (fun j hj hjlt ↦ le_of_lt (hspec.2.1 j hj hjlt)) ?_
    intro j hj hge
    omega

end ArrayContainer

namespace BitmapContainer

/-- Bitmask with bits `0 .. k` set to `1` in a 64-bit word. -/
private def lowMask (k : Fin 64) : BitVec 64 :=
  BitString.equivBitVec (fun i : Fin 64 ↦ decide (i.val ≤ k.val))

private theorem getLsbD_lowMask (k i : Fin 64) :
    (lowMask k).getLsbD i.val = decide (i.val ≤ k.val) := by
  unfold lowMask
  exact BitString.getLsbD_equivBitVec _ i

/-- Words strictly preceding `wordIdx v` in a 1024-word bitmap container. -/
private def prevWords (v : Fin (2 ^ 16)) : Finset (Fin 1024) :=
  Finset.univ.filter fun j : Fin 1024 ↦ j < wordIdx v

/-- Word-accelerated rank query on a bitmap container: sum full-word `bitCount`s before
`wordIdx v` plus masked `bitCount` of `wordIdx v` (`main.tex:297`). -/
def rank (b : BitmapContainer) (v : Fin (2 ^ 16)) : ℕ :=
  (∑ j ∈ prevWords v, bitCount (b.words j)) +
    bitCount (b.words (wordIdx v) &&& lowMask (bitIdx v))

/-- Select query on a bitmap container: 0-indexed `i`-th set bit via Algorithm 2 extraction
(`main.tex:297`). -/
def select (b : BitmapContainer) (i : ℕ) : Option (Fin (2 ^ 16)) :=
  (extractBitmapList b.words)[i]?

/-- Exact rank correctness on bitmap containers (`main.tex:297`). -/
theorem rank_eq_card_filter (b : BitmapContainer) (v : Fin (2 ^ 16)) :
    b.rank v = (b.toFinset.filter (· ≤ v)).card := by
  have hcard :
      (b.toFinset.filter (· ≤ v)).card =
        ∑ u : Fin (2 ^ 16), if b.testBit u = true ∧ u ≤ v then 1 else 0 := by
    rw [Finset.card_filter]
    have hfilt : b.toFinset = Finset.univ.filter fun u : Fin (2 ^ 16) ↦ b.testBit u = true := by
      ext u
      rw [BitmapContainer.mem_toFinset_iff, Finset.mem_filter]
      simp
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases h1 : b.testBit u = true <;> by_cases h2 : u ≤ v <;> simp [h1, h2]
  rw [hcard, ← Equiv.sum_comp wordBitEquiv, Fintype.sum_prod_type]
  have hinner : ∀ j : Fin 1024,
      (∑ k : Fin 64,
        if b.testBit (wordBitEquiv (j, k)) = true ∧ wordBitEquiv (j, k) ≤ v then 1 else 0) =
      if j < wordIdx v then bitCount (b.words j)
      else if j = wordIdx v then bitCount (b.words (wordIdx v) &&& lowMask (bitIdx v))
      else 0 := by
    intro j
    split_ifs with hlt heq
    · rw [bitCount_eq_sum_getLsbD]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hle : wordBitVal j k ≤ v := by
        simp only [Fin.le_def, Fin.lt_def, val_wordBitVal, val_wordIdx] at hlt ⊢; omega
      rw [wordBitEquiv_apply, BitmapContainer.testBit_eq, wordIdx_wordBitVal, bitIdx_wordBitVal]
      simp only [hle, and_true]
      cases (b.words j).getLsbD k.val <;> rfl
    · subst heq
      rw [bitCount_eq_sum_getLsbD]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hle_iff : wordBitVal (wordIdx v) k ≤ v ↔ k.val ≤ (bitIdx v).val := by
        simp only [Fin.le_def, val_wordBitVal, val_wordIdx, val_bitIdx]; omega
      rw [wordBitEquiv_apply, BitmapContainer.testBit_eq, wordIdx_wordBitVal, bitIdx_wordBitVal,
        BitVec.getLsbD_and, getLsbD_lowMask]
      by_cases hk : k.val ≤ (bitIdx v).val
      · have hle : wordBitVal (wordIdx v) k ≤ v := hle_iff.mpr hk
        simp only [hk, hle, decide_true, Bool.and_true, and_true]
        cases (b.words (wordIdx v)).getLsbD k.val <;> rfl
      · have hnle : ¬(wordBitVal (wordIdx v) k ≤ v) := fun h ↦ hk (hle_iff.mp h)
        simp only [hk, hnle, decide_false, Bool.and_false, and_false, ↓reduceIte]
        rfl
    · refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hgt : wordIdx v < j := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
      have hnle : ¬(wordBitVal j k ≤ v) := by
        simp only [Fin.le_def, Fin.lt_def, val_wordBitVal, val_wordIdx] at hgt ⊢; omega
      simp only [wordBitEquiv_apply, hnle, and_false, ↓reduceIte]
  have hsum :
      (∑ j : Fin 1024,
        ∑ k : Fin 64,
          if b.testBit (wordBitEquiv (j, k)) = true ∧ wordBitEquiv (j, k) ≤ v then 1 else 0) =
      ∑ j : Fin 1024,
        ((if j < wordIdx v then bitCount (b.words j) else 0) +
          (if j = wordIdx v then
            bitCount (b.words (wordIdx v) &&& lowMask (bitIdx v)) else 0)) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hinner j]
    by_cases hlt : j < wordIdx v
    · have hne : j ≠ wordIdx v := ne_of_lt hlt
      simp [hlt, hne]
    · by_cases heq : j = wordIdx v <;> simp [hlt, heq]
  rw [hsum, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_ite_eq']
  simp [rank, prevWords]

end BitmapContainer

namespace Container

/-- Membership check inside a single container (`main.tex:311`). -/
def contains : Container → Fin (2 ^ 16) → Bool
  | .array a, v => a.contains v
  | .bitmap b, v => b.testBit v

/-- Insert a 16-bit offset into a container, upgrading an array container to a bitmap container
when its cardinality exceeds 4096 (`main.tex:313-315`). -/
def insert (c : Container) (v : Fin (2 ^ 16)) : Container :=
  match c with
  | .bitmap b => .bitmap (b.setBit v)
  | .array a =>
    let a' := a.insertSorted v
    if roaringThreshold < a'.card then
      .bitmap (arrayToBitmap a')
    else
      .array a'

/-- Remove a 16-bit offset from a container, downgrading a bitmap container to an array container
via Algorithm 2 when its cardinality drops to 4096, and returning `none` if the container becomes
empty (`main.tex:313-315`). -/
def remove (c : Container) (v : Fin (2 ^ 16)) : Option Container :=
  match c with
  | .bitmap b =>
    let b' := b.clearBit v
    if b'.card ≤ roaringThreshold then
      some (.array (bitmapToArray b'))
    else
      some (.bitmap b')
  | .array a =>
    let a' := a.removeSorted v
    if a'.card = 0 then none else some (.array a')

/-- Local rank query on a container (`main.tex:297`). -/
def rank : Container → Fin (2 ^ 16) → ℕ
  | .array a, v => a.rank v
  | .bitmap b, v => b.rank v

/-- Local select query on a container (`main.tex:297`). -/
def select : Container → ℕ → Option (Fin (2 ^ 16))
  | .array a, i => a.select i
  | .bitmap b, i => b.select i

/-- Container membership correctness (`main.tex:311`). -/
theorem contains_iff_mem {c : Container} (h : c.WellFormed) (v : Fin (2 ^ 16)) :
    c.contains v = true ↔ v ∈ c.toFinset := by
  cases c with
  | array a =>
    rw [wellFormed_array_iff, ArrayContainer.wellFormed_iff] at h
    rw [toFinset_array]
    exact a.contains_iff_mem h.1 v
  | bitmap b =>
    rw [toFinset_bitmap]
    exact BitmapContainer.mem_toFinset_iff.symm

/-- Container insertion preserves `WellFormed`. -/
theorem insert_wellFormed {c : Container} (h : c.WellFormed) (v : Fin (2 ^ 16)) :
    (c.insert v).WellFormed := by
  cases c with
  | bitmap b =>
    rw [wellFormed_bitmap_iff, BitmapContainer.wellFormed_iff] at h
    rw [insert, wellFormed_bitmap_iff, BitmapContainer.wellFormed_iff]
    have hcc := BitmapContainer.cardConsistent_setBit h.1 v
    refine ⟨hcc, ?_⟩
    rw [BitmapContainer.card_eq_card_toFinset hcc, BitmapContainer.toFinset_setBit]
    have hle : b.toFinset.card ≤ (Insert.insert v b.toFinset).card :=
      Finset.card_le_card (Finset.subset_insert v _)
    rw [← BitmapContainer.card_eq_card_toFinset h.1] at hle
    exact lt_of_lt_of_le h.2 hle
  | array a =>
    rw [wellFormed_array_iff, ArrayContainer.wellFormed_iff] at h
    unfold insert
    dsimp only
    set a' := a.insertSorted v
    have hs' : a'.Sorted := a.insertSorted_sorted h.1 v
    split_ifs with hgt
    · rw [wellFormed_bitmap_iff]
      apply arrayToBitmap_wellFormed
      rwa [← ArrayContainer.card_eq_card_toFinset hs']
    · rw [wellFormed_array_iff, ArrayContainer.wellFormed_iff]
      have hpos : 0 < a'.elems.size := by
        rw [← ArrayContainer.card_eq_size, ArrayContainer.card_eq_card_toFinset hs',
          ArrayContainer.toFinset_insertSorted h.1 v]
        exact Finset.card_pos.mpr (Finset.insert_nonempty v _)
      have hle : a'.elems.size ≤ roaringThreshold := by
        rw [← ArrayContainer.card_eq_size]
        exact Nat.not_lt.mp hgt
      exact ⟨hs', hpos, hle⟩

/-- Container insertion inserts `v` into `c.toFinset`. -/
theorem toFinset_insert {c : Container} (h : c.WellFormed) (v : Fin (2 ^ 16)) :
    (c.insert v).toFinset = Insert.insert v c.toFinset := by
  cases c with
  | bitmap b =>
    rw [insert, toFinset_bitmap, toFinset_bitmap]
    exact BitmapContainer.toFinset_setBit b v
  | array a =>
    rw [wellFormed_array_iff, ArrayContainer.wellFormed_iff] at h
    rw [toFinset_array]
    unfold insert
    dsimp only
    split_ifs
    · rw [toFinset_bitmap, arrayToBitmap_toFinset, ArrayContainer.toFinset_insertSorted h.1 v]
    · rw [toFinset_array, ArrayContainer.toFinset_insertSorted h.1 v]

/-- Container deletion returns `none` iff removing `v` empties the container, and otherwise
returns a well-formed container representing `c.toFinset.erase v` (`main.tex:313-315`). -/
theorem remove_spec {c : Container} (h : c.WellFormed) (v : Fin (2 ^ 16)) :
    match c.remove v with
    | none => c.toFinset.erase v = ∅
    | some c' => c'.WellFormed ∧ c'.toFinset = c.toFinset.erase v := by
  cases c with
  | bitmap b =>
    rw [wellFormed_bitmap_iff, BitmapContainer.wellFormed_iff] at h
    rw [toFinset_bitmap]
    unfold remove
    dsimp only
    set b' := b.clearBit v
    have hcc : b'.CardConsistent := BitmapContainer.cardConsistent_clearBit h.1 v
    have hfin : b'.toFinset = b.toFinset.erase v := BitmapContainer.toFinset_clearBit b v
    have hcard_ge : roaringThreshold ≤ b'.card := by
      rw [BitmapContainer.card_eq_card_toFinset hcc, hfin]
      have h1 : b.toFinset.card - 1 ≤ (b.toFinset.erase v).card := by
        by_cases hm : v ∈ b.toFinset
        · rw [Finset.card_erase_of_mem hm]
        · rw [Finset.erase_eq_of_notMem hm]; omega
      rw [← BitmapContainer.card_eq_card_toFinset h.1] at h1
      have hgt := h.2
      omega
    split_ifs with hle
    · refine ⟨?_, by rw [toFinset_array, bitmapToArray_toFinset, hfin]⟩
      rw [wellFormed_array_iff]
      apply bitmapToArray_wellFormed
      · rw [← BitmapContainer.cardConsistent_iff.mp hcc]
        rw [roaringThreshold_eq] at hcard_ge; omega
      · rw [← BitmapContainer.cardConsistent_iff.mp hcc]; exact hle
    · refine ⟨?_, by rw [toFinset_bitmap, hfin]⟩
      rw [wellFormed_bitmap_iff, BitmapContainer.wellFormed_iff]
      exact ⟨hcc, Nat.lt_of_not_ge hle⟩
  | array a =>
    rw [wellFormed_array_iff, ArrayContainer.wellFormed_iff] at h
    rw [toFinset_array]
    unfold remove
    dsimp only
    set a' := a.removeSorted v
    have hs' : a'.Sorted := a.removeSorted_sorted h.1 v
    have hfin : a'.toFinset = a.toFinset.erase v := a.toFinset_removeSorted h.1 v
    split_ifs with h0
    · rw [← Finset.card_eq_zero, ← hfin, ← ArrayContainer.card_eq_card_toFinset hs']
      exact h0
    · refine ⟨?_, by rw [toFinset_array, hfin]⟩
      rw [wellFormed_array_iff, ArrayContainer.wellFormed_iff]
      have hpos : 0 < a'.elems.size := by
        rw [← ArrayContainer.card_eq_size]; omega
      have hle : a'.elems.size ≤ roaringThreshold := by
        rw [← ArrayContainer.card_eq_size, ArrayContainer.card_eq_card_toFinset hs', hfin]
        calc (a.toFinset.erase v).card ≤ a.toFinset.card := Finset.card_erase_le
          _ = a.card := (a.card_eq_card_toFinset h.1).symm
          _ = a.elems.size := a.card_eq_size
          _ ≤ roaringThreshold := h.2.2
      exact ⟨hs', hpos, hle⟩

/-- Container rank correctness (`main.tex:297`). -/
theorem rank_eq_card_filter {c : Container} (h : c.WellFormed) (v : Fin (2 ^ 16)) :
    c.rank v = (c.toFinset.filter (· ≤ v)).card := by
  cases c with
  | array a =>
    rw [wellFormed_array_iff, ArrayContainer.wellFormed_iff] at h
    rw [toFinset_array]
    exact a.rank_eq_card_filter h.1 v
  | bitmap b =>
    rw [toFinset_bitmap]
    exact b.rank_eq_card_filter v

/-- Elements of a well-formed container listed in ascending order. -/
def sortedElems : Container → List (Fin (2 ^ 16))
  | .array a => a.elems.toList
  | .bitmap b => extractBitmapList b.words

/-- `sortedElems c` equals `c.toFinset.sort (· ≤ ·)`. -/
theorem sortedElems_eq_sort {c : Container} (h : c.WellFormed) :
    c.sortedElems = c.toFinset.sort (· ≤ ·) := by
  have hpw : c.sortedElems.Pairwise (· < ·) := by
    cases c with
    | array a =>
      rw [wellFormed_array_iff, ArrayContainer.wellFormed_iff] at h
      exact ArrayContainer.sorted_iff.mp h.1
    | bitmap b =>
      exact extractBitmapList_pairwise_lt b.words
  have hmem : ∀ v, v ∈ c.sortedElems ↔ v ∈ c.toFinset.sort (· ≤ ·) := by
    intro v
    rw [Finset.mem_sort]
    cases c with
    | array a =>
      rw [toFinset_array]
      exact ArrayContainer.mem_toFinset_iff.symm
    | bitmap b =>
      rw [toFinset_bitmap, BitmapContainer.mem_toFinset_iff, BitmapContainer.testBit_eq]
      exact mem_extractBitmapList_iff b.words v
  have hpw2 : (c.toFinset.sort (· ≤ ·)).Pairwise (· < ·) := finset_sort_pairwise_lt _
  have hperm : c.sortedElems.Perm (c.toFinset.sort (· ≤ ·)) :=
    (List.perm_ext_iff_of_nodup (hpw.imp fun h ↦ ne_of_lt h)
      (hpw2.imp fun h ↦ ne_of_lt h)).mpr hmem
  exact hperm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ absurd (lt_trans hab hba) (lt_irrefl _))
    hpw hpw2

/-- Container select returns the `i`-th element of `c.toFinset.sort (· ≤ ·)`. -/
theorem select_eq_sort {c : Container} (h : c.WellFormed) (i : ℕ) :
    c.select i = (c.toFinset.sort (· ≤ ·))[i]? := by
  rw [← sortedElems_eq_sort h]
  cases c with
  | array a =>
    simp [select, ArrayContainer.select, sortedElems]
  | bitmap b =>
    rfl

end Container

/-! ### RoaringBitmap Access, Rank, and Select (`main.tex:297,307-316`) -/

namespace RoaringBitmap

/-- Section 3 Membership Query (`main.tex:310-311`): seek the container for `high16 x` via
binary search on the first-level array, then query the container for `low16 x`. -/
def contains (rb : RoaringBitmap) (x : Fin (2 ^ 32)) : Bool :=
  match binarySearch rb.entries ContainerEntry.key (high16 x) with
  | none => false
  | some e => e.container.contains (low16 x)

/-- Section 3 Insertion (`main.tex:313-315`): locate or create the container for `high16 x`,
insert `low16 x`, and upgrade an array container to a bitmap container when cardinality exceeds
4096. -/
def insert (rb : RoaringBitmap) (x : Fin (2 ^ 32)) : RoaringBitmap :=
  let hi := high16 x
  let lo := low16 x
  match binarySearch rb.entries ContainerEntry.key hi with
  | none =>
    let newEntry : ContainerEntry := ⟨hi, .array ⟨#[lo]⟩⟩
    ⟨upsertSorted rb.entries ContainerEntry.key newEntry⟩
  | some e =>
    let updated : ContainerEntry := ⟨hi, e.container.insert lo⟩
    ⟨upsertSorted rb.entries ContainerEntry.key updated⟩

/-- Section 3 Removal (`main.tex:313-315`): locate the container for `high16 x`, remove `low16 x`,
downgrade a bitmap container via Algorithm 2 if cardinality reaches 4096, and remove the entry if
the container becomes empty. -/
def remove (rb : RoaringBitmap) (x : Fin (2 ^ 32)) : RoaringBitmap :=
  let hi := high16 x
  let lo := low16 x
  match binarySearch rb.entries ContainerEntry.key hi with
  | none => rb
  | some e =>
    match e.container.remove lo with
    | none => ⟨eraseSorted rb.entries ContainerEntry.key hi⟩
    | some c' => ⟨upsertSorted rb.entries ContainerEntry.key ⟨hi, c'⟩⟩

/-- Section 2 Rank Query (`main.tex:297`): count set bits in `[0, x]` by summing cached container
cardinalities strictly below `high16 x` and adding local rank in container `high16 x`. -/
def rank (rb : RoaringBitmap) (x : Fin (2 ^ 32)) : ℕ :=
  let hi := high16 x
  let lo := low16 x
  let prefixSum :=
    ((rb.entries.toList.filter fun e ↦ e.key < hi).map fun e ↦ e.container.card).sum
  match binarySearch rb.entries ContainerEntry.key hi with
  | none => prefixSum
  | some e => prefixSum + e.container.rank lo

private def selectAux : List ContainerEntry → ℕ → Option (Fin (2 ^ 32))
  | [], _ => none
  | e :: rest, i =>
    if i < e.container.card then
      (e.container.select i).map (pack32 e.key)
    else
      selectAux rest (i - e.container.card)

/-- Section 2 Select Query (`main.tex:297`): find the 0-indexed `i`-th smallest integer in `rb`
by scanning cached container cardinalities to locate the target container, then selecting
locally. -/
def select (rb : RoaringBitmap) (i : ℕ) : Option (Fin (2 ^ 32)) :=
  selectAux rb.entries.toList i

/-- Section 3 Membership Correctness (`main.tex:310-311`):
`rb.contains x = true ↔ x ∈ rb.toFinset`. -/
theorem contains_iff_mem {rb : RoaringBitmap} (h : rb.WellFormed) (x : Fin (2 ^ 32)) :
    rb.contains x = true ↔ x ∈ rb.toFinset := by
  have hwf := RoaringBitmap.wellFormed_iff.mp h
  unfold contains
  rw [RoaringBitmap.mem_toFinset_iff]
  cases hbs : binarySearch rb.entries ContainerEntry.key (high16 x) with
  | none =>
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro e he hhi
    have hnone := (binarySearch_eq_none_iff hwf.1 (high16 x)).mp hbs e he
    exact absurd hhi.symm hnone
  | some e =>
    have hfound := (binarySearch_eq_some_iff hwf.1 (high16 x) e).mp hbs
    rw [Container.contains_iff_mem (hwf.2 e hfound.1)]
    constructor
    · intro hlo
      exact ⟨e, hfound.1, hfound.2.symm, hlo⟩
    · rintro ⟨e', he', hhi', hlo'⟩
      have heq : e' = e := by
        have h1 := (binarySearch_eq_some_iff hwf.1 (high16 x) e').mpr ⟨he', hhi'.symm⟩
        rw [hbs] at h1
        exact Option.some.inj h1.symm
      exact heq ▸ hlo'

/-- Section 3 Insertion Invariant Preservation (`main.tex:313-315`). -/
theorem insert_wellFormed {rb : RoaringBitmap} (h : rb.WellFormed) (x : Fin (2 ^ 32)) :
    (rb.insert x).WellFormed := by
  have hwf := RoaringBitmap.wellFormed_iff.mp h
  rw [RoaringBitmap.wellFormed_iff]
  unfold insert
  dsimp only
  cases hbs : binarySearch rb.entries ContainerEntry.key (high16 x) with
  | none =>
    dsimp only
    set newEntry : ContainerEntry := ⟨high16 x, .array ⟨#[low16 x]⟩⟩
    refine ⟨upsertSorted_pairwise hwf.1 newEntry, ?_⟩
    intro e he
    rw [mem_upsertSorted_iff hwf.1 newEntry e] at he
    rcases he with rfl | ⟨hm, _⟩
    · rw [Container.wellFormed_array_iff, ArrayContainer.wellFormed_iff,
        ArrayContainer.sorted_iff]
      exact ⟨by simp, by simp, by simp [roaringThreshold_eq]⟩
    · exact hwf.2 e hm
  | some e₀ =>
    dsimp only
    have hfound := (binarySearch_eq_some_iff hwf.1 (high16 x) e₀).mp hbs
    set updated : ContainerEntry := ⟨high16 x, e₀.container.insert (low16 x)⟩
    refine ⟨upsertSorted_pairwise hwf.1 updated, ?_⟩
    intro e he
    rw [mem_upsertSorted_iff hwf.1 updated e] at he
    rcases he with rfl | ⟨hm, _⟩
    · exact Container.insert_wellFormed (hwf.2 e₀ hfound.1) (low16 x)
    · exact hwf.2 e hm

/-- Section 3 Insertion Semantics (`main.tex:313-315`):
`(rb.insert x).toFinset = insert x rb.toFinset`. -/
theorem toFinset_insert {rb : RoaringBitmap} (h : rb.WellFormed) (x : Fin (2 ^ 32)) :
    (rb.insert x).toFinset = Insert.insert x rb.toFinset := by
  have hwf := RoaringBitmap.wellFormed_iff.mp h
  ext y
  rw [Finset.mem_insert, RoaringBitmap.mem_toFinset_iff, RoaringBitmap.mem_toFinset_iff]
  unfold insert
  dsimp only
  cases hbs : binarySearch rb.entries ContainerEntry.key (high16 x) with
  | none =>
    dsimp only
    have hnone := (binarySearch_eq_none_iff hwf.1 (high16 x)).mp hbs
    set newEntry : ContainerEntry := ⟨high16 x, .array ⟨#[low16 x]⟩⟩
    constructor
    · rintro ⟨e, he, hhi, hlo⟩
      rw [mem_upsertSorted_iff hwf.1 newEntry e] at he
      rcases he with rfl | ⟨hm, _⟩
      · left
        have hlo' : low16 y = low16 x := by
          rw [Container.toFinset_array, ArrayContainer.mem_toFinset_iff] at hlo
          simpa using hlo
        rw [← pack32_high16_low16 y, ← pack32_high16_low16 x, hhi, hlo']
      · exact Or.inr ⟨e, hm, hhi, hlo⟩
    · rintro (rfl | ⟨e, hm, hhi, hlo⟩)
      · refine ⟨newEntry, (mem_upsertSorted_iff hwf.1 newEntry newEntry).mpr (Or.inl rfl), rfl, ?_⟩
        rw [Container.toFinset_array, ArrayContainer.mem_toFinset_iff]
        simp
      · refine ⟨e, (mem_upsertSorted_iff hwf.1 newEntry e).mpr (Or.inr ⟨hm, hnone e hm⟩), hhi, hlo⟩
  | some e₀ =>
    dsimp only
    have hfound := (binarySearch_eq_some_iff hwf.1 (high16 x) e₀).mp hbs
    set updated : ContainerEntry := ⟨high16 x, e₀.container.insert (low16 x)⟩
    constructor
    · rintro ⟨e, he, hhi, hlo⟩
      rw [mem_upsertSorted_iff hwf.1 updated e] at he
      rcases he with rfl | ⟨hm, _⟩
      · rw [Container.toFinset_insert (hwf.2 e₀ hfound.1), Finset.mem_insert] at hlo
        rcases hlo with hloeq | hlomem
        · left
          rw [← pack32_high16_low16 y, ← pack32_high16_low16 x, hhi, hloeq]
        · right
          exact ⟨e₀, hfound.1, hhi.trans hfound.2.symm, hlomem⟩
      · exact Or.inr ⟨e, hm, hhi, hlo⟩
    · rintro (rfl | ⟨e, hm, hhi, hlo⟩)
      · refine ⟨updated, (mem_upsertSorted_iff hwf.1 updated updated).mpr (Or.inl rfl), rfl, ?_⟩
        rw [Container.toFinset_insert (hwf.2 e₀ hfound.1)]
        exact Finset.mem_insert_self _ _
      · by_cases hkey : e.key = high16 x
        · have heq : e = e₀ := by
            have h1 := (binarySearch_eq_some_iff hwf.1 (high16 x) e).mpr ⟨hm, hkey⟩
            rw [hbs] at h1
            exact Option.some.inj h1.symm
          subst heq
          refine ⟨updated, (mem_upsertSorted_iff hwf.1 updated updated).mpr (Or.inl rfl),
            hhi.trans hfound.2, ?_⟩
          rw [Container.toFinset_insert (hwf.2 e hfound.1)]
          exact Finset.mem_insert_of_mem hlo
        · exact ⟨e, (mem_upsertSorted_iff hwf.1 updated e).mpr (Or.inr ⟨hm, hkey⟩), hhi, hlo⟩

/-- Section 3 Removal Invariant Preservation (`main.tex:313-315`). -/
theorem remove_wellFormed {rb : RoaringBitmap} (h : rb.WellFormed) (x : Fin (2 ^ 32)) :
    (rb.remove x).WellFormed := by
  have hwf := RoaringBitmap.wellFormed_iff.mp h
  unfold remove
  dsimp only
  cases hbs : binarySearch rb.entries ContainerEntry.key (high16 x) with
  | none => exact h
  | some e₀ =>
    dsimp only
    have hfound := (binarySearch_eq_some_iff hwf.1 (high16 x) e₀).mp hbs
    have hspec := Container.remove_spec (hwf.2 e₀ hfound.1) (low16 x)
    cases hrem : e₀.container.remove (low16 x) with
    | none =>
      dsimp only
      rw [RoaringBitmap.wellFormed_iff]
      refine ⟨eraseSorted_pairwise hwf.1 (high16 x), ?_⟩
      intro e he
      rw [mem_eraseSorted_iff hwf.1 (high16 x) e] at he
      exact hwf.2 e he.1
    | some c' =>
      dsimp only
      rw [hrem] at hspec
      rw [RoaringBitmap.wellFormed_iff]
      set updated : ContainerEntry := ⟨high16 x, c'⟩
      refine ⟨upsertSorted_pairwise hwf.1 updated, ?_⟩
      intro e he
      rw [mem_upsertSorted_iff hwf.1 updated e] at he
      rcases he with rfl | ⟨hm, _⟩
      · exact hspec.1
      · exact hwf.2 e hm

/-- Section 3 Removal Semantics (`main.tex:313-315`):
`(rb.remove x).toFinset = rb.toFinset.erase x`. -/
theorem toFinset_remove {rb : RoaringBitmap} (h : rb.WellFormed) (x : Fin (2 ^ 32)) :
    (rb.remove x).toFinset = rb.toFinset.erase x := by
  have hwf := RoaringBitmap.wellFormed_iff.mp h
  ext y
  rw [Finset.mem_erase, RoaringBitmap.mem_toFinset_iff, RoaringBitmap.mem_toFinset_iff]
  unfold remove
  dsimp only
  cases hbs : binarySearch rb.entries ContainerEntry.key (high16 x) with
  | none =>
    dsimp only
    have hnone := (binarySearch_eq_none_iff hwf.1 (high16 x)).mp hbs
    constructor
    · rintro ⟨e, hm, hhi, hlo⟩
      refine ⟨?_, e, hm, hhi, hlo⟩
      intro hyx
      subst hyx
      exact hnone e hm hhi.symm
    · exact And.right
  | some e₀ =>
    dsimp only
    have hfound := (binarySearch_eq_some_iff hwf.1 (high16 x) e₀).mp hbs
    have hspec := Container.remove_spec (hwf.2 e₀ hfound.1) (low16 x)
    cases hrem : e₀.container.remove (low16 x) with
    | none =>
      dsimp only
      rw [hrem] at hspec
      constructor
      · rintro ⟨e, he, hhi, hlo⟩
        rw [mem_eraseSorted_iff hwf.1 (high16 x) e] at he
        refine ⟨?_, e, he.1, hhi, hlo⟩
        intro hyx
        subst hyx
        exact he.2 hhi.symm
      · rintro ⟨hne, e, hm, hhi, hlo⟩
        by_cases hkey : e.key = high16 x
        · have heq : e = e₀ := by
            have h1 := (binarySearch_eq_some_iff hwf.1 (high16 x) e).mpr ⟨hm, hkey⟩
            rw [hbs] at h1
            exact Option.some.inj h1.symm
          subst heq
          have hlo_ne : low16 y ≠ low16 x := by
            intro hloeq
            apply hne
            rw [← pack32_high16_low16 y, ← pack32_high16_low16 x, hhi, hfound.2, hloeq]
          have hmem : low16 y ∈ e.container.toFinset.erase (low16 x) :=
            Finset.mem_erase.mpr ⟨hlo_ne, hlo⟩
          rw [hspec] at hmem
          exact absurd hmem (Finset.notMem_empty _)
        · exact ⟨e, (mem_eraseSorted_iff hwf.1 (high16 x) e).mpr ⟨hm, hkey⟩, hhi, hlo⟩
    | some c' =>
      dsimp only
      rw [hrem] at hspec
      set updated : ContainerEntry := ⟨high16 x, c'⟩
      constructor
      · rintro ⟨e, he, hhi, hlo⟩
        rw [mem_upsertSorted_iff hwf.1 updated e] at he
        rcases he with rfl | ⟨hm, hkey⟩
        · rw [hspec.2, Finset.mem_erase] at hlo
          refine ⟨fun hyx ↦ hlo.1 (congrArg low16 hyx),
            e₀, hfound.1, hhi.trans hfound.2.symm, hlo.2⟩
        · refine ⟨fun hyx ↦ hkey (hhi.symm.trans (congrArg high16 hyx)), e, hm, hhi, hlo⟩
      · rintro ⟨hne, e, hm, hhi, hlo⟩
        by_cases hkey : e.key = high16 x
        · have heq : e = e₀ := by
            have h1 := (binarySearch_eq_some_iff hwf.1 (high16 x) e).mpr ⟨hm, hkey⟩
            rw [hbs] at h1
            exact Option.some.inj h1.symm
          subst heq
          have hlo_ne : low16 y ≠ low16 x := by
            intro hloeq
            apply hne
            rw [← pack32_high16_low16 y, ← pack32_high16_low16 x, hhi, hfound.2, hloeq]
          refine ⟨updated, (mem_upsertSorted_iff hwf.1 updated updated).mpr (Or.inl rfl),
            hhi.trans hfound.2, ?_⟩
          rw [hspec.2]
          exact Finset.mem_erase.mpr ⟨hlo_ne, hlo⟩
        · exact ⟨e, (mem_upsertSorted_iff hwf.1 updated e).mpr (Or.inr ⟨hm, hkey⟩), hhi, hlo⟩

/-- Section 2 Rank Query Correctness (`main.tex:297`):
`rb.rank x = (rb.toFinset.filter (· ≤ x)).card`. -/
theorem rank_eq_card_filter {rb : RoaringBitmap} (h : rb.WellFormed) (x : Fin (2 ^ 32)) :
    rb.rank x = (rb.toFinset.filter (· ≤ x)).card := by
  have hwf := RoaringBitmap.wellFormed_iff.mp h
  have hpart : rb.toFinset.filter (· ≤ x) =
      (rb.toFinset.filter fun y ↦ high16 y < high16 x) ∪
        (rb.toFinset.filter fun y ↦ high16 y = high16 x ∧ low16 y ≤ low16 x) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_union]
    constructor
    · rintro ⟨hy, hle⟩
      have hle' : pack32 (high16 y) (low16 y) ≤ pack32 (high16 x) (low16 x) := by
        simpa only [pack32_high16_low16] using hle
      rw [pack32_le_pack32_iff] at hle'
      rcases hle' with hlt | ⟨heq, hlo⟩
      · exact Or.inl ⟨hy, hlt⟩
      · exact Or.inr ⟨hy, heq, hlo⟩
    · rintro (⟨hy, hlt⟩ | ⟨hy, heq, hlo⟩)
      · refine ⟨hy, ?_⟩
        rw [← pack32_high16_low16 y, ← pack32_high16_low16 x, pack32_le_pack32_iff]
        exact Or.inl hlt
      · refine ⟨hy, ?_⟩
        rw [← pack32_high16_low16 y, ← pack32_high16_low16 x, pack32_le_pack32_iff]
        exact Or.inr ⟨heq, hlo⟩
  have hdisj : Disjoint
      (rb.toFinset.filter fun y ↦ high16 y < high16 x)
      (rb.toFinset.filter fun y ↦ high16 y = high16 x ∧ low16 y ≤ low16 x) := by
    rw [Finset.disjoint_left]
    intro y hy1 hy2
    simp only [Finset.mem_filter] at hy1 hy2
    exact ne_of_lt hy1.2 hy2.2.1
  rw [hpart, Finset.card_union_of_disjoint hdisj]
  let prefixRb : RoaringBitmap := ⟨(rb.entries.toList.filter fun e ↦ e.key < high16 x).toArray⟩
  have hpref_wf : prefixRb.WellFormed := by
    rw [RoaringBitmap.wellFormed_iff]
    have hsub : (rb.entries.toList.filter fun e ↦ e.key < high16 x).Sublist rb.entries.toList :=
      List.filter_sublist
    refine ⟨by simpa [prefixRb] using hwf.1.sublist (hsub.map ContainerEntry.key), ?_⟩
    intro e he
    have he' : e ∈ rb.entries.toList.filter fun e ↦ e.key < high16 x := by
      simpa [prefixRb] using he
    exact hwf.2 e (List.mem_filter.mp he').1
  have hpref_finset : prefixRb.toFinset = rb.toFinset.filter fun y ↦ high16 y < high16 x := by
    ext y
    rw [Finset.mem_filter, RoaringBitmap.mem_toFinset_iff, RoaringBitmap.mem_toFinset_iff]
    constructor
    · rintro ⟨e, he, hhi, hlo⟩
      have he' : e ∈ rb.entries.toList ∧ e.key < high16 x := by
        simpa [prefixRb] using he
      exact ⟨⟨e, he'.1, hhi, hlo⟩, hhi.symm ▸ he'.2⟩
    · rintro ⟨⟨e, he, hhi, hlo⟩, hlt⟩
      have hlt' : e.key < high16 x := hhi ▸ hlt
      exact ⟨e, by simp [prefixRb, he, hlt'], hhi, hlo⟩
  have hpref_card :
      ((rb.entries.toList.filter fun e ↦ e.key < high16 x).map fun e ↦ e.container.card).sum =
        (rb.toFinset.filter fun y ↦ high16 y < high16 x).card := by
    rw [← hpref_finset, ← RoaringBitmap.card_eq_card_toFinset hpref_wf, RoaringBitmap.card_eq_sum]
  unfold rank
  dsimp only
  rw [hpref_card]
  cases hbs : binarySearch rb.entries ContainerEntry.key (high16 x) with
  | none =>
    dsimp only
    have hnone := (binarySearch_eq_none_iff hwf.1 (high16 x)).mp hbs
    have hempty : (rb.toFinset.filter fun y ↦ high16 y = high16 x ∧ low16 y ≤ low16 x) = ∅ := by
      ext y
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hy hhi _
      rw [RoaringBitmap.mem_toFinset_iff] at hy
      rcases hy with ⟨e, he, hhi', _⟩
      exact hnone e he (hhi'.symm.trans hhi)
    rw [hempty, Finset.card_empty, add_zero]
  | some e =>
    dsimp only
    have hfound := (binarySearch_eq_some_iff hwf.1 (high16 x) e).mp hbs
    congr 1
    rw [Container.rank_eq_card_filter (hwf.2 e hfound.1)]
    have himg :
        (rb.toFinset.filter fun y ↦ high16 y = high16 x ∧ low16 y ≤ low16 x) =
          (e.container.toFinset.filter (· ≤ low16 x)).image (pack32 (high16 x)) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_image, RoaringBitmap.mem_toFinset_iff]
      constructor
      · rintro ⟨⟨e', he', hhi', hlo'⟩, hhi, hle⟩
        have heq : e' = e := by
          have h1 := (binarySearch_eq_some_iff hwf.1 (high16 x) e').mpr ⟨he', hhi'.symm.trans hhi⟩
          rw [hbs] at h1
          exact Option.some.inj h1.symm
        subst heq
        exact ⟨low16 y, ⟨hlo', hle⟩, by rw [← hhi, pack32_high16_low16]⟩
      · rintro ⟨lo, ⟨hlo, hle⟩, rfl⟩
        exact ⟨⟨e, hfound.1, (high16_pack32 _ _).trans hfound.2.symm,
          by simpa only [low16_pack32] using hlo⟩,
          high16_pack32 _ _, by simpa only [low16_pack32] using hle⟩
    rw [himg, Finset.card_image_of_injective _ (pack32_injective (high16 x))]

private def sortedElemsAux (l : List ContainerEntry) : List (Fin (2 ^ 32)) :=
  l.flatMap fun e ↦ e.container.sortedElems.map (pack32 e.key)

private theorem sortedElemsAux_pairwise_lt {l : List ContainerEntry}
    (hkeys : (l.map ContainerEntry.key).Pairwise (· < ·))
    (hwf : ∀ e ∈ l, e.container.WellFormed) :
    (sortedElemsAux l).Pairwise (· < ·) := by
  unfold sortedElemsAux
  rw [List.pairwise_flatMap]
  refine ⟨?_, ?_⟩
  · intro e he
    have hsorted : e.container.sortedElems.Pairwise (· < ·) := by
      rw [Container.sortedElems_eq_sort (hwf e he)]
      exact finset_sort_pairwise_lt _
    exact hsorted.map (pack32 e.key) fun _ _ hlt ↦ pack32_strictMono e.key hlt
  · rw [List.pairwise_map] at hkeys
    refine hkeys.imp ?_
    intro e₁ e₂ hlt x hx y hy
    rw [List.mem_map] at hx hy
    rcases hx with ⟨lo₁, _, rfl⟩
    rcases hy with ⟨lo₂, _, rfl⟩
    rw [pack32_lt_pack32_iff]
    exact Or.inl hlt

private theorem selectAux_eq_getElem? (l : List ContainerEntry)
    (hwf : ∀ e ∈ l, e.container.WellFormed) (i : ℕ) :
    selectAux l i = (sortedElemsAux l)[i]? := by
  induction l generalizing i with
  | nil => simp [selectAux, sortedElemsAux]
  | cons e rest ih =>
    have hwf_e := hwf e (List.mem_cons_self ..)
    have hwf_rest : ∀ e' ∈ rest, e'.container.WellFormed :=
      fun e' he' ↦ hwf e' (List.mem_cons_of_mem _ he')
    have hlen : (e.container.sortedElems.map (pack32 e.key)).length = e.container.card := by
      rw [List.length_map, Container.sortedElems_eq_sort hwf_e, Finset.length_sort,
        ← Container.card_eq_card_toFinset hwf_e]
    unfold selectAux sortedElemsAux
    simp only [List.flatMap_cons]
    split_ifs with hlt
    · rw [List.getElem?_append_left (by omega), List.getElem?_map,
        Container.select_eq_sort hwf_e, Container.sortedElems_eq_sort hwf_e]
    · rw [List.getElem?_append_right (by omega), hlen]
      exact ih hwf_rest (i - e.container.card)

/-- Section 2 Select Query Correctness (`main.tex:297`): `rb.select i` returns the exact 0-indexed
`i`-th smallest element of `rb.toFinset.sort (· ≤ ·)` (and `none` when `rb.toFinset.card ≤ i`). -/
theorem select_eq_sort_getElem? {rb : RoaringBitmap} (h : rb.WellFormed) (i : ℕ) :
    rb.select i = (rb.toFinset.sort (· ≤ ·))[i]? := by
  have hwf := RoaringBitmap.wellFormed_iff.mp h
  unfold select
  rw [selectAux_eq_getElem? rb.entries.toList hwf.2 i]
  congr 1
  have hpw1 := sortedElemsAux_pairwise_lt hwf.1 hwf.2
  have hpw2 : (rb.toFinset.sort (· ≤ ·)).Pairwise (· < ·) := finset_sort_pairwise_lt _
  have hperm : (sortedElemsAux rb.entries.toList).Perm (rb.toFinset.sort (· ≤ ·)) := by
    refine (List.perm_ext_iff_of_nodup (hpw1.imp fun h ↦ ne_of_lt h)
      (hpw2.imp fun h ↦ ne_of_lt h)).mpr ?_
    intro x
    rw [Finset.mem_sort, RoaringBitmap.mem_toFinset_iff]
    unfold sortedElemsAux
    simp only [List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨e, he, lo, hlo, rfl⟩
      rw [Container.sortedElems_eq_sort (hwf.2 e he), Finset.mem_sort] at hlo
      exact ⟨e, he, high16_pack32 _ _, by simpa only [low16_pack32] using hlo⟩
    · rintro ⟨e, he, hhi, hlo⟩
      refine ⟨e, he, low16 x, ?_, by rw [← hhi, pack32_high16_low16]⟩
      rw [Container.sortedElems_eq_sort (hwf.2 e he), Finset.mem_sort]
      exact hlo
  exact hperm.eq_of_pairwise (fun _ _ _ _ hab hba ↦ absurd (lt_trans hab hba) (lt_irrefl _))
    hpw1 hpw2

end RoaringBitmap

end Papers.arxiv_1402_6407
