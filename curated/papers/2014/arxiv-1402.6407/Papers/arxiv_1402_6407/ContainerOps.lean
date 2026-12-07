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

public import Mathlib.Data.Nat.Log
public import Papers.arxiv_1402_6407.BinarySearch
public import Papers.arxiv_1402_6407.BitExtract
public import Papers.arxiv_1402_6407.Defs

import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith

/-!
# Container-Level Logical Operations: Algorithms 1 & 3 and Galloping (`arXiv:1402.6407`, §4)

This module formalizes all container-level union and intersection routines in Section 4
(`sec:logicalOp`, `main.tex:325-441`) under standard Lean axioms:

* **Bitmap vs Bitmap**: Algorithm 1 (`algo:bitmapor`, `main.tex:330-345`) and Algorithm 3
  (`algo:bitmapand`, `main.tex:390-415`, invoking Algorithm 2 when cardinality `≤ 4096`).
* **Bitmap vs Array**: filtered array intersection and bit-setting union (`main.tex:418,439`).
* **Array vs Array**: threshold-switched union (`|A| + |B| ≤ 4096` merge vs bitmap conversion,
  `main.tex:420`), linear merge intersection, and exponential **galloping intersection** when
  cardinalities differ by a factor of at least 64 (`main.tex:423-428`).

## Main definitions

* `Papers.arxiv_1402_6407.bitmapOr`: Algorithm 1 (`algo:bitmapor`).
* `Papers.arxiv_1402_6407.bitmapAnd`: Algorithm 3 (`algo:bitmapand`).
* `Papers.arxiv_1402_6407.bitmapArrayAnd`, `bitmapArrayOr`: mixed container operations.
* `Papers.arxiv_1402_6407.gallopAdvance`, `gallopingAnd`, `arrayArrayOr`, `arrayArrayAnd`:
  array-array logical operations with galloping exponential + binary search.
* `Papers.arxiv_1402_6407.containerOr`, `containerAnd`: unified container dispatchers.

## Main results

* `Papers.arxiv_1402_6407.bitmapOr_toFinset`, `bitmapOr_wellFormed`: Algorithm 1 correctness.
* `Papers.arxiv_1402_6407.bitmapAnd_toFinset`, `bitmapAnd_wellFormed`,
  `bitmapAnd_isBitmap_iff`: Algorithm 3 correctness and 4096 container selection.
* `Papers.arxiv_1402_6407.gallopAdvance_spec`, `gallopAdvanceSteps_le`,
  `gallopingAnd_toFinset`: exactness and logarithmic skip-distance bound of galloping search.
* `Papers.arxiv_1402_6407.containerOr_wellFormed`, `containerOr_toFinset`,
  `containerAnd_spec`: complete container-level correctness across all pairs.
-/

public section

namespace Papers.arxiv_1402_6407

/-! ### Algorithm 1 (`algo:bitmapor`, `main.tex:330-345`): Bitmap vs Bitmap Union -/

/-- Algorithm 1 (`algo:bitmapor`, `main.tex:330-345`): compute the union of two bitmap
containers by bitwise OR over all 1024 64-bit words while accumulating `bitCount` into `c`. -/
def bitmapOr (A B : BitmapContainer) : BitmapContainer where
  words i := A.words i ||| B.words i
  card := ∑ i : Fin 1024, bitCount (A.words i ||| B.words i)

/-- Word-level specification of Algorithm 1 (`algo:bitmapor`). -/
theorem bitmapOr_words (A B : BitmapContainer) (i : Fin 1024) :
    (bitmapOr A B).words i = A.words i ||| B.words i := by
  simp [bitmapOr]

/-- Bitwise semantics of Algorithm 1 (`algo:bitmapor`). -/
theorem bitmapOr_testBit (A B : BitmapContainer) (v : Fin (2 ^ 16)) :
    (bitmapOr A B).testBit v = (A.testBit v || B.testBit v) := by
  simp [bitmapOr, BitmapContainer.testBit_eq, BitVec.getLsbD_or]

/-- Algorithm 1 Set Correctness (`algo:bitmapor`, `main.tex:336`):
`(bitmapOr A B).toFinset = A.toFinset ∪ B.toFinset`. -/
theorem bitmapOr_toFinset (A B : BitmapContainer) :
    (bitmapOr A B).toFinset = A.toFinset ∪ B.toFinset := by
  ext v
  simp only [BitmapContainer.mem_toFinset_iff, Finset.mem_union, bitmapOr_testBit, Bool.or_eq_true]

/-- Algorithm 1 Cardinality Consistency (`algo:bitmapor`, `main.tex:341`):
the accumulated counter `c` equals the true cardinality of the union bitmap. -/
theorem bitmapOr_cardConsistent (A B : BitmapContainer) :
    (bitmapOr A B).CardConsistent := by
  rw [BitmapContainer.cardConsistent_iff, BitmapContainer.trueCard_eq_sum]
  dsimp only [bitmapOr]

/-- Algorithm 1 Exact Cardinality: `(bitmapOr A B).card = (A.toFinset ∪ B.toFinset).card`. -/
theorem bitmapOr_card (A B : BitmapContainer) :
    (bitmapOr A B).card = (A.toFinset ∪ B.toFinset).card := by
  rw [BitmapContainer.card_eq_card_toFinset (bitmapOr_cardConsistent A B), bitmapOr_toFinset]

/-- Algorithm 1 Invariant Preservation: if `A` (or `B`) is a well-formed bitmap container, then
`bitmapOr A B` is a well-formed bitmap container (`|A ∪ B| ≥ |A| > 4096`). -/
theorem bitmapOr_wellFormed {A : BitmapContainer} (hA : A.WellFormed) (B : BitmapContainer) :
    (bitmapOr A B).WellFormed := by
  rw [BitmapContainer.wellFormed_iff] at hA ⊢
  refine ⟨bitmapOr_cardConsistent A B, ?_⟩
  rw [bitmapOr_card]
  have hsub : A.toFinset.card ≤ (A.toFinset ∪ B.toFinset).card :=
    Finset.card_le_card Finset.subset_union_left
  rw [← BitmapContainer.card_eq_card_toFinset hA.1] at hsub
  exact lt_of_lt_of_le hA.2 hsub

/-! ### Algorithm 3 (`algo:bitmapand`, `main.tex:390-415`): Bitmap vs Bitmap Intersection -/

/-- Bitwise AND of two bitmap containers with exact summed `bitCount` (Pass 1 & bitmap branch of
Algorithm 3, `main.tex:397-406`). -/
def rawBitmapAnd (A B : BitmapContainer) : BitmapContainer where
  words i := A.words i &&& B.words i
  card := ∑ i : Fin 1024, bitCount (A.words i &&& B.words i)

/-- Algorithm 3 (`algo:bitmapand`, `main.tex:390-415`): compute the intersection of two bitmap
containers by first summing `bitCount (A_i &&& B_i)` over all 1024 words; if `c > 4096` produce
a bitmap container with bitwise ANDs and cardinality `c`, otherwise extract the set bits of
`A_i &&& B_i` into an array container using Algorithm 2 (`bitmapToArray`). -/
def bitmapAnd (A B : BitmapContainer) : Container :=
  let raw := rawBitmapAnd A B
  if roaringThreshold < raw.card then
    .bitmap raw
  else
    .array (bitmapToArray raw)

private theorem rawBitmapAnd_toFinset (A B : BitmapContainer) :
    (rawBitmapAnd A B).toFinset = A.toFinset ∩ B.toFinset := by
  ext v
  simp only [BitmapContainer.mem_toFinset_iff, Finset.mem_inter, BitmapContainer.testBit_eq,
    rawBitmapAnd, BitVec.getLsbD_and, Bool.and_eq_true]

private theorem rawBitmapAnd_cardConsistent (A B : BitmapContainer) :
    (rawBitmapAnd A B).CardConsistent := by
  rw [BitmapContainer.cardConsistent_iff, BitmapContainer.trueCard_eq_sum]
  dsimp only [rawBitmapAnd]

private theorem rawBitmapAnd_card (A B : BitmapContainer) :
    (rawBitmapAnd A B).card = (A.toFinset ∩ B.toFinset).card := by
  rw [BitmapContainer.card_eq_card_toFinset (rawBitmapAnd_cardConsistent A B),
    rawBitmapAnd_toFinset]

/-- Algorithm 3 Set Correctness (`algo:bitmapand`, `main.tex:396`):
`(bitmapAnd A B).toFinset = A.toFinset ∩ B.toFinset`. -/
theorem bitmapAnd_toFinset (A B : BitmapContainer) :
    (bitmapAnd A B).toFinset = A.toFinset ∩ B.toFinset := by
  unfold bitmapAnd
  dsimp only
  split_ifs
  · rw [Container.toFinset_bitmap]
    exact rawBitmapAnd_toFinset A B
  · rw [Container.toFinset_array, bitmapToArray_toFinset]
    exact rawBitmapAnd_toFinset A B

/-- Algorithm 3 Exact Cardinality: `(bitmapAnd A B).card = (A.toFinset ∩ B.toFinset).card`. -/
theorem bitmapAnd_card (A B : BitmapContainer) :
    (bitmapAnd A B).card = (A.toFinset ∩ B.toFinset).card := by
  unfold bitmapAnd
  dsimp only
  split_ifs
  · rw [Container.card_bitmap]
    exact rawBitmapAnd_card A B
  · rw [Container.card_array, bitmapToArray_card]
    have h := rawBitmapAnd_card A B
    rw [BitmapContainer.cardConsistent_iff.mp (rawBitmapAnd_cardConsistent A B)] at h
    exact h

/-- Algorithm 3 Container Selection: `bitmapAnd A B` returns a bitmap container iff
`|A ∩ B| > 4096`, and an array container otherwise (`main.tex:396,401`). -/
theorem bitmapAnd_isBitmap_iff (A B : BitmapContainer) :
    (bitmapAnd A B).isBitmap = true ↔ roaringThreshold < (A.toFinset ∩ B.toFinset).card := by
  unfold bitmapAnd
  dsimp only
  rw [rawBitmapAnd_card]
  split_ifs with hgt
  · simp [hgt]
  · simp [hgt]

/-- Word-level specification of `rawBitmapAnd`. -/
theorem rawBitmapAnd_words (A B : BitmapContainer) (i : Fin 1024) :
    (rawBitmapAnd A B).words i = A.words i &&& B.words i := by
  simp [rawBitmapAnd]

/-- Sum-of-`bitCount` specification of `(rawBitmapAnd A B).card`. -/
theorem rawBitmapAnd_card_eq_sum (A B : BitmapContainer) :
    (rawBitmapAnd A B).card = ∑ i : Fin 1024, bitCount (A.words i &&& B.words i) := by
  simp [rawBitmapAnd]

/-- When `|A ∩ B| > 4096`, Algorithm 3 returns `.bitmap (rawBitmapAnd A B)` (`main.tex:401-406`). -/
theorem bitmapAnd_of_card_gt {A B : BitmapContainer}
    (hgt : roaringThreshold < (A.toFinset ∩ B.toFinset).card) :
    bitmapAnd A B = .bitmap (rawBitmapAnd A B) := by
  unfold bitmapAnd
  dsimp only
  have hc : roaringThreshold < (rawBitmapAnd A B).card := by
    rwa [rawBitmapAnd_card]
  simp only [hc, ↓reduceIte]

/-- Algorithm 3 Invariant Preservation: whenever `A ∩ B` is non-empty, `bitmapAnd A B` is a
well-formed Roaring container (`main.tex:396-413`). -/
theorem bitmapAnd_wellFormed {A B : BitmapContainer} (hne : (A.toFinset ∩ B.toFinset).Nonempty) :
    (bitmapAnd A B).WellFormed := by
  unfold bitmapAnd
  dsimp only
  split_ifs with hgt
  · rw [Container.wellFormed_bitmap_iff, BitmapContainer.wellFormed_iff]
    exact ⟨rawBitmapAnd_cardConsistent A B, hgt⟩
  · rw [Container.wellFormed_array_iff]
    have hpos : 0 < (rawBitmapAnd A B).trueCard := by
      rw [← BitmapContainer.cardConsistent_iff.mp (rawBitmapAnd_cardConsistent A B),
        rawBitmapAnd_card]
      exact Finset.card_pos.mpr hne
    have hle : (rawBitmapAnd A B).trueCard ≤ roaringThreshold := by
      rw [← BitmapContainer.cardConsistent_iff.mp (rawBitmapAnd_cardConsistent A B)]
      exact Nat.not_lt.mp hgt
    exact bitmapToArray_wellFormed hpos hle

/-! ### Bitmap vs Array Operations (`main.tex:418,439`) -/

/-- Bitmap vs Array Intersection (`main.tex:418`): iterate over the sorted array container and
keep every 16-bit integer whose bit is set in the bitmap container. -/
def bitmapArrayAnd (b : BitmapContainer) (a : ArrayContainer) : ArrayContainer :=
  ⟨(a.elems.toList.filter fun v ↦ b.testBit v).toArray⟩

/-- Bitmap vs Array Union (`main.tex:418,439`): copy the bitmap container and set each bit from
the array container, updating cardinality via the word-modification check. -/
def bitmapArrayOr (b : BitmapContainer) (a : ArrayContainer) : BitmapContainer :=
  a.elems.toList.foldl BitmapContainer.setBit b

/-- `bitmapArrayAnd` preserves strict sortedness. -/
theorem bitmapArrayAnd_sorted (b : BitmapContainer) {a : ArrayContainer} (hs : a.Sorted) :
    (bitmapArrayAnd b a).Sorted := by
  rw [ArrayContainer.sorted_iff] at hs ⊢
  simpa [bitmapArrayAnd] using hs.sublist List.filter_sublist

/-- `bitmapArrayAnd` represents `b.toFinset ∩ a.toFinset` (`main.tex:418`). -/
theorem bitmapArrayAnd_toFinset (b : BitmapContainer) (a : ArrayContainer) :
    (bitmapArrayAnd b a).toFinset = b.toFinset ∩ a.toFinset := by
  ext v
  rw [ArrayContainer.mem_toFinset_iff, Finset.mem_inter, BitmapContainer.mem_toFinset_iff,
    ArrayContainer.mem_toFinset_iff]
  unfold bitmapArrayAnd
  change v ∈ a.elems.toList.filter (fun v ↦ b.testBit v) ↔ _
  rw [List.mem_filter]
  exact and_comm

/-- `bitmapArrayAnd` preserves validity (`≤ 4096` elements). -/
theorem bitmapArrayAnd_valid (b : BitmapContainer) {a : ArrayContainer} (hv : a.Valid) :
    (bitmapArrayAnd b a).Valid := by
  rw [ArrayContainer.valid_iff] at hv ⊢
  refine ⟨bitmapArrayAnd_sorted b hv.1, ?_⟩
  unfold bitmapArrayAnd
  have hle : (a.elems.toList.filter fun v ↦ b.testBit v).length ≤ a.elems.toList.length :=
    List.length_filter_le _ _
  simpa using le_trans hle (by simpa using hv.2)

private theorem foldl_setBit_toFinset' (l : List (Fin (2 ^ 16))) (init : BitmapContainer) :
    (l.foldl BitmapContainer.setBit init).toFinset = init.toFinset ∪ l.toFinset := by
  induction l generalizing init with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldl_cons, List.toFinset_cons]
    rw [ih, BitmapContainer.toFinset_setBit]
    ext v
    simp

private theorem foldl_setBit_cardConsistent' (l : List (Fin (2 ^ 16)))
    {init : BitmapContainer} (hc : init.CardConsistent) :
    (l.foldl BitmapContainer.setBit init).CardConsistent := by
  induction l generalizing init with
  | nil => exact hc
  | cons hd tl ih =>
    exact ih (BitmapContainer.cardConsistent_setBit hc hd)

/-- `bitmapArrayOr` folds `BitmapContainer.setBit` across `a.elems.toList`. -/
theorem bitmapArrayOr_eq_foldl (b : BitmapContainer) (a : ArrayContainer) :
    bitmapArrayOr b a = a.elems.toList.foldl BitmapContainer.setBit b := by
  simp [bitmapArrayOr]

/-- `bitmapArrayOr` represents `b.toFinset ∪ a.toFinset` (`main.tex:418`). -/
theorem bitmapArrayOr_toFinset (b : BitmapContainer) (a : ArrayContainer) :
    (bitmapArrayOr b a).toFinset = b.toFinset ∪ a.toFinset := by
  ext v
  unfold bitmapArrayOr
  rw [foldl_setBit_toFinset', Finset.mem_union, Finset.mem_union, List.mem_toFinset,
    ArrayContainer.mem_toFinset_iff]

/-- `bitmapArrayOr` preserves `CardConsistent`. -/
theorem bitmapArrayOr_cardConsistent {b : BitmapContainer} (hc : b.CardConsistent)
    (a : ArrayContainer) : (bitmapArrayOr b a).CardConsistent :=
  foldl_setBit_cardConsistent' a.elems.toList hc

/-- `bitmapArrayOr` preserves `WellFormed` (`|b ∪ a| ≥ |b| > 4096`). -/
theorem bitmapArrayOr_wellFormed {b : BitmapContainer} (hb : b.WellFormed) (a : ArrayContainer) :
    (bitmapArrayOr b a).WellFormed := by
  rw [BitmapContainer.wellFormed_iff] at hb ⊢
  have hcc := bitmapArrayOr_cardConsistent hb.1 a
  refine ⟨hcc, ?_⟩
  rw [BitmapContainer.card_eq_card_toFinset hcc, bitmapArrayOr_toFinset]
  have hle : b.toFinset.card ≤ (b.toFinset ∪ a.toFinset).card :=
    Finset.card_le_card Finset.subset_union_left
  rw [← BitmapContainer.card_eq_card_toFinset hb.1] at hle
  exact lt_of_lt_of_le hb.2 hle

/-! ### Array vs Array: Sorted Merge Union and Intersection (`main.tex:420-423`) -/

/-- Two-pointer sorted list merge computing union without duplicates (`main.tex:420`). -/
def mergeOrList : List (Fin (2 ^ 16)) → List (Fin (2 ^ 16)) → List (Fin (2 ^ 16))
  | [], ys => ys
  | xs, [] => xs
  | x :: xs, y :: ys =>
    if x < y then x :: mergeOrList xs (y :: ys)
    else if y < x then y :: mergeOrList (x :: xs) ys
    else x :: mergeOrList xs ys

/-- Two-pointer sorted list merge computing intersection (`main.tex:423`). -/
def mergeAndList : List (Fin (2 ^ 16)) → List (Fin (2 ^ 16)) → List (Fin (2 ^ 16))
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys =>
    if x < y then mergeAndList xs (y :: ys)
    else if y < x then mergeAndList (x :: xs) ys
    else x :: mergeAndList xs ys

/-- Membership in `mergeOrList`. -/
theorem mem_mergeOrList_iff (xs ys : List (Fin (2 ^ 16))) (v : Fin (2 ^ 16)) :
    v ∈ mergeOrList xs ys ↔ v ∈ xs ∨ v ∈ ys := by
  cases xs with
  | nil => unfold mergeOrList; simp
  | cons x xs =>
    cases ys with
    | nil => unfold mergeOrList; simp
    | cons y ys =>
      unfold mergeOrList
      split_ifs with hlt hgt
      · rw [List.mem_cons, mem_mergeOrList_iff xs (y :: ys) v]
        simp only [List.mem_cons]
        tauto
      · rw [List.mem_cons, mem_mergeOrList_iff (x :: xs) ys v]
        simp only [List.mem_cons]
        tauto
      · have hxy : x = y := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        subst hxy
        rw [List.mem_cons, mem_mergeOrList_iff xs ys v]
        simp only [List.mem_cons]
        tauto
termination_by xs.length + ys.length

/-- `mergeOrList` preserves strict sortedness. -/
theorem mergeOrList_pairwise_lt {xs ys : List (Fin (2 ^ 16))}
    (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·)) :
    (mergeOrList xs ys).Pairwise (· < ·) := by
  cases xs with
  | nil => unfold mergeOrList; exact hy
  | cons x xs =>
    cases ys with
    | nil => unfold mergeOrList; exact hx
    | cons y ys =>
      rw [List.pairwise_cons] at hx hy
      unfold mergeOrList
      split_ifs with hlt hgt
      · rw [List.pairwise_cons]
        refine ⟨?_, mergeOrList_pairwise_lt hx.2 (List.pairwise_cons.mpr hy)⟩
        intro z hz
        rw [mem_mergeOrList_iff] at hz
        rcases hz with hzx | hzy
        · exact hx.1 z hzx
        · rw [List.mem_cons] at hzy
          rcases hzy with rfl | hzy
          · exact hlt
          · exact lt_trans hlt (hy.1 z hzy)
      · rw [List.pairwise_cons]
        refine ⟨?_, mergeOrList_pairwise_lt (List.pairwise_cons.mpr hx) hy.2⟩
        intro z hz
        rw [mem_mergeOrList_iff] at hz
        rcases hz with hzx | hzy
        · rw [List.mem_cons] at hzx
          rcases hzx with rfl | hzx
          · exact hgt
          · exact lt_trans hgt (hx.1 z hzx)
        · exact hy.1 z hzy
      · have hxy : x = y := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        subst hxy
        rw [List.pairwise_cons]
        refine ⟨?_, mergeOrList_pairwise_lt hx.2 hy.2⟩
        intro z hz
        rw [mem_mergeOrList_iff] at hz
        rcases hz with hzx | hzy
        · exact hx.1 z hzx
        · exact hy.1 z hzy
termination_by xs.length + ys.length

/-- Membership in `mergeAndList` for strictly sorted lists. -/
theorem mem_mergeAndList_iff {xs ys : List (Fin (2 ^ 16))}
    (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·)) (v : Fin (2 ^ 16)) :
    v ∈ mergeAndList xs ys ↔ v ∈ xs ∧ v ∈ ys := by
  cases xs with
  | nil => unfold mergeAndList; simp
  | cons x xs =>
    cases ys with
    | nil => unfold mergeAndList; simp
    | cons y ys =>
      rw [List.pairwise_cons] at hx hy
      unfold mergeAndList
      split_ifs with hlt hgt
      · rw [mem_mergeAndList_iff hx.2 (List.pairwise_cons.mpr hy) v]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨List.mem_cons_of_mem _ h1, h2⟩
        · rintro ⟨h1, h2⟩
          rcases List.mem_cons.mp h1 with rfl | h1
          · rcases List.mem_cons.mp h2 with rfl | h2
            · exact absurd hlt (lt_irrefl _)
            · exact absurd (lt_trans hlt (hy.1 v h2)) (lt_irrefl _)
          · exact ⟨h1, h2⟩
      · rw [mem_mergeAndList_iff (List.pairwise_cons.mpr hx) hy.2 v]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, List.mem_cons_of_mem _ h2⟩
        · rintro ⟨h1, h2⟩
          rcases List.mem_cons.mp h2 with rfl | h2
          · rcases List.mem_cons.mp h1 with rfl | h1
            · exact absurd hgt (lt_irrefl _)
            · exact absurd (lt_trans hgt (hx.1 v h1)) (lt_irrefl _)
          · exact ⟨h1, h2⟩
      · have hxy : x = y := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
        subst hxy
        rw [List.mem_cons, mem_mergeAndList_iff hx.2 hy.2 v]
        simp only [List.mem_cons]
        tauto
termination_by xs.length + ys.length

/-- `mergeAndList` preserves strict sortedness. -/
theorem mergeAndList_pairwise_lt {xs ys : List (Fin (2 ^ 16))}
    (hx : xs.Pairwise (· < ·)) (hy : ys.Pairwise (· < ·)) :
    (mergeAndList xs ys).Pairwise (· < ·) := by
  cases xs with
  | nil => unfold mergeAndList; exact List.Pairwise.nil
  | cons x xs =>
    cases ys with
    | nil => unfold mergeAndList; exact List.Pairwise.nil
    | cons y ys =>
      rw [List.pairwise_cons] at hx hy
      unfold mergeAndList
      split_ifs with hlt hgt
      · exact mergeAndList_pairwise_lt hx.2 (List.pairwise_cons.mpr hy)
      · exact mergeAndList_pairwise_lt (List.pairwise_cons.mpr hx) hy.2
      · rw [List.pairwise_cons]
        refine ⟨?_, mergeAndList_pairwise_lt hx.2 hy.2⟩
        intro z hz
        rw [mem_mergeAndList_iff hx.2 hy.2] at hz
        exact hx.1 z hz.1
termination_by xs.length + ys.length

/-- Array vs Array Union (`main.tex:420`): if `|a₁| + |a₂| ≤ 4096`, merge directly into an array
container; otherwise set both in a bitmap container, compute cardinality, and convert back via
Algorithm 2 if cardinality `≤ 4096`. -/
def arrayArrayOr (a₁ a₂ : ArrayContainer) : Container :=
  if a₁.card + a₂.card ≤ roaringThreshold then
    .array ⟨(mergeOrList a₁.elems.toList a₂.elems.toList).toArray⟩
  else
    let b := bitmapArrayOr (arrayToBitmap a₁) a₂
    if b.card ≤ roaringThreshold then
      .array (bitmapToArray b)
    else
      .bitmap b

/-- Set correctness of `arrayArrayOr` (`main.tex:420`). -/
theorem arrayArrayOr_toFinset (a₁ a₂ : ArrayContainer) :
    (arrayArrayOr a₁ a₂).toFinset = a₁.toFinset ∪ a₂.toFinset := by
  unfold arrayArrayOr
  dsimp only
  split_ifs
  · ext v
    rw [Container.toFinset_array, ArrayContainer.mem_toFinset_iff, Finset.mem_union,
      ArrayContainer.mem_toFinset_iff, ArrayContainer.mem_toFinset_iff]
    exact mem_mergeOrList_iff a₁.elems.toList a₂.elems.toList v
  · rw [Container.toFinset_array, bitmapToArray_toFinset, bitmapArrayOr_toFinset,
      arrayToBitmap_toFinset]
  · rw [Container.toFinset_bitmap, bitmapArrayOr_toFinset, arrayToBitmap_toFinset]

/-- Invariant preservation of `arrayArrayOr` (`main.tex:420`). -/
theorem arrayArrayOr_wellFormed {a₁ a₂ : ArrayContainer}
    (h₁ : a₁.WellFormed) (h₂ : a₂.WellFormed) :
    (arrayArrayOr a₁ a₂).WellFormed := by
  rw [ArrayContainer.wellFormed_iff] at h₁ h₂
  unfold arrayArrayOr
  dsimp only
  split_ifs with hsum hcard
  · rw [Container.wellFormed_array_iff, ArrayContainer.wellFormed_iff]
    let m : ArrayContainer := ⟨(mergeOrList a₁.elems.toList a₂.elems.toList).toArray⟩
    have hs : m.Sorted := by
      rw [ArrayContainer.sorted_iff]
      exact mergeOrList_pairwise_lt (ArrayContainer.sorted_iff.mp h₁.1)
        (ArrayContainer.sorted_iff.mp h₂.1)
    have hfin : m.toFinset = a₁.toFinset ∪ a₂.toFinset := by
      ext v
      rw [ArrayContainer.mem_toFinset_iff, Finset.mem_union,
        ArrayContainer.mem_toFinset_iff, ArrayContainer.mem_toFinset_iff]
      exact mem_mergeOrList_iff a₁.elems.toList a₂.elems.toList v
    have hsz : m.elems.size = (a₁.toFinset ∪ a₂.toFinset).card := by
      rw [← hfin, ← ArrayContainer.card_eq_card_toFinset hs, ArrayContainer.card_eq_size]
    refine ⟨hs, ?_, ?_⟩
    · rw [hsz]
      have hne : a₁.toFinset.Nonempty := by
        rw [← Finset.card_pos, ← ArrayContainer.card_eq_card_toFinset h₁.1,
          ArrayContainer.card_eq_size]
        exact h₁.2.1
      exact Finset.card_pos.mpr (hne.mono Finset.subset_union_left)
    · rw [hsz]
      calc (a₁.toFinset ∪ a₂.toFinset).card
          ≤ a₁.toFinset.card + a₂.toFinset.card := Finset.card_union_le _ _
        _ = a₁.card + a₂.card := by
          rw [ArrayContainer.card_eq_card_toFinset h₁.1, ArrayContainer.card_eq_card_toFinset h₂.1]
        _ ≤ roaringThreshold := hsum
  · set b := bitmapArrayOr (arrayToBitmap a₁) a₂
    have hcc : b.CardConsistent := bitmapArrayOr_cardConsistent (arrayToBitmap_cardConsistent a₁) a₂
    have hpos : 0 < b.trueCard := by
      rw [BitmapContainer.trueCard_eq_card_toFinset, bitmapArrayOr_toFinset, arrayToBitmap_toFinset]
      have hne : a₁.toFinset.Nonempty := by
        rw [← Finset.card_pos, ← ArrayContainer.card_eq_card_toFinset h₁.1,
          ArrayContainer.card_eq_size]
        exact h₁.2.1
      exact Finset.card_pos.mpr (hne.mono Finset.subset_union_left)
    have hle : b.trueCard ≤ roaringThreshold := by
      rw [← BitmapContainer.cardConsistent_iff.mp hcc]; exact hcard
    rw [Container.wellFormed_array_iff]
    exact bitmapToArray_wellFormed hpos hle
  · set b := bitmapArrayOr (arrayToBitmap a₁) a₂
    have hcc : b.CardConsistent := bitmapArrayOr_cardConsistent (arrayToBitmap_cardConsistent a₁) a₂
    rw [Container.wellFormed_bitmap_iff, BitmapContainer.wellFormed_iff]
    exact ⟨hcc, Nat.lt_of_not_ge hcard⟩

/-! ### Galloping Search and Galloping Intersection (`main.tex:423-428`) -/

/-- Exponential bracketing phase of galloping search (`main.tex:426`): starting from `prev` where
`f[prev] < target`, probe `next`, then `next + step`, doubling `step` each iteration until
`next ≥ f.size` or `target ≤ f[next]`. -/
def gallopBracketAux (f : Array (Fin (2 ^ 16))) (target : Fin (2 ^ 16))
    (prev next step : ℕ) (hstep : 0 < step) : ℕ × ℕ :=
  if h : next < f.size then
    if f[next]'h < target then
      gallopBracketAux f target next (next + step) (2 * step) (by omega)
    else
      (prev, next + 1)
  else
    (prev, f.size)
termination_by f.size - next
decreasing_by omega

/-- Exact number of exponential probes executed by `gallopBracketAux`. -/
def gallopBracketSteps (f : Array (Fin (2 ^ 16))) (target : Fin (2 ^ 16))
    (next step : ℕ) (hstep : 0 < step) : ℕ :=
  if h : next < f.size then
    if f[next]'h < target then
      1 + gallopBracketSteps f target (next + step) (2 * step) (by omega)
    else 1
  else 0
termination_by f.size - next
decreasing_by omega

private theorem gallopBracketAux_spec {f : Array (Fin (2 ^ 16))}
    (hs : (f.toList.map id).Pairwise (· < ·)) (target : Fin (2 ^ 16))
    (prev next step : ℕ) (hstep : 0 < step)
    (hprev : prev < f.size) (hpn : prev < next) (hlt : f[prev]'hprev < target) :
    let res := gallopBracketAux f target prev next step hstep
    prev ≤ res.1 ∧ res.1 < res.2 ∧ res.2 ≤ f.size ∧
      (∀ j (hj : j < f.size), j ≤ res.1 → f[j]'hj < target) ∧
      (∀ j (hj : j < f.size), res.2 ≤ j → target ≤ f[j]'hj) := by
  induction hd : f.size - next using Nat.strong_induction_on generalizing prev next step with
  | _ d ih =>
    rw [gallopBracketAux]
    by_cases hn : next < f.size
    · simp only [hn, ↓reduceDIte]
      split_ifs with hcmp
      · have hrec := ih (f.size - (next + step)) (by omega) next (next + step) (2 * step)
          (by omega) hn (by omega) hcmp rfl
        exact ⟨le_trans (le_of_lt hpn) hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2⟩
      · push Not at hcmp
        refine ⟨le_rfl, by omega, by omega, ?_, ?_⟩
        · intro j hj hjle
          by_cases hjeq : j = prev
          · subst hjeq; exact hlt
          · exact lt_trans (key_lt_of_index_lt hs hj hprev (by omega)) hlt
        · intro j hj hjge
          exact le_trans hcmp (le_of_lt (key_lt_of_index_lt hs hn hj (by omega)))
    · simp only [hn, ↓reduceDIte]
      refine ⟨le_rfl, hprev, le_rfl, ?_, fun j hj hge ↦ absurd hj (Nat.not_lt.mpr hge)⟩
      intro j hj hjle
      by_cases hjeq : j = prev
      · subst hjeq; exact hlt
      · exact lt_trans (key_lt_of_index_lt hs hj hprev (by omega)) hlt

/-- Galloping advance (`main.tex:426-427`): starting at `pos` in sorted array `f`, exponentially
bracket `target` and then binary-search inside the bracket to find the first index `j ≥ pos` with
`target ≤ f[j]` (or `f.size`). -/
def gallopAdvance (f : Array (Fin (2 ^ 16))) (pos : ℕ) (target : Fin (2 ^ 16)) : ℕ :=
  if h : pos < f.size then
    if f[pos]'h < target then
      let b := gallopBracketAux f target pos (pos + 1) 2 (by omega)
      if hb : b.2 ≤ f.size then
        lowerBoundAux f id target (b.1 + 1) b.2 hb
      else
        lowerBoundAux f id target pos f.size le_rfl
    else pos
  else f.size

/-- Total comparison probes (exponential bracketing + binary search) used by `gallopAdvance`. -/
def gallopAdvanceSteps (f : Array (Fin (2 ^ 16))) (pos : ℕ) (target : Fin (2 ^ 16)) : ℕ :=
  if h : pos < f.size then
    if f[pos]'h < target then
      let b := gallopBracketAux f target pos (pos + 1) 2 (by omega)
      let eSteps := gallopBracketSteps f target (pos + 1) 2 (by omega)
      if hb : b.2 ≤ f.size then
        1 + eSteps + lowerBoundAuxSteps f id target (b.1 + 1) b.2 hb
      else
        1 + eSteps + lowerBoundAuxSteps f id target pos f.size le_rfl
    else 1
  else 0

/-- Exactness of `gallopAdvance` (`main.tex:426-427`): on any sorted array `f` and starting
index `pos ≤ f.size`, `gallopAdvance f pos target` returns the least index `idx ∈ [pos, f.size]`
satisfying `target ≤ f[idx]` (or `f.size` if none). -/
theorem gallopAdvance_spec {f : Array (Fin (2 ^ 16))}
    (hs : f.toList.Pairwise (· < ·)) (pos : ℕ) (hpos : pos ≤ f.size) (target : Fin (2 ^ 16)) :
    let idx := gallopAdvance f pos target
    pos ≤ idx ∧ idx ≤ f.size ∧
      (∀ j (hj : j < f.size), pos ≤ j → j < idx → f[j]'hj < target) ∧
      (∀ j (hj : j < f.size), idx ≤ j → target ≤ f[j]'hj) := by
  have hs' : (f.toList.map id).Pairwise (· < ·) := by simpa using hs
  unfold gallopAdvance
  by_cases hlt : pos < f.size
  · simp only [hlt, ↓reduceDIte]
    by_cases hcmp : f[pos]'hlt < target
    · simp only [hcmp, ↓reduceIte]
      have hb := gallopBracketAux_spec hs' target pos (pos + 1) 2 (by omega) hlt (by omega) hcmp
      dsimp only at hb
      set b := gallopBracketAux f target pos (pos + 1) 2 (by omega)
      have hb_le : b.2 ≤ f.size := hb.2.2.1
      simp only [hb_le, ↓reduceDIte]
      have hlo_all : ∀ j (hj : j < f.size), j < b.1 + 1 → id (f[j]'hj) < target :=
        fun j hj hjm ↦ hb.2.2.2.1 j hj (by omega)
      have hlb := lowerBoundAux_spec hs' target (b.1 + 1) b.2 (by omega) hb_le hlo_all
        hb.2.2.2.2
      dsimp only at hlb
      exact ⟨by omega, le_trans hlb.2.1 hb_le, fun j hj _ hjm ↦ hlb.2.2.1 j hj hjm, hlb.2.2.2⟩
    · simp only [hcmp, ↓reduceIte]
      push Not at hcmp
      refine ⟨le_rfl, le_of_lt hlt, fun _ _ h1 h2 ↦ absurd h2 (not_lt_of_ge h1), ?_⟩
      intro j hj hge
      by_cases hjeq : j = pos
      · subst hjeq; exact hcmp
      · exact le_trans hcmp (le_of_lt (key_lt_of_index_lt hs' hlt hj (by omega)))
  · simp only [hlt, ↓reduceDIte]
    have hpeq : pos = f.size := by omega
    subst hpeq
    exact ⟨le_rfl, le_rfl, fun j hj hge _ ↦ absurd hj (Nat.not_lt.mpr hge),
      fun j hj hge ↦ absurd hj (Nat.not_lt.mpr hge)⟩

private theorem gallopBracket_bounds {f : Array (Fin (2 ^ 16))}
    (hs : (f.toList.map id).Pairwise (· < ·)) (target : Fin (2 ^ 16))
    (prev next step : ℕ) (hstep : 0 < step) (hgap : 2 * (next - prev) = step)
    (hprev : prev < f.size) (hpn : prev < next) (hlt : f[prev]'hprev < target) :
    let res := gallopBracketAux f target prev next step hstep
    let k := gallopBracketSteps f target next step hstep
    (k = 0 → res.2 - (res.1 + 1) ≤ next - prev) ∧
    (0 < k → res.2 - (res.1 + 1) ≤ 2 ^ (k - 1) * step ∧
      (k ≥ 2 → prev + (2 ^ (k - 1) - 1) * (next - prev) ≤ res.1)) := by
  induction hd : f.size - next using Nat.strong_induction_on generalizing prev next step with
  | _ d ih =>
    rw [gallopBracketAux, gallopBracketSteps]
    by_cases hn : next < f.size
    · simp only [hn, ↓reduceDIte]
      by_cases hcmp : f[next]'hn < target
      · simp only [hcmp, ↓reduceIte]
        have hrec := ih (f.size - (next + step)) (by omega) next (next + step) (2 * step)
          (by omega) (by omega) hn (by omega) hcmp rfl
        set k' := gallopBracketSteps f target (next + step) (2 * step) (by omega)
        set res := gallopBracketAux f target next (next + step) (2 * step) (by omega)
        refine ⟨fun h0 ↦ absurd h0 (by omega), fun _ ↦ ?_⟩
        cases hk' : k' with
        | zero =>
          have h1 : res.2 - (res.1 + 1) ≤ step := by
            have := hrec.1 hk'; omega
          refine ⟨by simp only [Nat.add_sub_cancel_left, pow_zero, one_mul]; exact h1,
            fun hge ↦ absurd hge (by omega)⟩
        | succ m =>
          have h1 := (hrec.2 (by omega)).1
          have hpow : 2 ^ (m + 1) * step = 2 ^ m * (2 * step) := by
            rw [pow_succ]; ring
          refine ⟨by simpa [hk', hpow] using h1, fun _ ↦ ?_⟩
          cases m with
          | zero =>
            have hres1 : next ≤ res.1 :=
              (gallopBracketAux_spec hs target next (next + step) (2 * step) (by omega) hn
                (by omega) hcmp).1
            simp only [Nat.add_sub_cancel, pow_one, Nat.reduceSub, one_mul]
            omega
          | succ m' =>
            have h2 := (hrec.2 (by omega)).2 (by omega)
            have h2' : next + (2 ^ (m' + 1) - 1) * step ≤ res.1 := by
              simpa [hk', Nat.add_sub_cancel_left] using h2
            have hbound :
                prev + (2 ^ (m' + 2) - 1) * (next - prev) ≤
                  next + (2 ^ (m' + 1) - 1) * step := by
              have hp1 : 1 ≤ 2 ^ (m' + 1) := Nat.one_le_two_pow
              have hp2 : 1 ≤ 2 ^ (m' + 2) := Nat.one_le_two_pow
              zify [hp1, hp2, le_of_lt hpn] at hgap ⊢
              have hp2Z : (2 ^ (m' + 2) : ℤ) = 2 * (2 ^ (m' + 1) : ℤ) := by
                rw [pow_succ]; ring
              rw [← hgap, hp2Z]
              exact le_of_eq (by ring)
            simpa [Nat.add_sub_cancel_left] using le_trans hbound h2'
      · simp only [hcmp, ↓reduceIte]
        refine ⟨fun h0 ↦ absurd h0 (by omega), fun _ ↦ ?_⟩
        exact ⟨by simp; omega, fun hge ↦ absurd hge (by omega)⟩
    · simp only [hn, ↓reduceDIte]
      exact ⟨fun _ ↦ by omega, fun hpos ↦ absurd hpos (by omega)⟩

/-- Logarithmic Skip-Distance Bound for Galloping Search (`main.tex:426-427`): when advancing
from `pos` to `idx = gallopAdvance f pos target` across skip distance `Δ = idx - pos`, the total
number of comparison probes is bounded by `2 * Nat.log 2 (Δ + 2) + 5` (`O(log Δ)`). -/
theorem gallopAdvanceSteps_le {f : Array (Fin (2 ^ 16))}
    (hs : f.toList.Pairwise (· < ·)) (pos : ℕ) (target : Fin (2 ^ 16)) :
    gallopAdvanceSteps f pos target ≤
      2 * Nat.log 2 (gallopAdvance f pos target - pos + 2) + 5 := by
  have hs' : (f.toList.map id).Pairwise (· < ·) := by simpa using hs
  unfold gallopAdvanceSteps gallopAdvance
  by_cases hlt : pos < f.size
  · simp only [hlt, ↓reduceDIte]
    by_cases hcmp : f[pos]'hlt < target
    · simp only [hcmp, ↓reduceIte]
      have hb := gallopBracketAux_spec hs' target pos (pos + 1) 2 (by omega) hlt (by omega) hcmp
      have hgb := gallopBracket_bounds hs' target pos (pos + 1) 2 (by omega) (by omega) hlt
        (by omega) hcmp
      dsimp only at hb hgb
      set b := gallopBracketAux f target pos (pos + 1) 2 (by omega)
      set k := gallopBracketSteps f target (pos + 1) 2 (by omega)
      have hb_le : b.2 ≤ f.size := hb.2.2.1
      simp only [hb_le, ↓reduceDIte]
      have hlo_all : ∀ j (hj : j < f.size), j < b.1 + 1 → id (f[j]'hj) < target :=
        fun j hj hjm ↦ hb.2.2.2.1 j hj (by omega)
      have hlb := lowerBoundAux_spec hs' target (b.1 + 1) b.2 (by omega) hb_le hlo_all hb.2.2.2.2
      dsimp only at hlb
      set idx := lowerBoundAux f id target (b.1 + 1) b.2 hb_le
      have hbs := lowerBoundAuxSteps_le_clog f id target (b.1 + 1) b.2 hb_le
      cases hk : k with
      | zero =>
        have hlen : b.2 - (b.1 + 1) ≤ 1 := by
          have := hgb.1 hk; omega
        have hclog : Nat.clog 2 (b.2 - (b.1 + 1) + 1) ≤ 1 :=
          le_trans (Nat.clog_mono_right 2 (by omega : b.2 - (b.1 + 1) + 1 ≤ 2)) (by decide)
        omega
      | succ m =>
        have hkpos : 0 < k := by omega
        have h1 : b.2 - (b.1 + 1) ≤ 2 ^ m * 2 := by
          have hraw := (hgb.2 hkpos).1
          rw [hk, Nat.add_sub_cancel] at hraw
          exact hraw
        have hclog : Nat.clog 2 (b.2 - (b.1 + 1) + 1) ≤ m + 2 := by
          have hpow : b.2 - (b.1 + 1) + 1 ≤ 2 ^ (m + 2) := by
            have : 2 ^ (m + 2) = 2 ^ m * 4 := by rw [pow_add]; ring
            have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
            omega
          exact le_trans (Nat.clog_mono_right 2 hpow) (by rw [Nat.clog_pow _ _ (by decide)])
        cases m with
        | zero =>
          omega
        | succ m' =>
          have h2 : pos + (2 ^ (m' + 1) - 1) ≤ b.1 := by
            have hraw := (hgb.2 hkpos).2 (by omega)
            rw [hk] at hraw
            simpa using hraw
          have h2pow : 2 ^ (m' + 1) ≤ idx - pos + 2 := by
            have : 1 ≤ 2 ^ (m' + 1) := Nat.one_le_two_pow
            have : b.1 < idx := hlb.1
            omega
          have hlog : m' + 1 ≤ Nat.log 2 (idx - pos + 2) :=
            (Nat.le_log_iff_pow_le (by decide) (by omega)).mpr h2pow
          omega
    · simp only [hcmp, ↓reduceIte]
      omega
  · simp only [hlt, ↓reduceDIte]
    exact Nat.zero_le _

/-- Galloping intersection loop (`main.tex:426-428`): iterate over the smaller array `small`,
galloping forward in `large` to test each element of `small`. -/
def gallopingAndAux (small large : Array (Fin (2 ^ 16))) (i pos : ℕ) : List (Fin (2 ^ 16)) :=
  if hi : i < small.size then
    let target := small[i]'hi
    let pos' := gallopAdvance large pos target
    if hp : pos' < large.size then
      if large[pos']'hp = target then
        target :: gallopingAndAux small large (i + 1) (pos' + 1)
      else
        gallopingAndAux small large (i + 1) pos'
    else []
  else []
termination_by small.size - i
decreasing_by all_goals omega

/-- Galloping intersection of two sorted array containers (`main.tex:424-428`). -/
def gallopingAnd (small large : ArrayContainer) : ArrayContainer :=
  ⟨(gallopingAndAux small.elems large.elems 0 0).toArray⟩

private theorem gallopingAndAux_spec {small large : Array (Fin (2 ^ 16))}
    (hs : small.toList.Pairwise (· < ·)) (hl : large.toList.Pairwise (· < ·))
    (i pos : ℕ) (hpos : pos ≤ large.size)
    (hskip : ∀ j (hj : j < large.size), j < pos →
      ∀ k (hk : k < small.size), i ≤ k → large[j]'hj < small[k]'hk) :
    (gallopingAndAux small large i pos).Pairwise (· < ·) ∧
      ∀ v, v ∈ gallopingAndAux small large i pos ↔
        (∃ (k : ℕ) (hk : k < small.size), i ≤ k ∧ small[k]'hk = v) ∧ v ∈ large.toList := by
  have hs' : (small.toList.map id).Pairwise (· < ·) := by simpa using hs
  have hl' : (large.toList.map id).Pairwise (· < ·) := by simpa using hl
  induction hd : small.size - i using Nat.strong_induction_on generalizing i pos with
  | _ d ih =>
    rw [gallopingAndAux]
    by_cases hi : i < small.size
    · simp only [hi, ↓reduceDIte]
      set target := small[i]'hi
      set pos' := gallopAdvance large pos target
      have hg := gallopAdvance_spec hl pos hpos target
      dsimp only at hg
      by_cases hp : pos' < large.size
      · simp only [hp, ↓reduceDIte]
        have hskip_lt : ∀ j (hj : j < large.size), j < pos' → large[j]'hj < target := by
          intro j hj hjp
          by_cases hjpos : j < pos
          · exact hskip j hj hjpos i hi le_rfl
          · exact hg.2.2.1 j hj (by omega) hjp
        split_ifs with heq
        · have hskip' : ∀ j (hj : j < large.size), j < pos' + 1 →
              ∀ k (hk : k < small.size), i + 1 ≤ k → large[j]'hj < small[k]'hk := by
            intro j hj hjp k hk hik
            have hst : target < small[k]'hk := key_lt_of_index_lt hs' hi hk (by omega)
            by_cases hjeq : j = pos'
            · subst hjeq; rwa [heq]
            · exact lt_trans (hskip_lt j hj (by omega)) hst
          have hrec := ih (small.size - (i + 1)) (by omega) (i + 1) (pos' + 1) (by omega) hskip' rfl
          refine ⟨?_, ?_⟩
          · rw [List.pairwise_cons]
            refine ⟨?_, hrec.1⟩
            intro z hz
            rcases (hrec.2 z).mp hz with ⟨⟨k, hk, hik, rfl⟩, _⟩
            exact key_lt_of_index_lt hs' hi hk (by omega)
          · intro v
            rw [List.mem_cons, hrec.2 v]
            constructor
            · rintro (rfl | ⟨⟨k, hk, hik, rfl⟩, hml⟩)
              · exact ⟨⟨i, hi, le_rfl, rfl⟩, heq ▸ Array.getElem_mem_toList hp⟩
              · exact ⟨⟨k, hk, by omega, rfl⟩, hml⟩
            · rintro ⟨⟨k, hk, hik, rfl⟩, hml⟩
              by_cases hki : k = i
              · subst hki; exact Or.inl rfl
              · exact Or.inr ⟨⟨k, hk, by omega, rfl⟩, hml⟩
        · have hskip' : ∀ j (hj : j < large.size), j < pos' →
              ∀ k (hk : k < small.size), i + 1 ≤ k → large[j]'hj < small[k]'hk := by
            intro j hj hjp k hk hik
            exact lt_trans (hskip_lt j hj hjp) (key_lt_of_index_lt hs' hi hk (by omega))
          have hrec := ih (small.size - (i + 1)) (by omega) (i + 1) pos' hg.2.1 hskip' rfl
          refine ⟨hrec.1, fun v ↦ ?_⟩
          rw [hrec.2 v]
          constructor
          · rintro ⟨⟨k, hk, hik, rfl⟩, hml⟩
            exact ⟨⟨k, hk, by omega, rfl⟩, hml⟩
          · rintro ⟨⟨k, hk, hik, rfl⟩, hml⟩
            by_cases hki : k = i
            · subst hki
              exfalso
              rw [List.mem_iff_getElem] at hml
              rcases hml with ⟨j, hj, hjeq⟩
              have hj' : j < large.size := by simpa using hj
              have hjeq' : large[j]'hj' = target := by simpa using hjeq
              rcases lt_trichotomy j pos' with hjl | rfl | hjg
              · exact ne_of_lt (hskip_lt j hj' hjl) hjeq'
              · exact heq hjeq'
              · have hge := hg.2.2.2 pos' hp le_rfl
                have hlt2 := key_lt_of_index_lt hl' hp hj' hjg
                rw [hjeq'] at hlt2
                exact not_lt_of_ge hge hlt2
            · exact ⟨⟨k, hk, by omega, rfl⟩, hml⟩
      · simp only [hp, ↓reduceDIte]
        have hpeq : pos' = large.size := by omega
        refine ⟨List.Pairwise.nil, fun v ↦ ?_⟩
        simp only [List.not_mem_nil, false_iff, not_and]
        rintro ⟨k, hk, hik, rfl⟩ hml
        rw [List.mem_iff_getElem] at hml
        rcases hml with ⟨j, hj, hjeq⟩
        have hj' : j < large.size := by simpa using hj
        have hlt_t : large[j]'hj' < target := by
          by_cases hjpos : j < pos
          · exact hskip j hj' hjpos i hi le_rfl
          · exact hg.2.2.1 j hj' (by omega) (by omega)
        have hle_k : target ≤ small[k]'hk := by
          by_cases hki : k = i
          · subst hki; exact le_rfl
          · exact le_of_lt (key_lt_of_index_lt hs' hi hk (by omega))
        have hjeq' : large[j]'hj' = small[k]'hk := by simpa using hjeq
        exact not_lt_of_ge hle_k (hjeq' ▸ hlt_t)
    · simp only [hi, ↓reduceDIte]
      refine ⟨List.Pairwise.nil, fun v ↦ ?_⟩
      simp only [List.not_mem_nil, false_iff, not_and]
      rintro ⟨k, hk, hik, _⟩ _
      omega

/-- `gallopingAnd` preserves strict sortedness (`main.tex:424-428`). -/
theorem gallopingAnd_sorted {small large : ArrayContainer}
    (hs : small.Sorted) (hl : large.Sorted) : (gallopingAnd small large).Sorted := by
  rw [ArrayContainer.sorted_iff] at hs hl ⊢
  have h := (gallopingAndAux_spec hs hl 0 0 (Nat.zero_le _)
    (fun _ _ h ↦ absurd h (Nat.not_lt_zero _))).1
  simpa [gallopingAnd] using h

/-- Exact set correctness of `gallopingAnd` (`main.tex:424-428`):
`(gallopingAnd small large).toFinset = small.toFinset ∩ large.toFinset`. -/
theorem gallopingAnd_toFinset {small large : ArrayContainer}
    (hs : small.Sorted) (hl : large.Sorted) :
    (gallopingAnd small large).toFinset = small.toFinset ∩ large.toFinset := by
  rw [ArrayContainer.sorted_iff] at hs hl
  have h := (gallopingAndAux_spec hs hl 0 0 (Nat.zero_le _)
    (fun _ _ h ↦ absurd h (Nat.not_lt_zero _))).2
  ext v
  rw [ArrayContainer.mem_toFinset_iff, Finset.mem_inter, ArrayContainer.mem_toFinset_iff,
    ArrayContainer.mem_toFinset_iff]
  unfold gallopingAnd
  change v ∈ gallopingAndAux small.elems large.elems 0 0 ↔ _
  rw [h v]
  constructor
  · rintro ⟨⟨k, hk, _, rfl⟩, hml⟩
    exact ⟨Array.getElem_mem_toList hk, hml⟩
  · rintro ⟨hms, hml⟩
    rw [List.mem_iff_getElem] at hms
    rcases hms with ⟨k, hk, rfl⟩
    exact ⟨⟨k, by simpa using hk, Nat.zero_le _, by simp⟩, hml⟩

/-- Array vs Array Intersection (`main.tex:423-425`): use galloping intersection when the two
array cardinalities differ by a factor of at least 64, and linear sorted merge otherwise. -/
def arrayArrayAnd (a₁ a₂ : ArrayContainer) : ArrayContainer :=
  if 64 * a₁.card ≤ a₂.card then
    gallopingAnd a₁ a₂
  else if 64 * a₂.card ≤ a₁.card then
    gallopingAnd a₂ a₁
  else
    ⟨(mergeAndList a₁.elems.toList a₂.elems.toList).toArray⟩

/-- `arrayArrayAnd` preserves strict sortedness. -/
theorem arrayArrayAnd_sorted {a₁ a₂ : ArrayContainer} (h₁ : a₁.Sorted) (h₂ : a₂.Sorted) :
    (arrayArrayAnd a₁ a₂).Sorted := by
  unfold arrayArrayAnd
  split_ifs
  · exact gallopingAnd_sorted h₁ h₂
  · exact gallopingAnd_sorted h₂ h₁
  · rw [ArrayContainer.sorted_iff] at h₁ h₂ ⊢
    exact mergeAndList_pairwise_lt h₁ h₂

/-- Exact set correctness of `arrayArrayAnd` (`main.tex:423-425`). -/
theorem arrayArrayAnd_toFinset {a₁ a₂ : ArrayContainer} (h₁ : a₁.Sorted) (h₂ : a₂.Sorted) :
    (arrayArrayAnd a₁ a₂).toFinset = a₁.toFinset ∩ a₂.toFinset := by
  unfold arrayArrayAnd
  split_ifs
  · exact gallopingAnd_toFinset h₁ h₂
  · rw [gallopingAnd_toFinset h₂ h₁, Finset.inter_comm]
  · ext v
    rw [ArrayContainer.mem_toFinset_iff, Finset.mem_inter, ArrayContainer.mem_toFinset_iff,
      ArrayContainer.mem_toFinset_iff]
    exact mem_mergeAndList_iff (ArrayContainer.sorted_iff.mp h₁)
      (ArrayContainer.sorted_iff.mp h₂) v

/-- `arrayArrayAnd` preserves container validity (`≤ 4096` elements). -/
theorem arrayArrayAnd_valid {a₁ a₂ : ArrayContainer} (h₁ : a₁.Valid) (h₂ : a₂.Valid) :
    (arrayArrayAnd a₁ a₂).Valid := by
  rw [ArrayContainer.valid_iff] at h₁ h₂ ⊢
  have hs := arrayArrayAnd_sorted h₁.1 h₂.1
  refine ⟨hs, ?_⟩
  rw [← ArrayContainer.card_eq_size, ArrayContainer.card_eq_card_toFinset hs,
    arrayArrayAnd_toFinset h₁.1 h₂.1]
  calc (a₁.toFinset ∩ a₂.toFinset).card
      ≤ a₁.toFinset.card := Finset.card_le_card Finset.inter_subset_left
    _ = a₁.card := (ArrayContainer.card_eq_card_toFinset h₁.1).symm
    _ = a₁.elems.size := a₁.card_eq_size
    _ ≤ roaringThreshold := h₁.2

/-! ### Unified Container-Level Union and Intersection Dispatchers -/

/-- Container-level logical union dispatching across all three container-pair cases
(`main.tex:325-420`). -/
def containerOr : Container → Container → Container
  | .bitmap b₁, .bitmap b₂ => .bitmap (bitmapOr b₁ b₂)
  | .bitmap b, .array a => .bitmap (bitmapArrayOr b a)
  | .array a, .bitmap b => .bitmap (bitmapArrayOr b a)
  | .array a₁, .array a₂ => arrayArrayOr a₁ a₂

/-- Container-level logical intersection dispatching across all three container-pair cases,
returning `none` when the resulting container is empty (`main.tex:321,325-428`). -/
def containerAnd : Container → Container → Option Container
  | .bitmap b₁, .bitmap b₂ =>
    let res := bitmapAnd b₁ b₂
    if res.card = 0 then none else some res
  | .bitmap b, .array a =>
    let res := bitmapArrayAnd b a
    if res.card = 0 then none else some (.array res)
  | .array a, .bitmap b =>
    let res := bitmapArrayAnd b a
    if res.card = 0 then none else some (.array res)
  | .array a₁, .array a₂ =>
    let res := arrayArrayAnd a₁ a₂
    if res.card = 0 then none else some (.array res)

/-- `containerOr` preserves `WellFormed`. -/
theorem containerOr_wellFormed {c₁ c₂ : Container} (h₁ : c₁.WellFormed) (h₂ : c₂.WellFormed) :
    (containerOr c₁ c₂).WellFormed := by
  cases c₁ <;> cases c₂
  · rw [Container.wellFormed_array_iff] at h₁ h₂
    exact arrayArrayOr_wellFormed h₁ h₂
  · rw [Container.wellFormed_bitmap_iff] at h₂
    rw [containerOr, Container.wellFormed_bitmap_iff]
    exact bitmapArrayOr_wellFormed h₂ _
  · rw [Container.wellFormed_bitmap_iff] at h₁
    rw [containerOr, Container.wellFormed_bitmap_iff]
    exact bitmapArrayOr_wellFormed h₁ _
  · rw [Container.wellFormed_bitmap_iff] at h₁
    rw [containerOr, Container.wellFormed_bitmap_iff]
    exact bitmapOr_wellFormed h₁ _

/-- `containerOr` represents `c₁.toFinset ∪ c₂.toFinset`. -/
theorem containerOr_toFinset (c₁ c₂ : Container) :
    (containerOr c₁ c₂).toFinset = c₁.toFinset ∪ c₂.toFinset := by
  cases c₁ <;> cases c₂
  · rw [containerOr, Container.toFinset_array, Container.toFinset_array]
    exact arrayArrayOr_toFinset _ _
  · rw [containerOr, Container.toFinset_bitmap, bitmapArrayOr_toFinset,
      Container.toFinset_array, Container.toFinset_bitmap, Finset.union_comm]
  · rw [containerOr, Container.toFinset_bitmap, bitmapArrayOr_toFinset,
      Container.toFinset_bitmap, Container.toFinset_array]
  · rw [containerOr, Container.toFinset_bitmap, bitmapOr_toFinset,
      Container.toFinset_bitmap, Container.toFinset_bitmap]

/-- `containerAnd` returns `none` iff `c₁ ∩ c₂ = ∅`, and otherwise returns `some c` with
`c.WellFormed` and `c.toFinset = c₁.toFinset ∩ c₂.toFinset`. -/
theorem containerAnd_spec {c₁ c₂ : Container} (h₁ : c₁.WellFormed) (h₂ : c₂.WellFormed) :
    match containerAnd c₁ c₂ with
    | none => c₁.toFinset ∩ c₂.toFinset = ∅
    | some c => c.WellFormed ∧ c.toFinset = c₁.toFinset ∩ c₂.toFinset := by
  cases c₁ with
  | bitmap b₁ =>
    cases c₂ with
    | bitmap b₂ =>
      unfold containerAnd
      dsimp only
      rw [Container.toFinset_bitmap, Container.toFinset_bitmap]
      split_ifs with h0
      · rw [bitmapAnd_card] at h0
        exact Finset.card_eq_zero.mp h0
      · have hne : (b₁.toFinset ∩ b₂.toFinset).Nonempty := by
          rw [← Finset.card_pos, ← bitmapAnd_card]; omega
        exact ⟨bitmapAnd_wellFormed hne, bitmapAnd_toFinset b₁ b₂⟩
    | array a₂ =>
      rw [Container.wellFormed_array_iff] at h₂
      have hv := ArrayContainer.WellFormed.valid h₂
      unfold containerAnd
      dsimp only
      rw [Container.toFinset_bitmap, Container.toFinset_array]
      have hres_v := bitmapArrayAnd_valid b₁ hv
      have hres_s := (ArrayContainer.valid_iff.mp hres_v).1
      have hres_le := (ArrayContainer.valid_iff.mp hres_v).2
      have hcard : (bitmapArrayAnd b₁ a₂).card = (b₁.toFinset ∩ a₂.toFinset).card := by
        rw [ArrayContainer.card_eq_card_toFinset hres_s, bitmapArrayAnd_toFinset]
      split_ifs with h0
      · rw [hcard] at h0
        exact Finset.card_eq_zero.mp h0
      · refine ⟨?_, by rw [Container.toFinset_array, bitmapArrayAnd_toFinset]⟩
        rw [Container.wellFormed_array_iff, ArrayContainer.wellFormed_iff]
        exact ⟨hres_s, by rw [← ArrayContainer.card_eq_size]; omega, hres_le⟩
  | array a₁ =>
    cases c₂ with
    | bitmap b₂ =>
      rw [Container.wellFormed_array_iff] at h₁
      have hv := ArrayContainer.WellFormed.valid h₁
      unfold containerAnd
      dsimp only
      rw [Container.toFinset_array, Container.toFinset_bitmap]
      have hres_v := bitmapArrayAnd_valid b₂ hv
      have hres_s := (ArrayContainer.valid_iff.mp hres_v).1
      have hres_le := (ArrayContainer.valid_iff.mp hres_v).2
      have hcard : (bitmapArrayAnd b₂ a₁).card = (b₂.toFinset ∩ a₁.toFinset).card := by
        rw [ArrayContainer.card_eq_card_toFinset hres_s, bitmapArrayAnd_toFinset]
      split_ifs with h0
      · rw [hcard, Finset.inter_comm] at h0
        exact Finset.card_eq_zero.mp h0
      · refine ⟨?_, by rw [Container.toFinset_array, bitmapArrayAnd_toFinset, Finset.inter_comm]⟩
        rw [Container.wellFormed_array_iff, ArrayContainer.wellFormed_iff]
        exact ⟨hres_s, by rw [← ArrayContainer.card_eq_size]; omega, hres_le⟩
    | array a₂ =>
      rw [Container.wellFormed_array_iff] at h₁ h₂
      have hv₁ := ArrayContainer.WellFormed.valid h₁
      have hv₂ := ArrayContainer.WellFormed.valid h₂
      unfold containerAnd
      dsimp only
      rw [Container.toFinset_array, Container.toFinset_array]
      have hres_v := arrayArrayAnd_valid hv₁ hv₂
      have hres_s := (ArrayContainer.valid_iff.mp hres_v).1
      have hres_le := (ArrayContainer.valid_iff.mp hres_v).2
      have hcard : (arrayArrayAnd a₁ a₂).card = (a₁.toFinset ∩ a₂.toFinset).card := by
        rw [ArrayContainer.card_eq_card_toFinset hres_s,
          arrayArrayAnd_toFinset (ArrayContainer.valid_iff.mp hv₁).1
            (ArrayContainer.valid_iff.mp hv₂).1]
      split_ifs with h0
      · rw [hcard] at h0
        exact Finset.card_eq_zero.mp h0
      · refine ⟨?_, by rw [Container.toFinset_array,
          arrayArrayAnd_toFinset (ArrayContainer.valid_iff.mp hv₁).1
            (ArrayContainer.valid_iff.mp hv₂).1]⟩
        rw [Container.wellFormed_array_iff, ArrayContainer.wellFormed_iff]
        exact ⟨hres_s, by rw [← ArrayContainer.card_eq_size]; omega, hres_le⟩

end Papers.arxiv_1402_6407
