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

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Foundations.Data.BitString.BitVec
public import CslibFrontier.Foundations.Data.BitString.Block
public import CslibFrontier.Foundations.Data.BitString.Weight
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.BitIndices
public import Mathlib.Logic.Equiv.Fin.Basic

import CslibFrontier.Foundations.Data.BitString.Positions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Roaring Bitmap Definitions and Space Bounds (`arXiv:1402.6407`, Section 2)

This module defines the two-level Roaring bitmap data structure introduced by Chambi, Lemire,
Kaser, and Godin (`arXiv:1402.6407`, `sec:roaring`, `main.tex:182-305`) on canonical `Fin`,
`BitVec`, and `Cslib.BitString` carriers, and establishes its fundamental invariants, cardinality
identities, and container-level space bounds under standard Lean axioms.

## Main definitions

* `Papers.arxiv_1402_6407.high16`, `low16`, `pack32`, `splitPackEquiv`: decomposition of 32-bit
  unsigned integers (`Fin (2 ^ 32)`) into 16-bit chunk keys and 16-bit offsets (`Fin (2 ^ 16)`).
* `Papers.arxiv_1402_6407.bitCount`: Hamming weight of a `W`-bit vector `BitVec W`, defined
  via `Cslib.BitString.weight` and `Cslib.BitString.equivBitVec`.
* `Papers.arxiv_1402_6407.ArrayContainer`, `BitmapContainer`, `Container`, `ContainerEntry`,
  `RoaringBitmap`: the two-level Roaring bitmap representation with sorted array containers
  (`≤ 4096` elements) and 1024-word 64-bit bitmap containers (`> 4096` elements).
* `Papers.arxiv_1402_6407.BitmapContainer.toBitString`: bridge to `Cslib.BitString (1024 * 64)`
  via `Cslib.BitString.blocksEquiv`.

## Main results

* `Papers.arxiv_1402_6407.RoaringBitmap.card_eq_card_toFinset`: summing cached container
  cardinalities recovers the exact cardinality of the represented 32-bit integer set.
* `Papers.arxiv_1402_6407.Container.threshold_4096_optimal` and
  `Container.payloadBits_le_sixteen_mul_card`: the 4096 threshold minimizes container payload bits
  and guarantees at most 16 bits/integer (strictly fewer than 16 for bitmap containers).
* `Papers.arxiv_1402_6407.RoaringBitmap.entries_size_le_ceil_div_chunk` and
  `entries_size_le_16_of_lt_million`: a Roaring bitmap over `[0, n)` has at most `⌈n / 2^16⌉`
  containers, and at most 16 containers when `n = 1,000,000`.
-/

public section

namespace Papers.arxiv_1402_6407

open Cslib

/-! ### Constants and 32-bit / 16-bit Chunk Decomposition -/

/-- The cardinality threshold separating sparse array containers (`≤ 4096`) from dense bitmap
containers (`> 4096`) (`main.tex:189`). -/
def roaringThreshold : ℕ := 4096

/-- Exact value of `roaringThreshold` (`4096`, `main.tex:189`). -/
theorem roaringThreshold_eq : roaringThreshold = 4096 := by
  simp [roaringThreshold]

/-- Number of 64-bit words in a `2^16`-bit bitmap container (`main.tex:326`). -/
@[expose] def bitmapWordCount : ℕ := 1024

/-- Bit width of each machine word in a bitmap container (`main.tex:326`). -/
@[expose] def wordBitWidth : ℕ := 64

/-- Number of integers per chunk (`2^16 = 65536`) (`main.tex:185`). -/
@[expose] def chunkSize : ℕ := 2 ^ 16

/-- The 16 most significant bits (`x / 2^16`) of a 32-bit unsigned integer (`main.tex:185`). -/
def high16 (x : Fin (2 ^ 32)) : Fin (2 ^ 16) :=
  ⟨x.val / 2 ^ 16, by omega⟩

/-- The 16 least significant bits (`x mod 2^16`) of a 32-bit unsigned integer (`main.tex:187`). -/
def low16 (x : Fin (2 ^ 32)) : Fin (2 ^ 16) :=
  ⟨x.val % 2 ^ 16, by omega⟩

/-- Recombine a 16-bit chunk key `hi` and 16-bit offset `lo` into a 32-bit unsigned integer. -/
def pack32 (hi lo : Fin (2 ^ 16)) : Fin (2 ^ 32) :=
  ⟨hi.val * 2 ^ 16 + lo.val, by omega⟩

@[simp]
theorem val_high16 (x : Fin (2 ^ 32)) : (high16 x).val = x.val / 2 ^ 16 := by
  simp [high16]

@[simp]
theorem val_low16 (x : Fin (2 ^ 32)) : (low16 x).val = x.val % 2 ^ 16 := by
  simp [low16]

@[simp]
theorem val_pack32 (hi lo : Fin (2 ^ 16)) : (pack32 hi lo).val = hi.val * 2 ^ 16 + lo.val := by
  simp [pack32]

@[simp]
theorem high16_pack32 (hi lo : Fin (2 ^ 16)) : high16 (pack32 hi lo) = hi := by
  ext
  simp only [val_high16, val_pack32]
  omega

@[simp]
theorem low16_pack32 (hi lo : Fin (2 ^ 16)) : low16 (pack32 hi lo) = lo := by
  ext
  simp only [val_low16, val_pack32]
  omega

@[simp]
theorem pack32_high16_low16 (x : Fin (2 ^ 32)) : pack32 (high16 x) (low16 x) = x := by
  ext
  simp only [val_pack32, val_high16, val_low16]
  omega

/-- Bijection between 32-bit unsigned integers and `(high16, low16)` pairs. -/
def splitPackEquiv : Fin (2 ^ 32) ≃ Fin (2 ^ 16) × Fin (2 ^ 16) where
  toFun x := (high16 x, low16 x)
  invFun p := pack32 p.1 p.2
  left_inv := pack32_high16_low16
  right_inv p := Prod.ext (high16_pack32 p.1 p.2) (low16_pack32 p.1 p.2)

@[simp]
theorem splitPackEquiv_apply (x : Fin (2 ^ 32)) : splitPackEquiv x = (high16 x, low16 x) := by
  simp [splitPackEquiv]

@[simp]
theorem splitPackEquiv_symm_apply (p : Fin (2 ^ 16) × Fin (2 ^ 16)) :
    splitPackEquiv.symm p = pack32 p.1 p.2 := by
  simp [splitPackEquiv]

/-- `pack32` is injective in both arguments jointly. -/
theorem pack32_injective_pair : Function.Injective (fun p : Fin (2 ^ 16) × Fin (2 ^ 16) ↦
    pack32 p.1 p.2) := by
  intro p q h
  have hpq : splitPackEquiv.symm p = splitPackEquiv.symm q := by
    simpa only [splitPackEquiv_symm_apply] using h
  exact splitPackEquiv.symm.injective hpq

/-- For a fixed chunk key `hi`, `pack32 hi` is injective. -/
theorem pack32_injective (hi : Fin (2 ^ 16)) : Function.Injective (pack32 hi) := by
  intro a b h
  have hlo := congrArg low16 h
  simpa only [low16_pack32] using hlo

/-- Two packed integers with distinct high keys are distinct. -/
theorem pack32_ne_of_high_ne {hi₁ hi₂ lo₁ lo₂ : Fin (2 ^ 16)} (h : hi₁ ≠ hi₂) :
    pack32 hi₁ lo₁ ≠ pack32 hi₂ lo₂ := by
  intro heq
  apply h
  have hhi := congrArg high16 heq
  simpa only [high16_pack32] using hhi

/-- Lexicographic strict order characterization of `pack32`. -/
theorem pack32_lt_pack32_iff {hi₁ hi₂ lo₁ lo₂ : Fin (2 ^ 16)} :
    pack32 hi₁ lo₁ < pack32 hi₂ lo₂ ↔ hi₁ < hi₂ ∨ (hi₁ = hi₂ ∧ lo₁ < lo₂) := by
  simp only [Fin.lt_def, val_pack32, Fin.ext_iff]
  omega

/-- Lexicographic order characterization of `pack32`. -/
theorem pack32_le_pack32_iff {hi₁ hi₂ lo₁ lo₂ : Fin (2 ^ 16)} :
    pack32 hi₁ lo₁ ≤ pack32 hi₂ lo₂ ↔ hi₁ < hi₂ ∨ (hi₁ = hi₂ ∧ lo₁ ≤ lo₂) := by
  simp only [Fin.le_def, Fin.lt_def, val_pack32, Fin.ext_iff]
  omega

/-- `pack32` is strictly monotone in the offset `lo` for a fixed key `hi`. -/
theorem pack32_strictMono (hi : Fin (2 ^ 16)) : StrictMono (pack32 hi) := by
  intro a b hab
  rw [pack32_lt_pack32_iff]
  exact Or.inr ⟨rfl, hab⟩

/-! ### Word-Level Hamming Weight (`bitCount`) -/

/-- Hamming weight (`bitCount` / `popcnt`) of a `W`-bit vector, defined via
`Cslib.BitString.weight` and `Cslib.BitString.equivBitVec` (`main.tex:327,369,391`). -/
def bitCount {W : ℕ} (w : BitVec W) : ℕ :=
  BitString.weight (BitString.equivBitVec.symm w)

/-- Hamming weight equals the sum of bit indicators over `Fin W`. -/
theorem bitCount_eq_sum_getLsbD {W : ℕ} (w : BitVec W) :
    bitCount w = ∑ i : Fin W, (w.getLsbD i.val).toNat := by
  unfold bitCount
  rw [BitString.weight_eq_sum_toNat]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [BitString.equivBitVec_symm_apply]
  simp [BitVec.getLsbD_eq_getElem]

/-- Hamming weight equals the cardinality of the set of set-bit indices in `Fin W`. -/
theorem bitCount_eq_card_filter {W : ℕ} (w : BitVec W) :
    bitCount w = (Finset.univ.filter fun i : Fin W ↦ w.getLsbD i.val = true).card := by
  rw [bitCount_eq_sum_getLsbD, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases w.getLsbD i.val <;> rfl

@[simp]
theorem bitCount_zero (W : ℕ) : bitCount (0#W) = 0 := by
  rw [bitCount_eq_sum_getLsbD]
  simp

/-- Hamming weight is bounded by the bit width `W`. -/
theorem bitCount_le {W : ℕ} (w : BitVec W) : bitCount w ≤ W := by
  unfold bitCount
  exact BitString.weight_le_length _

/-- A bit vector has zero Hamming weight iff it is `0#W`. -/
theorem bitCount_eq_zero_iff {W : ℕ} {w : BitVec W} : bitCount w = 0 ↔ w = 0#W := by
  rw [bitCount_eq_card_filter, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi' := h (Finset.mem_univ ⟨i, hi⟩)
    simp only [BitVec.getLsbD_zero]
    cases hb : w.getLsbD i
    · rfl
    · exact absurd hb hi'
  · rintro rfl i _
    simp

/-- A bit vector has positive Hamming weight iff it is nonzero. -/
theorem bitCount_pos_iff {W : ℕ} {w : BitVec W} : 0 < bitCount w ↔ w ≠ 0#W := by
  rw [Nat.pos_iff_ne_zero, ne_eq, bitCount_eq_zero_iff]

/-- Hamming weight of `w : BitVec W` equals `w.toNat.bitIndices.length`. -/
theorem bitCount_eq_length_bitIndices {W : ℕ} (w : BitVec W) :
    bitCount w = w.toNat.bitIndices.length := by
  rw [bitCount_eq_card_filter]
  have hnodup : w.toNat.bitIndices.Nodup := Nat.bitIndices_nodup
  rw [← List.toFinset_card_of_nodup hnodup]
  refine Finset.card_bij (fun i _ ↦ i.val) ?_ ?_ ?_
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    rw [List.mem_toFinset, Nat.mem_bitIndices, BitVec.testBit_toNat]
    exact hi
  · intro a _ b _ hab
    exact Fin.ext hab
  · intro k hk
    rw [List.mem_toFinset, Nat.mem_bitIndices] at hk
    have hklt : k < W := by
      by_contra hge
      push Not at hge
      have hlt : w.toNat < 2 ^ k :=
        lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by decide) hge)
      have hfalse : w.toNat.testBit k = false := Nat.testBit_lt_two_pow hlt
      rw [hfalse] at hk
      exact Bool.false_ne_true hk
    refine ⟨⟨k, hklt⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rwa [← BitVec.testBit_toNat]

/-- Monotonicity of `bitCount` under bitwise OR (left). -/
theorem bitCount_le_or_left {W : ℕ} (a b : BitVec W) : bitCount a ≤ bitCount (a ||| b) := by
  rw [bitCount_eq_card_filter, bitCount_eq_card_filter]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.getLsbD_or] at hi ⊢
  simp [hi]

/-- Monotonicity of `bitCount` under bitwise OR (right). -/
theorem bitCount_le_or_right {W : ℕ} (a b : BitVec W) : bitCount b ≤ bitCount (a ||| b) := by
  rw [bitCount_eq_card_filter, bitCount_eq_card_filter]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.getLsbD_or] at hi ⊢
  simp [hi]

/-- Upper bound on `bitCount` of bitwise AND (left). -/
theorem bitCount_and_le_left {W : ℕ} (a b : BitVec W) : bitCount (a &&& b) ≤ bitCount a := by
  rw [bitCount_eq_card_filter, bitCount_eq_card_filter]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.getLsbD_and,
    Bool.and_eq_true] at hi ⊢
  exact hi.1

/-- Upper bound on `bitCount` of bitwise AND (right). -/
theorem bitCount_and_le_right {W : ℕ} (a b : BitVec W) : bitCount (a &&& b) ≤ bitCount b := by
  rw [bitCount_eq_card_filter, bitCount_eq_card_filter]
  refine Finset.card_le_card fun i hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, BitVec.getLsbD_and,
    Bool.and_eq_true] at hi ⊢
  exact hi.2

/-- Subadditivity of `bitCount` under bitwise OR. -/
theorem bitCount_or_le_add {W : ℕ} (a b : BitVec W) :
    bitCount (a ||| b) ≤ bitCount a + bitCount b := by
  rw [bitCount_eq_sum_getLsbD, bitCount_eq_sum_getLsbD, bitCount_eq_sum_getLsbD,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  simp only [BitVec.getLsbD_or]
  cases a.getLsbD i.val <;> cases b.getLsbD i.val <;> decide

/-! ### Array Containers -/

/-- A sparse Roaring array container storing packed 16-bit integers in a sorted array
(`main.tex:189-191`). -/
@[ext]
structure ArrayContainer where
  /-- Strictly increasing array of 16-bit integer offsets within a chunk. -/
  elems : Array (Fin (2 ^ 16))
  deriving DecidableEq

namespace ArrayContainer

/-- The empty array container. -/
def empty : ArrayContainer := ⟨#[]⟩

/-- Cached/direct cardinality of an array container. -/
def card (a : ArrayContainer) : ℕ := a.elems.size

/-- The finite set of 16-bit offsets represented by an array container. -/
def toFinset (a : ArrayContainer) : Finset (Fin (2 ^ 16)) :=
  a.elems.toList.toFinset

/-- Strict sortedness invariant of an array container (`main.tex:189`). -/
def Sorted (a : ArrayContainer) : Prop :=
  a.elems.toList.Pairwise (· < ·)

/-- Intermediate validity for an array container (sorted and at most 4096 elements, possibly
empty before omission from a first-level Roaring index). -/
def Valid (a : ArrayContainer) : Prop :=
  a.Sorted ∧ a.elems.size ≤ roaringThreshold

/-- Full Roaring invariant for a stored array container: strictly sorted, non-empty, and at most
4096 elements (`main.tex:189,321`). -/
def WellFormed (a : ArrayContainer) : Prop :=
  a.Sorted ∧ 0 < a.elems.size ∧ a.elems.size ≤ roaringThreshold

/-- Container-level payload storage in bits: 16 bits per stored integer (`main.tex:192`). -/
def payloadBits (a : ArrayContainer) : ℕ := 16 * a.elems.size

@[simp]
theorem card_empty : empty.card = 0 := by
  simp [empty, card]

@[simp]
theorem toFinset_empty : empty.toFinset = ∅ := by
  simp [empty, toFinset]

theorem sorted_empty : empty.Sorted := by
  simp [empty, Sorted]

theorem valid_empty : empty.Valid :=
  ⟨sorted_empty, by simp [empty, roaringThreshold]⟩

/-- Characterization of `ArrayContainer.card` as `a.elems.size`. -/
theorem card_eq_size (a : ArrayContainer) : a.card = a.elems.size := by
  simp [card]

/-- Characterization of `ArrayContainer.Sorted`. -/
theorem sorted_iff {a : ArrayContainer} : a.Sorted ↔ a.elems.toList.Pairwise (· < ·) := by
  simp [Sorted]

/-- Characterization of `ArrayContainer.Valid`. -/
theorem valid_iff {a : ArrayContainer} : a.Valid ↔ a.Sorted ∧ a.elems.size ≤ roaringThreshold := by
  simp [Valid]

/-- Characterization of `ArrayContainer.WellFormed`. -/
theorem wellFormed_iff {a : ArrayContainer} :
    a.WellFormed ↔ a.Sorted ∧ 0 < a.elems.size ∧ a.elems.size ≤ roaringThreshold := by
  simp [WellFormed]

/-- Membership in `a.toFinset` is equivalent to membership in `a.elems.toList`. -/
theorem mem_toFinset_iff {a : ArrayContainer} {v : Fin (2 ^ 16)} :
    v ∈ a.toFinset ↔ v ∈ a.elems.toList :=
  List.mem_toFinset

/-- A strictly sorted array container has no duplicate elements. -/
theorem nodup_of_sorted {a : ArrayContainer} (hs : a.Sorted) : a.elems.toList.Nodup :=
  hs.imp (fun h ↦ ne_of_lt h)

/-- For a strictly sorted array container, `a.card` equals `a.toFinset.card`. -/
theorem card_eq_card_toFinset {a : ArrayContainer} (hs : a.Sorted) :
    a.card = a.toFinset.card := by
  unfold card toFinset
  rw [List.toFinset_card_of_nodup (nodup_of_sorted hs), Array.length_toList]

/-- A well-formed array container is valid. -/
theorem WellFormed.valid {a : ArrayContainer} (h : a.WellFormed) : a.Valid :=
  ⟨h.1, h.2.2⟩

/-- A well-formed array container represents a non-empty set. -/
theorem WellFormed.toFinset_nonempty {a : ArrayContainer} (h : a.WellFormed) :
    a.toFinset.Nonempty := by
  rw [← Finset.card_pos, ← card_eq_card_toFinset h.1]
  exact h.2.1

/-- An array container uses exactly `16 * a.card` payload bits (`main.tex:192`). -/
theorem payloadBits_eq (a : ArrayContainer) : a.payloadBits = 16 * a.card := by
  simp [payloadBits, card]

end ArrayContainer

/-! ### Bitmap Containers -/

/-- Index of the 64-bit word (`v / 64 ∈ Fin 1024`) storing bit `v ∈ Fin (2^16)`. -/
def wordIdx (v : Fin (2 ^ 16)) : Fin 1024 :=
  ⟨v.val / 64, by omega⟩

/-- Bit offset (`v % 64 ∈ Fin 64`) within a 64-bit word for `v ∈ Fin (2^16)`. -/
def bitIdx (v : Fin (2 ^ 16)) : Fin 64 :=
  ⟨v.val % 64, by omega⟩

/-- Combine a word index `i : Fin 1024` and bit offset `b : Fin 64` into `Fin (2^16)`. -/
def wordBitVal (i : Fin 1024) (b : Fin 64) : Fin (2 ^ 16) :=
  ⟨i.val * 64 + b.val, by omega⟩

@[simp]
theorem val_wordIdx (v : Fin (2 ^ 16)) : (wordIdx v).val = v.val / 64 := by
  simp [wordIdx]

@[simp]
theorem val_bitIdx (v : Fin (2 ^ 16)) : (bitIdx v).val = v.val % 64 := by
  simp [bitIdx]

@[simp]
theorem val_wordBitVal (i : Fin 1024) (b : Fin 64) :
    (wordBitVal i b).val = i.val * 64 + b.val := by
  simp [wordBitVal]

@[simp]
theorem wordIdx_wordBitVal (i : Fin 1024) (b : Fin 64) :
    wordIdx (wordBitVal i b) = i := by
  ext
  simp only [val_wordIdx, val_wordBitVal]
  omega

@[simp]
theorem bitIdx_wordBitVal (i : Fin 1024) (b : Fin 64) :
    bitIdx (wordBitVal i b) = b := by
  ext
  simp only [val_bitIdx, val_wordBitVal]
  omega

@[simp]
theorem wordBitVal_wordIdx_bitIdx (v : Fin (2 ^ 16)) :
    wordBitVal (wordIdx v) (bitIdx v) = v := by
  ext
  simp only [val_wordBitVal, val_wordIdx, val_bitIdx]
  omega

/-- Bijection `Fin 1024 × Fin 64 ≃ Fin (2^16)` matching `finProdFinEquiv`. -/
def wordBitEquiv : Fin 1024 × Fin 64 ≃ Fin (2 ^ 16) where
  toFun p := wordBitVal p.1 p.2
  invFun v := (wordIdx v, bitIdx v)
  left_inv p := Prod.ext (wordIdx_wordBitVal p.1 p.2) (bitIdx_wordBitVal p.1 p.2)
  right_inv := wordBitVal_wordIdx_bitIdx

@[simp]
theorem wordBitEquiv_apply (p : Fin 1024 × Fin 64) :
    wordBitEquiv p = wordBitVal p.1 p.2 := by
  simp [wordBitEquiv]

@[simp]
theorem wordBitEquiv_symm_apply (v : Fin (2 ^ 16)) :
    wordBitEquiv.symm v = (wordIdx v, bitIdx v) := by
  simp [wordBitEquiv]

/-- Relation between `wordBitEquiv` and `finProdFinEquiv` (they agree identically). -/
theorem wordBitEquiv_eq_finProdFinEquiv (p : Fin 1024 × Fin 64) :
    (wordBitEquiv p : Fin (1024 * 64)) = finProdFinEquiv p := by
  ext
  simp only [wordBitEquiv_apply, val_wordBitVal, finProdFinEquiv, Equiv.coe_fn_mk]
  omega

/-- A dense Roaring bitmap container indexed as 1024 64-bit words together with its cached
cardinality counter (`main.tex:189-191,297,326`). -/
@[ext]
structure BitmapContainer where
  /-- The 1024 64-bit machine words storing the `2^16` bits. -/
  words : Fin 1024 → BitVec 64
  /-- Cached cardinality counter tracking the total number of set bits. -/
  card : ℕ
  deriving DecidableEq

namespace BitmapContainer

/-- All-zero bitmap container (intermediate starting state before populating bits). -/
def empty : BitmapContainer where
  words _ := 0#64
  card := 0

/-- Test whether bit `v ∈ Fin (2^16)` is set in a bitmap container (`main.tex:311`). -/
def testBit (b : BitmapContainer) (v : Fin (2 ^ 16)) : Bool :=
  (b.words (wordIdx v)).getLsbD (bitIdx v).val

/-- Exact Hamming weight computed by summing `bitCount` over all 1024 words (`main.tex:341`). -/
def trueCard (b : BitmapContainer) : ℕ :=
  ∑ i : Fin 1024, bitCount (b.words i)

/-- View a bitmap container as a flat `2^16`-bit `Cslib.BitString (1024 * 64)` using
`Cslib.BitString.blocksEquiv`. -/
def toBitString (b : BitmapContainer) : BitString (1024 * 64) :=
  BitString.blocksEquiv.symm (fun i ↦ BitString.equivBitVec.symm (b.words i))

/-- The finite set of 16-bit offsets whose bits are set in `b`. -/
def toFinset (b : BitmapContainer) : Finset (Fin (2 ^ 16)) :=
  Finset.univ.filter fun v ↦ b.testBit v = true

/-- Consistency of the cached cardinality counter with the true bit count. -/
def CardConsistent (b : BitmapContainer) : Prop :=
  b.card = b.trueCard

/-- Full Roaring invariant for a stored bitmap container: consistent cardinality strictly
exceeding 4096 (`main.tex:189,297`). -/
def WellFormed (b : BitmapContainer) : Prop :=
  b.CardConsistent ∧ roaringThreshold < b.card

/-- Container-level payload storage in bits: `2^16 = 65536` bits (`main.tex:192,196`). -/
def payloadBits (_ : BitmapContainer) : ℕ := 2 ^ 16

@[simp]
theorem testBit_empty (v : Fin (2 ^ 16)) : empty.testBit v = false := by
  simp [testBit, empty]

@[simp]
theorem trueCard_empty : empty.trueCard = 0 := by
  simp [trueCard, empty]

@[simp]
theorem toFinset_empty : empty.toFinset = ∅ := by
  ext v
  simp [toFinset]

theorem cardConsistent_empty : empty.CardConsistent := by
  simp [CardConsistent, empty, trueCard]

/-- Characterization of `BitmapContainer.testBit`. -/
theorem testBit_eq (b : BitmapContainer) (v : Fin (2 ^ 16)) :
    b.testBit v = (b.words (wordIdx v)).getLsbD (bitIdx v).val := by
  simp [testBit]

/-- Characterization of `BitmapContainer.trueCard` as the sum of `bitCount` over all 1024 words. -/
theorem trueCard_eq_sum (b : BitmapContainer) :
    b.trueCard = ∑ i : Fin 1024, bitCount (b.words i) := by
  simp [trueCard]

/-- Characterization of `BitmapContainer.CardConsistent`. -/
theorem cardConsistent_iff {b : BitmapContainer} : b.CardConsistent ↔ b.card = b.trueCard := by
  simp [CardConsistent]

/-- Characterization of `BitmapContainer.WellFormed`. -/
theorem wellFormed_iff {b : BitmapContainer} :
    b.WellFormed ↔ b.CardConsistent ∧ roaringThreshold < b.card := by
  simp [WellFormed]

/-- Membership in `b.toFinset` is equivalent to `b.testBit v = true`. -/
theorem mem_toFinset_iff {b : BitmapContainer} {v : Fin (2 ^ 16)} :
    v ∈ b.toFinset ↔ b.testBit v = true := by
  simp [toFinset]

/-- `toBitString` agrees pointwise with `testBit`. -/
theorem toBitString_apply (b : BitmapContainer) (v : Fin (2 ^ 16)) :
    b.toBitString v = b.testBit v := by
  have hv : v = finProdFinEquiv (wordIdx v, bitIdx v) := by
    rw [← wordBitEquiv_eq_finProdFinEquiv]
    exact (wordBitVal_wordIdx_bitIdx v).symm
  conv_lhs => rw [hv]
  unfold toBitString testBit
  have hb := congrFun (BitString.block_blocksEquiv_symm
    (fun i : Fin 1024 ↦ BitString.equivBitVec.symm (b.words i))) (wordIdx v)
  have hpt := congrFun hb (bitIdx v)
  rw [BitString.block_apply] at hpt
  rw [hpt, BitString.equivBitVec_symm_apply, BitVec.getLsbD_eq_getElem]

/-- The flat `Cslib.BitString.weight` of `b.toBitString` equals `b.trueCard`. -/
theorem trueCard_eq_weight_toBitString (b : BitmapContainer) :
    b.trueCard = BitString.weight b.toBitString := by
  unfold trueCard
  rw [BitString.weight_eq_sum_toNat]
  have hcomp :
      ∑ v : Fin (2 ^ 16), (b.toBitString v).toNat =
        ∑ p : Fin 1024 × Fin 64, (b.toBitString (wordBitEquiv p)).toNat :=
    (Equiv.sum_comp wordBitEquiv fun v : Fin (2 ^ 16) ↦ (b.toBitString v).toNat).symm
  change ∑ i : Fin 1024, bitCount (b.words i) = ∑ v : Fin (2 ^ 16), (b.toBitString v).toNat
  rw [hcomp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [bitCount_eq_sum_getLsbD]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [toBitString_apply, testBit, wordBitEquiv_apply, wordIdx_wordBitVal, bitIdx_wordBitVal,
    BitVec.getLsbD_eq_getElem j.isLt]

/-- `b.trueCard` equals the cardinality of `b.toFinset`. -/
theorem trueCard_eq_card_toFinset (b : BitmapContainer) :
    b.trueCard = b.toFinset.card := by
  rw [trueCard_eq_weight_toBitString, BitString.weight_eq_sum_toNat]
  unfold toFinset
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [toBitString_apply]
  cases b.testBit v <;> rfl

/-- For a card-consistent bitmap container, `b.card` equals `b.toFinset.card`. -/
theorem card_eq_card_toFinset {b : BitmapContainer} (hc : b.CardConsistent) :
    b.card = b.toFinset.card :=
  hc.trans b.trueCard_eq_card_toFinset

/-- The true cardinality of any bitmap container is at most `2^16`. -/
theorem trueCard_le (b : BitmapContainer) : b.trueCard ≤ 2 ^ 16 := by
  rw [trueCard_eq_card_toFinset]
  exact le_trans (Finset.card_le_univ _) (by simp)

/-- A well-formed bitmap container represents a non-empty set. -/
theorem WellFormed.toFinset_nonempty {b : BitmapContainer} (h : b.WellFormed) :
    b.toFinset.Nonempty := by
  rw [← Finset.card_pos, ← card_eq_card_toFinset h.1]
  have hgt := h.2
  unfold roaringThreshold at hgt
  omega

/-- A bitmap container with `card > 4096` uses strictly fewer than 16 bits per integer
(`main.tex:192`). -/
theorem payloadBits_lt_sixteen_mul_card {b : BitmapContainer} (h : b.WellFormed) :
    b.payloadBits < 16 * b.card := by
  have hgt := h.2
  unfold payloadBits roaringThreshold at *
  omega

/-- Set bit `v` to `1` in `b`, updating the cached cardinality counter only when the bit was
previously `0` (`main.tex:313,439`). -/
def setBit (b : BitmapContainer) (v : Fin (2 ^ 16)) : BitmapContainer :=
  let i := wordIdx v
  let oldWord := b.words i
  let mask : BitVec 64 := 1#64 <<< (bitIdx v).val
  let newWord := oldWord ||| mask
  { words := Function.update b.words i newWord
    card := if newWord == oldWord then b.card else b.card + 1 }

/-- Clear bit `v` to `0` in `b`, decrementing the cached cardinality counter only when the bit
was previously `1` (`main.tex:313`). -/
def clearBit (b : BitmapContainer) (v : Fin (2 ^ 16)) : BitmapContainer :=
  let i := wordIdx v
  let oldWord := b.words i
  let mask : BitVec 64 := ~~~(1#64 <<< (bitIdx v).val)
  let newWord := oldWord &&& mask
  { words := Function.update b.words i newWord
    card := if newWord == oldWord then b.card else b.card - 1 }

private theorem getLsbD_one_shiftLeft {W : ℕ} (k j : ℕ) (hk : k < W) (hj : j < W) :
    (1#W <<< k).getLsbD j = decide (j = k) := by
  rw [BitVec.getLsbD_shiftLeft]
  have hW : 0 < W := lt_of_le_of_lt (Nat.zero_le k) hk
  by_cases hjk : j < k
  · have hne : j ≠ k := ne_of_lt hjk
    simp [hj, hjk, hne]
  · push Not at hjk
    have hsub : j - k = 0 ↔ j = k := by omega
    simp [hj, Nat.not_lt.mpr hjk, BitVec.getLsbD_one, hsub, hW]

/-- Testing bit `u` after `setBit b v`. -/
theorem testBit_setBit (b : BitmapContainer) (v u : Fin (2 ^ 16)) :
    (b.setBit v).testBit u = (if u = v then true else b.testBit u) := by
  unfold setBit testBit
  dsimp only
  by_cases hi : wordIdx u = wordIdx v
  · rw [hi, Function.update_self, BitVec.getLsbD_or,
      getLsbD_one_shiftLeft (bitIdx v).val (bitIdx u).val (bitIdx v).isLt (bitIdx u).isLt]
    by_cases huv : u = v
    · subst huv; simp
    · have hbi : (bitIdx u).val ≠ (bitIdx v).val := by
        intro hval
        apply huv
        rw [← wordBitVal_wordIdx_bitIdx u, ← wordBitVal_wordIdx_bitIdx v, hi, Fin.ext hval]
      simp only [hbi, decide_false, Bool.or_false, huv, ↓reduceIte]
  · rw [Function.update_of_ne hi]
    have huv : u ≠ v := fun h ↦ hi (congrArg wordIdx h)
    simp [huv]

/-- The represented set after `setBit b v` is `insert v b.toFinset`. -/
theorem toFinset_setBit (b : BitmapContainer) (v : Fin (2 ^ 16)) :
    (b.setBit v).toFinset = insert v b.toFinset := by
  ext u
  simp only [mem_toFinset_iff, Finset.mem_insert, testBit_setBit]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Word-change check in `setBit` (cf. `main.tex:439`) detects exactly whether bit `v` was `0`. -/
theorem setBit_word_eq_iff (b : BitmapContainer) (v : Fin (2 ^ 16)) :
    (b.words (wordIdx v) ||| (1#64 <<< (bitIdx v).val) == b.words (wordIdx v)) =
      b.testBit v := by
  cases h : b.testBit v
  · simp only [beq_eq_false_iff_ne]
    intro heq
    have hbit := congrArg (fun w : BitVec 64 ↦ w.getLsbD (bitIdx v).val) heq
    rw [BitVec.getLsbD_or,
      getLsbD_one_shiftLeft _ _ (bitIdx v).isLt (bitIdx v).isLt] at hbit
    simp only [decide_true, Bool.or_true] at hbit
    unfold testBit at h
    rw [h] at hbit
    exact Bool.noConfusion hbit
  · simp only [beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_or, getLsbD_one_shiftLeft _ _ (bitIdx v).isLt hj]
    by_cases hjb : j = (bitIdx v).val
    · subst hjb
      unfold testBit at h
      simp only [h, decide_true, Bool.or_true]
    · simp only [hjb, decide_false, Bool.or_false]

/-- `setBit` preserves `CardConsistent`. -/
theorem cardConsistent_setBit {b : BitmapContainer} (hc : b.CardConsistent) (v : Fin (2 ^ 16)) :
    (b.setBit v).CardConsistent := by
  unfold CardConsistent at hc ⊢
  rw [trueCard_eq_card_toFinset, toFinset_setBit]
  have hcard : (b.setBit v).card = if b.testBit v = true then b.card else b.card + 1 := by
    unfold setBit
    dsimp only
    rw [setBit_word_eq_iff]
  rw [hcard, hc, b.trueCard_eq_card_toFinset]
  by_cases hm : v ∈ b.toFinset
  · have ht : b.testBit v = true := mem_toFinset_iff.mp hm
    simp only [ht, ↓reduceIte, Finset.insert_eq_of_mem hm]
  · have ht : b.testBit v ≠ true := fun h ↦ hm (mem_toFinset_iff.mpr h)
    simp [ht, Finset.card_insert_of_notMem hm]

/-- Testing bit `u` after `clearBit b v`. -/
theorem testBit_clearBit (b : BitmapContainer) (v u : Fin (2 ^ 16)) :
    (b.clearBit v).testBit u = (if u = v then false else b.testBit u) := by
  unfold clearBit testBit
  dsimp only
  by_cases hi : wordIdx u = wordIdx v
  · rw [hi, Function.update_self, BitVec.getLsbD_and, BitVec.getLsbD_not,
      getLsbD_one_shiftLeft (bitIdx v).val (bitIdx u).val (bitIdx v).isLt (bitIdx u).isLt]
    simp only [(bitIdx u).isLt, decide_true, Bool.true_and]
    by_cases huv : u = v
    · subst huv; simp
    · have hbi : (bitIdx u).val ≠ (bitIdx v).val := by
        intro hval
        apply huv
        rw [← wordBitVal_wordIdx_bitIdx u, ← wordBitVal_wordIdx_bitIdx v, hi, Fin.ext hval]
      simp only [hbi, decide_false, Bool.not_false, Bool.and_true, huv, ↓reduceIte]
  · rw [Function.update_of_ne hi]
    have huv : u ≠ v := fun h ↦ hi (congrArg wordIdx h)
    simp [huv]

/-- The represented set after `clearBit b v` is `b.toFinset.erase v`. -/
theorem toFinset_clearBit (b : BitmapContainer) (v : Fin (2 ^ 16)) :
    (b.clearBit v).toFinset = b.toFinset.erase v := by
  ext u
  simp only [mem_toFinset_iff, Finset.mem_erase, testBit_clearBit]
  split_ifs with h
  · simp [h]
  · simp [h]

/-- Word-change check in `clearBit` detects exactly whether bit `v` was `0`. -/
theorem clearBit_word_eq_iff (b : BitmapContainer) (v : Fin (2 ^ 16)) :
    (b.words (wordIdx v) &&& ~~~(1#64 <<< (bitIdx v).val) == b.words (wordIdx v)) =
      !(b.testBit v) := by
  cases h : b.testBit v
  · simp only [Bool.not_false, beq_iff_eq]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not,
      getLsbD_one_shiftLeft _ _ (bitIdx v).isLt hj]
    simp only [hj, decide_true, Bool.true_and]
    by_cases hjb : j = (bitIdx v).val
    · subst hjb
      unfold testBit at h
      simp only [h, decide_true, Bool.not_true, Bool.and_false]
    · simp only [hjb, decide_false, Bool.not_false, Bool.and_true]
  · simp only [Bool.not_true, beq_eq_false_iff_ne]
    intro heq
    have hbit := congrArg (fun w : BitVec 64 ↦ w.getLsbD (bitIdx v).val) heq
    rw [BitVec.getLsbD_and, BitVec.getLsbD_not,
      getLsbD_one_shiftLeft _ _ (bitIdx v).isLt (bitIdx v).isLt] at hbit
    simp only [(bitIdx v).isLt, decide_true, Bool.not_true, Bool.and_false] at hbit
    unfold testBit at h
    rw [h] at hbit
    exact Bool.noConfusion hbit

/-- `clearBit` preserves `CardConsistent`. -/
theorem cardConsistent_clearBit {b : BitmapContainer} (hc : b.CardConsistent) (v : Fin (2 ^ 16)) :
    (b.clearBit v).CardConsistent := by
  unfold CardConsistent at hc ⊢
  rw [trueCard_eq_card_toFinset, toFinset_clearBit]
  have hcard : (b.clearBit v).card = if b.testBit v = true then b.card - 1 else b.card := by
    unfold clearBit
    dsimp only
    rw [clearBit_word_eq_iff]
    cases b.testBit v <;> simp
  rw [hcard, hc, b.trueCard_eq_card_toFinset]
  by_cases hm : v ∈ b.toFinset
  · have ht : b.testBit v = true := mem_toFinset_iff.mp hm
    simp only [ht, ↓reduceIte, Finset.card_erase_of_mem hm]
  · have ht : b.testBit v ≠ true := fun h ↦ hm (mem_toFinset_iff.mpr h)
    simp [ht, Finset.erase_eq_of_notMem hm]

end BitmapContainer

/-! ### Containers and First-Level Roaring Bitmap Index -/

/-- A Roaring container for a single `2^16`-integer chunk: either an array container (sparse) or
a bitmap container (dense) (`main.tex:190-191`). -/
inductive Container where
  /-- Sparse chunk (`≤ 4096` elements) stored as a sorted 16-bit integer array. -/
  | array (a : ArrayContainer)
  /-- Dense chunk (`> 4096` elements) stored as a `2^16`-bit bitmap. -/
  | bitmap (b : BitmapContainer)
  deriving DecidableEq

namespace Container

/-- Cardinality of a container (`O(1)` via array size or cached bitmap counter,
`main.tex:297`). -/
def card : Container → ℕ
  | .array a => a.card
  | .bitmap b => b.card

/-- Whether a container is a bitmap container. -/
def isBitmap : Container → Bool
  | .array _ => false
  | .bitmap _ => true

/-- Whether a container is an array container. -/
def isArray : Container → Bool
  | .array _ => true
  | .bitmap _ => false

/-- The finite set of 16-bit offsets represented by a container. -/
def toFinset : Container → Finset (Fin (2 ^ 16))
  | .array a => a.toFinset
  | .bitmap b => b.toFinset

/-- Full Roaring container invariant (`main.tex:189-191,297,321`). -/
inductive WellFormed : Container → Prop where
  /-- A well-formed sparse array container (`1 ≤ card ≤ 4096`, strictly sorted). -/
  | array {a : ArrayContainer} (h : a.WellFormed) : WellFormed (.array a)
  /-- A well-formed dense bitmap container (`card > 4096`, cardinality counter consistent). -/
  | bitmap {b : BitmapContainer} (h : b.WellFormed) : WellFormed (.bitmap b)

/-- Container-level payload storage in bits (`main.tex:192`). -/
def payloadBits : Container → ℕ
  | .array a => a.payloadBits
  | .bitmap b => b.payloadBits

@[simp] theorem card_array (a : ArrayContainer) :
    (Container.array a).card = a.card := by simp [card]
@[simp] theorem card_bitmap (b : BitmapContainer) :
    (Container.bitmap b).card = b.card := by simp [card]
@[simp] theorem isBitmap_array (a : ArrayContainer) :
    (Container.array a).isBitmap = false := by simp [isBitmap]
@[simp] theorem isBitmap_bitmap (b : BitmapContainer) :
    (Container.bitmap b).isBitmap = true := by simp [isBitmap]
@[simp] theorem isArray_array (a : ArrayContainer) :
    (Container.array a).isArray = true := by simp [isArray]
@[simp] theorem isArray_bitmap (b : BitmapContainer) :
    (Container.bitmap b).isArray = false := by simp [isArray]
@[simp] theorem toFinset_array (a : ArrayContainer) :
    (Container.array a).toFinset = a.toFinset := by simp [toFinset]
@[simp] theorem toFinset_bitmap (b : BitmapContainer) :
    (Container.bitmap b).toFinset = b.toFinset := by simp [toFinset]
@[simp] theorem payloadBits_array (a : ArrayContainer) :
    (Container.array a).payloadBits = a.payloadBits := by simp [payloadBits]
@[simp] theorem payloadBits_bitmap (b : BitmapContainer) :
    (Container.bitmap b).payloadBits = b.payloadBits := by simp [payloadBits]

/-- Well-formedness of an array container wrapped in `Container.array`. -/
theorem wellFormed_array_iff {a : ArrayContainer} :
    (Container.array a).WellFormed ↔ a.WellFormed :=
  ⟨fun | .array h => h, .array⟩

/-- Well-formedness of a bitmap container wrapped in `Container.bitmap`. -/
theorem wellFormed_bitmap_iff {b : BitmapContainer} :
    (Container.bitmap b).WellFormed ↔ b.WellFormed :=
  ⟨fun | .bitmap h => h, .bitmap⟩

/-- A well-formed container's `card` equals the cardinality of its represented set. -/
theorem card_eq_card_toFinset {c : Container} (h : c.WellFormed) : c.card = c.toFinset.card := by
  cases c with
  | array a =>
    rw [wellFormed_array_iff] at h
    exact a.card_eq_card_toFinset h.1
  | bitmap b =>
    rw [wellFormed_bitmap_iff] at h
    exact b.card_eq_card_toFinset h.1

/-- A well-formed container is non-empty. -/
theorem WellFormed.card_pos {c : Container} (h : c.WellFormed) : 0 < c.card := by
  cases c with
  | array a =>
    rw [wellFormed_array_iff] at h
    exact h.2.1
  | bitmap b =>
    rw [wellFormed_bitmap_iff] at h
    have hgt := h.2
    simp only [card_bitmap, roaringThreshold] at hgt ⊢
    omega

/-- A well-formed container represents a non-empty set. -/
theorem WellFormed.toFinset_nonempty {c : Container} (h : c.WellFormed) : c.toFinset.Nonempty := by
  cases c with
  | array a =>
    rw [wellFormed_array_iff] at h
    exact ArrayContainer.WellFormed.toFinset_nonempty h
  | bitmap b =>
    rw [wellFormed_bitmap_iff] at h
    exact BitmapContainer.WellFormed.toFinset_nonempty h

/-- A well-formed container is a bitmap iff its cardinality strictly exceeds 4096. -/
theorem WellFormed.isBitmap_iff_card_gt {c : Container} (h : c.WellFormed) :
    c.isBitmap = true ↔ roaringThreshold < c.card := by
  cases c with
  | array a =>
    rw [wellFormed_array_iff] at h
    simp only [isBitmap_array, card_array, Bool.false_eq_true, false_iff]
    exact Nat.not_lt.mpr h.2.2
  | bitmap b =>
    rw [wellFormed_bitmap_iff] at h
    simp only [isBitmap_bitmap, card_bitmap, true_iff]
    exact h.2

/-- A well-formed container is an array iff its cardinality is at most 4096. -/
theorem WellFormed.isArray_iff_card_le {c : Container} (h : c.WellFormed) :
    c.isArray = true ↔ c.card ≤ roaringThreshold := by
  cases c with
  | array a =>
    rw [wellFormed_array_iff] at h
    simp only [isArray_array, card_array, true_iff]
    exact h.2.2
  | bitmap b =>
    rw [wellFormed_bitmap_iff] at h
    simp only [isArray_bitmap, card_bitmap, Bool.false_eq_true, false_iff]
    exact Nat.not_le.mpr h.2

/-- The 4096 threshold is the exact break-even point minimizing container storage
`min (16 * k) (2^16)` (`main.tex:192`). -/
theorem threshold_4096_optimal (k : ℕ) :
    min (16 * k) (2 ^ 16) = if k ≤ roaringThreshold then 16 * k else 2 ^ 16 := by
  unfold roaringThreshold
  split_ifs with h <;> omega

/-- Every well-formed container achieves the optimal payload storage `min (16 * c.card) (2^16)`. -/
theorem payloadBits_eq_min {c : Container} (h : c.WellFormed) :
    c.payloadBits = min (16 * c.card) (2 ^ 16) := by
  rw [threshold_4096_optimal]
  cases c with
  | array a =>
    rw [wellFormed_array_iff] at h
    have hle : a.card ≤ roaringThreshold := h.2.2
    simp [hle, ArrayContainer.payloadBits_eq]
  | bitmap b =>
    rw [wellFormed_bitmap_iff] at h
    have hnle : ¬((Container.bitmap b).card ≤ roaringThreshold) := Nat.not_le.mpr h.2
    simp only [hnle, ↓reduceIte, payloadBits_bitmap, BitmapContainer.payloadBits]

/-- Section 2 Container Space Bound (`main.tex:192`): at the container level, every stored integer
uses at most 16 bits (`c.payloadBits ≤ 16 * c.card`), with equality for array containers and
strict inequality for bitmap containers. -/
theorem payloadBits_le_sixteen_mul_card {c : Container} (h : c.WellFormed) :
    c.payloadBits ≤ 16 * c.card := by
  rw [payloadBits_eq_min h]
  exact Nat.min_le_left _ _

/-- Section 2 Container Memory Cap (`main.tex:196`): every well-formed container payload uses at
most `2^16` bits (`8192` bytes = 8 KiB). -/
theorem payloadBits_le_eight_KiB {c : Container} (h : c.WellFormed) :
    c.payloadBits ≤ 8192 * 8 := by
  rw [payloadBits_eq_min h]
  exact le_trans (Nat.min_le_right _ _) (by decide)

end Container

/-- A first-level index entry pairing a 16-bit chunk key (most significant bits) with its
container (`main.tex:195`). -/
@[ext]
structure ContainerEntry where
  /-- The shared 16 most significant bits of all integers stored in `container`. -/
  key : Fin (2 ^ 16)
  /-- The array or bitmap container holding the 16 least significant bits. -/
  container : Container
  deriving DecidableEq

/-- A Roaring bitmap storing a set of 32-bit unsigned integers as a first-level sorted dynamic
array of `(key, container)` pairs (`main.tex:185-196`). -/
@[ext]
structure RoaringBitmap where
  /-- Dynamic array of containers sorted strictly by their 16-bit keys. -/
  entries : Array ContainerEntry
  deriving DecidableEq

namespace RoaringBitmap

/-- The empty Roaring bitmap containing no containers. -/
def empty : RoaringBitmap := ⟨#[]⟩

/-- Sum of cached container cardinalities across the first-level index (`main.tex:297`). -/
def card (rb : RoaringBitmap) : ℕ :=
  (rb.entries.toList.map fun e ↦ e.container.card).sum

/-- Total container payload storage in bits across all containers in `rb`. -/
def payloadBits (rb : RoaringBitmap) : ℕ :=
  (rb.entries.toList.map fun e ↦ e.container.payloadBits).sum

/-- The 32-bit integer set represented by a single `(key, container)` entry. -/
def entryFinset (e : ContainerEntry) : Finset (Fin (2 ^ 32)) :=
  e.container.toFinset.image (pack32 e.key)

/-- The 32-bit integer set represented by a Roaring bitmap (`main.tex:185-196`). -/
def toFinset (rb : RoaringBitmap) : Finset (Fin (2 ^ 32)) :=
  rb.entries.toList.foldr (fun e acc ↦ entryFinset e ∪ acc) ∅

/-- Full Roaring bitmap invariant: strictly increasing 16-bit keys in the first-level array and
every container well-formed (non-empty and obeying the 4096 threshold) (`main.tex:189-195,321`). -/
def WellFormed (rb : RoaringBitmap) : Prop :=
  (rb.entries.toList.map ContainerEntry.key).Pairwise (· < ·) ∧
    ∀ e ∈ rb.entries.toList, e.container.WellFormed

@[simp]
theorem card_empty : empty.card = 0 := by
  simp [empty, card]

@[simp]
theorem toFinset_empty : empty.toFinset = ∅ := by
  simp [empty, toFinset]

@[simp]
theorem payloadBits_empty : empty.payloadBits = 0 := by
  simp [empty, payloadBits]

theorem wellFormed_empty : empty.WellFormed :=
  ⟨by simp [empty], fun _ h ↦ absurd h (by simp [empty])⟩

/-- Characterization of `RoaringBitmap.WellFormed`. -/
theorem wellFormed_iff {rb : RoaringBitmap} :
    rb.WellFormed ↔
      (rb.entries.toList.map ContainerEntry.key).Pairwise (· < ·) ∧
        ∀ e ∈ rb.entries.toList, e.container.WellFormed := by
  simp [WellFormed]

/-- Characterization of `RoaringBitmap.card` as the sum of container cardinalities. -/
theorem card_eq_sum (rb : RoaringBitmap) :
    rb.card = (rb.entries.toList.map fun e ↦ e.container.card).sum := by
  simp [card]

/-- Characterization of `RoaringBitmap.payloadBits` as the sum of container payload bits. -/
theorem payloadBits_eq_sum (rb : RoaringBitmap) :
    rb.payloadBits = (rb.entries.toList.map fun e ↦ e.container.payloadBits).sum := by
  simp [payloadBits]

/-- Membership in `entryFinset e` in terms of `high16` and `low16`. -/
theorem mem_entryFinset_iff {e : ContainerEntry} {x : Fin (2 ^ 32)} :
    x ∈ entryFinset e ↔ high16 x = e.key ∧ low16 x ∈ e.container.toFinset := by
  unfold entryFinset
  rw [Finset.mem_image]
  constructor
  · rintro ⟨lo, hlo, rfl⟩
    exact ⟨high16_pack32 e.key lo, by simpa only [low16_pack32] using hlo⟩
  · rintro ⟨hhi, hlo⟩
    refine ⟨low16 x, hlo, ?_⟩
    rw [← hhi, pack32_high16_low16]

/-- Cardinality of `entryFinset e` equals `e.container.toFinset.card`. -/
theorem card_entryFinset (e : ContainerEntry) :
    (entryFinset e).card = e.container.toFinset.card :=
  Finset.card_image_of_injective _ (pack32_injective e.key)

/-- Entries with distinct keys represent disjoint subsets of `Fin (2^32)`. -/
theorem disjoint_entryFinset_of_key_ne {e₁ e₂ : ContainerEntry} (h : e₁.key ≠ e₂.key) :
    Disjoint (entryFinset e₁) (entryFinset e₂) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  rw [mem_entryFinset_iff] at hx₁ hx₂
  exact h (hx₁.1.symm.trans hx₂.1)

private theorem mem_foldr_entryFinset_iff (l : List ContainerEntry) (x : Fin (2 ^ 32)) :
    x ∈ l.foldr (fun e acc ↦ entryFinset e ∪ acc) ∅ ↔
      ∃ e ∈ l, high16 x = e.key ∧ low16 x ∈ e.container.toFinset := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.foldr_cons, Finset.mem_union, mem_entryFinset_iff, ih, List.mem_cons]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨e, he, h1, h2⟩)
      · exact ⟨hd, Or.inl rfl, h1, h2⟩
      · exact ⟨e, Or.inr he, h1, h2⟩
    · rintro ⟨e, rfl | he, h1, h2⟩
      · exact Or.inl ⟨h1, h2⟩
      · exact Or.inr ⟨e, he, h1, h2⟩

/-- Membership characterization of `rb.toFinset`. -/
theorem mem_toFinset_iff {rb : RoaringBitmap} {x : Fin (2 ^ 32)} :
    x ∈ rb.toFinset ↔
      ∃ e ∈ rb.entries.toList, high16 x = e.key ∧ low16 x ∈ e.container.toFinset :=
  mem_foldr_entryFinset_iff rb.entries.toList x

private theorem card_foldr_entryFinset (l : List ContainerEntry)
    (hkeys : (l.map ContainerEntry.key).Pairwise (· < ·))
    (hwf : ∀ e ∈ l, e.container.WellFormed) :
    (l.foldr (fun e acc ↦ entryFinset e ∪ acc) ∅).card =
      (l.map fun e ↦ e.container.card).sum := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    rw [List.map_cons, List.pairwise_cons] at hkeys
    have hwf_hd : hd.container.WellFormed := hwf hd (List.mem_cons_self ..)
    have hwf_tl : ∀ e ∈ tl, e.container.WellFormed := fun e he ↦ hwf e (List.mem_cons_of_mem _ he)
    have hdisj : Disjoint (entryFinset hd) (tl.foldr (fun e acc ↦ entryFinset e ∪ acc) ∅) := by
      rw [Finset.disjoint_left]
      intro x hxhd hxtl
      rw [mem_entryFinset_iff] at hxhd
      rw [mem_foldr_entryFinset_iff] at hxtl
      rcases hxtl with ⟨e, he, hhi, _⟩
      have hlt : hd.key < e.key := hkeys.1 e.key (List.mem_map_of_mem he)
      exact ne_of_lt hlt (hxhd.1.symm.trans hhi)
    simp only [List.foldr_cons, List.map_cons, List.sum_cons]
    rw [Finset.card_union_of_disjoint hdisj, ih hkeys.2 hwf_tl, card_entryFinset,
      hd.container.card_eq_card_toFinset hwf_hd]

/-- Section 2 Cardinality Identity (`main.tex:297`): summing the cached container cardinality
counters yields the exact cardinality of `rb.toFinset`. -/
theorem card_eq_card_toFinset {rb : RoaringBitmap} (h : rb.WellFormed) :
    rb.card = rb.toFinset.card :=
  (card_foldr_entryFinset rb.entries.toList h.1 h.2).symm

/-- Total container payload bits of a well-formed Roaring bitmap is at most `16 * rb.card`
(`main.tex:192`). -/
theorem payloadBits_le_sixteen_mul_card {rb : RoaringBitmap} (h : rb.WellFormed) :
    rb.payloadBits ≤ 16 * rb.card := by
  unfold payloadBits card
  have haux : ∀ (l : List ContainerEntry), (∀ e ∈ l, e.container.WellFormed) →
      (l.map fun e ↦ e.container.payloadBits).sum ≤
        16 * (l.map fun e ↦ e.container.card).sum := by
    intro l
    induction l with
    | nil => intro _; simp
    | cons hd tl ih =>
      intro hwf
      simp only [List.map_cons, List.sum_cons, Nat.mul_add]
      have h1 := hd.container.payloadBits_le_sixteen_mul_card (hwf hd (List.mem_cons_self ..))
      have h2 := ih (fun e he ↦ hwf e (List.mem_cons_of_mem _ he))
      omega
  exact haux rb.entries.toList h.2

/-- Section 2 First-Level Index Bound (`main.tex:196,297`): if every integer in a well-formed
Roaring bitmap `rb` lies in `[0, n)`, then the first-level index contains at most
`⌈n / 2^16⌉ = (n + 65535) / 65536` entries. -/
theorem entries_size_le_ceil_div_chunk {rb : RoaringBitmap} {n : ℕ}
    (h : rb.WellFormed) (hbnd : ∀ x ∈ rb.toFinset, x.val < n) :
    rb.entries.size ≤ (n + 65535) / 65536 := by
  set K := (n + 65535) / 65536
  have hnodup : (rb.entries.toList.map ContainerEntry.key).Nodup :=
    h.1.imp fun hlt ↦ ne_of_lt hlt
  have hsub : ((rb.entries.toList.map ContainerEntry.key).map Fin.val).toFinset ⊆
      Finset.range K := by
    intro k hk
    rw [List.mem_toFinset, List.mem_map] at hk
    rcases hk with ⟨key, hkey_mem, rfl⟩
    rw [List.mem_map] at hkey_mem
    rcases hkey_mem with ⟨e, he_mem, rfl⟩
    obtain ⟨lo, hlo⟩ := (h.2 e he_mem).toFinset_nonempty
    have hx : pack32 e.key lo ∈ rb.toFinset := by
      rw [mem_toFinset_iff]
      exact ⟨e, he_mem, high16_pack32 e.key lo, by simpa only [low16_pack32] using hlo⟩
    have hlt := hbnd _ hx
    simp only [val_pack32] at hlt
    rw [Finset.mem_range]
    omega
  have hnodup_val : ((rb.entries.toList.map ContainerEntry.key).map Fin.val).Nodup :=
    hnodup.map Fin.val_injective
  calc rb.entries.size
      = ((rb.entries.toList.map ContainerEntry.key).map Fin.val).length := by simp
    _ = ((rb.entries.toList.map ContainerEntry.key).map Fin.val).toFinset.card :=
        (List.toFinset_card_of_nodup hnodup_val).symm
    _ ≤ (Finset.range K).card := Finset.card_le_card hsub
    _ = K := Finset.card_range K

/-- Section 2 Concrete First-Level Index Bound (`main.tex:196`): when `n = 1,000,000`, the
first-level index contains at most 16 entries. -/
theorem entries_size_le_16_of_lt_million {rb : RoaringBitmap}
    (h : rb.WellFormed) (hbnd : ∀ x ∈ rb.toFinset, x.val < 1000000) :
    rb.entries.size ≤ 16 :=
  entries_size_le_ceil_div_chunk h hbnd

end RoaringBitmap

end Papers.arxiv_1402_6407
