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

public import Mathlib.Data.Rat.Defs
public import Papers.arxiv_1402_6407.Access
public import Papers.arxiv_1402_6407.BitExtract
public import Papers.arxiv_1402_6407.ContainerOps
public import Papers.arxiv_1402_6407.Defs
public import Papers.arxiv_1402_6407.FormatsComparison
public import Papers.arxiv_1402_6407.HorizontalOr
public import Papers.arxiv_1402_6407.LogicalOps

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-!
# Figure 1 Example, Section 2 Density Note, and Non-Vacuity Witnesses (`arXiv:1402.6407`)

This module constructs and verifies:

1. **Figure 1 (`fig:roaringcontainer`, `main.tex:198-294`)**: the exact three-container Roaring
   bitmap containing the first 1000 multiples of 62 (chunk `0x0000`, array container),
   `[2^16, 2^16 + 100)` (chunk `0x0001`, array container), and all even integers in
   `[2 * 2^16, 3 * 2^16)` (chunk `0x0002`, bitmap container of cardinality `2^15`).
2. **Section 2 density-ratio clarification (`main.tex:299`)**: formal proof that the prose
   inequality `n / |S| > 0.001` holds unconditionally for every non-empty `S ⊆ Fin n`, together
   with a witness showing the inversion relative to the intended density condition
   `|S| / n > 0.001 ↔ n < 1000 * |S|`.
3. **Unconditional non-degenerate non-vacuity witnesses**: explicit mixed-container Roaring
   bitmaps exercising `contains`, `insert`, `remove`, `rank`, `select`, Algorithm 1 (`bitmapOr`),
   Algorithm 2 (`extractSetBits`), Algorithm 3 (`bitmapAnd`, both dense and sparse-conversion
   branches), galloping intersection (`gallopingAnd`), `roaringOr`, `roaringAnd`, and Algorithm 4
   (`horizontalOr`).

## Main definitions

* `Papers.arxiv_1402_6407.figure1Roaring`: Figure 1 Roaring bitmap (`main.tex:198-294`).
* `Papers.arxiv_1402_6407.companionRoaring`, `almostOddBitmap`: non-degenerate mixed-container
  witnesses for binary and multi-way Roaring operations.

## Main results

* `Papers.arxiv_1402_6407.figure1Roaring_wellFormed`, `figure1Roaring_card`,
  `figure1Roaring_mem_iff`, `figure1Roaring_payloadBits`: Figure 1 verification.
* `Papers.arxiv_1402_6407.inverse_density_trivially_gt_one_thousandth`,
  `density_ratio_inversion_witness`, `density_gt_one_thousandth_iff`: Section 2 density note.
* `Papers.arxiv_1402_6407.nonvacuity_headline_witness`: joint non-vacuity witness across all
  headline operations.
-/

public section

namespace Papers.arxiv_1402_6407

/-! ### 64-Bit Pattern Words and Their Hamming Weights -/

/-- 64-bit word mask selecting all even bit indices (`0, 2, 4, ..., 62`): `0x5555555555555555`. -/
def evenMask64 : BitVec 64 := 0x5555555555555555#64

/-- 64-bit word mask selecting all odd bit indices (`1, 3, 5, ..., 63`): `0xAAAAAAAAAAAAAAAA`. -/
def oddMask64 : BitVec 64 := 0xAAAAAAAAAAAAAAAA#64

/-- 64-bit word mask selecting bit indices with `i % 4 ≠ 3` (`48` bits set per word). -/
def threeQuarterMask64 : BitVec 64 := 0x7777777777777777#64

theorem getLsbD_evenMask64 (i : Fin 64) :
    evenMask64.getLsbD i.val = decide (i.val % 2 = 0) := by
  revert i
  decide

theorem bitCount_evenMask64 : bitCount evenMask64 = 32 := by
  rw [bitCount_eq_sum_getLsbD]
  have h : (∑ i : Fin 64, (evenMask64.getLsbD i.val).toNat) =
      ∑ i : Fin 64, (decide (i.val % 2 = 0)).toNat :=
    Finset.sum_congr rfl fun i _ ↦ by rw [getLsbD_evenMask64]
  rw [h]
  decide

theorem getLsbD_oddMask64 (i : Fin 64) :
    oddMask64.getLsbD i.val = decide (i.val % 2 = 1) := by
  revert i
  decide

theorem bitCount_oddMask64 : bitCount oddMask64 = 32 := by
  rw [bitCount_eq_sum_getLsbD]
  have h : (∑ i : Fin 64, (oddMask64.getLsbD i.val).toNat) =
      ∑ i : Fin 64, (decide (i.val % 2 = 1)).toNat :=
    Finset.sum_congr rfl fun i _ ↦ by rw [getLsbD_oddMask64]
  rw [h]
  decide

theorem getLsbD_threeQuarterMask64 (i : Fin 64) :
    threeQuarterMask64.getLsbD i.val = decide (i.val % 4 ≠ 3) := by
  revert i
  decide

theorem bitCount_threeQuarterMask64 : bitCount threeQuarterMask64 = 48 := by
  rw [bitCount_eq_sum_getLsbD]
  have h : (∑ i : Fin 64, (threeQuarterMask64.getLsbD i.val).toNat) =
      ∑ i : Fin 64, (decide (i.val % 4 ≠ 3)).toNat :=
    Finset.sum_congr rfl fun i _ ↦ by rw [getLsbD_threeQuarterMask64]
  rw [h]
  decide

theorem bitCount_allOnes64 : bitCount (BitVec.allOnes 64) = 64 := by
  rw [bitCount_eq_sum_getLsbD]
  decide

/-! ### Figure 1 Roaring Bitmap (`fig:roaringcontainer`, `main.tex:198-294`) -/

/-- Figure 1, Chunk `0x0000` (`main.tex:233-244`): array container of the first 1000 multiples of
62 (`0, 62, 124, ..., 61938`). -/
def fig1Chunk0 : ArrayContainer :=
  ⟨Array.ofFn (fun i : Fin 1000 ↦ ⟨62 * i.val, by omega⟩)⟩

/-- Figure 1, Chunk `0x0001` (`main.tex:253-264`): array container of `[0, 100)` representing
`[2^16, 2^16 + 100)`. -/
def fig1Chunk1 : ArrayContainer :=
  ⟨Array.ofFn (fun i : Fin 100 ↦ ⟨i.val, by omega⟩)⟩

/-- Figure 1, Chunk `0x0002` (`main.tex:273-284`): bitmap container of all `2^15 = 32768` even
offsets in `[0, 2^16)`, representing all even integers in `[2 * 2^16, 3 * 2^16)`. -/
def fig1Chunk2 : BitmapContainer :=
  ⟨fun _ ↦ evenMask64, 2 ^ 15⟩

/-- The exact three-container Roaring bitmap illustrated in Figure 1 (`fig:roaringcontainer`,
`main.tex:198-294`). -/
def figure1Roaring : RoaringBitmap :=
  ⟨#[⟨⟨0, by omega⟩, .array fig1Chunk0⟩,
     ⟨⟨1, by omega⟩, .array fig1Chunk1⟩,
     ⟨⟨2, by omega⟩, .bitmap fig1Chunk2⟩]⟩

theorem fig1Chunk0_wellFormed : fig1Chunk0.WellFormed := by
  rw [ArrayContainer.wellFormed_iff, ArrayContainer.sorted_iff]
  refine ⟨arrayOfFn_pairwise_lt _ (fun a b hab ↦ by
    change 62 * a.val < 62 * b.val; exact Nat.mul_lt_mul_of_pos_left hab (by omega)), ?_, ?_⟩
  · simp [fig1Chunk0]
  · simp [fig1Chunk0, roaringThreshold_eq]

theorem fig1Chunk1_wellFormed : fig1Chunk1.WellFormed := by
  rw [ArrayContainer.wellFormed_iff, ArrayContainer.sorted_iff]
  refine ⟨arrayOfFn_pairwise_lt _ (fun a b hab ↦ hab), ?_, ?_⟩
  · simp [fig1Chunk1]
  · simp [fig1Chunk1, roaringThreshold_eq]

theorem fig1Chunk2_wellFormed : fig1Chunk2.WellFormed := by
  rw [BitmapContainer.wellFormed_iff, BitmapContainer.cardConsistent_iff,
    BitmapContainer.trueCard_eq_sum]
  refine ⟨?_, by simp [fig1Chunk2, roaringThreshold_eq]⟩
  have hsum : (∑ i : Fin 1024, bitCount (fig1Chunk2.words i)) = ∑ _ : Fin 1024, 32 :=
    Finset.sum_congr rfl fun _ _ ↦ bitCount_evenMask64
  rw [hsum]
  simp [fig1Chunk2]

theorem fig1Chunk2_mem_iff (v : Fin (2 ^ 16)) :
    v ∈ fig1Chunk2.toFinset ↔ v.val % 2 = 0 := by
  rw [BitmapContainer.mem_toFinset_iff, BitmapContainer.testBit_eq]
  change evenMask64.getLsbD (bitIdx v).val = true ↔ v.val % 2 = 0
  rw [getLsbD_evenMask64 (bitIdx v), decide_eq_true_eq, val_bitIdx]
  omega

/-- Figure 1 Invariant Verification (`fig:roaringcontainer`, `main.tex:198-294`):
`figure1Roaring` is a well-formed Roaring bitmap. -/
theorem figure1Roaring_wellFormed : figure1Roaring.WellFormed := by
  rw [RoaringBitmap.wellFormed_iff]
  refine ⟨?_, ?_⟩
  · simp [figure1Roaring]
  · intro e he
    simp only [figure1Roaring, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · rw [Container.wellFormed_array_iff]; exact fig1Chunk0_wellFormed
    · rw [Container.wellFormed_array_iff]; exact fig1Chunk1_wellFormed
    · rw [Container.wellFormed_bitmap_iff]; exact fig1Chunk2_wellFormed

/-- Figure 1 Cardinality (`main.tex:233,253,273`): `figure1Roaring` stores `1000 + 100 + 32768 =
33868` integers. -/
theorem figure1Roaring_card :
    figure1Roaring.card = 33868 ∧ figure1Roaring.toFinset.card = 33868 := by
  have hc : figure1Roaring.card = 33868 := by
    rw [RoaringBitmap.card_eq_sum]
    simp [figure1Roaring, fig1Chunk0, fig1Chunk1, fig1Chunk2, ArrayContainer.card_eq_size]
  exact ⟨hc, by rw [← RoaringBitmap.card_eq_card_toFinset figure1Roaring_wellFormed, hc]⟩

/-- Figure 1 Exact Set Characterization (`main.tex:199-201,291-293`): `figure1Roaring` represents
exactly the union of the first 1000 multiples of 62, `[2^16, 2^16 + 100)`, and all even integers
in `[2 * 2^16, 3 * 2^16)`. -/
theorem figure1Roaring_mem_iff (x : Fin (2 ^ 32)) :
    x ∈ figure1Roaring.toFinset ↔
      (∃ i < 1000, x.val = 62 * i) ∨
      (2 ^ 16 ≤ x.val ∧ x.val < 2 ^ 16 + 100) ∨
      (2 * 2 ^ 16 ≤ x.val ∧ x.val < 3 * 2 ^ 16 ∧ x.val % 2 = 0) := by
  rw [RoaringBitmap.mem_toFinset_iff]
  simp only [figure1Roaring, List.mem_cons, List.not_mem_nil, or_false,
    exists_eq_or_imp, exists_eq_left, Container.toFinset_array, Container.toFinset_bitmap,
    ArrayContainer.mem_toFinset_iff, fig1Chunk2_mem_iff]
  constructor
  · rintro (⟨hhi, hlo⟩ | ⟨hhi, hlo⟩ | ⟨hhi, hlo⟩)
    · rw [Array.mem_toList_iff, fig1Chunk0, Array.mem_ofFn] at hlo
      rcases hlo with ⟨i, hi⟩
      have h1 : x.val / 2 ^ 16 = 0 := by
        have := congrArg Fin.val hhi; rwa [val_high16] at this
      have h2 : x.val % 2 ^ 16 = 62 * i.val := by
        have := congrArg Fin.val hi.symm; rwa [val_low16] at this
      exact Or.inl ⟨i.val, i.isLt, by omega⟩
    · rw [Array.mem_toList_iff, fig1Chunk1, Array.mem_ofFn] at hlo
      rcases hlo with ⟨i, hi⟩
      have h1 : x.val / 2 ^ 16 = 1 := by
        have := congrArg Fin.val hhi; rwa [val_high16] at this
      have h2 : x.val % 2 ^ 16 = i.val := by
        have := congrArg Fin.val hi.symm; rwa [val_low16] at this
      exact Or.inr (Or.inl ⟨by omega, by omega⟩)
    · have h1 : x.val / 2 ^ 16 = 2 := by
        have := congrArg Fin.val hhi; rwa [val_high16] at this
      simp only [val_low16] at hlo
      exact Or.inr (Or.inr ⟨by omega, by omega, by omega⟩)
  · rintro (⟨i, hi, hval⟩ | ⟨hlo, hhi⟩ | ⟨hlo, hhi, hev⟩)
    · left
      refine ⟨by ext; simp only [val_high16]; omega, ?_⟩
      rw [Array.mem_toList_iff, fig1Chunk0, Array.mem_ofFn]
      exact ⟨⟨i, hi⟩, by ext; simp only [val_low16]; omega⟩
    · right; left
      refine ⟨by ext; simp only [val_high16]; omega, ?_⟩
      rw [Array.mem_toList_iff, fig1Chunk1, Array.mem_ofFn]
      exact ⟨⟨x.val - 2 ^ 16, by omega⟩, by ext; simp only [val_low16]; omega⟩
    · right; right
      exact ⟨by ext; simp only [val_high16]; omega, by simp only [val_low16]; omega⟩

/-- Figure 1 Payload Storage (`main.tex:201`): the two array containers use `16 * 1000 + 16 * 100
= 17600` bits and the bitmap container uses `65536` bits, totaling `83136` bits (`< 3` bits per
integer across the `33868` stored integers). -/
theorem figure1Roaring_payloadBits :
    figure1Roaring.payloadBits = 83136 ∧
      figure1Roaring.payloadBits < 3 * figure1Roaring.card := by
  have hb : (Container.bitmap fig1Chunk2).payloadBits = 65536 := by
    rw [Container.payloadBits_eq_min (Container.wellFormed_bitmap_iff.mpr fig1Chunk2_wellFormed)]
    simp [fig1Chunk2]
  have hp : figure1Roaring.payloadBits = 83136 := by
    rw [RoaringBitmap.payloadBits_eq_sum]
    simp only [figure1Roaring, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero, Container.payloadBits_array, ArrayContainer.payloadBits_eq,
      ArrayContainer.card_eq_size, fig1Chunk0, fig1Chunk1, Array.size_ofFn, hb]
  exact ⟨hp, by rw [hp, figure1Roaring_card.1]; omega⟩

/-! ### Section 2: Density-Ratio Clarification (`main.tex:299`) -/

/-- Clarification of the prose density inequality at `main.tex:299`: for any positive universe
size `n` and any non-empty subset `S ⊆ Fin n`, the inverted ratio `(n : ℚ) / S.card` is always
at least `1`, hence strictly exceeds `1 / 1000` unconditionally regardless of how sparse `S` is. -/
theorem inverse_density_trivially_gt_one_thousandth {n : ℕ} {S : Finset (Fin n)}
    (hS : S.Nonempty) : (1 : ℚ) / 1000 < (n : ℚ) / (S.card : ℚ) := by
  have hcard_pos : 0 < S.card := hS.card_pos
  have hcard_le : S.card ≤ n := by
    calc S.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ S
      _ = n := Fintype.card_fin n
  have hq_pos : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.mpr hcard_pos
  have hq_le : (S.card : ℚ) ≤ (n : ℚ) := Nat.cast_le.mpr hcard_le
  have hge_one : (1 : ℚ) ≤ (n : ℚ) / (S.card : ℚ) := (one_le_div hq_pos).mpr hq_le
  linarith

/-- Explicit non-degenerate witness of the ratio inversion at `main.tex:299`: for `n = 1,000,000`
and a singleton `S = {0}`, the literal prose condition `n / |S| > 0.001` holds (`1,000,000 >
0.001`) even though the actual set density `|S| / n = 10⁻⁶` is well below `0.1%` (`0.001`). -/
theorem density_ratio_inversion_witness :
    ∃ (n : ℕ) (S : Finset (Fin n)), S.Nonempty ∧
      (1 : ℚ) / 1000 < (n : ℚ) / (S.card : ℚ) ∧
      (S.card : ℚ) / (n : ℚ) < (1 : ℚ) / 1000 := by
  refine ⟨1000000, {⟨0, by omega⟩}, Finset.singleton_nonempty _, ?_, ?_⟩
  · simp; norm_num
  · simp; norm_num

/-- The intended density condition `> 0.1%` at `main.tex:299`: `|S| / n > 0.001` holds iff
`n < 1000 * |S|` (equivalently `n / |S| < 1000`). -/
theorem density_gt_one_thousandth_iff {n : ℕ} (hn : 0 < n) (S : Finset (Fin n)) :
    (1 : ℚ) / 1000 < (S.card : ℚ) / (n : ℚ) ↔ n < 1000 * S.card := by
  have hqn : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr hn
  rw [div_lt_div_iff₀ (by norm_num : (0 : ℚ) < 1000) hqn]
  have hcast : ((n : ℚ) < (1000 * S.card : ℕ)) ↔ n < 1000 * S.card := Nat.cast_lt
  push_cast at hcast
  constructor
  · intro h; exact hcast.mp (by linarith)
  · intro h; linarith [hcast.mpr h]

/-! ### Unconditional Non-Degenerate Non-Vacuity Witnesses -/

/-- Companion array container for chunk `0x0000`: first 500 multiples of 124 (overlapping
`fig1Chunk0` on all 500 elements). -/
def compChunk0 : ArrayContainer :=
  ⟨Array.ofFn (fun i : Fin 500 ↦ ⟨124 * i.val, by omega⟩)⟩

/-- Companion bitmap container for chunk `0x0002`: all integers with `v % 4 ≠ 3` (cardinality
`1024 * 48 = 49152 > 4096`), whose intersection with `fig1Chunk2` stays dense (`32768 > 4096`). -/
def compChunk2 : BitmapContainer :=
  ⟨fun _ ↦ threeQuarterMask64, 49152⟩

/-- Companion array container for chunk `0x0003`: `[0, 50)`, exercising unmatched high keys. -/
def compChunk3 : ArrayContainer :=
  ⟨Array.ofFn (fun i : Fin 50 ↦ ⟨i.val, by omega⟩)⟩

/-- Companion multi-container Roaring bitmap combining array and bitmap containers across keys
`0x0000`, `0x0002`, and `0x0003`. -/
def companionRoaring : RoaringBitmap :=
  ⟨#[⟨⟨0, by omega⟩, .array compChunk0⟩,
     ⟨⟨2, by omega⟩, .bitmap compChunk2⟩,
     ⟨⟨3, by omega⟩, .array compChunk3⟩]⟩

/-- Bitmap container with word `0` all ones (`64` bits) and words `1..1023` odd bits (`32` bits
each): total cardinality `64 + 1023 * 32 = 32800 > 4096`, while its intersection with `fig1Chunk2`
(all even bits) has cardinality `32 ≤ 4096`, exercising the Algorithm 3 bitmap-to-array branch. -/
def almostOddBitmap : BitmapContainer :=
  ⟨fun i ↦ if i = 0 then BitVec.allOnes 64 else oddMask64, 32800⟩

theorem compChunk0_wellFormed : compChunk0.WellFormed := by
  rw [ArrayContainer.wellFormed_iff, ArrayContainer.sorted_iff]
  refine ⟨arrayOfFn_pairwise_lt _ (fun a b hab ↦ by
    change 124 * a.val < 124 * b.val; exact Nat.mul_lt_mul_of_pos_left hab (by omega)), ?_, ?_⟩
  · simp [compChunk0]
  · simp [compChunk0, roaringThreshold_eq]

theorem compChunk2_wellFormed : compChunk2.WellFormed := by
  rw [BitmapContainer.wellFormed_iff, BitmapContainer.cardConsistent_iff,
    BitmapContainer.trueCard_eq_sum]
  refine ⟨?_, by simp [compChunk2, roaringThreshold_eq]⟩
  have hsum : (∑ i : Fin 1024, bitCount (compChunk2.words i)) = ∑ _ : Fin 1024, 48 :=
    Finset.sum_congr rfl fun _ _ ↦ bitCount_threeQuarterMask64
  rw [hsum]
  simp [compChunk2]

theorem compChunk3_wellFormed : compChunk3.WellFormed := by
  rw [ArrayContainer.wellFormed_iff, ArrayContainer.sorted_iff]
  refine ⟨arrayOfFn_pairwise_lt _ (fun a b hab ↦ hab), ?_, ?_⟩
  · simp [compChunk3]
  · simp [compChunk3, roaringThreshold_eq]

theorem companionRoaring_wellFormed : companionRoaring.WellFormed := by
  rw [RoaringBitmap.wellFormed_iff]
  refine ⟨?_, ?_⟩
  · simp [companionRoaring]
  · intro e he
    simp only [companionRoaring, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · rw [Container.wellFormed_array_iff]; exact compChunk0_wellFormed
    · rw [Container.wellFormed_bitmap_iff]; exact compChunk2_wellFormed
    · rw [Container.wellFormed_array_iff]; exact compChunk3_wellFormed

theorem almostOddBitmap_wellFormed : almostOddBitmap.WellFormed := by
  rw [BitmapContainer.wellFormed_iff, BitmapContainer.cardConsistent_iff,
    BitmapContainer.trueCard_eq_sum]
  refine ⟨?_, by simp [almostOddBitmap, roaringThreshold_eq]⟩
  have hsplit : (∑ i : Fin 1024, bitCount (almostOddBitmap.words i)) =
      bitCount (almostOddBitmap.words 0) +
        ∑ i ∈ Finset.univ.erase (0 : Fin 1024), bitCount (almostOddBitmap.words i) :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ _)).symm
  rw [hsplit]
  have h0 : bitCount (almostOddBitmap.words 0) = 64 := by
    simpa [almostOddBitmap] using bitCount_allOnes64
  have hrest : (∑ i ∈ Finset.univ.erase (0 : Fin 1024),
      bitCount (almostOddBitmap.words i)) =
      ∑ _ ∈ Finset.univ.erase (0 : Fin 1024), 32 := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ 0 := (Finset.mem_erase.mp hi).1
    simpa [almostOddBitmap, hne] using bitCount_oddMask64
  rw [h0, hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp [almostOddBitmap]

/-- Joint non-vacuity witness across all headline Roaring structures and algorithms:
instantiates well-formed multi-container bitmaps (`figure1Roaring`, `companionRoaring`),
verifies `contains`, `insert`, `remove`, `rank`, `select`, Algorithm 1 (`bitmapOr`), Algorithm 2
(`extractSetBits`), Algorithm 3 (`bitmapAnd` on both dense-result and sparse-conversion pairs),
galloping intersection (`gallopingAnd`), two-way `roaringOr`/`roaringAnd`, and Algorithm 4
(`horizontalOr`) on non-degenerate inputs. -/
theorem nonvacuity_headline_witness :
    let x62 : Fin (2 ^ 32) := ⟨62, by omega⟩
    let x63 : Fin (2 ^ 32) := ⟨63, by omega⟩
    let xEven : Fin (2 ^ 32) := ⟨2 * 2 ^ 16 + 4, by omega⟩
    figure1Roaring.WellFormed ∧
      companionRoaring.WellFormed ∧
      almostOddBitmap.WellFormed ∧
      figure1Roaring.contains x62 = true ∧
      figure1Roaring.contains x63 = false ∧
      (figure1Roaring.insert x63).WellFormed ∧
      (figure1Roaring.remove x62).WellFormed ∧
      figure1Roaring.rank x62 = 2 ∧
      figure1Roaring.select 1 = some x62 ∧
      (extractSetBits evenMask64).length = 32 ∧
      extractSetBitsSteps evenMask64 = 32 ∧
      (bitmapOr fig1Chunk2 compChunk2).WellFormed ∧
      (bitmapAnd fig1Chunk2 compChunk2).isBitmap = true ∧
      (bitmapAnd fig1Chunk2 almostOddBitmap).isArray = true ∧
      (gallopingAnd fig1Chunk0 compChunk0).WellFormed ∧
      (roaringOr figure1Roaring companionRoaring).WellFormed ∧
      (roaringAnd figure1Roaring companionRoaring).WellFormed ∧
      xEven ∈ (roaringAnd figure1Roaring companionRoaring).toFinset ∧
      (horizontalOr [figure1Roaring, companionRoaring]).WellFormed ∧
      (horizontalOr [figure1Roaring, companionRoaring]).toFinset =
        (roaringOr figure1Roaring companionRoaring).toFinset := by
  have hwf1 := figure1Roaring_wellFormed
  have hwf2 := companionRoaring_wellFormed
  have hwfOdd := almostOddBitmap_wellFormed
  set x62 : Fin (2 ^ 32) := ⟨62, by omega⟩
  set x63 : Fin (2 ^ 32) := ⟨63, by omega⟩
  set xEven : Fin (2 ^ 32) := ⟨2 * 2 ^ 16 + 4, by omega⟩
  have hx62_in : x62 ∈ figure1Roaring.toFinset := by
    rw [figure1Roaring_mem_iff]
    exact Or.inl ⟨1, by omega, by simp [x62]⟩
  have hx63_out : x63 ∉ figure1Roaring.toFinset := by
    rw [figure1Roaring_mem_iff]
    rintro (⟨i, _, hi⟩ | ⟨hlo, _⟩ | ⟨hlo, _⟩)
    · simp only [x63] at hi; omega
    · simp only [x63] at hlo; omega
    · simp only [x63] at hlo; omega
  have hrank62 : figure1Roaring.rank x62 = 2 := by
    rw [RoaringBitmap.rank_eq_card_filter hwf1]
    have hfilt : figure1Roaring.toFinset.filter (· ≤ x62) = {⟨0, by omega⟩, x62} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton,
        figure1Roaring_mem_iff, Fin.le_def, Fin.ext_iff, x62]
      constructor
      · rintro ⟨⟨i, _, hi⟩ | ⟨hlo, _⟩ | ⟨hlo, _⟩, hle⟩
        · have : i = 0 ∨ i = 1 := by omega
          rcases this with rfl | rfl <;> [left; right] <;> omega
        · omega
        · omega
      · rintro (hy | hy)
        · exact ⟨Or.inl ⟨0, by omega, by omega⟩, by omega⟩
        · exact ⟨Or.inl ⟨1, by omega, by omega⟩, by omega⟩
    rw [hfilt, Finset.card_pair (by decide : (⟨0, by omega⟩ : Fin (2 ^ 32)) ≠ x62)]
  have hsel1 : figure1Roaring.select 1 = some x62 := by
    rw [RoaringBitmap.select_eq_sort_getElem? hwf1]
    have hpw : (figure1Roaring.toFinset.sort (· ≤ ·)).Pairwise (· < ·) := by
      have hnd := Finset.sort_nodup figure1Roaring.toFinset (· ≤ ·)
      have hle := Finset.pairwise_sort figure1Roaring.toFinset (· ≤ ·)
      exact (hle.and hnd).imp fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2
    have hlen : 2 ≤ (figure1Roaring.toFinset.sort (· ≤ ·)).length := by
      rw [Finset.length_sort, figure1Roaring_card.2]; omega
    have h0_mem : (⟨0, by omega⟩ : Fin (2 ^ 32)) ∈ figure1Roaring.toFinset := by
      rw [figure1Roaring_mem_iff]; exact Or.inl ⟨0, by omega, rfl⟩
    have hget0 : (figure1Roaring.toFinset.sort (· ≤ ·))[0] = ⟨0, by omega⟩ := by
      by_contra hne
      have hpos : (⟨0, by omega⟩ : Fin (2 ^ 32)) < (figure1Roaring.toFinset.sort (· ≤ ·))[0] :=
        lt_of_le_of_ne (Fin.zero_le _) (Ne.symm hne)
      have h0_in : (⟨0, by omega⟩ : Fin (2 ^ 32)) ∈ figure1Roaring.toFinset.sort (· ≤ ·) :=
        (Finset.mem_sort _).mpr h0_mem
      rw [List.mem_iff_getElem] at h0_in
      rcases h0_in with ⟨idx, hidx, heq⟩
      cases idx with
      | zero => exact hne heq
      | succ idx' =>
        have hlt := List.pairwise_iff_getElem.mp hpw 0 (idx' + 1) (by omega) hidx (by omega)
        rw [heq] at hlt
        exact not_lt_of_gt hpos hlt
    have hget1 : (figure1Roaring.toFinset.sort (· ≤ ·))[1] = x62 := by
      have hmem1 : (figure1Roaring.toFinset.sort (· ≤ ·))[1] ∈ figure1Roaring.toFinset := by
        rw [← Finset.mem_sort (· ≤ ·)]; exact List.getElem_mem _
      have hgt0 : 0 < ((figure1Roaring.toFinset.sort (· ≤ ·))[1]).val := by
        have h := List.pairwise_iff_getElem.mp hpw 0 1 (by omega) (by omega) (by omega)
        rw [hget0, Fin.lt_def] at h
        exact h
      have hge62 : x62 ≤ (figure1Roaring.toFinset.sort (· ≤ ·))[1] := by
        rw [Fin.le_def]
        dsimp only [x62]
        rw [figure1Roaring_mem_iff] at hmem1
        rcases hmem1 with ⟨i, _, hi⟩ | ⟨hlo, _⟩ | ⟨hlo, _⟩
        · omega
        · omega
        · omega
      have hle62 : (figure1Roaring.toFinset.sort (· ≤ ·))[1] ≤ x62 := by
        have hx_in : x62 ∈ figure1Roaring.toFinset.sort (· ≤ ·) := (Finset.mem_sort _).mpr hx62_in
        rw [List.mem_iff_getElem] at hx_in
        rcases hx_in with ⟨idx, hidx, heq⟩
        have hidx_ne0 : idx ≠ 0 := by
          intro h0; subst h0; rw [hget0] at heq
          exact absurd (congrArg Fin.val heq) (by simp [x62])
        cases lt_or_eq_of_le (show 1 ≤ idx by omega) with
        | inl hlt =>
          have h := List.pairwise_iff_getElem.mp hpw 1 idx (by omega) hidx hlt
          rw [heq] at h; exact le_of_lt h
        | inr h1 => subst h1; exact le_of_eq heq
      exact le_antisymm hle62 hge62
    rw [List.getElem?_eq_getElem (by omega), hget1]
  have hand_dense : (bitmapAnd fig1Chunk2 compChunk2).isBitmap = true := by
    rw [bitmapAnd_isBitmap_iff fig1Chunk2 compChunk2]
    have hsub : fig1Chunk2.toFinset ⊆ fig1Chunk2.toFinset ∩ compChunk2.toFinset := by
      intro v hv
      refine Finset.mem_inter.mpr ⟨hv, ?_⟩
      rw [fig1Chunk2_mem_iff] at hv
      rw [BitmapContainer.mem_toFinset_iff, BitmapContainer.testBit_eq]
      change threeQuarterMask64.getLsbD (bitIdx v).val = true
      rw [getLsbD_threeQuarterMask64, decide_eq_true_eq, val_bitIdx]
      omega
    have hcard_ge := Finset.card_le_card hsub
    have hcard_f : fig1Chunk2.toFinset.card = 2 ^ 15 := by
      rw [← BitmapContainer.card_eq_card_toFinset
        (BitmapContainer.wellFormed_iff.mp fig1Chunk2_wellFormed).1]
      rfl
    simp only [roaringThreshold_eq] at *; omega
  have hand_sparse : (bitmapAnd fig1Chunk2 almostOddBitmap).isArray = true := by
    have h0_mem : (0 : Fin (2 ^ 16)) ∈ fig1Chunk2.toFinset ∩ almostOddBitmap.toFinset := by
      rw [Finset.mem_inter, fig1Chunk2_mem_iff, BitmapContainer.mem_toFinset_iff,
        BitmapContainer.testBit_eq]
      refine ⟨by simp, ?_⟩
      have hwi : wordIdx (0 : Fin (2 ^ 16)) = 0 := by ext; simp [val_wordIdx]
      have hbi : (bitIdx (0 : Fin (2 ^ 16))).val = 0 := by simp [val_bitIdx]
      rw [hbi]
      change (if wordIdx (0 : Fin (2 ^ 16)) = 0 then BitVec.allOnes 64 else oddMask64).getLsbD 0 =
        true
      rw [hwi]
      decide
    have hwf_c : (bitmapAnd fig1Chunk2 almostOddBitmap).WellFormed :=
      bitmapAnd_wellFormed ⟨0, h0_mem⟩
    rw [Container.WellFormed.isArray_iff_card_le hwf_c,
      Container.card_eq_card_toFinset hwf_c, bitmapAnd_toFinset]
    have hsub : fig1Chunk2.toFinset ∩ almostOddBitmap.toFinset ⊆
        Finset.univ.filter (fun v : Fin (2 ^ 16) ↦ v.val < 64) := by
      intro v hv
      rw [Finset.mem_inter, fig1Chunk2_mem_iff, BitmapContainer.mem_toFinset_iff,
        BitmapContainer.testBit_eq] at hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_contra hge
      have hwi : wordIdx v ≠ 0 := by
        intro h; have := congrArg Fin.val h; rw [val_wordIdx] at this; omega
      have hodd : oddMask64.getLsbD (bitIdx v).val = true := by
        simpa [almostOddBitmap, hwi] using hv.2
      rw [getLsbD_oddMask64, decide_eq_true_eq, val_bitIdx] at hodd
      omega
    have hle64 : (Finset.univ.filter (fun v : Fin (2 ^ 16) ↦ v.val < 64)).card ≤ 64 := by
      have himg : (Finset.univ.filter (fun v : Fin (2 ^ 16) ↦ v.val < 64)).image Fin.val ⊆
          Finset.range 64 := by
        intro n hn
        rw [Finset.mem_image] at hn
        rcases hn with ⟨v, hv, rfl⟩
        rw [Finset.mem_range]
        exact (Finset.mem_filter.mp hv).2
      calc _ = ((Finset.univ.filter (fun v : Fin (2 ^ 16) ↦ v.val < 64)).image Fin.val).card :=
            (Finset.card_image_of_injective _ Fin.val_injective).symm
        _ ≤ (Finset.range 64).card := Finset.card_le_card himg
        _ = 64 := Finset.card_range 64
    have hle := le_trans (Finset.card_le_card hsub) hle64
    simp only [roaringThreshold_eq]; omega
  have hgallop_wf : (gallopingAnd fig1Chunk0 compChunk0).WellFormed := by
    have hs1 := (ArrayContainer.wellFormed_iff.mp fig1Chunk0_wellFormed).1
    have hs2 := (ArrayContainer.wellFormed_iff.mp compChunk0_wellFormed).1
    have hsorted := gallopingAnd_sorted hs1 hs2
    have hfin := gallopingAnd_toFinset hs1 hs2
    have hcard : (gallopingAnd fig1Chunk0 compChunk0).elems.size =
        (fig1Chunk0.toFinset ∩ compChunk0.toFinset).card := by
      rw [← hfin, ← ArrayContainer.card_eq_size, ArrayContainer.card_eq_card_toFinset hsorted]
    have h0_mem : (⟨0, by omega⟩ : Fin (2 ^ 16)) ∈ fig1Chunk0.toFinset ∩ compChunk0.toFinset := by
      rw [Finset.mem_inter, ArrayContainer.mem_toFinset_iff, ArrayContainer.mem_toFinset_iff,
        Array.mem_toList_iff, Array.mem_toList_iff]
      exact ⟨by rw [fig1Chunk0, Array.mem_ofFn]; exact ⟨⟨0, by omega⟩, rfl⟩,
             by rw [compChunk0, Array.mem_ofFn]; exact ⟨⟨0, by omega⟩, rfl⟩⟩
    have hpos : 0 < (fig1Chunk0.toFinset ∩ compChunk0.toFinset).card :=
      Finset.card_pos.mpr ⟨_, h0_mem⟩
    have hle : (fig1Chunk0.toFinset ∩ compChunk0.toFinset).card ≤ roaringThreshold := by
      have h1 : (fig1Chunk0.toFinset ∩ compChunk0.toFinset).card ≤ fig1Chunk0.toFinset.card :=
        Finset.card_le_card Finset.inter_subset_left
      rw [← ArrayContainer.card_eq_card_toFinset hs1, ArrayContainer.card_eq_size] at h1
      exact le_trans h1 (ArrayContainer.wellFormed_iff.mp fig1Chunk0_wellFormed).2.2
    rw [ArrayContainer.wellFormed_iff]
    exact ⟨hsorted, by omega, by omega⟩
  have hxEven_and : xEven ∈ (roaringAnd figure1Roaring companionRoaring).toFinset := by
    rw [toFinset_roaringAnd hwf1 hwf2, Finset.mem_inter]
    refine ⟨?_, ?_⟩
    · rw [figure1Roaring_mem_iff]
      exact Or.inr (Or.inr ⟨by simp [xEven], by simp [xEven], by simp [xEven]⟩)
    · rw [RoaringBitmap.mem_toFinset_iff]
      refine ⟨⟨⟨2, by omega⟩, .bitmap compChunk2⟩, by simp [companionRoaring],
        by ext; simp [xEven, val_high16], ?_⟩
      rw [Container.toFinset_bitmap, BitmapContainer.mem_toFinset_iff, BitmapContainer.testBit_eq]
      change threeQuarterMask64.getLsbD (bitIdx (low16 xEven)).val = true
      rw [getLsbD_threeQuarterMask64, decide_eq_true_eq, val_bitIdx, val_low16]
      simp [xEven]
  have hR : ∀ B ∈ [figure1Roaring, companionRoaring], B.WellFormed := by
    intro B hB
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hB
    rcases hB with rfl | rfl
    · exact hwf1
    · exact hwf2
  have hhor_eq : (horizontalOr [figure1Roaring, companionRoaring]).toFinset =
      (roaringOr figure1Roaring companionRoaring).toFinset := by
    ext x
    rw [mem_horizontalOr_iff hR, toFinset_roaringOr hwf1 hwf2, Finset.mem_union]
    simp
  refine ⟨hwf1, hwf2, hwfOdd,
    (RoaringBitmap.contains_iff_mem hwf1 x62).mpr hx62_in,
    by cases hc : figure1Roaring.contains x63
       · rfl
       · exact absurd ((RoaringBitmap.contains_iff_mem hwf1 x63).mp hc) hx63_out,
    RoaringBitmap.insert_wellFormed hwf1 x63,
    RoaringBitmap.remove_wellFormed hwf1 x62,
    hrank62, hsel1,
    by rw [extractSetBits_length, bitCount_evenMask64],
    by rw [extractSetBitsSteps_eq_bitCount, bitCount_evenMask64],
    bitmapOr_wellFormed fig1Chunk2_wellFormed compChunk2,
    hand_dense,
    hand_sparse,
    hgallop_wf,
    roaringOr_wellFormed hwf1 hwf2,
    roaringAnd_wellFormed hwf1 hwf2,
    hxEven_and,
    horizontalOr_wellFormed hR,
    hhor_eq⟩

end Papers.arxiv_1402_6407
