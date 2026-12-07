module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ragnar Groot Koerkamp, "PtrHash: Minimal
   Perfect Hashing at RAM Throughput", arXiv:2502.15539, https://arxiv.org/abs/2502.15539, DOI:
   https://doi.org/10.4230/LIPIcs.SEA.2025.21. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.Dictionary.KickTree.Metadata
public import Mathlib.Basic.Real.Basic

import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.BitVec
import CslibFrontier.Foundations.Data.BitString.Positions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# CacheLineEF: Per-Cacheline Elias-Fano Compressed Monotone Arrays

Formalization of the CacheLineEF data structure from Section 3.4 (*Remapping using CacheLineEF*,
Eq. `(5)` `eq:clef`, `main.tex:620–675`) of Ragnar Groot Koerkamp, *PtrHash: Minimal Perfect
Hashing at RAM Throughput* (`arXiv:2502.15539`), building directly on upstream
`Cslib.DataStructure.Dictionary.KickTree.FourRussians.{popcount, select1}` and
`Cslib.BitString.positions`.

## Main definitions

- `CacheLineEFChunk`: exact 64-byte (`32 + 128 + 44 × 8 = 512` bits) cache-line chunk storing a
  32-bit base offset, a 128-bit unary relative-high bitvector, and 44 trailing 8-bit low parts.
- `CacheLineEFChunk.encode` / `CacheLineEFChunk.lookup`: encoding and single-cacheline lookup via
  `FourRussians.select1 128`.
- `select1Split128` / `CacheLineEFChunk.lookupSplit`: two-half 64-bit `popcount` + `select1`
  implementation (`main.tex:659–661`).
- `CacheLineEF`: multi-chunk compressed array splitting `M` monotone values into `⌈M / 44⌉`
  chunks (`main.tex:623–624`).

## Main results

- `clef_layout_bits` and `clef_bits_per_value`: exact 64-byte (`512`-bit) layout and
  `128 / 11 ≈ 11.6` bits/value (`main.tex:627, 643–648, 664`).
- `clef_decomp`: exact decomposition identity Eq. `(5)` (`main.tex:633–640`).
- `strictMono_clefBitPos`, `clefBitPos_lt_128_of_span_le`, `clefBitPos_lt_128_of_avg_stride_le_500`,
  and `exists_clefBitPos_overflow_21505`: distinctness of the unary bit positions, the exact
  worst-case span guarantee `21_504 = (128 - 44) · 2^8`, the average-stride-`500` sufficiency, and
  sharpness at span `21_505` (`main.tex:625–626, 644–646, 670–671`).
- `select1Split128_eq_select1`: exact equivalence between the 64-bit popcount-split lookup and
  128-bit `FourRussians.select1`.
- `CacheLineEFChunk.popcount_encode_upper` and `CacheLineEFChunk.lookup_encode`: exact popcount
  (`44` set bits for full chunks) and lossless round-trip recovery for every chunk.
- `CacheLineEF.lookup_encode`: full multi-chunk lossless round-trip correctness.
-/

public section

namespace Papers.arxiv_2502_15539

open Cslib
open Cslib.DataStructure.Dictionary.KickTree

/-! ### Constants, Byte Layout, and Decomposition Identity (`main.tex:623–671`) -/

/-- Number of values per CacheLineEF chunk (`C = 44`, `main.tex:624`). -/
abbrev clefChunkSize : ℕ := 44

/-- Number of low bits stored directly per value (`8`, `main.tex:630`). -/
abbrev clefLowBits : ℕ := 8

/-- Number of bits in the chunk base offset (`32`, `main.tex:643`). -/
abbrev clefOffsetBits : ℕ := 32

/-- Number of bits in the unary relative-high bitvector (`128`, `main.tex:644`). -/
abbrev clefUpperBits : ℕ := 128

/-- Byte size of one CacheLineEF chunk (one 64-byte CPU cache line, `main.tex:627`). -/
abbrev clefBytes : ℕ := 64

/-- Worst-case guaranteed value span `(128 - 44) · 2^8 = 21_504` of a full 44-element chunk
(`main.tex:670–671`). -/
abbrev clefMaxSpan : ℕ := (clefUpperBits - clefChunkSize) * 2 ^ clefLowBits

/-- Exact cache-line bit budget: `32 + 128 + 44 · 8 = 512 = 64 · 8` bits (`main.tex:627, 643–648`).
-/
theorem clef_layout_bits :
    clefOffsetBits + clefUpperBits + clefChunkSize * clefLowBits = clefBytes * 8 := by
  decide

/-- Exact space usage per value in a full CacheLineEF chunk: `64 / 44 · 8 = 128 / 11 ≈ 11.6`
bits/value (`main.tex:664`). -/
theorem clef_bits_per_value :
    (clefBytes : ℝ) / (clefChunkSize : ℝ) * 8 = (128 : ℝ) / 11 ∧
      (116 : ℝ) / 10 < (clefBytes : ℝ) / (clefChunkSize : ℝ) * 8 ∧
      (clefBytes : ℝ) / (clefChunkSize : ℝ) * 8 < (1164 : ℝ) / 100 := by
  refine ⟨?_, ?_, ?_⟩ <;> norm_num

/-- Equation `(5)` (`eq:clef`, `main.tex:633–640`): exact base-offset, relative-high, and low-bit
decomposition of `vᵢ` relative to `v₀ ≤ vᵢ`. -/
theorem clef_decomp {v₀ vᵢ : ℕ} (h : v₀ ≤ vᵢ) :
    vᵢ = 2 ^ 8 * (v₀ / 2 ^ 8) + 2 ^ 8 * (vᵢ / 2 ^ 8 - v₀ / 2 ^ 8) + vᵢ % 2 ^ 8 := by
  have hdiv0 : v₀ / 2 ^ 8 ≤ vᵢ / 2 ^ 8 := Nat.div_le_div_right h
  have hmod := Nat.div_add_mod vᵢ (2 ^ 8)
  have hsub : v₀ / 2 ^ 8 + (vᵢ / 2 ^ 8 - v₀ / 2 ^ 8) = vᵢ / 2 ^ 8 := Nat.add_sub_of_le hdiv0
  have hmul : 2 ^ 8 * (v₀ / 2 ^ 8) + 2 ^ 8 * (vᵢ / 2 ^ 8 - v₀ / 2 ^ 8) = 2 ^ 8 * (vᵢ / 2 ^ 8) := by
    rw [← Nat.mul_add, hsub]
  omega

/-- Unary bit position `i + ⌊vᵢ / 2^8⌋ - ⌊v₀ / 2^8⌋` set in the 128-bit relative-high word
(`main.tex:644–645`). -/
@[expose] def clefBitPos {m : ℕ} (v : Fin m → ℕ) (hm : 0 < m) (i : Fin m) : ℕ :=
  i.val + (v i / 2 ^ 8 - v ⟨0, hm⟩ / 2 ^ 8)

/-- Since `v` is non-decreasing, the unary bit positions `clefBitPos v hm` are strictly increasing
and hence all `m` indices set distinct bits (`main.tex:646`). -/
theorem strictMono_clefBitPos {m : ℕ} {v : Fin m → ℕ} (hm : 0 < m) (hv : Monotone v) :
    StrictMono (clefBitPos v hm) := by
  intro i j hij
  have hdiv : v i / 2 ^ 8 ≤ v j / 2 ^ 8 := Nat.div_le_div_right (hv hij.le)
  have h0i : v ⟨0, hm⟩ / 2 ^ 8 ≤ v i / 2 ^ 8 :=
    Nat.div_le_div_right (hv (show (⟨0, hm⟩ : Fin m) ≤ i from Nat.zero_le i.val))
  dsimp [clefBitPos]
  have hval : i.val < j.val := hij
  omega

/-- Necessary and sufficient condition for all `m` unary bit positions to fit in `128` bits. -/
theorem clefBitPos_lt_128_iff {m : ℕ} {v : Fin m → ℕ} (hm : 0 < m) (hm44 : m ≤ 44)
    (hv : Monotone v) :
    (∀ i : Fin m, clefBitPos v hm i < 128) ↔
      v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ / 2 ^ 8 - v ⟨0, hm⟩ / 2 ^ 8 ≤ 128 - m := by
  constructor
  · intro hall
    have hlast := hall ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩
    dsimp [clefBitPos] at hlast
    omega
  · intro hbound i
    have hle : clefBitPos v hm i ≤ clefBitPos v hm ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ := by
      have hi_le : i ≤ ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ := by
        change i.val ≤ m - 1
        omega
      exact (strictMono_clefBitPos hm hv).monotone hi_le
    dsimp [clefBitPos] at hle ⊢
    omega

/-- Exact worst-case span guarantee (`main.tex:670–671`): if `v_{m-1} - v_0 ≤ (128 - m) · 2^8`
(for `m = 44`, `v_{43} - v_0 ≤ 21_504`), every unary bit position fits in `128` bits. -/
theorem clefBitPos_lt_128_of_span_le {m : ℕ} {v : Fin m → ℕ} (hm : 0 < m) (hm44 : m ≤ 44)
    (hv : Monotone v)
    (hspan : v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ - v ⟨0, hm⟩ ≤ (128 - m) * 2 ^ 8) :
    ∀ i : Fin m, clefBitPos v hm i < 128 := by
  rw [clefBitPos_lt_128_iff hm hm44 hv]
  have h0le : v ⟨0, hm⟩ ≤ v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ :=
    hv (show (⟨0, hm⟩ : Fin m) ≤ ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ from Nat.zero_le _)
  have hdiv0 := Nat.div_add_mod (v ⟨0, hm⟩) (2 ^ 8)
  have hmod0 := Nat.mod_lt (v ⟨0, hm⟩) (Nat.two_pow_pos 8)
  have hdiv1 := Nat.div_add_mod (v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) (2 ^ 8)
  have hmod1 := Nat.mod_lt (v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩) (Nat.two_pow_pos 8)
  omega

/-- Average-stride guarantee (`main.tex:625–626, 671`): for a full 44-element chunk, if the average
difference between adjacent values is at most `500`, then `v_{43} - v_0 ≤ 21_500 ≤ 21_504` and all
unary bit positions fit in `128` bits. -/
theorem clefBitPos_lt_128_of_avg_stride_le_500 {v : Fin 44 → ℕ} (hv : Monotone v)
    (hstride : ((v ⟨43, by omega⟩ - v ⟨0, by omega⟩ : ℕ) : ℝ) / 43 ≤ 500) :
    ∀ i : Fin 44, clefBitPos v (by omega) i < 128 := by
  apply clefBitPos_lt_128_of_span_le (by omega) le_rfl hv
  have hreal : ((v ⟨43, by omega⟩ - v ⟨0, by omega⟩ : ℕ) : ℝ) ≤ 21500 := by linarith
  have hnat : v ⟨43, by omega⟩ - v ⟨0, by omega⟩ ≤ 21500 := by exact_mod_cast hreal
  change v ⟨43, by omega⟩ - v ⟨0, by omega⟩ ≤ (128 - 44) * 2 ^ 8
  have hcap : (128 - 44) * 2 ^ 8 = 21504 := by decide
  rw [hcap]
  omega

/-- Sharpness of the `21_504` span bound (`main.tex:670–671`): at span `21_505` (only `1` above
`clefMaxSpan`), a monotone 44-element chunk can overflow bit position `128`. -/
theorem exists_clefBitPos_overflow_21505 :
    ∃ v : Fin 44 → ℕ, Monotone v ∧
      v ⟨43, by omega⟩ - v ⟨0, by omega⟩ = clefMaxSpan + 1 ∧
      clefBitPos v (by omega) ⟨43, by omega⟩ = 128 := by
  refine ⟨fun i ↦ if i.val < 43 then 255 else 21760, ?_, ?_, ?_⟩
  · intro i j hij
    have hval : i.val ≤ j.val := hij
    dsimp only
    split_ifs <;> omega
  · decide
  · decide

/-! ### Sorted-Positions Uniqueness and 64-Bit Popcount-Split `select1` -/

private theorem list_eq_of_pairwise_lt_of_mem_iff {α : Type*} [LinearOrder α] :
    ∀ {l₁ l₂ : List α}, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ x, x ∈ l₁ ↔ x ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hmem => by
    have := (hmem b).mpr (List.mem_cons_self)
    cases this
  | a :: _, [], _, _, hmem => by
    have := (hmem a).mp (List.mem_cons_self)
    cases this
  | a :: as, b :: bs, ha, hb, hmem => by
    obtain ⟨ha_lt, has⟩ := List.pairwise_cons.mp ha
    obtain ⟨hb_lt, hbs⟩ := List.pairwise_cons.mp hb
    have hab : a = b := by
      have ha_in : a ∈ b :: bs := (hmem a).mp List.mem_cons_self
      have hb_in : b ∈ a :: as := (hmem b).mpr List.mem_cons_self
      rcases List.mem_cons.mp ha_in with rfl | ha_bs
      · rfl
      · rcases List.mem_cons.mp hb_in with rfl | hb_as
        · rfl
        · exact absurd ((hb_lt a ha_bs).trans (ha_lt b hb_as)) (lt_irrefl b)
    subst hab
    congr 1
    apply list_eq_of_pairwise_lt_of_mem_iff has hbs
    intro x
    constructor
    · intro hx
      have hx' : x ∈ a :: bs := (hmem x).mp (List.mem_cons_of_mem a hx)
      rcases List.mem_cons.mp hx' with rfl | hxb
      · exact absurd (ha_lt x hx) (lt_irrefl x)
      · exact hxb
    · intro hx
      have hx' : x ∈ a :: as := (hmem x).mpr (List.mem_cons_of_mem a hx)
      rcases List.mem_cons.mp hx' with rfl | hxa
      · exact absurd (hb_lt x hx) (lt_irrefl x)
      · exact hxa

private theorem positions_eq_ofFn_of_strictMono {B m : ℕ} {f : Fin m → Fin B}
    (hf : StrictMono f) {x : BitString B}
    (hx : ∀ b : Fin B, x b = true ↔ ∃ i : Fin m, f i = b) :
    BitString.positions x = List.ofFn f := by
  apply list_eq_of_pairwise_lt_of_mem_iff (BitString.pairwise_positions x)
    (List.pairwise_ofFn.mpr hf)
  intro b
  rw [BitString.mem_positions, hx b, List.mem_ofFn]

/-- Two-half 64-bit `select1` on a 128-bit word (`main.tex:659–661`): uses `popcount` on the low
64 bits to branch into the low or high 64-bit half, then applies 64-bit `select1`. -/
@[expose] def select1Split128 (w : BitVec 128) (k : ℕ) : Option (Fin 128) :=
  let lo : BitVec 64 := w.truncate 64
  let hi : BitVec 64 := (w >>> 64).truncate 64
  let loCount := FourRussians.popcount 64 lo.toFin
  if k < loCount then
    (FourRussians.select1 64 lo.toFin k).map fun i ↦ ⟨i.val, by omega⟩
  else
    (FourRussians.select1 64 hi.toFin (k - loCount)).map fun i ↦ ⟨64 + i.val, by omega⟩

private theorem testBit_truncate64 (w : BitVec 128) (i : ℕ) (hi : i < 64) :
    (w.truncate 64).toFin.val.testBit i = w.toFin.val.testBit i := by
  change (w.truncate 64).toNat.testBit i = w.toNat.testBit i
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, Nat.testBit_mod_two_pow,
    decide_eq_true hi, Bool.true_and]

private theorem testBit_shift64_truncate64 (w : BitVec 128) (i : ℕ) (hi : i < 64) :
    ((w >>> 64).truncate 64).toFin.val.testBit i = w.toFin.val.testBit (64 + i) := by
  change ((w >>> 64).truncate 64).toNat.testBit i = w.toNat.testBit (64 + i)
  rw [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, Nat.testBit_mod_two_pow,
    decide_eq_true hi, Bool.true_and, BitVec.toNat_ushiftRight, Nat.testBit_shiftRight]

private theorem positions_split128 (w : BitVec 128) :
    BitString.positions ((BitString.equivFin 128).symm w.toFin) =
      (BitString.positions ((BitString.equivFin 64).symm (w.truncate 64).toFin)).map
          (fun i : Fin 64 ↦ (⟨i.val, by omega⟩ : Fin 128)) ++
        (BitString.positions ((BitString.equivFin 64).symm ((w >>> 64).truncate 64).toFin)).map
          (fun i : Fin 64 ↦ (⟨64 + i.val, by omega⟩ : Fin 128)) := by
  set loPos := BitString.positions ((BitString.equivFin 64).symm (w.truncate 64).toFin)
  set hiPos := BitString.positions ((BitString.equivFin 64).symm ((w >>> 64).truncate 64).toFin)
  have hpw_lo : (loPos.map (fun i : Fin 64 ↦ (⟨i.val, by omega⟩ : Fin 128))).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact (BitString.pairwise_positions _).imp fun h ↦ h
  have hpw_hi :
      (hiPos.map (fun i : Fin 64 ↦ (⟨64 + i.val, by omega⟩ : Fin 128))).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact (BitString.pairwise_positions _).imp fun h ↦ Nat.add_lt_add_left h 64
  have hpw_rhs :
      (loPos.map (fun i : Fin 64 ↦ (⟨i.val, by omega⟩ : Fin 128)) ++
        hiPos.map (fun i : Fin 64 ↦ (⟨64 + i.val, by omega⟩ : Fin 128))).Pairwise (· < ·) := by
    rw [List.pairwise_append]
    refine ⟨hpw_lo, hpw_hi, ?_⟩
    intro a ha b hb
    rcases List.mem_map.mp ha with ⟨i, _, rfl⟩
    rcases List.mem_map.mp hb with ⟨j, _, rfl⟩
    change i.val < 64 + j.val
    omega
  apply list_eq_of_pairwise_lt_of_mem_iff (BitString.pairwise_positions _) hpw_rhs
  intro b
  rw [BitString.mem_positions, BitString.equivFin_symm_apply, List.mem_append,
    List.mem_map, List.mem_map]
  by_cases hb : b.val < 64
  · constructor
    · intro hbit
      left
      refine ⟨⟨b.val, hb⟩, ?_, Fin.ext rfl⟩
      rw [BitString.mem_positions, BitString.equivFin_symm_apply, testBit_truncate64 w b.val hb]
      exact hbit
    · rintro (⟨i, hi, heq⟩ | ⟨j, _, heq⟩)
      · have hval : i.val = b.val := congrArg Fin.val heq
        rw [BitString.mem_positions, BitString.equivFin_symm_apply,
          testBit_truncate64 w i.val i.isLt] at hi
        rwa [← hval]
      · have hval : 64 + j.val = b.val := congrArg Fin.val heq
        omega
  · constructor
    · intro hbit
      right
      refine ⟨⟨b.val - 64, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      rw [BitString.mem_positions, BitString.equivFin_symm_apply,
        testBit_shift64_truncate64 w (b.val - 64) (by omega)]
      have hadd : 64 + (b.val - 64) = b.val := by omega
      rwa [hadd]
    · rintro (⟨i, _, heq⟩ | ⟨j, hj, heq⟩)
      · have hval : i.val = b.val := congrArg Fin.val heq
        omega
      · have hval : 64 + j.val = b.val := congrArg Fin.val heq
        rw [BitString.mem_positions, BitString.equivFin_symm_apply,
          testBit_shift64_truncate64 w j.val j.isLt] at hj
        rwa [← hval]

/-- The 64-bit `popcount`-split `select1Split128` agrees identically with 128-bit
`FourRussians.select1` on every 128-bit word and every index `k` (`main.tex:659–661`). -/
theorem select1Split128_eq_select1 (w : BitVec 128) (k : ℕ) :
    select1Split128 w k = FourRussians.select1 128 w.toFin k := by
  dsimp [select1Split128, FourRussians.select1]
  rw [positions_split128 w]
  set loPos := BitString.positions ((BitString.equivFin 64).symm (w.truncate 64).toFin)
  set hiPos := BitString.positions ((BitString.equivFin 64).symm ((w >>> 64).truncate 64).toFin)
  have hlen : FourRussians.popcount 64 (w.truncate 64).toFin = loPos.length :=
    FourRussians.popcount_eq_length_positions 64 (w.truncate 64).toFin
  rw [hlen]
  split_ifs with hlt
  · have hlt' : k < (loPos.map (fun i : Fin 64 ↦ (⟨i.val, by omega⟩ : Fin 128))).length := by
      simpa using hlt
    rw [List.getElem?_append_left hlt', List.getElem?_map]
  · have hle' : (loPos.map (fun i : Fin 64 ↦ (⟨i.val, by omega⟩ : Fin 128))).length ≤ k := by
      simpa using Nat.le_of_not_lt hlt
    rw [List.getElem?_append_right hle', List.length_map, List.getElem?_map]

/-! ### `CacheLineEFChunk` Encoding and Lookup (`main.tex:620–662`) -/

/-- A single 64-byte (`512`-bit) CacheLineEF chunk (`main.tex:627–648`, Figure 3):
- `offset`: 32-bit base high part `⌊v₀ / 2^8⌋`;
- `upper`: 128-bit unary encoding of relative high parts `⌊vᵢ / 2^8⌋ - ⌊v₀ / 2^8⌋`;
- `lower`: 44 trailing 8-bit low parts `vᵢ mod 2^8`. -/
@[ext] structure CacheLineEFChunk where
  /-- 32-bit base offset `⌊v₀ / 2^8⌋`. -/
  offset : BitVec 32
  /-- 128-bit unary-encoded relative high parts. -/
  upper : BitVec 128
  /-- 44 trailing bytes storing the 8 low bits of each value. -/
  lower : Fin 44 → BitVec 8

/-- Encode a chunk of `m` values (`1 ≤ m ≤ 44`) into a 64-byte `CacheLineEFChunk`
(`main.tex:630–648`). -/
def CacheLineEFChunk.encode (m : ℕ) (hm : 0 < m) (_hm44 : m ≤ 44) (v : Fin m → ℕ) :
    CacheLineEFChunk where
  offset := BitVec.ofNat 32 (v ⟨0, hm⟩ / 2 ^ 8)
  upper := BitString.equivBitVec (fun b : Fin 128 ↦ decide (∃ i : Fin m, clefBitPos v hm i = b.val))
  lower := fun j ↦ if h : j.val < m then BitVec.ofNat 8 (v ⟨j.val, h⟩ % 2 ^ 8) else 0#8

/-- Lookup value at position `i ∈ [44]` in a `CacheLineEFChunk` using Eq. `(5)` and
`FourRussians.select1 128` (`main.tex:656–662`). -/
def CacheLineEFChunk.lookup (c : CacheLineEFChunk) (i : Fin 44) : Option ℕ :=
  (FourRussians.select1 128 c.upper.toFin i.val).map fun pos ↦
    2 ^ 8 * c.offset.toNat + 2 ^ 8 * (pos.val - i.val) + (c.lower i).toNat

/-- Lookup value at position `i ∈ [44]` using the two-half 64-bit `popcount` + `select1` split
(`main.tex:659–661`). -/
def CacheLineEFChunk.lookupSplit (c : CacheLineEFChunk) (i : Fin 44) : Option ℕ :=
  (select1Split128 c.upper i.val).map fun pos ↦
    2 ^ 8 * c.offset.toNat + 2 ^ 8 * (pos.val - i.val) + (c.lower i).toNat

/-- `lookupSplit` produces the exact same result as `lookup`. -/
theorem CacheLineEFChunk.lookupSplit_eq_lookup (c : CacheLineEFChunk) (i : Fin 44) :
    c.lookupSplit i = c.lookup i := by
  dsimp [CacheLineEFChunk.lookupSplit, CacheLineEFChunk.lookup]
  rw [select1Split128_eq_select1]

private theorem positions_encode_upper {m : ℕ} (hm : 0 < m) (hm44 : m ≤ 44) {v : Fin m → ℕ}
    (hv : Monotone v) (hfit : ∀ i : Fin m, clefBitPos v hm i < 128) :
    BitString.positions
        ((BitString.equivFin 128).symm (CacheLineEFChunk.encode m hm hm44 v).upper.toFin) =
      List.ofFn (fun i : Fin m ↦ (⟨clefBitPos v hm i, hfit i⟩ : Fin 128)) := by
  have hf_mono : StrictMono (fun i : Fin m ↦ (⟨clefBitPos v hm i, hfit i⟩ : Fin 128)) :=
    fun i j hij ↦ strictMono_clefBitPos hm hv hij
  set x : BitString 128 := fun b : Fin 128 ↦ decide (∃ i : Fin m, clefBitPos v hm i = b.val)
  have hfin : (CacheLineEFChunk.encode m hm hm44 v).upper.toFin = BitString.equivFin 128 x := by
    apply Fin.ext
    simpa [CacheLineEFChunk.encode, x] using BitString.toNat_equivBitVec_eq_equivFin x
  rw [hfin, Equiv.symm_apply_apply]
  apply positions_eq_ofFn_of_strictMono hf_mono
  intro b
  simp only [x, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, Fin.ext hi⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, congrArg Fin.val hi⟩

/-- The 32-bit base offset stored by `CacheLineEFChunk.encode` is `⌊v₀ / 2^8⌋` (`main.tex:643`). -/
theorem CacheLineEFChunk.offset_encode {m : ℕ} (hm : 0 < m) (hm44 : m ≤ 44) (v : Fin m → ℕ) :
    (CacheLineEFChunk.encode m hm hm44 v).offset = BitVec.ofNat 32 (v ⟨0, hm⟩ / 2 ^ 8) := by
  rfl

/-- Popcount of the 128-bit relative-high word equals the chunk length `m` (in particular, `44`
set bits for a full chunk, `main.tex:646`). -/
theorem CacheLineEFChunk.popcount_encode_upper {m : ℕ} (hm : 0 < m) (hm44 : m ≤ 44)
    {v : Fin m → ℕ} (hv : Monotone v) (hfit : ∀ i : Fin m, clefBitPos v hm i < 128) :
    FourRussians.popcount 128 (CacheLineEFChunk.encode m hm hm44 v).upper.toFin = m := by
  rw [FourRussians.popcount_eq_length_positions, positions_encode_upper hm hm44 hv hfit,
    List.length_ofFn]

/-- Exact `select1` recovery on an encoded CacheLineEF chunk: the `i`-th 1-bit sits at position
`i + ⌊vᵢ / 2^8⌋ - ⌊v₀ / 2^8⌋` (`main.tex:658–659`). -/
theorem CacheLineEFChunk.select1_encode_upper {m : ℕ} (hm : 0 < m) (hm44 : m ≤ 44)
    {v : Fin m → ℕ} (hv : Monotone v) (hfit : ∀ i : Fin m, clefBitPos v hm i < 128) (i : Fin m) :
    FourRussians.select1 128 (CacheLineEFChunk.encode m hm hm44 v).upper.toFin i.val =
      some ⟨clefBitPos v hm i, hfit i⟩ := by
  rw [FourRussians.select1, positions_encode_upper hm hm44 hv hfit, List.getElem?_ofFn]
  simp [i.isLt]

/-- Main CacheLineEF chunk round-trip correctness theorem (`main.tex:630–662`):
for any monotone sequence `v : Fin m → ℕ` (`1 ≤ m ≤ 44`) with 40-bit base value `v₀ < 2^40`
and relative high spread `⌊v_{m-1}/2^8⌋ - ⌊v₀/2^8⌋ ≤ 128 - m`, lookup recovers `v i` exactly for
every `i : Fin m`. -/
theorem CacheLineEFChunk.lookup_encode {m : ℕ} (hm : 0 < m) (hm44 : m ≤ 44) {v : Fin m → ℕ}
    (hv : Monotone v) (h40 : v ⟨0, hm⟩ < 2 ^ 40)
    (hhigh : v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ / 2 ^ 8 - v ⟨0, hm⟩ / 2 ^ 8 ≤ 128 - m)
    (i : Fin m) :
    (CacheLineEFChunk.encode m hm hm44 v).lookup ⟨i.val, lt_of_lt_of_le i.isLt hm44⟩ =
      some (v i) := by
  have hfit : ∀ j : Fin m, clefBitPos v hm j < 128 :=
    (clefBitPos_lt_128_iff hm hm44 hv).mpr hhigh
  dsimp [CacheLineEFChunk.lookup]
  rw [CacheLineEFChunk.select1_encode_upper hm hm44 hv hfit i]
  simp only [Option.map_some, Option.some.injEq]
  dsimp [CacheLineEFChunk.encode]
  simp only [i.isLt, ↓reduceIte]
  have hoff_lt : v ⟨0, hm⟩ / 256 < 2 ^ 32 := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 256)]
    exact h40
  have hoff : (BitVec.ofNat 32 (v ⟨0, hm⟩ / 256)).toNat = v ⟨0, hm⟩ / 256 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt]
  have hlow : (BitVec.ofNat 8 (v i % 256)).toNat = v i % 256 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.mod_lt _ (by omega : 0 < 256))]
  rw [hoff, hlow]
  have hpos_sub : clefBitPos v hm i - i.val = v i / 256 - v ⟨0, hm⟩ / 256 := by
    dsimp [clefBitPos]
    omega
  rw [hpos_sub]
  exact (clef_decomp (hv (show (⟨0, hm⟩ : Fin m) ≤ i from Nat.zero_le i.val))).symm

/-- Chunk round-trip correctness under the worst-case span condition `v_{m-1} - v₀ ≤ (128-m) · 2^8`
(`21_504` for full chunks, `main.tex:670–671`). -/
theorem CacheLineEFChunk.lookup_encode_of_span_le {m : ℕ} (hm : 0 < m) (hm44 : m ≤ 44)
    {v : Fin m → ℕ} (hv : Monotone v) (h40 : v ⟨0, hm⟩ < 2 ^ 40)
    (hspan : v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ - v ⟨0, hm⟩ ≤ (128 - m) * 2 ^ 8)
    (i : Fin m) :
    (CacheLineEFChunk.encode m hm hm44 v).lookup ⟨i.val, lt_of_lt_of_le i.isLt hm44⟩ =
      some (v i) := by
  have hfit := clefBitPos_lt_128_of_span_le hm hm44 hv hspan
  exact CacheLineEFChunk.lookup_encode hm hm44 hv h40
    ((clefBitPos_lt_128_iff hm hm44 hv).mp hfit) i

/-- Full-chunk round-trip correctness under the paper's average-stride-`500` assumption
(`main.tex:625–626, 671`). -/
theorem CacheLineEFChunk.lookup_encode_of_avg_stride_le_500 {v : Fin 44 → ℕ} (hv : Monotone v)
    (h40 : v ⟨0, by omega⟩ < 2 ^ 40)
    (hstride : ((v ⟨43, by omega⟩ - v ⟨0, by omega⟩ : ℕ) : ℝ) / 43 ≤ 500) (i : Fin 44) :
    (CacheLineEFChunk.encode 44 (by omega) le_rfl v).lookup i = some (v i) := by
  have hfit := clefBitPos_lt_128_of_avg_stride_le_500 hv hstride
  exact CacheLineEFChunk.lookup_encode (by omega) le_rfl hv h40
    ((clefBitPos_lt_128_iff (by omega) le_rfl hv).mp hfit) i

/-! ### Multi-Chunk `CacheLineEF` Array (`main.tex:623–628`) -/

/-- Multi-chunk CacheLineEF structure storing a monotone sequence of `len` integers as
`⌈len / 44⌉` 64-byte `CacheLineEFChunk`s (`main.tex:623–628`). -/
@[ext] structure CacheLineEF (len : ℕ) where
  /-- Array of 64-byte chunks of up to 44 values each. -/
  chunks : Fin ((len + 43) / 44) → CacheLineEFChunk

/-- Chunk length of the `c`-th chunk in a sequence of total length `M`. -/
@[expose] def clefSliceLen (M : ℕ) (c : Fin ((M + 43) / 44)) : ℕ :=
  min 44 (M - 44 * c.val)

/-- Every chunk in a sequence of length `M` is nonempty. -/
theorem clefSliceLen_pos (M : ℕ) (c : Fin ((M + 43) / 44)) :
    0 < clefSliceLen M c := by
  have hc : c.val < (M + 43) / 44 := c.isLt
  have hlt : 44 * c.val < M := by
    have h1 : (c.val + 1) * 44 ≤ M + 43 := by
      have := (Nat.le_div_iff_mul_le (by omega : 0 < 44)).mp (Nat.succ_le_of_lt hc)
      omega
    omega
  dsimp [clefSliceLen]
  omega

/-- Every chunk has at most `44` elements. -/
theorem clefSliceLen_le (M : ℕ) (c : Fin ((M + 43) / 44)) :
    clefSliceLen M c ≤ 44 :=
  Nat.min_le_left 44 _

/-- Encode a monotone array `F : Fin M → ℕ` into a multi-chunk `CacheLineEF M` (`main.tex:623–628`).
-/
def CacheLineEF.encode (M : ℕ) (F : Fin M → ℕ) : CacheLineEF M where
  chunks := fun c ↦
    CacheLineEFChunk.encode (clefSliceLen M c) (clefSliceLen_pos M c) (clefSliceLen_le M c)
      fun i ↦ F ⟨44 * c.val + i.val, by
        have hi : i.val < min 44 (M - 44 * c.val) := i.isLt
        omega⟩

/-- Lookup index `j : Fin len` in a multi-chunk `CacheLineEF len` by reading chunk `⌊j / 44⌋` at
offset `j mod 44` (`main.tex:623–628, 656–662`). -/
def CacheLineEF.lookup {len : ℕ} (ef : CacheLineEF len) (j : Fin len) : Option ℕ :=
  let c : Fin ((len + 43) / 44) := ⟨j.val / 44, by
    have hj : j.val < len := j.isLt
    have h1 : j.val / 44 * 44 ≤ j.val := Nat.div_mul_le_self j.val 44
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 44)]
    omega⟩
  let off : Fin 44 := ⟨j.val % 44, Nat.mod_lt _ (by omega)⟩
  (ef.chunks c).lookup off

/-- Start index `44 · c` of chunk `c` is strictly less than `M`. -/
theorem clefChunkStart_lt (M : ℕ) (c : Fin ((M + 43) / 44)) : 44 * c.val < M := by
  have hpos := clefSliceLen_pos M c
  have hle : clefSliceLen M c ≤ M - 44 * c.val := Nat.min_le_right 44 _
  omega

/-- End index `44 · c + (clefSliceLen M c - 1)` of chunk `c` is strictly less than `M`. -/
theorem clefChunkEnd_lt (M : ℕ) (c : Fin ((M + 43) / 44)) :
    44 * c.val + (clefSliceLen M c - 1) < M := by
  have hpos := clefSliceLen_pos M c
  have hle : clefSliceLen M c ≤ M - 44 * c.val := Nat.min_le_right 44 _
  omega

/-- Chunk-level span condition for a multi-chunk array `F : Fin M → ℕ`: every chunk's relative
high spread fits in `128 - chunkLen` unary bits. -/
def CacheLineEF.FitsChunks (M : ℕ) (F : Fin M → ℕ) : Prop :=
  ∀ c : Fin ((M + 43) / 44),
    F ⟨44 * c.val + (clefSliceLen M c - 1), clefChunkEnd_lt M c⟩ / 2 ^ 8 -
      F ⟨44 * c.val, clefChunkStart_lt M c⟩ / 2 ^ 8 ≤ 128 - clefSliceLen M c

/-- Multi-chunk CacheLineEF lossless round-trip correctness theorem (`main.tex:623–662`):
for any monotone array `F : Fin M → ℕ` of 40-bit integers satisfying `FitsChunks M F`,
`CacheLineEF.lookup` on `CacheLineEF.encode M F` recovers `F j` for every `j : Fin M`. -/
theorem CacheLineEF.lookup_encode {M : ℕ} {F : Fin M → ℕ} (hF : Monotone F)
    (h40 : ∀ j : Fin M, F j < 2 ^ 40) (hfit : CacheLineEF.FitsChunks M F) (j : Fin M) :
    (CacheLineEF.encode M F).lookup j = some (F j) := by
  set c : Fin ((M + 43) / 44) := ⟨j.val / 44, by
    have hj : j.val < M := j.isLt
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < 44)]
    omega⟩
  set m := clefSliceLen M c
  have hm : 0 < m := clefSliceLen_pos M c
  have hm44 : m ≤ 44 := clefSliceLen_le M c
  have hmod_lt : j.val % 44 < m := by
    have hdiv := Nat.div_add_mod j.val 44
    have hmod := Nat.mod_lt j.val (by omega : 0 < 44)
    have hj : j.val < M := j.isLt
    dsimp [m, clefSliceLen, c]
    omega
  set v : Fin m → ℕ := fun i ↦ F ⟨44 * c.val + i.val, by
    have hi : i.val < min 44 (M - 44 * c.val) := i.isLt
    omega⟩
  have hv_mono : Monotone v := by
    intro a b hab
    apply hF
    change 44 * c.val + a.val ≤ 44 * c.val + b.val
    have hval : a.val ≤ b.val := hab
    omega
  have hv40 : v ⟨0, hm⟩ < 2 ^ 40 := h40 _
  have hvhigh : v ⟨m - 1, Nat.sub_lt hm Nat.zero_lt_one⟩ / 2 ^ 8 - v ⟨0, hm⟩ / 2 ^ 8 ≤ 128 - m := by
    simpa [v, m] using hfit c
  have hchunk := CacheLineEFChunk.lookup_encode hm hm44 hv_mono hv40 hvhigh ⟨j.val % 44, hmod_lt⟩
  have hidx : (⟨44 * c.val + j.val % 44, by
      have : j.val % 44 < min 44 (M - 44 * c.val) := hmod_lt
      omega⟩ : Fin M) = j := by
    ext
    dsimp [c]
    have := Nat.div_add_mod j.val 44
    omega
  simpa [CacheLineEF.lookup, CacheLineEF.encode, v, c, m, hidx] using hchunk

/-- Sufficient uniform span bound for multi-chunk `CacheLineEF`: if every chunk has value span at
most `21_504` (`clefMaxSpan`), then `CacheLineEF.FitsChunks M F` holds. -/
theorem CacheLineEF.fitsChunks_of_chunk_span_le {M : ℕ} {F : Fin M → ℕ} (hF : Monotone F)
    (hspan : ∀ c : Fin ((M + 43) / 44),
      F ⟨44 * c.val + (clefSliceLen M c - 1), clefChunkEnd_lt M c⟩ -
        F ⟨44 * c.val, clefChunkStart_lt M c⟩ ≤ clefMaxSpan) :
    CacheLineEF.FitsChunks M F := by
  intro c
  set m := clefSliceLen M c
  have hm : 0 < m := clefSliceLen_pos M c
  have hm44 : m ≤ 44 := clefSliceLen_le M c
  have hspan_m :
      F ⟨44 * c.val + (m - 1), clefChunkEnd_lt M c⟩ -
        F ⟨44 * c.val, clefChunkStart_lt M c⟩ ≤ (128 - m) * 2 ^ 8 :=
    Nat.le_trans (hspan c)
      (Nat.mul_le_mul_right (2 ^ 8) (by dsimp [clefUpperBits, clefChunkSize]; omega))
  set v : Fin m → ℕ := fun i ↦ F ⟨44 * c.val + i.val, by
    have hi : i.val < min 44 (M - 44 * c.val) := i.isLt
    omega⟩
  have hv_mono : Monotone v := by
    intro a b hab
    apply hF
    change 44 * c.val + a.val ≤ 44 * c.val + b.val
    have hval : a.val ≤ b.val := hab
    omega
  have hfit := clefBitPos_lt_128_of_span_le hm hm44 hv_mono (by simpa [v] using hspan_m)
  simpa [v] using (clefBitPos_lt_128_iff hm hm44 hv_mono).mp hfit

end Papers.arxiv_2502_15539

end
