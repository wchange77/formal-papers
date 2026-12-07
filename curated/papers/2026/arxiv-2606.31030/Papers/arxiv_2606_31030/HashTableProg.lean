module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gonzalo Navarro, Francisco Olivares,
   "Optimal-Time Contextual Pattern Matching in Compressed Space", arXiv:2606.31030,
   https://arxiv.org/abs/2606.31030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31030.HashTable
public import CslibFrontier.Computability.WordRAM.Structured
public import CslibFrontier.Computability.WordRAM.SymbolicExec
public import CslibFrontier.Computability.WordRAM.Notation

import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.WramOmega
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Bitwise

/-!
# Word-RAM Memory Representation and `O(1)` Lookup Program for FKS Tables

This module lays out `Papers.arxiv_2606_31030.FKS.Table` in flat word-RAM memory (`Table.Rep`,
`Table.Rep.congr`, and `Table.writeMem`) and verifies a fixed 24-register `Code .standard` lookup
program (`lookupCode`) running in at most 115 standard word-RAM instructions for every `w ≥ 4`.

## Main definitions

* `Papers.arxiv_2606_31030.FKS.Table.slotBase`: starting address of bucket `j`'s secondary slots.
* `Papers.arxiv_2606_31030.FKS.Table.Rep`: flat word-RAM memory representation predicate.
* `Papers.arxiv_2606_31030.FKS.Table.writeMem`: writes a table into `[base, base + T.span)`.
* `Papers.arxiv_2606_31030.FKS.Reg`: caller-visible input/output register indices.
* `Papers.arxiv_2606_31030.FKS.lookupCode`: 24-register standard word-RAM lookup subroutine.

## Main results

* `Papers.arxiv_2606_31030.FKS.Table.rep_writeMem`, `Table.writeMem_fits`, `Table.Rep.congr`:
  concrete bounded word-RAM realization and memory-frame invariance.
* `Papers.arxiv_2606_31030.FKS.lookupCode_spec`: worst-case `O(1)` (`≤ 115` instructions) exact
  lookup preserving memory, `Reg.base`, and `Reg.key`.
-/

public section

namespace Papers.arxiv_2606_31030.FKS

open Cslib.WordRAM Finset

/-! ## Flat word-RAM memory layout -/

/-- Starting address of bucket `j`'s secondary slot array (4 words per slot). -/
@[expose] def Table.slotBase {w : ℕ} {entries : List Entry} (T : Table w entries)
    (base : ℕ) (j : Fin (2 ^ T.topLog)) : ℕ :=
  base + 10 + 3 * 2 ^ T.topLog +
    4 * ∑ i ∈ Finset.univ.filter (· < j), T.bucketSlots i

private theorem Table.slotBase_add_le_span {w : ℕ} {entries : List Entry}
    (T : Table w entries) (hempty : entries ≠ []) (base : ℕ) (j : Fin (2 ^ T.topLog)) :
    T.slotBase base j + 4 * T.bucketSlots j ≤ base + T.span := by
  have hsp := T.span_of_ne_nil hempty
  unfold Table.slotBase
  have hsub : insert j (Finset.univ.filter (· < j)) ⊆ Finset.univ := Finset.subset_univ _
  have hnotmem : j ∉ Finset.univ.filter (· < j) := by simp
  have hle : (∑ i ∈ Finset.univ.filter (· < j), T.bucketSlots i) + T.bucketSlots j ≤
      ∑ i : Fin (2 ^ T.topLog), T.bucketSlots i := by
    rw [Nat.add_comm, ← Finset.sum_insert hnotmem]
    exact Finset.sum_le_sum_of_subset hsub
  omega

private theorem Table.slotBase_mono {w : ℕ} {entries : List Entry}
    (T : Table w entries) (base : ℕ) {i j : Fin (2 ^ T.topLog)} (hij : i < j) :
    T.slotBase base i + 4 * T.bucketSlots i ≤ T.slotBase base j := by
  unfold Table.slotBase
  have hnotmem : i ∉ Finset.univ.filter (· < i) := by simp
  have hsub : insert i (Finset.univ.filter (· < i)) ⊆ Finset.univ.filter (· < j) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
    rcases hk with rfl | hki
    · exact hij
    · exact lt_trans hki hij
  have hle : (∑ k ∈ Finset.univ.filter (· < i), T.bucketSlots k) + T.bucketSlots i ≤
      ∑ k ∈ Finset.univ.filter (· < j), T.bucketSlots k := by
    rw [Nat.add_comm, ← Finset.sum_insert hnotmem]
    exact Finset.sum_le_sum_of_subset hsub
  omega

/-- Memory representation predicate for `T : Table w entries` stored in `[base, base + T.span)`. -/
structure Table.Rep {w : ℕ} {entries : List Entry} (T : Table w entries)
    (base : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Word 0: 0 if empty, 1 if nonempty. -/
  hdr_nonempty : mem base = if entries.isEmpty then 0 else 1
  /-- Word 1: half-word split `h = (w - 1) / 2`. -/
  hdr_h : mem (base + 1) = (w - 1) / 2
  /-- Word 2: mask `2 ^ (w - 1) - 1`. -/
  hdr_maskM : mem (base + 2) = 2 ^ (w - 1) - 1
  /-- Word 3: mask `2 ^ h - 1`. -/
  hdr_maskH : mem (base + 3) = 2 ^ ((w - 1) / 2) - 1
  /-- Word 4: mask `2 ^ ((w - 1) - h) - 1`. -/
  hdr_maskMH : mem (base + 4) = 2 ^ ((w - 1) - (w - 1) / 2) - 1
  /-- Word 5: mask `2 ^ ((w - 1) - 2 * h) - 1`. -/
  hdr_maskM2H : mem (base + 5) = 2 ^ ((w - 1) - 2 * ((w - 1) / 2)) - 1
  /-- Word 6: `2 * h`. -/
  hdr_twoH : mem (base + 6) = 2 * ((w - 1) / 2)
  /-- Word 7: top-level shift `w - T.topLog`. -/
  hdr_topShift : mem (base + 7) = w - T.topLog
  /-- Word 8: top-level seed `T.topSeed.val`. -/
  hdr_topSeed : mem (base + 8) = T.topSeed.val
  /-- Bucket header word 0: secondary slot base (or 0 if empty). -/
  bucket_slotBase : entries ≠ [] → ∀ j : Fin (2 ^ T.topLog),
    mem (base + 10 + 3 * j.val) = if (T.buckets j).nonempty then T.slotBase base j else 0
  /-- Bucket header word 1: secondary shift `w - secLog`. -/
  bucket_secShift : entries ≠ [] → ∀ j : Fin (2 ^ T.topLog),
    mem (base + 10 + 3 * j.val + 1) = w - (T.buckets j).secLog
  /-- Bucket header word 2: secondary seed `secSeed.val`. -/
  bucket_secSeed : entries ≠ [] → ∀ j : Fin (2 ^ T.topLog),
    mem (base + 10 + 3 * j.val + 2) = (T.buckets j).secSeed.val
  /-- Secondary slot contents for every nonempty bucket `j` and slot `s`. -/
  slot_contents : entries ≠ [] → ∀ j : Fin (2 ^ T.topLog), (T.buckets j).nonempty = true →
    ∀ s : Fin (2 ^ (T.buckets j).secLog),
      match entries.find? (fun e =>
          hashEval w T.topLog T.topSeed.val e.key == j.val &&
          hashEval w (T.buckets j).secLog (T.buckets j).secSeed.val e.key == s.val) with
      | none => mem (T.slotBase base j + 4 * s.val) = 0
      | some e =>
          mem (T.slotBase base j + 4 * s.val) = 1 ∧
          mem (T.slotBase base j + 4 * s.val + 1) = e.key ∧
          mem (T.slotBase base j + 4 * s.val + 2) = e.val1 ∧
          mem (T.slotBase base j + 4 * s.val + 3) = e.val2

/-- Frame invariance: agreeing on `[base, base + T.span)` preserves `T.Rep`. -/
theorem Table.Rep.congr {w base : ℕ} {entries : List Entry} {T : Table w entries}
    {mem mem' : ℕ → ℕ} (hrep : T.Rep base mem)
    (heq : ∀ a, base ≤ a → a < base + T.span → mem' a = mem a) :
    T.Rep base mem' := by
  have h10 : 10 ≤ T.span := T.ten_le_span
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq _ (by omega) (by omega)]; exact hrep.hdr_nonempty
  · rw [heq _ (by omega) (by omega)]; exact hrep.hdr_h
  · rw [heq _ (by omega) (by omega)]; exact hrep.hdr_maskM
  · rw [heq _ (by omega) (by omega)]; exact hrep.hdr_maskH
  · rw [heq _ (by omega) (by omega)]; exact hrep.hdr_maskMH
  · rw [heq _ (by omega) (by omega)]; exact hrep.hdr_maskM2H
  · rw [heq _ (by omega) (by omega)]; exact hrep.hdr_twoH
  · rw [heq _ (by omega) (by omega)]; exact hrep.hdr_topShift
  · rw [heq _ (by omega) (by omega)]; exact hrep.hdr_topSeed
  · intro hempty j
    have hsp : 10 + 3 * 2 ^ T.topLog ≤ T.span := T.bucket_header_le_span hempty
    rw [heq _ (by omega) (by omega)]; exact hrep.bucket_slotBase hempty j
  · intro hempty j
    have hsp : 10 + 3 * 2 ^ T.topLog ≤ T.span := T.bucket_header_le_span hempty
    rw [heq _ (by omega) (by omega)]; exact hrep.bucket_secShift hempty j
  · intro hempty j
    have hsp : 10 + 3 * 2 ^ T.topLog ≤ T.span := T.bucket_header_le_span hempty
    rw [heq _ (by omega) (by omega)]; exact hrep.bucket_secSeed hempty j
  · intro hempty j hjb s
    have hle := T.slotBase_add_le_span hempty base j
    have hbs : T.bucketSlots j = 2 ^ (T.buckets j).secLog := T.bucketSlots_of_nonempty hjb
    have hlo : base ≤ T.slotBase base j := by unfold Table.slotBase; omega
    have hsc := hrep.slot_contents hempty j hjb s
    cases hfind : entries.find? (fun e =>
        hashEval w T.topLog T.topSeed.val e.key == j.val &&
        hashEval w (T.buckets j).secLog (T.buckets j).secSeed.val e.key == s.val) with
    | none =>
      rw [hfind] at hsc
      rw [heq _ (by omega) (by omega)]; exact hsc
    | some e =>
      rw [hfind] at hsc
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [heq _ (by omega) (by omega)]; exact hsc.1
      · rw [heq _ (by omega) (by omega)]; exact hsc.2.1
      · rw [heq _ (by omega) (by omega)]; exact hsc.2.2.1
      · rw [heq _ (by omega) (by omega)]; exact hsc.2.2.2

/-- Exact word value at address `a ∈ [base, base + T.span)` in the flat RAM encoding of `T`. -/
private def Table.cellVal {w : ℕ} {entries : List Entry} (T : Table w entries)
    (base a : ℕ) : ℕ :=
  let m := w - 1
  let h := m / 2
  if a = base then (if entries.isEmpty then 0 else 1)
  else if a = base + 1 then h
  else if a = base + 2 then 2 ^ m - 1
  else if a = base + 3 then 2 ^ h - 1
  else if a = base + 4 then 2 ^ (m - h) - 1
  else if a = base + 5 then 2 ^ (m - 2 * h) - 1
  else if a = base + 6 then 2 * h
  else if a = base + 7 then w - T.topLog
  else if a = base + 8 then T.topSeed.val
  else if a = base + 9 then 0
  else if a < base + 10 + 3 * 2 ^ T.topLog then
    let idx := (a - (base + 10)) / 3
    let rem := (a - (base + 10)) % 3
    if hidx : idx < 2 ^ T.topLog then
      let j : Fin (2 ^ T.topLog) := ⟨idx, hidx⟩
      if rem = 0 then (if (T.buckets j).nonempty then T.slotBase base j else 0)
      else if rem = 1 then w - (T.buckets j).secLog
      else (T.buckets j).secSeed.val
    else 0
  else
    match (List.finRange (2 ^ T.topLog)).find? (fun j =>
        (T.buckets j).nonempty &&
        decide (T.slotBase base j ≤ a ∧ a < T.slotBase base j + 4 * T.bucketSlots j)) with
    | none => 0
    | some j =>
      let s := (a - T.slotBase base j) / 4
      let off := (a - T.slotBase base j) % 4
      match entries.find? (fun e =>
          hashEval w T.topLog T.topSeed.val e.key == j.val &&
          hashEval w (T.buckets j).secLog (T.buckets j).secSeed.val e.key == s) with
      | none => 0
      | some e =>
        if off = 0 then 1
        else if off = 1 then e.key
        else if off = 2 then e.val1
        else e.val2

/-- Write `T` into `[base, base + T.span)` of background memory `bg`, leaving all other
addresses untouched. -/
def Table.writeMem {w : ℕ} {entries : List Entry} (T : Table w entries)
    (base : ℕ) (bg : ℕ → ℕ) (a : ℕ) : ℕ :=
  if base ≤ a ∧ a < base + T.span then T.cellVal base a else bg a

theorem Table.writeMem_outside {w : ℕ} {entries : List Entry} (T : Table w entries)
    (base : ℕ) (bg : ℕ → ℕ) {a : ℕ} (ha : a < base ∨ base + T.span ≤ a) :
    T.writeMem base bg a = bg a := by
  unfold Table.writeMem
  rw [ite_eq_right (by omega)]

/-- Inside `[base, base + T.span)`, `T.writeMem` is independent of the background memory. -/
theorem Table.writeMem_inside_congr {w : ℕ} {entries : List Entry} (T : Table w entries)
    (base : ℕ) (bg₁ bg₂ : ℕ → ℕ) {a : ℕ} (hlo : base ≤ a) (hhi : a < base + T.span) :
    T.writeMem base bg₁ a = T.writeMem base bg₂ a := by
  unfold Table.writeMem
  rw [ite_eq_left ⟨hlo, hhi⟩, ite_eq_left ⟨hlo, hhi⟩]

private theorem Table.writeMem_inside {w : ℕ} {entries : List Entry} (T : Table w entries)
    (base : ℕ) (bg : ℕ → ℕ) {a : ℕ} (hlo : base ≤ a) (hhi : a < base + T.span) :
    T.writeMem base bg a = T.cellVal base a := by
  unfold Table.writeMem
  rw [ite_eq_left ⟨hlo, hhi⟩]

theorem Table.rep_writeMem {w : ℕ} {entries : List Entry} (T : Table w entries)
    (base : ℕ) (bg : ℕ → ℕ) : T.Rep base (T.writeMem base bg) := by
  have h10 : 10 ≤ T.span := T.ten_le_span
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [T.writeMem_inside base bg (by omega) (by omega)]; simp [Table.cellVal]
  · rw [T.writeMem_inside base bg (by omega) (by omega)]; simp [Table.cellVal]
  · rw [T.writeMem_inside base bg (by omega) (by omega)]; simp [Table.cellVal]
  · rw [T.writeMem_inside base bg (by omega) (by omega)]; simp [Table.cellVal]
  · rw [T.writeMem_inside base bg (by omega) (by omega)]; simp [Table.cellVal]
  · rw [T.writeMem_inside base bg (by omega) (by omega)]; simp [Table.cellVal]
  · rw [T.writeMem_inside base bg (by omega) (by omega)]; simp [Table.cellVal]
  · rw [T.writeMem_inside base bg (by omega) (by omega)]; simp [Table.cellVal]
  · rw [T.writeMem_inside base bg (by omega) (by omega)]; simp [Table.cellVal]
  · intro hempty j
    have hsp : 10 + 3 * 2 ^ T.topLog ≤ T.span := T.bucket_header_le_span hempty
    rw [T.writeMem_inside base bg (by omega) (by omega)]
    unfold Table.cellVal
    simp only [show base + 10 + 3 * j.val ≠ base by omega,
      show base + 10 + 3 * j.val ≠ base + 1 by omega,
      show base + 10 + 3 * j.val ≠ base + 2 by omega,
      show base + 10 + 3 * j.val ≠ base + 3 by omega,
      show base + 10 + 3 * j.val ≠ base + 4 by omega,
      show base + 10 + 3 * j.val ≠ base + 5 by omega,
      show base + 10 + 3 * j.val ≠ base + 6 by omega,
      show base + 10 + 3 * j.val ≠ base + 7 by omega,
      show base + 10 + 3 * j.val ≠ base + 8 by omega,
      show base + 10 + 3 * j.val ≠ base + 9 by omega,
      ite_false]
    rw [ite_eq_left (by omega)]
    have hdiv : (base + 10 + 3 * j.val - (base + 10)) / 3 = j.val := by omega
    have hmod : (base + 10 + 3 * j.val - (base + 10)) % 3 = 0 := by omega
    simp only [hdiv, hmod, j.isLt, ↓reduceDIte, ↓reduceIte, Fin.eta]
  · intro hempty j
    have hsp : 10 + 3 * 2 ^ T.topLog ≤ T.span := T.bucket_header_le_span hempty
    rw [T.writeMem_inside base bg (by omega) (by omega)]
    unfold Table.cellVal
    simp only [show base + 10 + 3 * j.val + 1 ≠ base by omega,
      show base + 10 + 3 * j.val + 1 ≠ base + 1 by omega,
      show base + 10 + 3 * j.val + 1 ≠ base + 2 by omega,
      show base + 10 + 3 * j.val + 1 ≠ base + 3 by omega,
      show base + 10 + 3 * j.val + 1 ≠ base + 4 by omega,
      show base + 10 + 3 * j.val + 1 ≠ base + 5 by omega,
      show base + 10 + 3 * j.val + 1 ≠ base + 6 by omega,
      show base + 10 + 3 * j.val + 1 ≠ base + 7 by omega,
      show base + 10 + 3 * j.val + 1 ≠ base + 8 by omega,
      show base + 10 + 3 * j.val + 1 ≠ base + 9 by omega,
      ite_false]
    rw [ite_eq_left (by omega)]
    have hdiv : (base + 10 + 3 * j.val + 1 - (base + 10)) / 3 = j.val := by omega
    have hmod : (base + 10 + 3 * j.val + 1 - (base + 10)) % 3 = 1 := by omega
    simp only [hdiv, hmod, j.isLt, ↓reduceDIte, show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, Fin.eta]
  · intro hempty j
    have hsp : 10 + 3 * 2 ^ T.topLog ≤ T.span := T.bucket_header_le_span hempty
    rw [T.writeMem_inside base bg (by omega) (by omega)]
    unfold Table.cellVal
    simp only [show base + 10 + 3 * j.val + 2 ≠ base by omega,
      show base + 10 + 3 * j.val + 2 ≠ base + 1 by omega,
      show base + 10 + 3 * j.val + 2 ≠ base + 2 by omega,
      show base + 10 + 3 * j.val + 2 ≠ base + 3 by omega,
      show base + 10 + 3 * j.val + 2 ≠ base + 4 by omega,
      show base + 10 + 3 * j.val + 2 ≠ base + 5 by omega,
      show base + 10 + 3 * j.val + 2 ≠ base + 6 by omega,
      show base + 10 + 3 * j.val + 2 ≠ base + 7 by omega,
      show base + 10 + 3 * j.val + 2 ≠ base + 8 by omega,
      show base + 10 + 3 * j.val + 2 ≠ base + 9 by omega,
      ite_false]
    rw [ite_eq_left (by omega)]
    have hdiv : (base + 10 + 3 * j.val + 2 - (base + 10)) / 3 = j.val := by omega
    have hmod : (base + 10 + 3 * j.val + 2 - (base + 10)) % 3 = 2 := by omega
    simp only [hdiv, hmod, j.isLt, ↓reduceDIte, show (2 : ℕ) ≠ 0 by decide,
      show (2 : ℕ) ≠ 1 by decide, ↓reduceIte, Fin.eta]
  · intro hempty j hjb s
    have hbs : T.bucketSlots j = 2 ^ (T.buckets j).secLog := T.bucketSlots_of_nonempty hjb
    have hle := T.slotBase_add_le_span hempty base j
    have hlo : base + 10 + 3 * 2 ^ T.topLog ≤ T.slotBase base j := by
      unfold Table.slotBase; omega
    have hfind_j : ∀ off < 4,
        (List.finRange (2 ^ T.topLog)).find? (fun i =>
          (T.buckets i).nonempty &&
          decide (T.slotBase base i ≤ T.slotBase base j + 4 * s.val + off ∧
            T.slotBase base j + 4 * s.val + off <
              T.slotBase base i + 4 * T.bucketSlots i)) = some j := by
      intro off hoff
      have huniq : ∀ i : Fin (2 ^ T.topLog),
          ((T.buckets i).nonempty &&
            decide (T.slotBase base i ≤ T.slotBase base j + 4 * s.val + off ∧
              T.slotBase base j + 4 * s.val + off <
                T.slotBase base i + 4 * T.bucketSlots i)) = true ↔ i = j := by
        intro i
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨_, h1, h2⟩
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hm := T.slotBase_mono base hlt; omega
          · have hm := T.slotBase_mono base hgt; omega
        · rintro rfl; exact ⟨hjb, by omega, by omega⟩
      cases hf : (List.finRange (2 ^ T.topLog)).find? (fun i =>
          (T.buckets i).nonempty &&
          decide (T.slotBase base i ≤ T.slotBase base j + 4 * s.val + off ∧
            T.slotBase base j + 4 * s.val + off <
              T.slotBase base i + 4 * T.bucketSlots i)) with
      | none =>
        have := List.find?_eq_none.mp hf j (List.mem_finRange j)
        rw [(huniq j).mpr rfl] at this; simp at this
      | some i =>
        have hi := List.find?_some hf
        rw [(huniq i).mp hi]
    have hval : ∀ off < 4, T.writeMem base bg (T.slotBase base j + 4 * s.val + off) =
        match entries.find? (fun e =>
          hashEval w T.topLog T.topSeed.val e.key == j.val &&
          hashEval w (T.buckets j).secLog (T.buckets j).secSeed.val e.key == s.val) with
        | none => 0
        | some e => if off = 0 then 1 else if off = 1 then e.key
            else if off = 2 then e.val1 else e.val2 := fun off hoff => by
      rw [T.writeMem_inside base bg (by omega) (by omega)]
      unfold Table.cellVal
      simp only [show T.slotBase base j + 4 * s.val + off ≠ base by omega,
        show T.slotBase base j + 4 * s.val + off ≠ base + 1 by omega,
        show T.slotBase base j + 4 * s.val + off ≠ base + 2 by omega,
        show T.slotBase base j + 4 * s.val + off ≠ base + 3 by omega,
        show T.slotBase base j + 4 * s.val + off ≠ base + 4 by omega,
        show T.slotBase base j + 4 * s.val + off ≠ base + 5 by omega,
        show T.slotBase base j + 4 * s.val + off ≠ base + 6 by omega,
        show T.slotBase base j + 4 * s.val + off ≠ base + 7 by omega,
        show T.slotBase base j + 4 * s.val + off ≠ base + 8 by omega,
        show T.slotBase base j + 4 * s.val + off ≠ base + 9 by omega,
        ite_false]
      rw [ite_eq_right (by omega), hfind_j off hoff]
      dsimp only
      have hdiv : (T.slotBase base j + 4 * s.val + off - T.slotBase base j) / 4 = s.val := by omega
      have hmod : (T.slotBase base j + 4 * s.val + off - T.slotBase base j) % 4 = off := by omega
      rw [hdiv, hmod]
    cases hfind : entries.find? (fun e =>
        hashEval w T.topLog T.topSeed.val e.key == j.val &&
        hashEval w (T.buckets j).secLog (T.buckets j).secSeed.val e.key == s.val) with
    | none =>
      simpa only [hfind, Nat.add_zero] using hval 0 (by omega)
    | some e =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · simpa only [hfind, ite_true, Nat.add_zero] using hval 0 (by omega)
      · simpa only [hfind, show (1 : ℕ) ≠ 0 by decide, ite_false, ite_true] using hval 1 (by omega)
      · simpa only [hfind, show (2 : ℕ) ≠ 0 by decide, show (2 : ℕ) ≠ 1 by decide,
          ite_false, ite_true] using hval 2 (by omega)
      · simpa only [hfind, show (3 : ℕ) ≠ 0 by decide, show (3 : ℕ) ≠ 1 by decide,
          show (3 : ℕ) ≠ 2 by decide, ite_false] using hval 3 (by omega)

theorem Table.writeMem_fits {w : ℕ} (hw : 4 ≤ w) {entries : List Entry}
    (T : Table w entries) {base : ℕ} {bg : ℕ → ℕ}
    (hbg : ∀ a, Fits w (bg a))
    (hent : ∀ e ∈ entries, Fits w e.key ∧ Fits w e.val1 ∧ Fits w e.val2)
    (harena : Fits w (base + T.span)) :
    ∀ a, Fits w (T.writeMem base bg a) := by
  have h10 : 10 ≤ T.span := T.ten_le_span
  have h1fit : Fits w 1 := harena.of_le (by omega)
  have hw_lt : w < 2 ^ w := Nat.lt_two_pow_self
  have hpowm : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
  have hpowh : 2 ^ ((w - 1) / 2) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
  have hpowmh : 2 ^ ((w - 1) - (w - 1) / 2) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
  have hpowm2h : 2 ^ ((w - 1) - 2 * ((w - 1) / 2)) ≤ 2 ^ w :=
    Nat.pow_le_pow_right (by omega) (by omega)
  intro a
  by_cases hout : a < base ∨ base + T.span ≤ a
  · rw [T.writeMem_outside base bg hout]; exact hbg a
  · rw [T.writeMem_inside base bg (by omega) (by omega)]
    unfold Table.cellVal
    by_cases h0 : a = base
    · rw [ite_eq_left h0]; split_ifs <;> [exact fits_zero w; exact h1fit]
    rw [ite_eq_right h0]
    by_cases h1 : a = base + 1
    · rw [ite_eq_left h1]; exact show (w - 1) / 2 < 2 ^ w by omega
    rw [ite_eq_right h1]
    by_cases h2 : a = base + 2
    · rw [ite_eq_left h2]
      exact show 2 ^ (w - 1) - 1 < 2 ^ w by have := Nat.two_pow_pos (w - 1); omega
    rw [ite_eq_right h2]
    by_cases h3 : a = base + 3
    · rw [ite_eq_left h3]; exact show 2 ^ ((w - 1) / 2) - 1 < 2 ^ w by
        have := Nat.two_pow_pos ((w - 1) / 2); omega
    rw [ite_eq_right h3]
    by_cases h4 : a = base + 4
    · rw [ite_eq_left h4]; exact show 2 ^ ((w - 1) - (w - 1) / 2) - 1 < 2 ^ w by
        have := Nat.two_pow_pos ((w - 1) - (w - 1) / 2); omega
    rw [ite_eq_right h4]
    by_cases h5 : a = base + 5
    · rw [ite_eq_left h5]; exact show 2 ^ ((w - 1) - 2 * ((w - 1) / 2)) - 1 < 2 ^ w by
        have := Nat.two_pow_pos ((w - 1) - 2 * ((w - 1) / 2)); omega
    rw [ite_eq_right h5]
    by_cases h6 : a = base + 6
    · rw [ite_eq_left h6]; exact show 2 * ((w - 1) / 2) < 2 ^ w by omega
    rw [ite_eq_right h6]
    by_cases h7 : a = base + 7
    · rw [ite_eq_left h7]; exact show w - T.topLog < 2 ^ w by omega
    rw [ite_eq_right h7]
    by_cases h8 : a = base + 8
    · rw [ite_eq_left h8]; exact lt_of_lt_of_le T.topSeed.isLt hpowm
    rw [ite_eq_right h8]
    by_cases h9 : a = base + 9
    · rw [ite_eq_left h9]; exact fits_zero w
    rw [ite_eq_right h9]
    by_cases hlt : a < base + 10 + 3 * 2 ^ T.topLog
    · rw [ite_eq_left hlt]
      by_cases hidx : (a - (base + 10)) / 3 < 2 ^ T.topLog
      · rw [dite_eq_left hidx]
        dsimp only
        let j : Fin (2 ^ T.topLog) := ⟨(a - (base + 10)) / 3, hidx⟩
        by_cases hr0 : (a - (base + 10)) % 3 = 0
        · rw [ite_eq_left hr0]
          by_cases hjb : (T.buckets j).nonempty = true
          · rw [ite_eq_left hjb]
            by_cases hempty : entries = []
            · subst hempty
              obtain ⟨e, he, _⟩ := (T.nonempty_iff j).mp hjb; simp at he
            · have hle := T.slotBase_add_le_span hempty base j
              exact harena.of_le (le_trans (Nat.le_add_right _ _) hle)
          · rw [ite_eq_right hjb]; exact fits_zero w
        rw [ite_eq_right hr0]
        by_cases hr1 : (a - (base + 10)) % 3 = 1
        · rw [ite_eq_left hr1]; exact show w - (T.buckets j).secLog < 2 ^ w by omega
        · rw [ite_eq_right hr1]; exact lt_of_lt_of_le (T.buckets j).secSeed.isLt hpowm
      · rw [dite_eq_right hidx]; exact fits_zero w
    · rw [ite_eq_right hlt]
      cases hfj : (List.finRange (2 ^ T.topLog)).find? (fun j =>
          (T.buckets j).nonempty &&
          decide (T.slotBase base j ≤ a ∧ a < T.slotBase base j + 4 * T.bucketSlots j)) with
      | none => exact fits_zero w
      | some j =>
        dsimp only
        cases hfe : entries.find? (fun e =>
            hashEval w T.topLog T.topSeed.val e.key == j.val &&
            hashEval w (T.buckets j).secLog (T.buckets j).secSeed.val e.key ==
              (a - T.slotBase base j) / 4) with
        | none => exact fits_zero w
        | some e =>
          have he := hent e (List.mem_of_find?_eq_some hfe)
          split_ifs
          · exact h1fit
          · exact he.1
          · exact he.2.1
          · exact he.2.2

/-! ## Word-RAM `O(1)` lookup subroutine (`Code .standard 24`) -/

/- Caller-visible register interface for `lookupCode : Code .standard 24`. -/
namespace Reg
/-- Input register: base address of the FKS table in RAM (preserved). -/
abbrev base : Fin 24 := 0
/-- Input register: query key `k` (preserved). -/
abbrev key : Fin 24 := 1
/-- Output register: `1` if found, `0` if absent. -/
abbrev found : Fin 24 := 2
/-- Output register: first payload word when `found = 1`. -/
abbrev val1 : Fin 24 := 3
/-- Output register: second payload word when `found = 1`. -/
abbrev val2 : Fin 24 := 4
end Reg

private abbrev rZero : Fin 24 := 5
private abbrev rOne : Fin 24 := 6
private abbrev rH : Fin 24 := 7
private abbrev rMaskM : Fin 24 := 8
private abbrev rMaskH : Fin 24 := 9
private abbrev rMaskMH : Fin 24 := 10
private abbrev rMaskM2H : Fin 24 := 11
private abbrev rTwoH : Fin 24 := 12
private abbrev rX0 : Fin 24 := 13
private abbrev rX1 : Fin 24 := 14
private abbrev rShift : Fin 24 := 15
private abbrev rSeed : Fin 24 := 16
private abbrev rHash : Fin 24 := 17
private abbrev rBkt : Fin 24 := 18
private abbrev rSlotBase : Fin 24 := 19
private abbrev rA0 : Fin 24 := 20
private abbrev rA1 : Fin 24 := 21
private abbrev rAcc : Fin 24 := 22
private abbrev rTmp : Fin 24 := 23

open Reg in
private def evalHashCode : Code .standard 24 := ram[
  rA0 ← rSeed &&& rMaskH;
  rA1 ← rSeed >>> rH;
  rAcc ← rA0 * rX0;
  rAcc ← rAcc &&& rMaskM;
  rTmp ← rA0 * rX1;
  rTmp ← rTmp &&& rMaskMH;
  rTmp ← rTmp <<< rH;
  rAcc ← rAcc + rTmp;
  rAcc ← rAcc &&& rMaskM;
  rTmp ← rA1 * rX0;
  rTmp ← rTmp &&& rMaskMH;
  rTmp ← rTmp <<< rH;
  rAcc ← rAcc + rTmp;
  rAcc ← rAcc &&& rMaskM;
  rA0 ← rA1 &&& rMaskM2H;
  rTmp ← rX1 &&& rMaskM2H;
  rTmp ← rA0 * rTmp;
  rTmp ← rTmp <<< rTwoH;
  rAcc ← rAcc + rTmp;
  rAcc ← rAcc &&& rMaskM;
  rTmp ← key >>> rOne;
  rAcc ← rTmp + rAcc;
  rAcc ← rAcc &&& rMaskM;
  rAcc ← rAcc <<< rOne;
  rTmp ← key &&& rOne;
  rAcc ← rTmp + rAcc;
  rHash ← rAcc >>> rShift
]

open Reg in
private def probeSlotCode : Code .standard 24 := ram[
  rTmp ← #4;
  rTmp ← rTmp * rHash;
  rBkt ← rSlotBase + rTmp;
  rTmp ← *rBkt;
  if rTmp = rOne then [
    rBkt ← rBkt + rOne;
    rTmp ← *rBkt;
    if rTmp = key then [
      found ← rOne;
      rBkt ← rBkt + rOne;
      val1 ← *rBkt;
      rBkt ← rBkt + rOne;
      val2 ← *rBkt
    ] else [
      found ← rZero
    ]
  ] else [
    found ← rZero
  ]
]

open Reg in
private def lookupBucketBranch : Code .standard 24 :=
  .branch (.lt rZero rSlotBase)
    (.seq (ram[
      rBkt ← rBkt + rOne;
      rShift ← *rBkt;
      rBkt ← rBkt + rOne;
      rSeed ← *rBkt
    ]) (.seq evalHashCode probeSlotCode))
    (ram[ found ← rZero ])

open Reg in
private def lookupNonemptyCode : Code .standard 24 :=
  .seq (ram[
    rBkt ← base + rOne;
    rH ← *rBkt;
    rBkt ← rBkt + rOne;
    rMaskM ← *rBkt;
    rBkt ← rBkt + rOne;
    rMaskH ← *rBkt;
    rBkt ← rBkt + rOne;
    rMaskMH ← *rBkt;
    rBkt ← rBkt + rOne;
    rMaskM2H ← *rBkt;
    rBkt ← rBkt + rOne;
    rTwoH ← *rBkt;
    rBkt ← rBkt + rOne;
    rShift ← *rBkt;
    rBkt ← rBkt + rOne;
    rSeed ← *rBkt;
    rTmp ← key &&& rMaskM;
    rX0 ← rTmp &&& rMaskH;
    rX1 ← rTmp >>> rH
  ]) <|
  .seq evalHashCode <|
  .seq (ram[
    rTmp ← #3;
    rTmp ← rTmp * rHash;
    rAcc ← #10;
    rBkt ← base + rAcc;
    rBkt ← rBkt + rTmp;
    rSlotBase ← *rBkt
  ]) <|
  lookupBucketBranch

/-- Fixed 24-register standard word-RAM program for static FKS dictionary lookup.
Reads `Reg.base` (table address) and `Reg.key` (query key); writes `Reg.found ∈ {0, 1}` and,
when `found = 1`, writes `(Reg.val1, Reg.val2)`. Preserves memory, `Reg.base`, and `Reg.key`. -/
def lookupCode : Code .standard 24 :=
  .seq (ram[
    rZero ← #0;
    rOne ← #1;
    Reg.found ← rZero;
    Reg.val1 ← rZero;
    Reg.val2 ← rZero;
    rTmp ← *Reg.base
  ]) (.branch (.eq rTmp rOne) lookupNonemptyCode (ram[ Reg.found ← rZero ]))

private theorem and_fits_of_lt {w a b : ℕ} (hb : Fits w b) : Fits w (a &&& b) :=
  lt_of_le_of_lt Nat.and_le_right hb

private theorem shr_fits {w a s : ℕ} (ha : Fits w a) : Fits w (a >>> s) := by
  rw [Nat.shiftRight_eq_div_pow]
  exact lt_of_le_of_lt (Nat.div_le_self _ _) ha

private theorem evalHashCode_spec {w M α k : ℕ} (hw : 4 ≤ w)
    (hα : α < 2 ^ (w - 1)) (hk : Fits w k) (x : Data 24)
    (ho : x.regs rOne = 1)
    (hh : x.regs rH = (w - 1) / 2)
    (hmM : x.regs rMaskM = 2 ^ (w - 1) - 1)
    (hmH : x.regs rMaskH = 2 ^ ((w - 1) / 2) - 1)
    (hmMH : x.regs rMaskMH = 2 ^ ((w - 1) - (w - 1) / 2) - 1)
    (hmM2H : x.regs rMaskM2H = 2 ^ ((w - 1) - 2 * ((w - 1) / 2)) - 1)
    (h2h : x.regs rTwoH = 2 * ((w - 1) / 2))
    (hkreg : x.regs Reg.key = k)
    (hx0 : x.regs rX0 = (k &&& (2 ^ (w - 1) - 1)) &&& (2 ^ ((w - 1) / 2) - 1))
    (hx1 : x.regs rX1 = (k &&& (2 ^ (w - 1) - 1)) >>> ((w - 1) / 2))
    (hsh : x.regs rShift = w - M)
    (hseed : x.regs rSeed = α) :
    ∃ y, ExecWithin w evalHashCode x y 27 ∧
      y.regs rHash = hashEval w M α k ∧
      y.mem = x.mem ∧
      (∀ r : Fin 24, r ≠ rA0 → r ≠ rA1 → r ≠ rAcc → r ≠ rTmp → r ≠ rHash →
        y.regs r = x.regs r) := by
  have hw_pos : 0 < w := by omega
  have hpowm : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
  have hpowh : 2 ^ ((w - 1) / 2) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
  have hpowmh : 2 ^ ((w - 1) - (w - 1) / 2) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
  have hpowm2h : 2 ^ ((w - 1) - 2 * ((w - 1) / 2)) ≤ 2 ^ w :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hfM : Fits w (2 ^ (w - 1) - 1) := by
    change 2 ^ (w - 1) - 1 < 2 ^ w; have := Nat.two_pow_pos (w - 1); omega
  have hfH : Fits w (2 ^ ((w - 1) / 2) - 1) := by
    change 2 ^ ((w - 1) / 2) - 1 < 2 ^ w; have := Nat.two_pow_pos ((w - 1) / 2); omega
  have hfMH : Fits w (2 ^ ((w - 1) - (w - 1) / 2) - 1) := by
    change 2 ^ ((w - 1) - (w - 1) / 2) - 1 < 2 ^ w
    have := Nat.two_pow_pos ((w - 1) - (w - 1) / 2); omega
  have hfM2H : Fits w (2 ^ ((w - 1) - 2 * ((w - 1) / 2)) - 1) := by
    change 2 ^ ((w - 1) - 2 * ((w - 1) / 2)) - 1 < 2 ^ w
    have := Nat.two_pow_pos ((w - 1) - 2 * ((w - 1) / 2)); omega
  have hf1 : Fits w 1 := lt_of_lt_of_le (by decide : 1 < 2 ^ 4) (Nat.pow_le_pow_right (by omega) hw)
  have hα_fit : Fits w α := lt_of_lt_of_le hα hpowm
  have hparts := oddMulModWord_parts_lt hw_pos hα hk
  dsimp only at hparts
  rcases hparts with ⟨hp0_raw, hp1_raw, hp1, hp2_raw, hp2, hp3_raw, hp3,
    hs1_raw, hs2_raw, hhm_raw, hadd_raw, hshl1, hodd⟩
  have hf_a0 : Fits w (α &&& (2 ^ ((w - 1) / 2) - 1)) := and_fits_of_lt hfH
  have hf_a1 : Fits w (α >>> ((w - 1) / 2)) := shr_fits hα_fit
  have hf_p0 : Fits w (((α &&& (2 ^ ((w - 1) / 2) - 1)) *
      ((k &&& (2 ^ (w - 1) - 1)) &&& (2 ^ ((w - 1) / 2) - 1))) &&& (2 ^ (w - 1) - 1)) :=
    and_fits_of_lt hfM
  have hf_p1a : Fits w (((α &&& (2 ^ ((w - 1) / 2) - 1)) *
      ((k &&& (2 ^ (w - 1) - 1)) >>> ((w - 1) / 2))) &&& (2 ^ ((w - 1) - (w - 1) / 2) - 1)) :=
    and_fits_of_lt hfMH
  have hf_s1 : Fits w (((((α &&& (2 ^ ((w - 1) / 2) - 1)) *
      ((k &&& (2 ^ (w - 1) - 1)) &&& (2 ^ ((w - 1) / 2) - 1))) &&& (2 ^ (w - 1) - 1)) +
      ((((α &&& (2 ^ ((w - 1) / 2) - 1)) *
        ((k &&& (2 ^ (w - 1) - 1)) >>> ((w - 1) / 2))) &&&
        (2 ^ ((w - 1) - (w - 1) / 2) - 1)) <<< ((w - 1) / 2))) &&& (2 ^ (w - 1) - 1)) :=
    and_fits_of_lt hfM
  have hf_p2a : Fits w (((α >>> ((w - 1) / 2)) *
      ((k &&& (2 ^ (w - 1) - 1)) &&& (2 ^ ((w - 1) / 2) - 1))) &&&
      (2 ^ ((w - 1) - (w - 1) / 2) - 1)) := and_fits_of_lt hfMH
  have hf_s2 : Fits w (((((((α &&& (2 ^ ((w - 1) / 2) - 1)) *
      ((k &&& (2 ^ (w - 1) - 1)) &&& (2 ^ ((w - 1) / 2) - 1))) &&& (2 ^ (w - 1) - 1)) +
      ((((α &&& (2 ^ ((w - 1) / 2) - 1)) *
        ((k &&& (2 ^ (w - 1) - 1)) >>> ((w - 1) / 2))) &&&
        (2 ^ ((w - 1) - (w - 1) / 2) - 1)) <<< ((w - 1) / 2))) &&& (2 ^ (w - 1) - 1)) +
      ((((α >>> ((w - 1) / 2)) *
        ((k &&& (2 ^ (w - 1) - 1)) &&& (2 ^ ((w - 1) / 2) - 1))) &&&
        (2 ^ ((w - 1) - (w - 1) / 2) - 1)) <<< ((w - 1) / 2))) &&& (2 ^ (w - 1) - 1)) :=
    and_fits_of_lt hfM
  have hf_a1m : Fits w ((α >>> ((w - 1) / 2)) &&& (2 ^ ((w - 1) - 2 * ((w - 1) / 2)) - 1)) :=
    and_fits_of_lt hfM2H
  have hf_x1m : Fits w (((k &&& (2 ^ (w - 1) - 1)) >>> ((w - 1) / 2)) &&&
      (2 ^ ((w - 1) - 2 * ((w - 1) / 2)) - 1)) := and_fits_of_lt hfM2H
  have hf_hm : Fits w (((((((((α &&& (2 ^ ((w - 1) / 2) - 1)) *
      ((k &&& (2 ^ (w - 1) - 1)) &&& (2 ^ ((w - 1) / 2) - 1))) &&& (2 ^ (w - 1) - 1)) +
      ((((α &&& (2 ^ ((w - 1) / 2) - 1)) *
        ((k &&& (2 ^ (w - 1) - 1)) >>> ((w - 1) / 2))) &&&
        (2 ^ ((w - 1) - (w - 1) / 2) - 1)) <<< ((w - 1) / 2))) &&& (2 ^ (w - 1) - 1)) +
      ((((α >>> ((w - 1) / 2)) *
        ((k &&& (2 ^ (w - 1) - 1)) &&& (2 ^ ((w - 1) / 2) - 1))) &&&
        (2 ^ ((w - 1) - (w - 1) / 2) - 1)) <<< ((w - 1) / 2))) &&& (2 ^ (w - 1) - 1)) +
      ((((α >>> ((w - 1) / 2)) &&& (2 ^ ((w - 1) - 2 * ((w - 1) / 2)) - 1)) *
        (((k &&& (2 ^ (w - 1) - 1)) >>> ((w - 1) / 2)) &&&
          (2 ^ ((w - 1) - 2 * ((w - 1) / 2)) - 1))) <<< (2 * ((w - 1) / 2)))) &&&
      (2 ^ (w - 1) - 1)) := and_fits_of_lt hfM
  have hf_kshr : Fits w (k >>> 1) := shr_fits hk
  have hf_kand : Fits w (k &&& 1) := and_fits_of_lt hf1
  have hf_addm : Fits w (((k >>> 1) + halfMulMod (w - 1) α (k &&& (2 ^ (w - 1) - 1))) &&&
      (2 ^ (w - 1) - 1)) := and_fits_of_lt hfM
  have hf_out : Fits w (oddMulModWord w α k >>> (w - M)) := shr_fits (oddMulModWord_lt hw_pos α k)
  refine WP.exists_execWithin ?_
  unfold evalHashCode
  wram_exec [ho, hh, hmM, hmH, hmMH, hmM2H, h2h, hkreg, hx0, hx1, hsh, hseed,
    hf_a0, hf_a1, hp0_raw, hf_p0, hp1_raw, hf_p1a, hp1, hs1_raw, hf_s1,
    hp2_raw, hf_p2a, hp2, hs2_raw, hf_s2, hf_a1m, hf_x1m, hp3_raw, hp3,
    hhm_raw, hf_hm, hf_kshr, hadd_raw, hf_addm, hshl1, hf_kand, hodd, hf_out]
  refine ⟨?_, rfl, ?_⟩
  · wram_simp [hashEval, oddMulModWord, halfMulMod]
  · intro r hr1 hr2 hr3 hr4 hr5
    simp [Data.set_regs, Function.update_of_ne hr1, Function.update_of_ne hr2,
      Function.update_of_ne hr3, Function.update_of_ne hr4, Function.update_of_ne hr5]

/-- **Worst-case `O(1)` static FKS lookup on the standard word RAM.**
For any `w ≥ 4`, duplicate-free `entries`, valid FKS table `T` represented at `baseAddr` inside
an arena fitting `w`-bit words, and any `w`-bit query key `k`: `lookupCode` executes within 115
standard word-RAM instructions, preserves memory and input registers (`Reg.base`, `Reg.key`),
and returns the exact payload pair iff `k` is stored in `entries`. -/
theorem lookupCode_spec {w baseAddr k : ℕ} (hw : 4 ≤ w) {entries : List Entry}
    (hnodup : (entries.map Entry.key).Nodup)
    (T : Table w entries) {x : Data 24}
    (hbase : x.regs Reg.base = baseAddr) (hkey : x.regs Reg.key = k)
    (hk : Fits w k) (harena : Fits w (baseAddr + T.span))
    (hrep : T.Rep baseAddr x.mem) :
    ∃ y, ExecWithin w lookupCode x y 115 ∧
      y.mem = x.mem ∧
      y.regs Reg.base = baseAddr ∧
      y.regs Reg.key = k ∧
      (match listLookup entries k with
       | some (v1, v2) => y.regs Reg.found = 1 ∧ y.regs Reg.val1 = v1 ∧ y.regs Reg.val2 = v2
       | none => y.regs Reg.found = 0) := by
  have hw_pos : 0 < w := by omega
  have h10 : 10 ≤ T.span := T.ten_le_span
  have hf1 : Fits w 1 := harena.of_le (by omega)
  have hf0 : Fits w 0 := fits_zero w
  have hm0 : x.mem baseAddr = if entries.isEmpty then 0 else 1 := hrep.hdr_nonempty
  have hinit : ∃ x₁, ExecWithin (B := .standard) w (ram[
      rZero ← #0; rOne ← #1; Reg.found ← rZero; Reg.val1 ← rZero; Reg.val2 ← rZero;
      rTmp ← *Reg.base ]) x x₁ 6 ∧
      x₁.mem = x.mem ∧ x₁.regs Reg.base = baseAddr ∧ x₁.regs Reg.key = k ∧
      x₁.regs rZero = 0 ∧ x₁.regs rOne = 1 ∧ x₁.regs Reg.found = 0 ∧
      x₁.regs rTmp = (if entries.isEmpty then 0 else 1) := by
    refine WP.exists_execWithin ?_
    wram_exec [hbase, hkey, hm0, hf0, hf1]
    exact ⟨rfl, by wram_simp [hbase], by wram_simp [hkey], by wram_simp, by wram_simp,
      by wram_simp, by wram_simp⟩
  obtain ⟨x₁, hex1, hx1m, hx1b, hx1k, hx1z, hx1o, _, hx1t⟩ := hinit
  unfold lookupCode
  by_cases hempty : entries = []
  · subst hempty
    have hcond : ¬(Cond.eq rTmp rOne).Holds x₁ := by simp [Cond.holds_eq, hx1t, hx1o]
    have hbr : ExecWithin (B := .standard) w (ram[ Reg.found ← rZero ]) x₁
        (x₁.set Reg.found 0) 1 := by
      simpa [hx1z] using
        ExecWithin.copy (B := .standard) (w := w) (d := Reg.found) (s := rZero) (x := x₁)
    refine ⟨x₁.set Reg.found 0, (hex1.seq (ExecWithin.branch_neg hcond hbr)).mono (by omega),
      by simp [hx1m], by simp +decide [hx1b], by simp +decide [hx1k], ?_⟩
    rw [listLookup_eq_none_iff.mpr (by simp)]
    simp +decide
  · have hnotemp : entries.isEmpty = false := List.isEmpty_eq_false_iff.mpr hempty
    have hcond : (Cond.eq rTmp rOne).Holds x₁ := by
      simp [Cond.holds_eq, hx1t, hx1o, hnotemp]
    have hsp_bkt : baseAddr + 10 + 3 * 2 ^ T.topLog ≤ baseAddr + T.span := by
      have := T.bucket_header_le_span hempty; omega
    have hf_b1 : Fits w (baseAddr + 1) := harena.of_le (by omega)
    have hf_b2 : Fits w (baseAddr + 1 + 1) := harena.of_le (by omega)
    have hf_b3 : Fits w (baseAddr + 1 + 1 + 1) := harena.of_le (by omega)
    have hf_b4 : Fits w (baseAddr + 1 + 1 + 1 + 1) := harena.of_le (by omega)
    have hf_b5 : Fits w (baseAddr + 1 + 1 + 1 + 1 + 1) := harena.of_le (by omega)
    have hf_b6 : Fits w (baseAddr + 1 + 1 + 1 + 1 + 1 + 1) := harena.of_le (by omega)
    have hf_b7 : Fits w (baseAddr + 1 + 1 + 1 + 1 + 1 + 1 + 1) := harena.of_le (by omega)
    have hf_b8 : Fits w (baseAddr + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) := harena.of_le (by omega)
    have hm1 : x₁.mem (baseAddr + 1) = (w - 1) / 2 := by rw [hx1m]; exact hrep.hdr_h
    have hm2 : x₁.mem (baseAddr + 1 + 1) = 2 ^ (w - 1) - 1 := by
      rw [hx1m]; simpa [Nat.add_assoc] using hrep.hdr_maskM
    have hm3 : x₁.mem (baseAddr + 1 + 1 + 1) = 2 ^ ((w - 1) / 2) - 1 := by
      rw [hx1m]; simpa [Nat.add_assoc] using hrep.hdr_maskH
    have hm4 : x₁.mem (baseAddr + 1 + 1 + 1 + 1) = 2 ^ ((w - 1) - (w - 1) / 2) - 1 := by
      rw [hx1m]; simpa [Nat.add_assoc] using hrep.hdr_maskMH
    have hm5 : x₁.mem (baseAddr + 1 + 1 + 1 + 1 + 1) =
        2 ^ ((w - 1) - 2 * ((w - 1) / 2)) - 1 := by
      rw [hx1m]; simpa [Nat.add_assoc] using hrep.hdr_maskM2H
    have hm6 : x₁.mem (baseAddr + 1 + 1 + 1 + 1 + 1 + 1) = 2 * ((w - 1) / 2) := by
      rw [hx1m]; simpa [Nat.add_assoc] using hrep.hdr_twoH
    have hm7 : x₁.mem (baseAddr + 1 + 1 + 1 + 1 + 1 + 1 + 1) = w - T.topLog := by
      rw [hx1m]; simpa [Nat.add_assoc] using hrep.hdr_topShift
    have hm8 : x₁.mem (baseAddr + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) = T.topSeed.val := by
      rw [hx1m]; simpa [Nat.add_assoc] using hrep.hdr_topSeed
    have hpowm : 2 ^ (w - 1) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
    have hpowh : 2 ^ ((w - 1) / 2) ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) (by omega)
    have hfM : Fits w (2 ^ (w - 1) - 1) := by
      change 2 ^ (w - 1) - 1 < 2 ^ w; have := Nat.two_pow_pos (w - 1); omega
    have hfH : Fits w (2 ^ ((w - 1) / 2) - 1) := by
      change 2 ^ ((w - 1) / 2) - 1 < 2 ^ w; have := Nat.two_pow_pos ((w - 1) / 2); omega
    have hfkM : Fits w (k &&& (2 ^ (w - 1) - 1)) := and_fits_of_lt hfM
    have hfk0 : Fits w ((k &&& (2 ^ (w - 1) - 1)) &&& (2 ^ ((w - 1) / 2) - 1)) :=
      and_fits_of_lt hfH
    have hfk1 : Fits w ((k &&& (2 ^ (w - 1) - 1)) >>> ((w - 1) / 2)) := shr_fits hfkM
    have hhdr : ∃ x₂, ExecWithin (B := .standard) w (ram[
        rBkt ← Reg.base + rOne; rH ← *rBkt;
        rBkt ← rBkt + rOne; rMaskM ← *rBkt;
        rBkt ← rBkt + rOne; rMaskH ← *rBkt;
        rBkt ← rBkt + rOne; rMaskMH ← *rBkt;
        rBkt ← rBkt + rOne; rMaskM2H ← *rBkt;
        rBkt ← rBkt + rOne; rTwoH ← *rBkt;
        rBkt ← rBkt + rOne; rShift ← *rBkt;
        rBkt ← rBkt + rOne; rSeed ← *rBkt;
        rTmp ← Reg.key &&& rMaskM;
        rX0 ← rTmp &&& rMaskH;
        rX1 ← rTmp >>> rH ]) x₁ x₂ 19 ∧
        x₂.mem = x.mem ∧ x₂.regs Reg.base = baseAddr ∧ x₂.regs Reg.key = k ∧
        x₂.regs rZero = 0 ∧ x₂.regs rOne = 1 ∧
        x₂.regs rH = (w - 1) / 2 ∧
        x₂.regs rMaskM = 2 ^ (w - 1) - 1 ∧
        x₂.regs rMaskH = 2 ^ ((w - 1) / 2) - 1 ∧
        x₂.regs rMaskMH = 2 ^ ((w - 1) - (w - 1) / 2) - 1 ∧
        x₂.regs rMaskM2H = 2 ^ ((w - 1) - 2 * ((w - 1) / 2)) - 1 ∧
        x₂.regs rTwoH = 2 * ((w - 1) / 2) ∧
        x₂.regs rShift = w - T.topLog ∧
        x₂.regs rSeed = T.topSeed.val ∧
        x₂.regs rX0 = (k &&& (2 ^ (w - 1) - 1)) &&& (2 ^ ((w - 1) / 2) - 1) ∧
        x₂.regs rX1 = (k &&& (2 ^ (w - 1) - 1)) >>> ((w - 1) / 2) := by
      refine WP.exists_execWithin ?_
      wram_exec [hx1b, hx1k, hx1o, hm1, hm2, hm3, hm4, hm5, hm6, hm7, hm8,
        hf_b1, hf_b2, hf_b3, hf_b4, hf_b5, hf_b6, hf_b7, hf_b8, hfkM, hfk0, hfk1]
      exact ⟨hx1m, by wram_simp [hx1b], by wram_simp [hx1k], by wram_simp [hx1z],
        by wram_simp [hx1o], by wram_simp, by wram_simp, by wram_simp, by wram_simp,
        by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
    obtain ⟨x₂, hex2, hx2m, hx2b, hx2k, hx2z, hx2o, hx2h, hx2mM, hx2mH, hx2mMH, hx2mM2H,
      hx2twoH, hx2sh, hx2sd, hx2x0, hx2x1⟩ := hhdr
    obtain ⟨x₃, hex3, hx3h, hx3m, hx3pres⟩ :=
      evalHashCode_spec hw T.topSeed.isLt hk x₂ hx2o hx2h hx2mM hx2mH hx2mMH hx2mM2H
        hx2twoH hx2k hx2x0 hx2x1 hx2sh hx2sd
    rw [hx2m] at hx3m
    have hx3b : x₃.regs Reg.base = baseAddr := by
      rw [hx3pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx2b]
    have hx3k : x₃.regs Reg.key = k := by
      rw [hx3pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx2k]
    have hx3z : x₃.regs rZero = 0 := by
      rw [hx3pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx2z]
    have hx3o : x₃.regs rOne = 1 := by
      rw [hx3pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx2o]
    have hx3H : x₃.regs rH = (w - 1) / 2 := by
      rw [hx3pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx2h]
    have hx3mM : x₃.regs rMaskM = 2 ^ (w - 1) - 1 := by
      rw [hx3pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx2mM]
    have hx3mH : x₃.regs rMaskH = 2 ^ ((w - 1) / 2) - 1 := by
      rw [hx3pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx2mH]
    have hx3mMH : x₃.regs rMaskMH = 2 ^ ((w - 1) - (w - 1) / 2) - 1 := by
      rw [hx3pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx2mMH]
    have hx3mM2H : x₃.regs rMaskM2H = 2 ^ ((w - 1) - 2 * ((w - 1) / 2)) - 1 := by
      rw [hx3pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx2mM2H]
    have hx3twoH : x₃.regs rTwoH = 2 * ((w - 1) / 2) := by
      rw [hx3pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx2twoH]
    have hx3x0 : x₃.regs rX0 = (k &&& (2 ^ (w - 1) - 1)) &&& (2 ^ ((w - 1) / 2) - 1) := by
      rw [hx3pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx2x0]
    have hx3x1 : x₃.regs rX1 = (k &&& (2 ^ (w - 1) - 1)) >>> ((w - 1) / 2) := by
      rw [hx3pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx2x1]
    let j : Fin (2 ^ T.topLog) :=
      ⟨hashEval w T.topLog T.topSeed.val k, hashEval_lt hw_pos T.topLog_le T.topSeed.val k⟩
    have hf3 : Fits w 3 := harena.of_le (by omega)
    have hf10 : Fits w 10 := harena.of_le (by omega)
    have hf_3j : Fits w (3 * j.val) := harena.of_le (by omega)
    have hf_b10 : Fits w (baseAddr + 10) := harena.of_le (by omega)
    have hf_bkt : Fits w (baseAddr + 10 + 3 * j.val) := harena.of_le (by omega)
    have hm_sb : x₃.mem (baseAddr + 10 + 3 * j.val) =
        if (T.buckets j).nonempty then T.slotBase baseAddr j else 0 := by
      rw [hx3m]; exact hrep.bucket_slotBase hempty j
    have hx3h' : x₃.regs rHash = j.val := hx3h
    have hbkt_load : ∃ x₄, ExecWithin (B := .standard) w (ram[
        rTmp ← #3; rTmp ← rTmp * rHash; rAcc ← #10;
        rBkt ← Reg.base + rAcc; rBkt ← rBkt + rTmp; rSlotBase ← *rBkt ]) x₃ x₄ 6 ∧
        x₄.mem = x.mem ∧ x₄.regs Reg.base = baseAddr ∧ x₄.regs Reg.key = k ∧
        x₄.regs rZero = 0 ∧ x₄.regs rOne = 1 ∧
        x₄.regs rH = (w - 1) / 2 ∧
        x₄.regs rMaskM = 2 ^ (w - 1) - 1 ∧
        x₄.regs rMaskH = 2 ^ ((w - 1) / 2) - 1 ∧
        x₄.regs rMaskMH = 2 ^ ((w - 1) - (w - 1) / 2) - 1 ∧
        x₄.regs rMaskM2H = 2 ^ ((w - 1) - 2 * ((w - 1) / 2)) - 1 ∧
        x₄.regs rTwoH = 2 * ((w - 1) / 2) ∧
        x₄.regs rX0 = (k &&& (2 ^ (w - 1) - 1)) &&& (2 ^ ((w - 1) / 2) - 1) ∧
        x₄.regs rX1 = (k &&& (2 ^ (w - 1) - 1)) >>> ((w - 1) / 2) ∧
        x₄.regs rBkt = baseAddr + 10 + 3 * j.val ∧
        x₄.regs rSlotBase = (if (T.buckets j).nonempty then T.slotBase baseAddr j else 0) := by
      refine WP.exists_execWithin ?_
      wram_exec [hx3b, hx3h', hm_sb, hf3, hf10, hf_3j, hf_b10, hf_bkt]
      exact ⟨hx3m, by wram_simp [hx3b], by wram_simp [hx3k], by wram_simp [hx3z],
        by wram_simp [hx3o], by wram_simp [hx3H], by wram_simp [hx3mM], by wram_simp [hx3mH],
        by wram_simp [hx3mMH], by wram_simp [hx3mM2H], by wram_simp [hx3twoH],
        by wram_simp [hx3x0], by wram_simp [hx3x1], by wram_simp, by wram_simp⟩
    obtain ⟨x₄, hex4, hx4m, hx4b, hx4k, hx4z, hx4o, hx4H, hx4mM, hx4mH, hx4mMH, hx4mM2H,
      hx4twoH, hx4x0, hx4x1, hx4bkt, hx4sb⟩ := hbkt_load
    by_cases hjb : (T.buckets j).nonempty = true
    · have hsb_pos : 0 < T.slotBase baseAddr j := by unfold Table.slotBase; omega
      have hcond2 : (Cond.lt rZero rSlotBase).Holds x₄ := by
        simp [Cond.holds_lt, hx4z, hx4sb, hjb, hsb_pos]
      have hf_bkt1 : Fits w (baseAddr + 10 + 3 * j.val + 1) := harena.of_le (by omega)
      have hf_bkt2 : Fits w (baseAddr + 10 + 3 * j.val + 1 + 1) := harena.of_le (by omega)
      have hm_sh : x₄.mem (baseAddr + 10 + 3 * j.val + 1) = w - (T.buckets j).secLog := by
        rw [hx4m]; exact hrep.bucket_secShift hempty j
      have hm_sd : x₄.mem (baseAddr + 10 + 3 * j.val + 1 + 1) = (T.buckets j).secSeed.val := by
        rw [hx4m]; simpa [Nat.add_assoc] using hrep.bucket_secSeed hempty j
      have hsec_prep : ∃ x₅, ExecWithin (B := .standard) w (ram[
          rBkt ← rBkt + rOne; rShift ← *rBkt; rBkt ← rBkt + rOne; rSeed ← *rBkt ]) x₄ x₅ 4 ∧
          x₅.mem = x.mem ∧ x₅.regs Reg.base = baseAddr ∧ x₅.regs Reg.key = k ∧
          x₅.regs rZero = 0 ∧ x₅.regs rOne = 1 ∧
          x₅.regs rH = (w - 1) / 2 ∧
          x₅.regs rMaskM = 2 ^ (w - 1) - 1 ∧
          x₅.regs rMaskH = 2 ^ ((w - 1) / 2) - 1 ∧
          x₅.regs rMaskMH = 2 ^ ((w - 1) - (w - 1) / 2) - 1 ∧
          x₅.regs rMaskM2H = 2 ^ ((w - 1) - 2 * ((w - 1) / 2)) - 1 ∧
          x₅.regs rTwoH = 2 * ((w - 1) / 2) ∧
          x₅.regs rX0 = (k &&& (2 ^ (w - 1) - 1)) &&& (2 ^ ((w - 1) / 2) - 1) ∧
          x₅.regs rX1 = (k &&& (2 ^ (w - 1) - 1)) >>> ((w - 1) / 2) ∧
          x₅.regs rSlotBase = T.slotBase baseAddr j ∧
          x₅.regs rShift = w - (T.buckets j).secLog ∧
          x₅.regs rSeed = (T.buckets j).secSeed.val := by
        refine WP.exists_execWithin ?_
        wram_exec [hx4bkt, hx4o, hm_sh, hm_sd, hf_bkt1, hf_bkt2]
        exact ⟨hx4m, by wram_simp [hx4b], by wram_simp [hx4k], by wram_simp [hx4z],
          by wram_simp [hx4o], by wram_simp [hx4H], by wram_simp [hx4mM], by wram_simp [hx4mH],
          by wram_simp [hx4mMH], by wram_simp [hx4mM2H], by wram_simp [hx4twoH],
          by wram_simp [hx4x0], by wram_simp [hx4x1], by wram_simp [hx4sb, hjb],
          by wram_simp, by wram_simp⟩
      obtain ⟨x₅, hex5, hx5m, hx5b, hx5k, hx5z, hx5o, hx5H, hx5mM, hx5mH, hx5mMH, hx5mM2H,
        hx5twoH, hx5x0, hx5x1, hx5sb, hx5sh, hx5sd⟩ := hsec_prep
      obtain ⟨x₆, hex6, hx6h, hx6m, hx6pres⟩ :=
        evalHashCode_spec hw (T.buckets j).secSeed.isLt hk x₅ hx5o hx5H hx5mM hx5mH hx5mMH
          hx5mM2H hx5twoH hx5k hx5x0 hx5x1 hx5sh hx5sd
      rw [hx5m] at hx6m
      have hx6b : x₆.regs Reg.base = baseAddr := by
        rw [hx6pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx5b]
      have hx6k : x₆.regs Reg.key = k := by
        rw [hx6pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx5k]
      have hx6z : x₆.regs rZero = 0 := by
        rw [hx6pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx5z]
      have hx6o : x₆.regs rOne = 1 := by
        rw [hx6pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx5o]
      have hx6sb : x₆.regs rSlotBase = T.slotBase baseAddr j := by
        rw [hx6pres _ (by decide) (by decide) (by decide) (by decide) (by decide), hx5sb]
      let s : Fin (2 ^ (T.buckets j).secLog) :=
        ⟨hashEval w (T.buckets j).secLog (T.buckets j).secSeed.val k,
          hashEval_lt hw_pos (T.buckets j).secLog_le (T.buckets j).secSeed.val k⟩
      have hbs : T.bucketSlots j = 2 ^ (T.buckets j).secLog := T.bucketSlots_of_nonempty hjb
      have hsb_le := T.slotBase_add_le_span hempty baseAddr j
      have hf4 : Fits w 4 := harena.of_le (by omega)
      have hf_4s : Fits w (4 * s.val) := harena.of_le (by omega)
      have hf_p0 : Fits w (T.slotBase baseAddr j + 4 * s.val) := harena.of_le (by omega)
      have hf_p1 : Fits w (T.slotBase baseAddr j + 4 * s.val + 1) := harena.of_le (by omega)
      have hf_p2 : Fits w (T.slotBase baseAddr j + 4 * s.val + 1 + 1) := harena.of_le (by omega)
      have hf_p3 : Fits w (T.slotBase baseAddr j + 4 * s.val + 1 + 1 + 1) := harena.of_le (by omega)
      have hslot_c := hrep.slot_contents hempty j hjb s
      have hx6h' : x₆.regs rHash = s.val := hx6h
      cases hfind : entries.find? (fun e =>
          hashEval w T.topLog T.topSeed.val e.key == j.val &&
          hashEval w (T.buckets j).secLog (T.buckets j).secSeed.val e.key == s.val) with
      | none =>
        rw [hfind] at hslot_c
        have hnone_lookup : listLookup entries k = none := by
          rw [listLookup_eq_none_iff]
          intro e he hkeq
          have := List.find?_eq_none.mp hfind e he
          simp [hkeq, j, s] at this
        have hm_f : x₆.mem (T.slotBase baseAddr j + 4 * s.val) = 0 := by rw [hx6m]; exact hslot_c
        have hprobe : ∃ y, ExecWithin w probeSlotCode x₆ y 10 ∧
            y.mem = x.mem ∧ y.regs Reg.base = baseAddr ∧ y.regs Reg.key = k ∧
            y.regs Reg.found = 0 := by
          refine WP.exists_execWithin ?_
          unfold probeSlotCode
          wram_exec [hx6h', hx6sb, hx6o, hx6z, hm_f, hf4, hf_4s, hf_p0]
          exact ⟨hx6m, by wram_simp [hx6b], by wram_simp [hx6k], by wram_simp⟩
        obtain ⟨y, hex7, hym, hyb, hyk, hyf⟩ := hprobe
        have hbr2 : ExecWithin w lookupBucketBranch x₄ y (4 + (27 + 10) + 1) :=
          ExecWithin.branch_pos hcond2 (hex5.seq (hex6.seq hex7))
        have hnonemp : ExecWithin w lookupNonemptyCode x₁ y
            (19 + (27 + (6 + (4 + (27 + 10) + 1)))) :=
          hex2.seq (hex3.seq (hex4.seq hbr2))
        refine ⟨y, (hex1.seq (ExecWithin.branch_pos hcond hnonemp)).mono (by omega),
          hym, hyb, hyk, ?_⟩
        rw [hnone_lookup]; exact hyf
      | some e =>
        rw [hfind] at hslot_c
        rcases hslot_c with ⟨hm0', hm1', hm2', hm3'⟩
        have he_mem : e ∈ entries := List.mem_of_find?_eq_some hfind
        have he_hashes := List.find?_some hfind
        simp only [Bool.and_eq_true, beq_iff_eq] at he_hashes
        by_cases hkeq : e.key = k
        · have hsome_lookup : listLookup entries k = some (e.val1, e.val2) := by
            rw [listLookup_eq_some_iff hnodup]
            cases e; dsimp only at hkeq; subst hkeq; exact he_mem
          have hmf0 : x₆.mem (T.slotBase baseAddr j + 4 * s.val) = 1 := by rw [hx6m]; exact hm0'
          have hmf1 : x₆.mem (T.slotBase baseAddr j + 4 * s.val + 1) = e.key := by
            rw [hx6m]; exact hm1'
          have hmf2 : x₆.mem (T.slotBase baseAddr j + 4 * s.val + 1 + 1) = e.val1 := by
            rw [hx6m]; simpa [Nat.add_assoc] using hm2'
          have hmf3 : x₆.mem (T.slotBase baseAddr j + 4 * s.val + 1 + 1 + 1) = e.val2 := by
            rw [hx6m]; simpa [Nat.add_assoc] using hm3'
          have hprobe : ∃ y, ExecWithin w probeSlotCode x₆ y 14 ∧
              y.mem = x.mem ∧ y.regs Reg.base = baseAddr ∧ y.regs Reg.key = k ∧
              y.regs Reg.found = 1 ∧ y.regs Reg.val1 = e.val1 ∧ y.regs Reg.val2 = e.val2 := by
            refine WP.exists_execWithin ?_
            unfold probeSlotCode
            wram_exec [hx6h', hx6sb, hx6o, hx6k, hmf0, hmf1, hmf2, hmf3, hkeq,
              hf4, hf_4s, hf_p0, hf_p1, hf_p2, hf_p3]
            exact ⟨hx6m, by wram_simp [hx6b], by wram_simp [hx6k],
              by wram_simp, by wram_simp, by wram_simp⟩
          obtain ⟨y, hex7, hym, hyb, hyk, hyf, hyv1, hyv2⟩ := hprobe
          have hbr2 : ExecWithin w lookupBucketBranch x₄ y (4 + (27 + 14) + 1) :=
            ExecWithin.branch_pos hcond2 (hex5.seq (hex6.seq hex7))
          have hnonemp : ExecWithin w lookupNonemptyCode x₁ y
              (19 + (27 + (6 + (4 + (27 + 14) + 1)))) :=
            hex2.seq (hex3.seq (hex4.seq hbr2))
          refine ⟨y, (hex1.seq (ExecWithin.branch_pos hcond hnonemp)).mono (by omega),
            hym, hyb, hyk, ?_⟩
          rw [hsome_lookup]; exact ⟨hyf, hyv1, hyv2⟩
        · have hnone_lookup : listLookup entries k = none := by
            rw [listLookup_eq_none_iff]
            intro e' he' hke'
            have hsame := T.sec_inj j e e' he_mem he' he_hashes.1
              (by rw [hke']) (by rw [he_hashes.2, hke'])
            exact hkeq (hsame.trans hke')
          have hmf0 : x₆.mem (T.slotBase baseAddr j + 4 * s.val) = 1 := by rw [hx6m]; exact hm0'
          have hmf1 : x₆.mem (T.slotBase baseAddr j + 4 * s.val + 1) = e.key := by
            rw [hx6m]; exact hm1'
          have hprobe : ∃ y, ExecWithin w probeSlotCode x₆ y 12 ∧
              y.mem = x.mem ∧ y.regs Reg.base = baseAddr ∧ y.regs Reg.key = k ∧
              y.regs Reg.found = 0 := by
            refine WP.exists_execWithin ?_
            unfold probeSlotCode
            wram_exec [hx6h', hx6sb, hx6o, hx6z, hx6k, hmf0, hmf1, hkeq,
              hf4, hf_4s, hf_p0, hf_p1]
            exact ⟨hx6m, by wram_simp [hx6b], by wram_simp [hx6k], by wram_simp⟩
          obtain ⟨y, hex7, hym, hyb, hyk, hyf⟩ := hprobe
          have hbr2 : ExecWithin w lookupBucketBranch x₄ y (4 + (27 + 12) + 1) :=
            ExecWithin.branch_pos hcond2 (hex5.seq (hex6.seq hex7))
          have hnonemp : ExecWithin w lookupNonemptyCode x₁ y
              (19 + (27 + (6 + (4 + (27 + 12) + 1)))) :=
            hex2.seq (hex3.seq (hex4.seq hbr2))
          refine ⟨y, (hex1.seq (ExecWithin.branch_pos hcond hnonemp)).mono (by omega),
            hym, hyb, hyk, ?_⟩
          rw [hnone_lookup]; exact hyf
    · have hjb' : (T.buckets j).nonempty = false := Bool.eq_false_iff.mpr hjb
      have hcond2 : ¬(Cond.lt rZero rSlotBase).Holds x₄ := by
        simp [Cond.holds_lt, hx4z, hx4sb, hjb']
      have hnone_lookup : listLookup entries k = none := by
        rw [listLookup_eq_none_iff]
        intro e he hke
        have := (T.nonempty_iff j).mpr ⟨e, he, by rw [hke]⟩
        exact hjb this
      have hbr2 : ExecWithin w lookupBucketBranch x₄ (x₄.set Reg.found 0) 3 :=
        ExecWithin.branch_neg hcond2
          (by simpa [hx4z] using
            ExecWithin.copy (B := .standard) (w := w) (d := Reg.found) (s := rZero) (x := x₄))
      have hnonemp : ExecWithin w lookupNonemptyCode x₁ (x₄.set Reg.found 0)
          (19 + (27 + (6 + 3))) :=
        hex2.seq (hex3.seq (hex4.seq hbr2))
      refine ⟨x₄.set Reg.found 0, (hex1.seq (ExecWithin.branch_pos hcond hnonemp)).mono (by omega),
        by simp [hx4m], by simp +decide [hx4b], by simp +decide [hx4k], ?_⟩
      rw [hnone_lookup]; simp +decide

end Papers.arxiv_2606_31030.FKS
