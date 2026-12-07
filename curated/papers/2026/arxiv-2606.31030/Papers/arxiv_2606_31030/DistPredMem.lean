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

public import Papers.arxiv_2606_31030.DistPred
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Flat Word-RAM Memory Layout for Distance-Sensitive Predecessor

This module lays out `Papers.arxiv_2606_31030.DistPred.Structure` in flat word-RAM memory and
verifies a standard word-RAM program `queryCode w : Code .standard 1056` that answers any finger
predecessor query `(t, j₀)` with `j₀ < keys.length` and `t ≤ keys[j₀]` in at most
`6500000 + 160 * (Nat.log 2 (Nat.log 2 (keys[j₀] - t + 2) + 2) + 1)` instructions, preserving
memory and input registers.

## Main definitions

* `Papers.arxiv_2606_31030.DistPred.writeRange`, `foldWrites`: disjoint-region RAM serializers.
* `Papers.arxiv_2606_31030.DistPred.Structure.Rep`, `Structure.writeMem`: flat RAM layout.
* `Papers.arxiv_2606_31030.DistPred.Reg`: caller-visible register interface (`base`, `query`,
  `finger`, `found`, `index`).
* `Papers.arxiv_2606_31030.DistPred.queryCode`: 1056-register standard word-RAM query program.

## Main results

* `Papers.arxiv_2606_31030.DistPred.Structure.rep_writeMem`, `Structure.writeMem_fits`,
  `Structure.Rep.congr`: bounded RAM realization and frame invariance.
* `Papers.arxiv_2606_31030.DistPred.queryCode_spec`: exact finger predecessor in
  `O(1 + log log(keys[j₀] - t + 2))` standard word-RAM instructions.
-/

public section

namespace Papers.arxiv_2606_31030.DistPred

open Cslib.WordRAM Cslib.DataStructure.FusionTree Cslib.DataStructure.FusionTree.WordRAM
open Papers.arxiv_2606_31030.FKS Finset

/-! ## Generic disjoint-region RAM serialization helpers -/

/-- Write a list of words `ws` into `[base, base + ws.length)` of background memory `bg`. -/
def writeRange (base : ℕ) (ws : List ℕ) (bg : ℕ → ℕ) (a : ℕ) : ℕ :=
  if h : base ≤ a ∧ a < base + ws.length then ws[a - base]'(by omega) else bg a

theorem writeRange_outside (base : ℕ) (ws : List ℕ) (bg : ℕ → ℕ) {a : ℕ}
    (ha : a < base ∨ base + ws.length ≤ a) :
    writeRange base ws bg a = bg a := by
  unfold writeRange; rw [dite_eq_right (by omega)]

theorem writeRange_get (base : ℕ) (ws : List ℕ) (bg : ℕ → ℕ) {i : ℕ} (hi : i < ws.length) :
    writeRange base ws bg (base + i) = ws[i] := by
  unfold writeRange
  rw [dite_eq_left (by omega)]
  congr 1; omega

theorem writeRange_holdsList (base : ℕ) (ws : List ℕ) (bg : ℕ → ℕ) :
    Block.HoldsList base ws (writeRange base ws bg) := fun i =>
  writeRange_get base ws bg i.isLt

theorem writeRange_fits {w : ℕ} (base : ℕ) (ws : List ℕ) (bg : ℕ → ℕ)
    (hbg : ∀ a, Fits w (bg a)) (hws : ∀ v ∈ ws, Fits w v) :
    ∀ a, Fits w (writeRange base ws bg a) := by
  intro a
  unfold writeRange
  split_ifs with h
  · exact hws _ (List.getElem_mem _)
  · exact hbg a

/-- Fold localized memory writers `f i` across a list `xs`. -/
def foldWrites {α : Type*} (xs : List α) (f : α → (ℕ → ℕ) → (ℕ → ℕ)) (bg : ℕ → ℕ) : ℕ → ℕ :=
  xs.foldl (fun m i => f i m) bg

theorem foldWrites_outside {α : Type*} (xs : List α) (f : α → (ℕ → ℕ) → (ℕ → ℕ))
    (lo hi : α → ℕ)
    (hloc : ∀ i ∈ xs, ∀ m a, a < lo i ∨ hi i ≤ a → f i m a = m a)
    (bg : ℕ → ℕ) {a : ℕ} (ha : ∀ i ∈ xs, a < lo i ∨ hi i ≤ a) :
    foldWrites xs f bg a = bg a := by
  unfold foldWrites
  induction xs generalizing bg with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [ih (fun i hi' => hloc i (List.mem_cons_of_mem x hi')) (f x bg)
      (fun i hi' => ha i (List.mem_cons_of_mem x hi'))]
    exact hloc x List.mem_cons_self bg a (ha x List.mem_cons_self)

theorem foldWrites_fits {α : Type*} {w : ℕ} (xs : List α) (f : α → (ℕ → ℕ) → (ℕ → ℕ))
    (hfit : ∀ i ∈ xs, ∀ m, (∀ a, Fits w (m a)) → ∀ a, Fits w (f i m a))
    (bg : ℕ → ℕ) (hbg : ∀ a, Fits w (bg a)) :
    ∀ a, Fits w (foldWrites xs f bg a) := by
  unfold foldWrites
  induction xs generalizing bg with
  | nil => exact hbg
  | cons x rest ih =>
    simp only [List.foldl_cons]
    exact ih (fun i hi => hfit i (List.mem_cons_of_mem x hi)) (f x bg)
      (hfit x List.mem_cons_self bg hbg)

theorem foldWrites_agrees {α : Type*} (xs : List α)
    (f : α → (ℕ → ℕ) → (ℕ → ℕ)) (lo hi : α → ℕ)
    (hnd : xs.Nodup)
    (hloc : ∀ i ∈ xs, ∀ m a, a < lo i ∨ hi i ≤ a → f i m a = m a)
    (hdisj : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i)
    (hdet : ∀ i ∈ xs, ∀ m₁ m₂ a, lo i ≤ a → a < hi i → f i m₁ a = f i m₂ a)
    (bg : ℕ → ℕ) {i : α} (hi_mem : i ∈ xs) {a : ℕ} (hlo : lo i ≤ a) (hhi : a < hi i) :
    foldWrites xs f bg a = f i bg a := by
  unfold foldWrites
  induction xs generalizing bg with
  | nil => simp at hi_mem
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hi_mem with rfl | hmem_rest
    · exact foldWrites_outside rest f lo hi
        (fun j hj => hloc j (List.mem_cons_of_mem i hj)) (f i bg)
        (fun j hj => by
          have hne : i ≠ j := fun h => hnd.1 (h ▸ hj)
          have hd := hdisj i List.mem_cons_self j (List.mem_cons_of_mem i hj) hne
          omega)
    · rw [ih hnd.2 (fun j hj => hloc j (List.mem_cons_of_mem x hj))
        (fun j₁ hj₁ j₂ hj₂ =>
          hdisj j₁ (List.mem_cons_of_mem x hj₁) j₂ (List.mem_cons_of_mem x hj₂))
        (fun j hj => hdet j (List.mem_cons_of_mem x hj)) (f x bg) hmem_rest]
      exact hdet i (List.mem_cons_of_mem x hmem_rest) (f x bg) bg a hlo hhi

theorem foldWrites_exists_mem {α : Type*} (xs : List α)
    (f : α → (ℕ → ℕ) → (ℕ → ℕ)) (lo hi : α → ℕ)
    (hnd : xs.Nodup)
    (hloc : ∀ i ∈ xs, ∀ m a, a < lo i ∨ hi i ≤ a → f i m a = m a)
    (hdisj : ∀ i ∈ xs, ∀ j ∈ xs, i ≠ j → hi i ≤ lo j ∨ hi j ≤ lo i)
    (bg : ℕ → ℕ) {i : α} (hi_mem : i ∈ xs) :
    ∃ m', ∀ a, lo i ≤ a → a < hi i → foldWrites xs f bg a = f i m' a := by
  unfold foldWrites
  induction xs generalizing bg with
  | nil => nomatch hi_mem
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.mp hi_mem with rfl | hmem_rest
    · refine ⟨bg, fun a ha1 ha2 => foldWrites_outside rest f lo hi
        (fun j hj => hloc j (List.mem_cons_of_mem i hj)) (f i bg)
        (fun j hj => by
          have hne : i ≠ j := fun h => hnd.1 (h ▸ hj)
          have hd := hdisj i List.mem_cons_self j (List.mem_cons_of_mem i hj) hne
          omega)⟩
    · exact ih hnd.2 (fun j hj => hloc j (List.mem_cons_of_mem x hj))
        (fun j₁ hj₁ j₂ hj₂ =>
          hdisj j₁ (List.mem_cons_of_mem x hj₁) j₂ (List.mem_cons_of_mem x hj₂))
        (f x bg) hmem_rest

/-! ## Address arithmetic and `Structure.Rep` -/

/-- Starting address of the `keyToIdx` FKS table. -/
@[expose] def Structure.keyToIdxBase {w : ℕ} {keys : List ℕ} {hw : 0 < w}
    (_S : Structure w keys hw) (base : ℕ) : ℕ :=
  if keys.length ≤ w then base + 12
  else base + 12 + numBlocks w keys.length + numBlocks w keys.length + (w + 1)

/-- Starting address of `smallFusionTree` (used when `keys.length ≤ w`). -/
@[expose] def Structure.smallTreeBase {w : ℕ} {keys : List ℕ} {hw : 0 < w}
    (S : Structure w keys hw) (base : ℕ) : ℕ :=
  S.keyToIdxBase base + S.keyToIdx.span

/-- Starting address of `B_ptr` array (used when `w < keys.length`). -/
@[expose] def Structure.bPtrBase {w : ℕ} {keys : List ℕ} {hw : 0 < w}
    (_S : Structure w keys hw) (base : ℕ) : ℕ :=
  base + 12

/-- Starting address of `R` (block minima) array (used when `w < keys.length`). -/
@[expose] def Structure.rMinBase {w : ℕ} {keys : List ℕ} {hw : 0 < w}
    (_S : Structure w keys hw) (base : ℕ) : ℕ :=
  base + 12 + numBlocks w keys.length

/-- Starting address of `H_ptr` array (used when `w < keys.length`). -/
@[expose] def Structure.hPtrBase {w : ℕ} {keys : List ℕ} {hw : 0 < w}
    (_S : Structure w keys hw) (base : ℕ) : ℕ :=
  base + 12 + 2 * numBlocks w keys.length

/-- Starting address of the contiguous block-fusion-tree region. -/
@[expose] def Structure.ftRegionBase {w : ℕ} {keys : List ℕ} {hw : 0 < w}
    (S : Structure w keys hw) (base : ℕ) : ℕ :=
  S.keyToIdxBase base + S.keyToIdx.span

/-- Starting address of block `b`'s fusion tree. -/
@[expose] def Structure.blockTreeBase {w : ℕ} {keys : List ℕ} {hw : 0 < w}
    (S : Structure w keys hw) (base : ℕ) (b : Fin (numBlocks w keys.length)) : ℕ :=
  S.ftRegionBase base +
    ∑ i ∈ Finset.univ.filter (· < b), WordRAM.span (blockFusionTree w keys i.val)

/-- Starting address of the contiguous prefix-FKS-table region. -/
@[expose] def Structure.prefRegionBase {w : ℕ} {keys : List ℕ} {hw : 0 < w}
    (S : Structure w keys hw) (base : ℕ) : ℕ :=
  S.ftRegionBase base +
    ∑ b : Fin (numBlocks w keys.length), WordRAM.span (blockFusionTree w keys b.val)

/-- Starting address of prefix FKS table `H_h`. -/
@[expose] def Structure.prefixTableBase {w : ℕ} {keys : List ℕ} {hw : 0 < w}
    (S : Structure w keys hw) (base : ℕ) (h : Fin (w + 1)) : ℕ :=
  S.prefRegionBase base +
    ∑ i ∈ Finset.univ.filter (· < h), (S.prefixTables i).span

private theorem prefix_sum_le_total {n : ℕ} (f : Fin n → ℕ) (j : Fin n) :
    (∑ i ∈ Finset.univ.filter (· < j), f i) + f j ≤ ∑ i : Fin n, f i := by
  have hnot : j ∉ Finset.univ.filter (· < j) := by simp
  rw [Nat.add_comm, ← Finset.sum_insert hnot]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem prefix_sum_mono {n : ℕ} (f : Fin n → ℕ) {i j : Fin n} (hij : i < j) :
    (∑ k ∈ Finset.univ.filter (· < i), f k) + f i ≤ ∑ k ∈ Finset.univ.filter (· < j), f k := by
  have hnot : i ∉ Finset.univ.filter (· < i) := by simp
  rw [Nat.add_comm, ← Finset.sum_insert hnot]
  refine Finset.sum_le_sum_of_subset fun k hk => ?_
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
  rcases hk with rfl | hki
  · exact hij
  · exact lt_trans hki hij

theorem Structure.blockTreeBase_add_le {w : ℕ} {keys : List ℕ} {hw : 0 < w}
    (S : Structure w keys hw) (base : ℕ) (b : Fin (numBlocks w keys.length)) :
    S.blockTreeBase base b + WordRAM.span (blockFusionTree w keys b.val) ≤
      S.prefRegionBase base := by
  unfold Structure.blockTreeBase Structure.prefRegionBase
  have := prefix_sum_le_total (fun i : Fin (numBlocks w keys.length) =>
    WordRAM.span (blockFusionTree w keys i.val)) b
  omega

theorem Structure.prefixTableBase_add_le {w : ℕ} {keys : List ℕ} {hw : 0 < w}
    (S : Structure w keys hw) (hlarge : ¬ keys.length ≤ w) (base : ℕ) (h : Fin (w + 1)) :
    S.prefixTableBase base h + (S.prefixTables h).span ≤ base + S.span := by
  have hsp := S.span_large hlarge
  unfold Structure.prefixTableBase Structure.prefRegionBase Structure.ftRegionBase
    Structure.keyToIdxBase
  rw [ite_eq_right hlarge]
  have := prefix_sum_le_total (fun i : Fin (w + 1) => (S.prefixTables i).span) h
  omega

theorem Structure.prefRegionBase_le_span {w : ℕ} {keys : List ℕ} {hw : 0 < w}
    (S : Structure w keys hw) (hlarge : ¬ keys.length ≤ w) (base : ℕ) :
    S.prefRegionBase base ≤ base + S.span := by
  have hsp := S.span_large hlarge
  unfold Structure.prefRegionBase Structure.ftRegionBase Structure.keyToIdxBase
  rw [ite_eq_right hlarge]
  omega

/-- The `keyToIdx` FKS table fits inside `[base, base + S.span)`. -/
theorem Structure.keyToIdxBase_add_le_span {w : ℕ} {keys : List ℕ} {hw : 0 < w}
    (S : Structure w keys hw) (base : ℕ) :
    S.keyToIdxBase base + S.keyToIdx.span ≤ base + S.span := by
  by_cases hs : keys.length ≤ w
  · have hsp := S.span_small hs
    unfold Structure.keyToIdxBase; rw [ite_eq_left hs]; omega
  · have hsp := S.span_large hs
    unfold Structure.keyToIdxBase; rw [ite_eq_right hs]; omega

/-- In small-array mode, the small fusion tree fits inside `[base, base + S.span)`. -/
theorem Structure.smallTreeBase_add_le_span {w : ℕ} {keys : List ℕ} {hw : 0 < w}
    (S : Structure w keys hw) (hsmall : keys.length ≤ w) (base : ℕ) :
    S.smallTreeBase base + WordRAM.span (smallFusionTree w keys) ≤ base + S.span := by
  have hsp := S.span_small hsmall
  unfold Structure.smallTreeBase Structure.keyToIdxBase
  rw [ite_eq_left hsmall]; omega

/-- In large-array mode, `B_ptr[b]` lies strictly inside `[base, base + S.span)`. -/
theorem Structure.bPtrBase_add_lt_span {w : ℕ} {keys : List ℕ} {hw : 0 < w}
    (S : Structure w keys hw) (hlarge : ¬ keys.length ≤ w) (base : ℕ)
    {b : ℕ} (hb : b < numBlocks w keys.length) :
    S.bPtrBase base + b < base + S.span := by
  have hsp := S.span_large hlarge
  unfold Structure.bPtrBase; omega

/-- In large-array mode, `R[b]` lies strictly inside `[base, base + S.span)`. -/
theorem Structure.rMinBase_add_lt_span {w : ℕ} {keys : List ℕ} {hw : 0 < w}
    (S : Structure w keys hw) (hlarge : ¬ keys.length ≤ w) (base : ℕ)
    {b : ℕ} (hb : b < numBlocks w keys.length) :
    S.rMinBase base + b < base + S.span := by
  have hsp := S.span_large hlarge
  unfold Structure.rMinBase; omega

/-- In large-array mode, `H_ptr[k]` lies strictly inside `[base, base + S.span)`. -/
theorem Structure.hPtrBase_add_lt_span {w : ℕ} {keys : List ℕ} {hw : 0 < w}
    (S : Structure w keys hw) (hlarge : ¬ keys.length ≤ w) (base : ℕ)
    {k : ℕ} (hk : k ≤ w) :
    S.hPtrBase base + k < base + S.span := by
  have hsp := S.span_large hlarge
  unfold Structure.hPtrBase; omega

/-- Flat word-RAM memory representation predicate for `S : Structure w keys hw` at `base`. -/
structure Structure.Rep {w : ℕ} {keys : List ℕ} {hw : 0 < w}
    (S : Structure w keys hw) (base : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Header word 0: mode (`0` if `keys.length ≤ w`, `1` if blocked). -/
  hdr_mode : mem base = if keys.length ≤ w then 0 else 1
  /-- Header word 1: word width `w`. -/
  hdr_w : mem (base + 1) = w
  /-- Header word 2: `keyToIdxBase`. -/
  hdr_keyToIdx : mem (base + 2) = S.keyToIdxBase base
  /-- Header word 3: `smallTreeBase` (used in small mode). -/
  hdr_smallTree : mem (base + 3) = S.smallTreeBase base
  /-- Header word 4: `bPtrBase`. -/
  hdr_bPtr : mem (base + 4) = S.bPtrBase base
  /-- Header word 5: `rMinBase`. -/
  hdr_rMin : mem (base + 5) = S.rMinBase base
  /-- Header word 6: `hPtrBase`. -/
  hdr_hPtr : mem (base + 6) = S.hPtrBase base
  /-- Representation of the `keyToIdx` FKS table. -/
  keyToIdx_rep : S.keyToIdx.Rep (S.keyToIdxBase base) mem
  /-- Representation of the small fusion tree when `keys.length ≤ w`. -/
  small_rep : keys.length ≤ w →
    WordRAM.Rep (parameterWords w) (smallFusionTree w keys) (S.smallTreeBase base) mem
  /-- Block fusion-tree pointer table when `w < keys.length`. -/
  bPtr_rep : ¬ keys.length ≤ w → ∀ b : Fin (numBlocks w keys.length),
    mem (S.bPtrBase base + b.val) = S.blockTreeBase base b
  /-- Block minima array `R` when `w < keys.length`. -/
  rMin_rep : ¬ keys.length ≤ w → ∀ b : Fin (numBlocks w keys.length),
    mem (S.rMinBase base + b.val) = blockMin w keys b.val hw b.isLt
  /-- Prefix FKS pointer table `H_ptr` when `w < keys.length`. -/
  hPtr_rep : ¬ keys.length ≤ w → ∀ h : Fin (w + 1),
    mem (S.hPtrBase base + h.val) = S.prefixTableBase base h
  /-- Every block fusion tree is represented when `w < keys.length`. -/
  blockTree_rep : ¬ keys.length ≤ w → ∀ b : Fin (numBlocks w keys.length),
    WordRAM.Rep (parameterWords w) (blockFusionTree w keys b.val) (S.blockTreeBase base b) mem
  /-- Every prefix FKS table is represented when `w < keys.length`. -/
  prefixTable_rep : ¬ keys.length ≤ w → ∀ h : Fin (w + 1),
    (S.prefixTables h).Rep (S.prefixTableBase base h) mem

/-- Frame invariance: agreeing on `[base, base + S.span)` preserves `S.Rep`. -/
theorem Structure.Rep.congr {w base : ℕ} {keys : List ℕ} {hw : 0 < w}
    {S : Structure w keys hw} {mem mem' : ℕ → ℕ} (hrep : S.Rep base mem)
    (heq : ∀ a, base ≤ a → a < base + S.span → mem' a = mem a) :
    S.Rep base mem' := by
  have h12 : 12 ≤ S.span := S.twelve_le_span
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq _ (by omega) (by omega)]; exact hrep.hdr_mode
  · rw [heq _ (by omega) (by omega)]; exact hrep.hdr_w
  · rw [heq _ (by omega) (by omega)]; exact hrep.hdr_keyToIdx
  · rw [heq _ (by omega) (by omega)]; exact hrep.hdr_smallTree
  · rw [heq _ (by omega) (by omega)]; exact hrep.hdr_bPtr
  · rw [heq _ (by omega) (by omega)]; exact hrep.hdr_rMin
  · rw [heq _ (by omega) (by omega)]; exact hrep.hdr_hPtr
  · refine hrep.keyToIdx_rep.congr fun a ha1 ha2 => heq a ?_ ?_
    · unfold Structure.keyToIdxBase at ha1; split_ifs at ha1 <;> omega
    · have := S.keyToIdxBase_add_le_span base; omega
  · intro hsmall
    refine Block.HoldsList.frame (hrep.small_rep hsmall) fun a ha1 ha2 => ?_
    rw [encode_length] at ha2
    have hlo : base ≤ S.smallTreeBase base := by
      unfold Structure.smallTreeBase Structure.keyToIdxBase; rw [ite_eq_left hsmall]; omega
    have hhi := S.smallTreeBase_add_le_span hsmall base
    exact heq a (by omega) (by omega)
  · intro hlarge b
    have hhi := S.bPtrBase_add_lt_span hlarge base b.isLt
    rw [heq _ (by unfold Structure.bPtrBase; omega) hhi]; exact hrep.bPtr_rep hlarge b
  · intro hlarge b
    have hhi := S.rMinBase_add_lt_span hlarge base b.isLt
    rw [heq _ (by unfold Structure.rMinBase; omega) hhi]; exact hrep.rMin_rep hlarge b
  · intro hlarge h
    have hhi := S.hPtrBase_add_lt_span hlarge base (by omega : h.val ≤ w)
    rw [heq _ (by unfold Structure.hPtrBase; omega) hhi]; exact hrep.hPtr_rep hlarge h
  · intro hlarge b
    refine Block.HoldsList.frame (hrep.blockTree_rep hlarge b) fun a ha1 ha2 => ?_
    rw [encode_length] at ha2
    have hlo : base ≤ S.blockTreeBase base b := by
      unfold Structure.blockTreeBase Structure.ftRegionBase Structure.keyToIdxBase
      rw [ite_eq_right hlarge]; omega
    have hhi1 := S.blockTreeBase_add_le base b
    have hhi2 := S.prefRegionBase_le_span hlarge base
    exact heq a (by omega) (by omega)
  · intro hlarge h
    refine (hrep.prefixTable_rep hlarge h).congr fun a ha1 ha2 => ?_
    have hlo : base ≤ S.prefixTableBase base h := by
      unfold Structure.prefixTableBase Structure.prefRegionBase Structure.ftRegionBase
        Structure.keyToIdxBase
      rw [ite_eq_right hlarge]; omega
    have hhi := S.prefixTableBase_add_le hlarge base h
    exact heq a (by omega) (by omega)

/-! ## Concrete flat RAM serialization (`Structure.writeMem`) -/

private def Structure.headerWords {w : ℕ} {keys : List ℕ} {hw : 0 < w}
    (S : Structure w keys hw) (base : ℕ) : List ℕ :=
  [if keys.length ≤ w then 0 else 1, w, S.keyToIdxBase base, S.smallTreeBase base,
   S.bPtrBase base, S.rMinBase base, S.hPtrBase base, 0, 0, 0, 0, 0]

/-- Serialize `S : Structure w keys hw` into `[base, base + S.span)` of background memory `bg`. -/
noncomputable def Structure.writeMem {w : ℕ} {keys : List ℕ} {hw : 0 < w}
    (S : Structure w keys hw) (base : ℕ) (bg : ℕ → ℕ) : ℕ → ℕ :=
  let m0 := writeRange base (S.headerWords base) bg
  if keys.length ≤ w then
    let m1 := S.keyToIdx.writeMem (S.keyToIdxBase base) m0
    writeRange (S.smallTreeBase base)
      (encode (parameterWords w) (S.smallTreeBase base) (smallFusionTree w keys)) m1
  else
    let L' := numBlocks w keys.length
    let bPtrList := (List.finRange L').map (fun b => S.blockTreeBase base b)
    let rMinList := (List.finRange L').map (fun b => blockMin w keys b.val hw b.isLt)
    let hPtrList := (List.finRange (w + 1)).map (fun h => S.prefixTableBase base h)
    let m1 := writeRange (S.bPtrBase base) bPtrList m0
    let m2 := writeRange (S.rMinBase base) rMinList m1
    let m3 := writeRange (S.hPtrBase base) hPtrList m2
    let m4 := S.keyToIdx.writeMem (S.keyToIdxBase base) m3
    let m5 := foldWrites (List.finRange L')
      (fun b m => writeRange (S.blockTreeBase base b)
        (encode (parameterWords w) (S.blockTreeBase base b) (blockFusionTree w keys b.val)) m) m4
    foldWrites (List.finRange (w + 1))
      (fun h m => (S.prefixTables h).writeMem (S.prefixTableBase base h) m) m5

theorem Structure.writeMem_outside {w : ℕ} {keys : List ℕ} {hw : 0 < w}
    (S : Structure w keys hw) (base : ℕ) (bg : ℕ → ℕ) {a : ℕ}
    (ha : a < base ∨ base + S.span ≤ a) :
    S.writeMem base bg a = bg a := by
  unfold Structure.writeMem
  have h12 : 12 ≤ S.span := S.twelve_le_span
  by_cases hsmall : keys.length ≤ w
  · rw [ite_eq_left hsmall]
    have hsp := S.span_small hsmall
    have hkb : S.keyToIdxBase base = base + 12 := by
      unfold Structure.keyToIdxBase; rw [ite_eq_left hsmall]
    have hsb : S.smallTreeBase base = base + 12 + S.keyToIdx.span := by
      unfold Structure.smallTreeBase; rw [hkb]
    rw [writeRange_outside _ _ _ (by rw [encode_length]; omega)]
    rw [S.keyToIdx.writeMem_outside _ _ (by omega)]
    rw [writeRange_outside _ _ _ (by simp [Structure.headerWords]; omega)]
  · rw [ite_eq_right hsmall]
    have hpref_out : ∀ h ∈ List.finRange (w + 1),
        a < S.prefixTableBase base h ∨ S.prefixTableBase base h + (S.prefixTables h).span ≤ a := by
      intro h _
      have hlo : base ≤ S.prefixTableBase base h := by
        unfold Structure.prefixTableBase Structure.prefRegionBase Structure.ftRegionBase
          Structure.keyToIdxBase
        rw [ite_eq_right hsmall]; omega
      have hhi := S.prefixTableBase_add_le hsmall base h
      omega
    rw [foldWrites_outside _ _ (fun h => S.prefixTableBase base h)
      (fun h => S.prefixTableBase base h + (S.prefixTables h).span)
      (fun h _ m x hx => (S.prefixTables h).writeMem_outside _ m hx) _ hpref_out]
    have hft_out : ∀ b ∈ List.finRange (numBlocks w keys.length),
        a < S.blockTreeBase base b ∨
          S.blockTreeBase base b + WordRAM.span (blockFusionTree w keys b.val) ≤ a := by
      intro b _
      have hlo : base ≤ S.blockTreeBase base b := by
        unfold Structure.blockTreeBase Structure.ftRegionBase Structure.keyToIdxBase
        rw [ite_eq_right hsmall]; omega
      have hhi1 := S.blockTreeBase_add_le base b
      have hhi2 := S.prefRegionBase_le_span hsmall base
      omega
    rw [foldWrites_outside _ _ (fun b => S.blockTreeBase base b)
      (fun b => S.blockTreeBase base b + WordRAM.span (blockFusionTree w keys b.val))
      (fun b _ m x hx => writeRange_outside _ _ m (by rw [encode_length]; exact hx)) _ hft_out]
    have hkb : S.keyToIdxBase base =
        base + 12 + numBlocks w keys.length + numBlocks w keys.length + (w + 1) := by
      unfold Structure.keyToIdxBase; rw [ite_eq_right hsmall]
    have hsp := S.span_large hsmall
    rw [S.keyToIdx.writeMem_outside _ _ (by omega)]
    rw [writeRange_outside _ _ _ (by simp [Structure.hPtrBase]; omega)]
    rw [writeRange_outside _ _ _ (by simp [Structure.rMinBase]; omega)]
    rw [writeRange_outside _ _ _ (by simp [Structure.bPtrBase]; omega)]
    rw [writeRange_outside _ _ _ (by simp [Structure.headerWords]; omega)]

theorem Structure.rep_writeMem {w : ℕ} {keys : List ℕ} {hw : 0 < w}
    (S : Structure w keys hw) (base : ℕ) (bg : ℕ → ℕ) :
    S.Rep base (S.writeMem base bg) := by
  by_cases hsmall : keys.length ≤ w
  · have hmem : ∀ a, S.writeMem base bg a =
        writeRange (S.smallTreeBase base)
          (encode (parameterWords w) (S.smallTreeBase base) (smallFusionTree w keys))
          (S.keyToIdx.writeMem (S.keyToIdxBase base)
            (writeRange base (S.headerWords base) bg)) a := fun a => by
      unfold Structure.writeMem; rw [ite_eq_left hsmall]
    have hkb : S.keyToIdxBase base = base + 12 := by
      unfold Structure.keyToIdxBase; rw [ite_eq_left hsmall]
    have hsb : S.smallTreeBase base = base + 12 + S.keyToIdx.span := by
      unfold Structure.smallTreeBase; rw [hkb]
    have hhdr : ∀ i (hi : i < 12), S.writeMem base bg (base + i) = (S.headerWords base)[i]'(by
        simp [Structure.headerWords]; omega) := fun i hi => by
      rw [hmem, writeRange_outside _ _ _ (by rw [encode_length]; omega),
        S.keyToIdx.writeMem_outside _ _ (by omega),
        writeRange_get base (S.headerWords base) bg (by simp [Structure.headerWords]; omega)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => absurd hsmall h,
      fun h => absurd hsmall h, fun h => absurd hsmall h, fun h => absurd hsmall h,
      fun h => absurd hsmall h⟩
    · simpa [Structure.headerWords] using hhdr 0 (by omega)
    · simpa [Structure.headerWords] using hhdr 1 (by omega)
    · simpa [Structure.headerWords] using hhdr 2 (by omega)
    · simpa [Structure.headerWords] using hhdr 3 (by omega)
    · simpa [Structure.headerWords] using hhdr 4 (by omega)
    · simpa [Structure.headerWords] using hhdr 5 (by omega)
    · simpa [Structure.headerWords] using hhdr 6 (by omega)
    · refine (S.keyToIdx.rep_writeMem (S.keyToIdxBase base)
        (writeRange base (S.headerWords base) bg)).congr fun a ha1 ha2 => ?_
      rw [hmem, writeRange_outside _ _ _ (by rw [encode_length]; omega)]
    · intro _
      refine (writeRange_holdsList (S.smallTreeBase base)
        (encode (parameterWords w) (S.smallTreeBase base) (smallFusionTree w keys))
        (S.keyToIdx.writeMem (S.keyToIdxBase base)
          (writeRange base (S.headerWords base) bg))).frame fun a _ _ => hmem a
  · let L' := numBlocks w keys.length
    let m0 := writeRange base (S.headerWords base) bg
    let bPtrList := (List.finRange L').map (fun b => S.blockTreeBase base b)
    let rMinList := (List.finRange L').map (fun b => blockMin w keys b.val hw b.isLt)
    let hPtrList := (List.finRange (w + 1)).map (fun h => S.prefixTableBase base h)
    let m1 := writeRange (S.bPtrBase base) bPtrList m0
    let m2 := writeRange (S.rMinBase base) rMinList m1
    let m3 := writeRange (S.hPtrBase base) hPtrList m2
    let m4 := S.keyToIdx.writeMem (S.keyToIdxBase base) m3
    let m5 := foldWrites (List.finRange L')
      (fun b m => writeRange (S.blockTreeBase base b)
        (encode (parameterWords w) (S.blockTreeBase base b) (blockFusionTree w keys b.val)) m) m4
    let m6 := foldWrites (List.finRange (w + 1))
      (fun h m => (S.prefixTables h).writeMem (S.prefixTableBase base h) m) m5
    have hmem : ∀ a, S.writeMem base bg a = m6 a := fun a => by
      unfold Structure.writeMem; rw [ite_eq_right hsmall]
    have hkb : S.keyToIdxBase base = base + 12 + L' + L' + (w + 1) := by
      unfold Structure.keyToIdxBase; rw [ite_eq_right hsmall]
    have hftb : S.ftRegionBase base = S.keyToIdxBase base + S.keyToIdx.span := rfl
    have hm6_lt : ∀ a, a < S.prefRegionBase base → m6 a = m5 a := fun a ha => by
      refine foldWrites_outside _ _ (fun h => S.prefixTableBase base h)
        (fun h => S.prefixTableBase base h + (S.prefixTables h).span)
        (fun h _ m x hx => (S.prefixTables h).writeMem_outside _ m hx) m5 fun h _ => ?_
      left; unfold Structure.prefixTableBase; omega
    have hm5_lt : ∀ a, a < S.ftRegionBase base → m5 a = m4 a := fun a ha => by
      refine foldWrites_outside _ _ (fun b => S.blockTreeBase base b)
        (fun b => S.blockTreeBase base b + WordRAM.span (blockFusionTree w keys b.val))
        (fun b _ m x hx => writeRange_outside _ _ m (by rw [encode_length]; exact hx)) m4
        fun b _ => ?_
      left; unfold Structure.blockTreeBase; omega
    have hpref_ge : S.ftRegionBase base ≤ S.prefRegionBase base := by
      unfold Structure.prefRegionBase; omega
    have hhdr : ∀ i (hi : i < 12), S.writeMem base bg (base + i) = (S.headerWords base)[i]'(by
        simp [Structure.headerWords]; omega) := fun i hi => by
      rw [hmem, hm6_lt _ (by omega), hm5_lt _ (by omega)]
      dsimp only [m4, m3, m2, m1, m0]
      rw [S.keyToIdx.writeMem_outside _ _ (by omega),
        writeRange_outside _ _ _ (by simp [hPtrList, Structure.hPtrBase]; omega),
        writeRange_outside _ _ _ (by simp [rMinList, Structure.rMinBase]; omega),
        writeRange_outside _ _ _ (by simp [bPtrList, Structure.bPtrBase]; omega),
        writeRange_get base (S.headerWords base) bg (by simp [Structure.headerWords]; omega)]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun h => absurd h hsmall, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Structure.headerWords] using hhdr 0 (by omega)
    · simpa [Structure.headerWords] using hhdr 1 (by omega)
    · simpa [Structure.headerWords] using hhdr 2 (by omega)
    · simpa [Structure.headerWords] using hhdr 3 (by omega)
    · simpa [Structure.headerWords] using hhdr 4 (by omega)
    · simpa [Structure.headerWords] using hhdr 5 (by omega)
    · simpa [Structure.headerWords] using hhdr 6 (by omega)
    · refine (S.keyToIdx.rep_writeMem (S.keyToIdxBase base) m3).congr fun a ha1 ha2 => ?_
      rw [hmem, hm6_lt _ (by omega), hm5_lt _ (by omega)]
    · intro _ b
      rw [hmem, hm6_lt _ (by unfold Structure.bPtrBase; omega),
        hm5_lt _ (by unfold Structure.bPtrBase; omega)]
      dsimp only [m4, m3, m2, m1, m0]
      rw [S.keyToIdx.writeMem_outside _ _ (by unfold Structure.bPtrBase; omega),
        writeRange_outside _ _ _
          (by simp [hPtrList, Structure.hPtrBase, Structure.bPtrBase]; omega),
        writeRange_outside _ _ _ (by simp [rMinList, Structure.rMinBase, Structure.bPtrBase]),
        writeRange_get _ _ _
          (by simp only [bPtrList, List.length_map, List.length_finRange]; exact b.isLt)]
      simp [bPtrList]
    · intro _ b
      rw [hmem, hm6_lt _ (by unfold Structure.rMinBase; omega),
        hm5_lt _ (by unfold Structure.rMinBase; omega)]
      dsimp only [m4, m3, m2, m1, m0]
      rw [S.keyToIdx.writeMem_outside _ _ (by unfold Structure.rMinBase; omega),
        writeRange_outside _ _ _
          (by simp [hPtrList, Structure.hPtrBase, Structure.rMinBase]; omega),
        writeRange_get _ _ _
          (by simp only [rMinList, List.length_map, List.length_finRange]; exact b.isLt)]
      simp [rMinList]
    · intro _ h
      rw [hmem, hm6_lt _ (by unfold Structure.hPtrBase; omega),
        hm5_lt _ (by unfold Structure.hPtrBase; omega)]
      dsimp only [m4, m3, m2, m1, m0]
      rw [S.keyToIdx.writeMem_outside _ _ (by unfold Structure.hPtrBase; omega),
        writeRange_get _ _ _ (by simp [hPtrList]; omega)]
      simp [hPtrList]
    · intro _ b
      refine (writeRange_holdsList (S.blockTreeBase base b)
        (encode (parameterWords w) (S.blockTreeBase base b) (blockFusionTree w keys b.val))
        m4).frame fun a ha1 ha2 => ?_
      rw [encode_length] at ha2
      have hle := S.blockTreeBase_add_le base b
      rw [hmem, hm6_lt a (by omega)]
      exact foldWrites_agrees (List.finRange L')
        (fun b' m => writeRange (S.blockTreeBase base b')
          (encode (parameterWords w) (S.blockTreeBase base b') (blockFusionTree w keys b'.val)) m)
        (fun b' => S.blockTreeBase base b')
        (fun b' => S.blockTreeBase base b' + WordRAM.span (blockFusionTree w keys b'.val))
        (List.nodup_finRange L')
        (fun b' _ m x hx => writeRange_outside _ _ m (by rw [encode_length]; exact hx))
        (fun b₁ _ b₂ _ hne => by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · left; unfold Structure.blockTreeBase
            have := prefix_sum_mono (fun i : Fin (numBlocks w keys.length) =>
              WordRAM.span (blockFusionTree w keys i.val)) hlt
            omega
          · right; unfold Structure.blockTreeBase
            have := prefix_sum_mono (fun i : Fin (numBlocks w keys.length) =>
              WordRAM.span (blockFusionTree w keys i.val)) hgt
            omega)
        (fun b' _ m₁ m₂ x hx1 hx2 => by
          unfold writeRange
          rw [dite_eq_left (by rw [encode_length]; exact ⟨hx1, hx2⟩),
            dite_eq_left (by rw [encode_length]; exact ⟨hx1, hx2⟩)])
        m4 (List.mem_finRange b) ha1 ha2
    · intro _ h
      refine ((S.prefixTables h).rep_writeMem (S.prefixTableBase base h) m5).congr
        fun a ha1 ha2 => ?_
      rw [hmem]
      exact foldWrites_agrees (List.finRange (w + 1))
        (fun h' m => (S.prefixTables h').writeMem (S.prefixTableBase base h') m)
        (fun h' => S.prefixTableBase base h')
        (fun h' => S.prefixTableBase base h' + (S.prefixTables h').span)
        (List.nodup_finRange (w + 1))
        (fun h' _ m x hx => (S.prefixTables h').writeMem_outside _ m hx)
        (fun h₁ _ h₂ _ hne => by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · left; unfold Structure.prefixTableBase
            have := prefix_sum_mono (fun i : Fin (w + 1) => (S.prefixTables i).span) hlt
            omega
          · right; unfold Structure.prefixTableBase
            have := prefix_sum_mono (fun i : Fin (w + 1) => (S.prefixTables i).span) hgt
            omega)
        (fun h' _ m₁ m₂ x hx1 hx2 => (S.prefixTables h').writeMem_inside_congr _ m₁ m₂ hx1 hx2)
        m5 (List.mem_finRange h) ha1 ha2

theorem encode_build_fits {w p : ℕ} {xs : List ℕ}
    (hk : ∀ k ∈ xs, Fits w k) (ha : ArenaFits w p (Tree.build (branching w) xs)) :
    ∀ v ∈ encode (parameterWords w) p (Tree.build (branching w) xs), Fits w v := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
  have hm := memory_fits ha (preprocessed_contentFits_build w xs hk) (p + i)
  have heq : memory (parameterWords w) (Tree.build (branching w) xs) p (p + i) =
      (encode (parameterWords w) p (Tree.build (branching w) xs))[i] := by
    simp [memory, hi]
  rwa [heq] at hm

theorem Structure.writeMem_fits {w : ℕ} (hw : 4 ≤ w) {keys : List ℕ}
    (hfit : ∀ k ∈ keys, Fits w k) (hlen : Fits w keys.length)
    (S : Structure w keys (by omega)) {base : ℕ} {bg : ℕ → ℕ}
    (hbg : ∀ a, Fits w (bg a))
    (harena : Fits w (base + S.span)) :
    ∀ a, Fits w (S.writeMem base bg a) := by
  have hw_pos : 0 < w := by omega
  have h12 : 12 ≤ S.span := S.twelve_le_span
  have hf1 : Fits w 1 := harena.of_le (by omega)
  have hfw : Fits w w := Nat.lt_two_pow_self
  have hki_le := S.keyToIdxBase_add_le_span base
  have hhdr_fits : ∀ v ∈ S.headerWords base, Fits w v := by
    intro v hv
    simp only [Structure.headerWords, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · split_ifs <;> [exact fits_zero w; exact hf1]
    · exact hfw
    · exact harena.of_le (by omega)
    · exact harena.of_le (by unfold Structure.smallTreeBase; omega)
    · refine harena.of_le ?_
      unfold Structure.bPtrBase; omega
    · by_cases hs : keys.length ≤ w
      · unfold Structure.rMinBase
        have hnb := numBlocks_le_one_of_le hw_pos hs
        have h13 : 12 + numBlocks w keys.length ≤ S.span := by
          have hsp := S.span_small hs
          have : 18 ≤ WordRAM.span (smallFusionTree w keys) := by
            cases smallFusionTree w keys <;> simp [WordRAM.span, WordRAM.headerWords]; omega
          omega
        exact harena.of_le (by omega)
      · have hsp := S.span_large hs
        exact harena.of_le (by unfold Structure.rMinBase; omega)
    · by_cases hs : keys.length ≤ w
      · unfold Structure.hPtrBase
        have hnb := numBlocks_le_one_of_le hw_pos hs
        have h14 : 12 + 2 * numBlocks w keys.length ≤ S.span := by
          have hsp := S.span_small hs
          have : 18 ≤ WordRAM.span (smallFusionTree w keys) := by
            cases smallFusionTree w keys <;> simp [WordRAM.span, WordRAM.headerWords]; omega
          omega
        exact harena.of_le (by omega)
      · have hsp := S.span_large hs
        exact harena.of_le (by unfold Structure.hPtrBase; omega)
    · exact fits_zero w
    · exact fits_zero w
    · exact fits_zero w
    · exact fits_zero w
    · exact fits_zero w
  have hm0_fit : ∀ a, Fits w (writeRange base (S.headerWords base) bg a) :=
    writeRange_fits base _ bg hbg hhdr_fits
  have hki_arena : Fits w (S.keyToIdxBase base + S.keyToIdx.span) := harena.of_le hki_le
  have hki_ent : ∀ e ∈ keyToIdxEntries keys, Fits w e.key ∧ Fits w e.val1 ∧ Fits w e.val2 :=
    keyToIdxEntries_fits hfit hlen
  unfold Structure.writeMem
  by_cases hsmall : keys.length ≤ w
  · rw [ite_eq_left hsmall]
    have hm1_fit := S.keyToIdx.writeMem_fits hw hm0_fit hki_ent hki_arena
    have hft_arena : ArenaFits w (S.smallTreeBase base) (smallFusionTree w keys) :=
      harena.of_le (S.smallTreeBase_add_le_span hsmall base)
    exact writeRange_fits _ _ _ hm1_fit (encode_build_fits hfit hft_arena)
  · rw [ite_eq_right hsmall]
    have hL'_fit : Fits w (numBlocks w keys.length) := by
      have hsp := S.span_large hsmall; exact harena.of_le (by omega)
    let m0 := writeRange base (S.headerWords base) bg
    let bPtrList := (List.finRange (numBlocks w keys.length)).map fun b => S.blockTreeBase base b
    let rMinList := (List.finRange (numBlocks w keys.length)).map
      fun b => blockMin w keys b.val hw_pos b.isLt
    let hPtrList := (List.finRange (w + 1)).map fun h => S.prefixTableBase base h
    let m1 := writeRange (S.bPtrBase base) bPtrList m0
    let m2 := writeRange (S.rMinBase base) rMinList m1
    let m3 := writeRange (S.hPtrBase base) hPtrList m2
    let m4 := S.keyToIdx.writeMem (S.keyToIdxBase base) m3
    let m5 := foldWrites (List.finRange (numBlocks w keys.length))
      (fun b m => writeRange (S.blockTreeBase base b)
        (encode (parameterWords w) (S.blockTreeBase base b) (blockFusionTree w keys b.val)) m) m4
    have hm1_fit : ∀ a, Fits w (m1 a) := by
      refine writeRange_fits _ _ m0 hm0_fit fun v hv => ?_
      simp only [bPtrList, List.mem_map, List.mem_finRange, true_and] at hv
      obtain ⟨b, rfl⟩ := hv
      have h1 := S.blockTreeBase_add_le base b
      have h2 := S.prefRegionBase_le_span hsmall base
      exact harena.of_le (by omega)
    have hm2_fit : ∀ a, Fits w (m2 a) := by
      refine writeRange_fits _ _ m1 hm1_fit fun v hv => ?_
      simp only [rMinList, List.mem_map, List.mem_finRange, true_and] at hv
      obtain ⟨b, rfl⟩ := hv
      exact hfit _ (List.getElem_mem (block_mul_lt hw_pos b.isLt))
    have hm3_fit : ∀ a, Fits w (m3 a) := by
      refine writeRange_fits _ _ m2 hm2_fit fun v hv => ?_
      simp only [hPtrList, List.mem_map, List.mem_finRange, true_and] at hv
      obtain ⟨h, rfl⟩ := hv
      have h1 := S.prefixTableBase_add_le hsmall base h
      exact harena.of_le (by omega)
    have hm4_fit : ∀ a, Fits w (m4 a) := S.keyToIdx.writeMem_fits hw hm3_fit hki_ent hki_arena
    have hm5_fit : ∀ a, Fits w (m5 a) := foldWrites_fits (List.finRange (numBlocks w keys.length))
      (fun b m => writeRange (S.blockTreeBase base b)
        (encode (parameterWords w) (S.blockTreeBase base b) (blockFusionTree w keys b.val)) m)
      (fun b _ m hm => by
        have h1 := S.blockTreeBase_add_le base b
        have h2 := S.prefRegionBase_le_span hsmall base
        have hba : ArenaFits w (S.blockTreeBase base b) (blockFusionTree w keys b.val) :=
          harena.of_le (by omega)
        exact writeRange_fits _ _ m hm (encode_build_fits (blockKeys_fits hw_pos hfit b.val) hba))
      m4 hm4_fit
    exact foldWrites_fits (List.finRange (w + 1))
      (fun h m => (S.prefixTables h).writeMem (S.prefixTableBase base h) m)
      (fun h _ m hm => (S.prefixTables h).writeMem_fits hw hm
        (prefixEntries_fits hw_pos hfit hL'_fit h.val)
        (harena.of_le (S.prefixTableBase_add_le hsmall base h)))
      m5 hm5_fit


end Papers.arxiv_2606_31030.DistPred
