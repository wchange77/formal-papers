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

public import Papers.arxiv_2606_31030.HeavyPathWA
import CslibFrontier.Computability.WordRAM.Call
import CslibFrontier.Computability.WordRAM.SymbolicExec.Call
import CslibFrontier.Tactic.WramOmega
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith

/-!
# Constant-Time Weighted Ancestors on Tiny Trees (Direct Walk & Universal Table)

This module implements Level 3 of Section 5 (`thm:weighted`) of Navarro & Olivares
(arXiv:2606.31030): constant-time weighted ancestor queries on tiny rooted trees of size
`k ≤ cap`:
* **Mode 0 (`cap ≤ 10`)**: stores flat `parent`, `wt`, and `toGlobal` arrays (`3 * k + 6` words)
  and answers queries via a direct parent walk of at most `10` steps (`O(1)` instructions, `0`
  universal table space).
* **Mode 1 (`10 < cap`)**: remaps distinct weights to ranks `{1, ..., k}` via one `FusionTree`
  and one `FKS` dictionary (`≤ 181 * k + 36` words), encodes `(parent, rank)` in `2 * cap * b`
  bits (`b = Nat.clog 2 (cap + 1)`), and performs a single `O(1)` lookup in one shared universal
  table of size `2 ^ (2 * cap * b) * (cap + 1) ^ 2` words.

## Main definitions

* `Papers.arxiv_2606_31030.TinyWA.universalTableSize`: size of the shared universal table.
* `Papers.arxiv_2606_31030.TinyWA.universalTableAt`: entry of the shared universal table.
* `Papers.arxiv_2606_31030.TinyWA.Structure`: per-tiny-tree data structure.
* `Papers.arxiv_2606_31030.TinyWA.queryCode`: 1088-register `O(1)` standard word-RAM query.

## Main results

* `Papers.arxiv_2606_31030.TinyWA.Structure.span_le`: `S.span ≤ 182 * k + 40`.
* `Papers.arxiv_2606_31030.TinyWA.queryCode_spec`: exact `O(1)` weighted ancestor query.
-/

public section

namespace Papers.arxiv_2606_31030.TinyWA

open Cslib.WordRAM Cslib.DataStructure.FusionTree Cslib.DataStructure.FusionTree.WordRAM
open Papers.arxiv_2606_31030.RootedTree
open Papers.arxiv_2606_31030.FKS
open Papers.arxiv_2606_31030.DistPred
open Papers.arxiv_2606_31030.HeavyPathWA
open Finset

/-! ## Base-`B` packing and universal lookup table -/

/-- Bit width per digit in the Level-3 tiny-tree encoding. -/
@[expose] def digitBits (cap : ℕ) : ℕ := Nat.clog 2 (cap + 1)

/-- Radix `B = 2 ^ digitBits cap` (strictly greater than `cap`). -/
@[expose] def digitRadix (cap : ℕ) : ℕ := 2 ^ digitBits cap

theorem cap_lt_digitRadix (cap : ℕ) : cap < digitRadix cap := by
  unfold digitRadix digitBits
  have h := Nat.le_pow_clog (by omega : 1 < 2) (cap + 1)
  omega

theorem digitRadix_pos (cap : ℕ) : 0 < digitRadix cap := by
  unfold digitRadix; positivity

theorem digitRadix_pow_eq (cap : ℕ) : digitRadix cap ^ cap = 2 ^ (cap * digitBits cap) := by
  unfold digitRadix; rw [← pow_mul, mul_comm]

/-- Number of possible packed `(parent, rank)` codes for trees of size `≤ cap`. -/
@[expose] def numCodes (cap : ℕ) : ℕ := 2 ^ (2 * cap * digitBits cap)

/-- Total word size of the shared Level-3 universal lookup table. -/
@[expose] def universalTableSize (cap : ℕ) : ℕ :=
  numCodes cap * (cap + 1) ^ 2

theorem pow_mul_le_universalTableSize (cap : ℕ) :
    2 ^ (cap * digitBits cap) * (cap + 1) ^ 2 ≤ universalTableSize cap := by
  unfold universalTableSize numCodes
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_right _ (by omega)))

theorem universalTableSize_eq_formula (cap : ℕ) :
    universalTableSize cap = 2 ^ (2 * cap * Nat.clog 2 (cap + 1)) * (cap + 1) ^ 2 := by
  unfold universalTableSize numCodes digitBits; rfl

theorem digitRadix_le (cap : ℕ) : digitRadix cap ≤ 2 * (cap + 1) := by
  unfold digitRadix digitBits
  by_cases h1 : cap + 1 ≤ 1
  · have h0 : cap = 0 := by omega
    subst h0; decide
  · have hclog := Nat.clog_pos (by omega : 1 < 2) (by omega : 1 < cap + 1)
    have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by omega : 1 < cap + 1)
    rw [Nat.pred_eq_sub_one] at hlt
    have hpow : 2 ^ Nat.clog 2 (cap + 1) = 2 * 2 ^ (Nat.clog 2 (cap + 1) - 1) := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hclog]
    omega

theorem two_mul_le_universalTableSize (cap : ℕ) (hc : 1 ≤ cap) :
    2 * (cap + 1) ≤ universalTableSize cap := by
  unfold universalTableSize numCodes
  have hsq : 2 * (cap + 1) ≤ (cap + 1) ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
  exact le_trans hsq (Nat.le_mul_of_pos_left _ Nat.one_le_two_pow)

/-- Walk up `s` steps in a decoded `(par, rk)` tiny tree until `rk cur ≤ tRank`, returning `cap`
as a not-found sentinel when no ancestor qualifies. -/
def tinyWalk (cap : ℕ) (par rk : ℕ → ℕ) (tRank : ℕ) : ℕ → ℕ → ℕ
  | 0, cur => if rk cur ≤ tRank then cur else cap
  | s + 1, cur => if rk cur ≤ tRank then cur else tinyWalk cap par rk tRank s (par cur)

/-- Decoded parent of local vertex `i` from packed `code`. -/
def decodeParent (cap code i : ℕ) : ℕ := (code / digitRadix cap ^ i) % digitRadix cap

/-- Decoded weight rank of local vertex `i` from packed `code`. -/
def decodeRank (cap code i : ℕ) : ℕ := (code / digitRadix cap ^ (cap + i)) % digitRadix cap

/-- Pure mathematical specification of the universal lookup table at `(code, uIdx, tRank)`. -/
def universalTableEval (cap code uIdx tRank : ℕ) : ℕ :=
  tinyWalk cap (decodeParent cap code) (decodeRank cap code) tRank cap uIdx

/-- Flat index into the universal lookup table. -/
@[expose] def universalTableIdx (cap code uIdx tRank : ℕ) : ℕ :=
  code * (cap + 1) ^ 2 + uIdx * (cap + 1) + tRank

/-- Entry at flat offset `idx` of the universal lookup table. -/
def universalTableAt (cap idx : ℕ) : ℕ :=
  let stride := (cap + 1) ^ 2
  let code := idx / stride
  let rem := idx % stride
  let uIdx := rem / (cap + 1)
  let tRank := rem % (cap + 1)
  universalTableEval cap code uIdx tRank

theorem universalTableAt_idx {cap code uIdx tRank : ℕ}
    (hu : uIdx < cap + 1) (ht : tRank < cap + 1) :
    universalTableAt cap (universalTableIdx cap code uIdx tRank) =
      universalTableEval cap code uIdx tRank := by
  unfold universalTableAt universalTableIdx
  dsimp only
  have hpos : 0 < cap + 1 := Nat.succ_pos cap
  have hsq : (cap + 1) ^ 2 = (cap + 1) * (cap + 1) := sq (cap + 1)
  have hrem_lt : uIdx * (cap + 1) + tRank < (cap + 1) ^ 2 := by
    rw [hsq]; nlinarith
  have hdiv1 : (code * (cap + 1) ^ 2 + uIdx * (cap + 1) + tRank) / (cap + 1) ^ 2 = code := by
    rw [add_assoc, mul_comm code, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrem_lt,
      add_zero]
  have hmod1 : (code * (cap + 1) ^ 2 + uIdx * (cap + 1) + tRank) % (cap + 1) ^ 2 =
      uIdx * (cap + 1) + tRank := by
    rw [add_assoc, mul_comm code, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  have hdiv2 : (uIdx * (cap + 1) + tRank) / (cap + 1) = uIdx := by
    rw [mul_comm uIdx, Nat.mul_add_div hpos, Nat.div_eq_of_lt ht, add_zero]
  have hmod2 : (uIdx * (cap + 1) + tRank) % (cap + 1) = tRank := by
    rw [mul_comm uIdx, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
  rw [hdiv1, hmod1, hdiv2, hmod2]

theorem tinyWalk_le_of_lt {cap : ℕ} {par rk : ℕ → ℕ} {tRank : ℕ}
    (hpar : ∀ i < cap, par i < cap) :
    ∀ s cur, cur < cap → tinyWalk cap par rk tRank s cur ≤ cap := by
  intro s
  induction s with
  | zero =>
    intro cur hc; unfold tinyWalk; split_ifs <;> omega
  | succ s ih =>
    intro cur hc; unfold tinyWalk; split_ifs
    · omega
    · exact ih (par cur) (hpar cur hc)

theorem universalTableAt_le (cap idx : ℕ) :
    universalTableAt cap idx ≤ digitRadix cap := by
  unfold universalTableAt universalTableEval
  dsimp only
  have haux : ∀ s cur, cur ≤ digitRadix cap →
      tinyWalk cap (decodeParent cap (idx / (cap + 1) ^ 2))
        (decodeRank cap (idx / (cap + 1) ^ 2)) (idx % (cap + 1) ^ 2 % (cap + 1)) s cur ≤
        digitRadix cap := by
    intro s
    induction s with
    | zero =>
      intro cur hc; unfold tinyWalk; split_ifs
      · exact hc
      · exact le_of_lt (cap_lt_digitRadix cap)
    | succ s ih =>
      intro cur hc; unfold tinyWalk; split_ifs
      · exact hc
      · exact ih _ (le_of_lt (Nat.mod_lt _ (by unfold digitRadix; positivity)))
  have hlt : idx % (cap + 1) ^ 2 / (cap + 1) < cap + 1 := by
    refine Nat.div_lt_of_lt_mul ?_
    calc idx % (cap + 1) ^ 2 < (cap + 1) ^ 2 := Nat.mod_lt _ (by positivity)
      _ = (cap + 1) * (cap + 1) := sq (cap + 1)
  have hcap := cap_lt_digitRadix cap
  exact haux cap _ (by omega)

/-- Predicate stating that memory at `[uTableBase, uTableBase + universalTableSize cap)` stores
the shared universal lookup table for capacity `cap`. -/
def UniversalTableRep (cap uTableBase : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ idx < universalTableSize cap, mem (uTableBase + idx) = universalTableAt cap idx

theorem UniversalTableRep.congr {cap uTableBase : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h : UniversalTableRep cap uTableBase mem₁)
    (heq : ∀ a, uTableBase ≤ a → a < uTableBase + universalTableSize cap → mem₂ a = mem₁ a) :
    UniversalTableRep cap uTableBase mem₂ := fun idx hidx => by
  rw [heq (uTableBase + idx) (by omega) (by omega)]
  exact h idx hidx

/-- Memory writer for the shared universal lookup table. -/
def writeUniversalTable (cap uTableBase : ℕ) (bg : ℕ → ℕ) (a : ℕ) : ℕ :=
  if uTableBase ≤ a ∧ a < uTableBase + universalTableSize cap then
    universalTableAt cap (a - uTableBase)
  else bg a

theorem writeUniversalTable_outside (cap uTableBase : ℕ) (bg : ℕ → ℕ) {a : ℕ}
    (ha : a < uTableBase ∨ uTableBase + universalTableSize cap ≤ a) :
    writeUniversalTable cap uTableBase bg a = bg a := by
  unfold writeUniversalTable; rw [ite_eq_right (by omega)]

theorem rep_writeUniversalTable (cap uTableBase : ℕ) (bg : ℕ → ℕ) :
    UniversalTableRep cap uTableBase (writeUniversalTable cap uTableBase bg) := by
  intro idx hidx
  unfold writeUniversalTable
  rw [ite_eq_left (by omega)]
  congr 1; omega

theorem writeUniversalTable_fits {w : ℕ} (cap uTableBase : ℕ) (bg : ℕ → ℕ)
    (hbg : ∀ a, Fits w (bg a)) (hrad : Fits w (digitRadix cap)) :
    ∀ a, Fits w (writeUniversalTable cap uTableBase bg a) := by
  intro a
  unfold writeUniversalTable
  split_ifs
  · exact hrad.of_le (universalTableAt_le cap _)
  · exact hbg a

/-! ## Digit packing / decoding correctness -/

private theorem base_sum_lt {B : ℕ} :
    ∀ (L : ℕ) (d : ℕ → ℕ), (∀ i < L, d i < B) →
      ∑ i ∈ Finset.range L, d i * B ^ i < B ^ L := by
  intro L
  induction L with
  | zero => intro _ _; simp
  | succ L ih =>
    intro d hd
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih d (fun i hi => hd i (by omega))
    have h2 : d L < B := hd L (by omega)
    have h3 : d L * B ^ L + B ^ L ≤ B * B ^ L := by
      have : (d L + 1) * B ^ L ≤ B * B ^ L := Nat.mul_le_mul_right _ (by omega)
      linarith
    have hcomm : B ^ L * B = B * B ^ L := mul_comm _ _
    omega

private theorem base_sum_extract {B : ℕ} (hB : 0 < B) (L : ℕ) (d : ℕ → ℕ)
    (hd : ∀ i < L, d i < B) {j : ℕ} (hj : j < L) :
    ((∑ i ∈ Finset.range L, d i * B ^ i) / B ^ j) % B = d j := by
  have hsplit : ∑ i ∈ Finset.range L, d i * B ^ i =
      (∑ i ∈ Finset.range j, d i * B ^ i) +
      (d j + B * ∑ r ∈ Finset.range (L - (j + 1)), d (j + 1 + r) * B ^ r) * B ^ j := by
    have h1 : Finset.range L = Finset.range j ∪ Finset.Ico j L := by
      ext x; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj1 : Disjoint (Finset.range j) (Finset.Ico j L) := by
      rw [Finset.disjoint_left]; intro x hx1 hx2
      simp only [Finset.mem_range, Finset.mem_Ico] at hx1 hx2; omega
    rw [h1, Finset.sum_union hdisj1]
    congr 1
    have h2 : Finset.Ico j L = insert j (Finset.Ico (j + 1) L) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : j ∉ Finset.Ico (j + 1) L := by simp
    rw [h2, Finset.sum_insert hnot, add_mul]
    congr 1
    have h3 : ∑ i ∈ Finset.Ico (j + 1) L, d i * B ^ i =
        ∑ r ∈ Finset.range (L - (j + 1)), d (j + 1 + r) * B ^ (j + 1 + r) := by
      refine Finset.sum_bij (fun i _ => i - (j + 1)) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ heq
        simp only [Finset.mem_Ico] at hi₁ hi₂; omega
      · intro r hr; simp only [Finset.mem_range, Finset.mem_Ico] at hr ⊢
        exact ⟨j + 1 + r, by omega, by omega⟩
      · intro i hi; simp only [Finset.mem_Ico] at hi
        have hsub : j + 1 + (i - (j + 1)) = i := by omega
        rw [hsub]
    rw [h3, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hpow : B ^ (j + 1 + r) = B * B ^ r * B ^ j := by
      rw [show j + 1 + r = 1 + r + j by omega, pow_add, pow_add, pow_one]
    rw [hpow]; ring
  rw [hsplit]
  set lo := ∑ i ∈ Finset.range j, d i * B ^ i
  set hi := ∑ r ∈ Finset.range (L - (j + 1)), d (j + 1 + r) * B ^ r
  have hlo : lo < B ^ j := base_sum_lt j d (fun i hi' => hd i (by omega))
  have hpow_pos : 0 < B ^ j := pow_pos hB j
  rw [add_comm, mul_comm (d j + B * hi), Nat.mul_add_div hpow_pos, Nat.div_eq_of_lt hlo, add_zero,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd j hj)]

/-! ## Rank remapping and encoding of a tiny tree -/

/-- Sorted strictly increasing distinct weights of a tiny tree `M`. -/
def sortedDistinctWts {k : ℕ} (wt : Fin k → ℕ) : List ℕ :=
  dedupLast id (((List.finRange k).map wt).mergeSort (· ≤ ·))

private theorem mergeSort_pairwise_le (xs : List ℕ) :
    (xs.mergeSort (· ≤ ·)).Pairwise (· ≤ ·) :=
  (List.pairwise_mergeSort (le := fun a b : ℕ => decide (a ≤ b))
    (fun a b c h1 h2 => by simp only [decide_eq_true_eq] at h1 h2 ⊢; exact le_trans h1 h2)
    (fun a b => by
      rw [Bool.or_eq_true]
      cases le_total a b with
      | inl h => left; exact decide_eq_true h
      | inr h => right; exact decide_eq_true h) xs).imp
    (fun {_ _} h => of_decide_eq_true h)

theorem sortedDistinctWts_pairwise_lt {k : ℕ} (wt : Fin k → ℕ) :
    (sortedDistinctWts wt).Pairwise (· < ·) := by
  have h := dedupLast_map_pairwise_lt id (mergeSort_pairwise_le ((List.finRange k).map wt))
  simpa [sortedDistinctWts] using h

theorem sortedDistinctWts_length_le {k : ℕ} (wt : Fin k → ℕ) :
    (sortedDistinctWts wt).length ≤ k := by
  unfold sortedDistinctWts
  calc (dedupLast id (((List.finRange k).map wt).mergeSort (· ≤ ·))).length
      ≤ (((List.finRange k).map wt).mergeSort (· ≤ ·)).length := dedupLast_length_le id _
    _ = ((List.finRange k).map wt).length := List.length_mergeSort _
    _ = k := by simp

theorem mem_sortedDistinctWts {k : ℕ} (wt : Fin k → ℕ) (u : Fin k) :
    wt u ∈ sortedDistinctWts wt := by
  have hmem : wt u ∈ ((List.finRange k).map wt).mergeSort (· ≤ ·) := by
    rw [List.mem_mergeSort]
    exact List.mem_map.mpr ⟨u, List.mem_finRange u, rfl⟩
  have h := mem_dedupLast_map id hmem
  simpa [sortedDistinctWts] using h

theorem sortedDistinctWts_mem_exists {k : ℕ} (wt : Fin k → ℕ) {v : ℕ}
    (hv : v ∈ sortedDistinctWts wt) : ∃ u : Fin k, wt u = v := by
  have h1 := dedupLast_subset id _ v hv
  rw [List.mem_mergeSort, List.mem_map] at h1
  obtain ⟨u, _, hwu⟩ := h1
  exact ⟨u, hwu⟩

/-- 1-based weight rank of `u` inside `sortedDistinctWts wt` (lies in `1..k`). -/
def weightRank {k : ℕ} (wt : Fin k → ℕ) (u : Fin k) : ℕ :=
  (sortedDistinctWts wt).idxOf (wt u) + 1

theorem weightRank_pos {k : ℕ} (wt : Fin k → ℕ) (u : Fin k) : 1 ≤ weightRank wt u := by
  unfold weightRank; omega

theorem weightRank_le {k : ℕ} (wt : Fin k → ℕ) (u : Fin k) : weightRank wt u ≤ k := by
  unfold weightRank
  have h1 : (sortedDistinctWts wt).idxOf (wt u) < (sortedDistinctWts wt).length :=
    List.idxOf_lt_length_iff.mpr (mem_sortedDistinctWts wt u)
  have h2 := sortedDistinctWts_length_le wt
  omega

theorem weightRank_le_iff {k : ℕ} (wt : Fin k → ℕ) (u v : Fin k) :
    weightRank wt u ≤ weightRank wt v ↔ wt u ≤ wt v := by
  unfold weightRank
  set L := sortedDistinctWts wt
  have hsort : L.Pairwise (· < ·) := sortedDistinctWts_pairwise_lt wt
  have hu : L.idxOf (wt u) < L.length := List.idxOf_lt_length_iff.mpr (mem_sortedDistinctWts wt u)
  have hv : L.idxOf (wt v) < L.length := List.idxOf_lt_length_iff.mpr (mem_sortedDistinctWts wt v)
  have hgu : L[L.idxOf (wt u)]'hu = wt u := List.getElem_idxOf hu
  have hgv : L[L.idxOf (wt v)]'hv = wt v := List.getElem_idxOf hv
  constructor
  · intro hle
    by_cases heq : L.idxOf (wt u) = L.idxOf (wt v)
    · have h1 : wt u = wt v := by
        rw [← hgu, ← hgv]
        exact congrArg (fun idx : Fin L.length => L[idx.val]'idx.isLt)
          (Fin.ext (a := ⟨L.idxOf (wt u), hu⟩) (b := ⟨L.idxOf (wt v), hv⟩) heq)
      omega
    · have hlt := (List.pairwise_iff_getElem.mp hsort) _ _ hu hv (by omega)
      rw [hgu, hgv] at hlt; omega
  · intro hle
    by_contra hgt
    have hlt := (List.pairwise_iff_getElem.mp hsort) _ _ hv hu (by omega)
    rw [hgu, hgv] at hlt; omega

/-- FKS dictionary entries mapping each distinct weight `w_j` of `M` to its 1-based rank `j + 1`. -/
def wtRankEntries {k : ℕ} (wt : Fin k → ℕ) : List Entry :=
  (List.finRange (sortedDistinctWts wt).length).map fun i =>
    ⟨(sortedDistinctWts wt)[i.val]'i.isLt, i.val + 1, 0⟩

theorem wtRankEntries_nodup {k : ℕ} (wt : Fin k → ℕ) :
    ((wtRankEntries wt).map Entry.key).Nodup := by
  have hmap : (wtRankEntries wt).map Entry.key = sortedDistinctWts wt := by
    refine List.ext_getElem (by simp [wtRankEntries]) fun i h1 h2 => by
      simp [wtRankEntries]
  rw [hmap]
  exact (sortedDistinctWts_pairwise_lt wt).imp (fun h => Nat.ne_of_lt h)

theorem wtRankEntries_length {k : ℕ} (wt : Fin k → ℕ) :
    (wtRankEntries wt).length = (sortedDistinctWts wt).length := by
  simp [wtRankEntries]

theorem listLookup_wtRankEntries {k : ℕ} (wt : Fin k → ℕ) {wPred : ℕ}
    (hmem : wPred ∈ sortedDistinctWts wt) :
    listLookup (wtRankEntries wt) wPred = some ((sortedDistinctWts wt).idxOf wPred + 1, 0) := by
  have hi : (sortedDistinctWts wt).idxOf wPred < (sortedDistinctWts wt).length :=
    List.idxOf_lt_length_iff.mpr hmem
  have hget : (sortedDistinctWts wt)[(sortedDistinctWts wt).idxOf wPred]'hi = wPred :=
    List.getElem_idxOf hi
  have he : (⟨wPred, (sortedDistinctWts wt).idxOf wPred + 1, 0⟩ : Entry) ∈ wtRankEntries wt := by
    unfold wtRankEntries
    rw [List.mem_map]
    exact ⟨⟨(sortedDistinctWts wt).idxOf wPred, hi⟩, List.mem_finRange _, by simp [hget]⟩
  exact (listLookup_eq_some_iff (wtRankEntries_nodup wt)).mpr he

/-- Base-`digitRadix cap` packed encoding of `(M.parent, weightRank wt)`. -/
def encodeTiny (cap : ℕ) {k : ℕ} (M : RootedTree k) (wt : Fin k → ℕ) : ℕ :=
  ∑ i ∈ Finset.range (2 * cap),
    (if h : i < k then (M.parent ⟨i, h⟩).val
     else if h2 : cap ≤ i ∧ i - cap < k then weightRank wt ⟨i - cap, h2.2⟩
     else 0) * digitRadix cap ^ i

theorem encodeTiny_lt {cap k : ℕ} (hk : k ≤ cap) (M : RootedTree k) (wt : Fin k → ℕ) :
    encodeTiny cap M wt < numCodes cap := by
  unfold encodeTiny numCodes
  have hrad : digitRadix cap ^ (2 * cap) = 2 ^ (2 * cap * digitBits cap) := by
    unfold digitRadix; rw [← pow_mul, mul_comm]
  rw [← hrad]
  refine base_sum_lt (2 * cap) _ fun i _ => ?_
  have hlt := cap_lt_digitRadix cap
  split_ifs with h1 h2
  · exact lt_trans (M.parent ⟨i, h1⟩).isLt (by omega)
  · exact lt_of_le_of_lt (weightRank_le wt ⟨i - cap, h2.2⟩) (by omega)
  · unfold digitRadix; positivity

theorem decodeParent_encodeTiny {cap k : ℕ} (hk : k ≤ cap) (M : RootedTree k) (wt : Fin k → ℕ)
    (u : Fin k) :
    decodeParent cap (encodeTiny cap M wt) u.val = (M.parent u).val := by
  unfold decodeParent encodeTiny
  have hlt := cap_lt_digitRadix cap
  have h := base_sum_extract (B := digitRadix cap) (by unfold digitRadix; positivity) (2 * cap)
    (fun i => if h : i < k then (M.parent ⟨i, h⟩).val
      else if h2 : cap ≤ i ∧ i - cap < k then weightRank wt ⟨i - cap, h2.2⟩ else 0)
    (fun i _ => by
      split_ifs with h1 h2
      · exact lt_trans (M.parent ⟨i, h1⟩).isLt (by omega)
      · exact lt_of_le_of_lt (weightRank_le wt ⟨i - cap, h2.2⟩) (by omega)
      · unfold digitRadix; positivity)
    (j := u.val) (by omega)
  rw [h]; simp [u.isLt]

theorem decodeRank_encodeTiny {cap k : ℕ} (hk : k ≤ cap) (M : RootedTree k) (wt : Fin k → ℕ)
    (u : Fin k) :
    decodeRank cap (encodeTiny cap M wt) u.val = weightRank wt u := by
  unfold decodeRank encodeTiny
  have hlt := cap_lt_digitRadix cap
  have h := base_sum_extract (B := digitRadix cap) (by unfold digitRadix; positivity) (2 * cap)
    (fun i => if h : i < k then (M.parent ⟨i, h⟩).val
      else if h2 : cap ≤ i ∧ i - cap < k then weightRank wt ⟨i - cap, h2.2⟩ else 0)
    (fun i _ => by
      split_ifs with h1 h2
      · exact lt_trans (M.parent ⟨i, h1⟩).isLt (by omega)
      · exact lt_of_le_of_lt (weightRank_le wt ⟨i - cap, h2.2⟩) (by omega)
      · unfold digitRadix; positivity)
    (j := cap + u.val) (by omega)
  rw [h]
  have hnot : ¬ (cap + u.val < k) := by omega
  have hyes : cap ≤ cap + u.val ∧ cap + u.val - cap < k := ⟨by omega, by omega⟩
  rw [dite_eq_right hnot, dite_eq_left hyes]
  congr 1; apply Fin.ext; dsimp; omega

/-- **Exact universal table correctness**: querying `universalTableEval` at `encodeTiny cap M wt`
with `u.val` and `tRank` matches `M.weightedAncestor wt u t` whenever `tRank` is the rank of the
predecessor weight of `t` (or `0` when all weights exceed `t`). -/
theorem universalTableEval_encodeTiny {cap k : ℕ} (hk : k ≤ cap) (M : RootedTree k)
    (wt : Fin k → ℕ) (hmono : M.WeaklyIncreasing wt) (u : Fin k) {t tRank : ℕ}
    (hrk_iff : ∀ v : Fin k, weightRank wt v ≤ tRank ↔ wt v ≤ t) :
    match M.weightedAncestor wt u t with
    | some a => universalTableEval cap (encodeTiny cap M wt) u.val tRank = a.val
    | none => universalTableEval cap (encodeTiny cap M wt) u.val tRank = cap := by
  have hwalk : ∀ s (v : Fin k), M.depth v ≤ s →
      match M.weightedAncestor wt v t with
      | some a =>
          tinyWalk cap (decodeParent cap (encodeTiny cap M wt))
            (decodeRank cap (encodeTiny cap M wt)) tRank s v.val = a.val
      | none =>
          tinyWalk cap (decodeParent cap (encodeTiny cap M wt))
            (decodeRank cap (encodeTiny cap M wt)) tRank s v.val = cap := by
    intro s
    induction s with
    | zero =>
      intro v hv
      have hr : v = M.root := (M.depth_eq_zero_iff v).mp (by omega)
      subst hr
      unfold tinyWalk
      rw [decodeRank_encodeTiny hk M wt M.root]
      by_cases hle : wt M.root ≤ t
      · have hwa : M.IsWeightedAncestor wt M.root t M.root :=
          ⟨M.isAncestor_refl _, hle, fun b hb _ => by
            have := hb.1; rw [M.depth_root] at this
            have hb0 : b = M.root := (M.depth_eq_zero_iff b).mp (by omega)
            subst hb0; exact M.isAncestor_refl _⟩
        rw [(M.weightedAncestor_eq_some_iff hmono).mpr hwa, ite_eq_left ((hrk_iff _).mpr hle)]
      · rw [(M.weightedAncestor_eq_none_iff hmono).mpr (by omega),
          ite_eq_right (fun h => hle ((hrk_iff _).mp h))]
    | succ s ih =>
      intro v hv
      unfold tinyWalk
      rw [decodeRank_encodeTiny hk M wt v, decodeParent_encodeTiny hk M wt v]
      by_cases hle : wt v ≤ t
      · have hwa : M.IsWeightedAncestor wt v t v :=
          ⟨M.isAncestor_refl _, hle, fun b hb _ => hb⟩
        rw [(M.weightedAncestor_eq_some_iff hmono).mpr hwa, ite_eq_left ((hrk_iff _).mpr hle)]
      · rw [ite_eq_right (fun h => hle ((hrk_iff _).mp h))]
        by_cases hr : v = M.root
        · subst hr
          rw [M.parent_root]
          have hrec := ih M.root (by rw [M.depth_root]; omega)
          rw [(M.weightedAncestor_eq_none_iff hmono).mpr (by omega)] at hrec ⊢
          exact hrec
        · have hdp := M.depth_parent v hr
          have hrec := ih (M.parent v) (by omega)
          cases hp : M.weightedAncestor wt (M.parent v) t with
          | none =>
            rw [hp] at hrec
            have hlt_root := (M.weightedAncestor_eq_none_iff hmono).mp hp
            rw [(M.weightedAncestor_eq_none_iff hmono).mpr hlt_root]
            exact hrec
          | some a =>
            rw [hp] at hrec
            have hwa_p := (M.weightedAncestor_eq_some_iff hmono).mp hp
            have hwa_v : M.IsWeightedAncestor wt v t a :=
              ⟨M.isAncestor_trans hwa_p.1 (M.isAncestor_parent v), hwa_p.2.1, fun b hbv hbt =>
                hwa_p.2.2 b
                  (M.isAncestor_parent_of_strict hbv (by intro heq; subst heq; omega)) hbt⟩
            rw [(M.weightedAncestor_eq_some_iff hmono).mpr hwa_v]
            exact hrec
  unfold universalTableEval
  exact hwalk cap u (by have := M.depth_lt u; omega)

/-! ## Per-tiny-tree structure, flat RAM layout, and `O(1)` query program -/

/-- FusionTree on the sorted distinct weights of a tiny tree. -/
@[expose] def wtFusionTree (w : ℕ) {k : ℕ} (wt : Fin k → ℕ) : Tree :=
  Tree.build (branching w) (sortedDistinctWts wt)

/-- Per-tiny-tree data structure for `(M, wt)` with capacity `cap`. -/
structure Structure (w cap : ℕ) {k : ℕ} (M : RootedTree k) (wt : Fin k → ℕ) where
  /-- Static FKS dictionary mapping each distinct weight of `M` to its 1-based rank. -/
  wtToRank : FKS.Table w (wtRankEntries wt)

theorem exists_structure {w cap k : ℕ} (hw : 4 ≤ w) (M : RootedTree k) (wt : Fin k → ℕ)
    (hwt_fit : ∀ u : Fin k, Fits w (wt u)) (hsize : 6 * k ≤ 2 ^ w) :
    Nonempty (Structure w cap M wt) := by
  have hkf : ∀ e ∈ wtRankEntries wt, Fits w e.key := by
    intro e he; unfold wtRankEntries at he; rw [List.mem_map] at he
    obtain ⟨i, _, rfl⟩ := he
    obtain ⟨u, hu⟩ := sortedDistinctWts_mem_exists wt (List.getElem_mem i.isLt)
    simpa [← hu] using hwt_fit u
  have hlen : (wtRankEntries wt).length ≤ k := by
    rw [wtRankEntries_length]; exact sortedDistinctWts_length_le wt
  obtain ⟨T⟩ := FKS.exists_table hw (wtRankEntries_nodup wt) hkf (by omega)
  exact ⟨⟨T⟩⟩

section Layout

variable {w cap k : ℕ} {M : RootedTree k} {wt : Fin k → ℕ}
variable (S : Structure w cap M wt)

/-- Mode 0 (`cap ≤ 10`) vs Mode 1 (`10 < cap`) flat memory footprint. -/
@[expose] def Structure.span : ℕ :=
  if cap ≤ 10 then 8 + 3 * k
  else 8 + k + WordRAM.span (wtFusionTree w wt) + S.wtToRank.span

theorem Structure.span_of_le (hc : cap ≤ 10) : S.span = 8 + 3 * k := by
  unfold Structure.span; rw [ite_eq_left hc]

theorem Structure.span_le : S.span ≤ 182 * k + 40 := by
  unfold Structure.span
  split_ifs
  · omega
  · have h1 := WordRAM.span_build_le (two_le_branching w) (sortedDistinctWts wt)
    have h2 := S.wtToRank.span_le
    have h3 := sortedDistinctWts_length_le wt
    have h4 := wtRankEntries_length wt
    unfold wtFusionTree; omega

/-- Base address of the parent-pointer array in small-tree mode. -/
@[expose] def Structure.parentBase (_S : Structure w cap M wt) (base : ℕ) : ℕ := base + 8
/-- Base address of the local-weight array in small-tree mode. -/
@[expose] def Structure.wtBase (_S : Structure w cap M wt) (base : ℕ) : ℕ := base + 8 + k
/-- Base address of the global node-id array in small-tree mode. -/
@[expose] def Structure.globalBase0 (_S : Structure w cap M wt) (base : ℕ) : ℕ := base + 8 + 2 * k
/-- Base address of the global node-id array in universal-table mode. -/
@[expose] def Structure.globalBase1 (_S : Structure w cap M wt) (base : ℕ) : ℕ := base + 8
/-- Base address of the rank-mapping fusion tree in universal-table mode. -/
@[expose] def Structure.ftBase (_S : Structure w cap M wt) (base : ℕ) : ℕ := base + 8 + k
/-- Base address of the weight-to-rank FKS table in universal-table mode. -/
@[expose] def Structure.fksBase (_S : Structure w cap M wt) (base : ℕ) : ℕ :=
  base + 8 + k + WordRAM.span (wtFusionTree w wt)

/-- Flat word-RAM memory representation predicate for `TinyWA.Structure` at `base` (with shared
universal table at `uTableBase` when `10 < cap`). -/
structure Structure.Rep (toGlobal : Fin k → ℕ) (uTableBase base : ℕ) (mem : ℕ → ℕ) : Prop where
  hdr_mode : mem base = if cap ≤ 10 then 0 else 1
  hdr1 : mem (base + 1) = if cap ≤ 10 then M.root.val else cap
  hdr2 : mem (base + 2) =
    if cap ≤ 10 then S.parentBase base else uTableBase + encodeTiny cap M wt * (cap + 1) ^ 2
  hdr3 : mem (base + 3) = if cap ≤ 10 then S.wtBase base else S.globalBase1 base
  hdr4 : mem (base + 4) = if cap ≤ 10 then S.globalBase0 base else S.ftBase base
  hdr5 : mem (base + 5) = if cap ≤ 10 then 0 else S.fksBase base
  hdr6 : mem (base + 6) = if cap ≤ 10 then 0 else cap + 1
  parent_rep : cap ≤ 10 → ∀ u : Fin k, mem (S.parentBase base + u.val) = (M.parent u).val
  wt_rep : cap ≤ 10 → ∀ u : Fin k, mem (S.wtBase base + u.val) = wt u
  global0_rep : cap ≤ 10 → ∀ u : Fin k, mem (S.globalBase0 base + u.val) = toGlobal u
  global1_rep : ¬ cap ≤ 10 → ∀ u : Fin k, mem (S.globalBase1 base + u.val) = toGlobal u
  ft_rep : ¬ cap ≤ 10 →
    WordRAM.Rep (parameterWords w) (wtFusionTree w wt) (S.ftBase base) mem
  fks_rep : ¬ cap ≤ 10 → S.wtToRank.Rep (S.fksBase base) mem

theorem Structure.Rep.congr {toGlobal : Fin k → ℕ} {uTableBase base : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h : S.Rep toGlobal uTableBase base mem₁)
    (heq : ∀ a, base ≤ a → a < base + S.span → mem₂ a = mem₁ a) :
    S.Rep toGlobal uTableBase base mem₂ := by
  have h8 : 8 ≤ S.span := by unfold Structure.span; split_ifs <;> omega
  refine ⟨by rw [heq base (by omega) (by omega)]; exact h.hdr_mode,
    by rw [heq (base + 1) (by omega) (by omega)]; exact h.hdr1,
    by rw [heq (base + 2) (by omega) (by omega)]; exact h.hdr2,
    by rw [heq (base + 3) (by omega) (by omega)]; exact h.hdr3,
    by rw [heq (base + 4) (by omega) (by omega)]; exact h.hdr4,
    by rw [heq (base + 5) (by omega) (by omega)]; exact h.hdr5,
    by rw [heq (base + 6) (by omega) (by omega)]; exact h.hdr6,
    fun hc u => by
      rw [heq _ (by unfold Structure.parentBase; omega)
        (by unfold Structure.parentBase Structure.span; rw [ite_eq_left hc]; omega)]
      exact h.parent_rep hc u,
    fun hc u => by
      rw [heq _ (by unfold Structure.wtBase; omega)
        (by unfold Structure.wtBase Structure.span; rw [ite_eq_left hc]; omega)]
      exact h.wt_rep hc u,
    fun hc u => by
      rw [heq _ (by unfold Structure.globalBase0; omega)
        (by unfold Structure.globalBase0 Structure.span; rw [ite_eq_left hc]; omega)]
      exact h.global0_rep hc u,
    fun hc u => by
      rw [heq _ (by unfold Structure.globalBase1; omega)
        (by unfold Structure.globalBase1 Structure.span; rw [ite_eq_right hc]; omega)]
      exact h.global1_rep hc u, ?_, ?_⟩
  · intro hc
    refine Block.HoldsList.frame (h.ft_rep hc) fun a ha1 ha2 => ?_
    rw [encode_length] at ha2
    exact heq a (by unfold Structure.ftBase at ha1; omega)
      (by unfold Structure.ftBase Structure.span at *; rw [ite_eq_right hc]; omega)
  · intro hc
    exact (h.fks_rep hc).congr fun a ha1 ha2 =>
      heq a (by unfold Structure.fksBase at ha1; omega)
        (by unfold Structure.fksBase Structure.span at *; rw [ite_eq_right hc]; omega)

private def Structure.headerWords (uTableBase base : ℕ) : List ℕ :=
  [ if cap ≤ 10 then 0 else 1,
    if cap ≤ 10 then M.root.val else cap,
    if cap ≤ 10 then S.parentBase base else uTableBase + encodeTiny cap M wt * (cap + 1) ^ 2,
    if cap ≤ 10 then S.wtBase base else S.globalBase1 base,
    if cap ≤ 10 then S.globalBase0 base else S.ftBase base,
    if cap ≤ 10 then 0 else S.fksBase base,
    if cap ≤ 10 then 0 else cap + 1,
    0 ]

/-- Flat RAM serializer writing `TinyWA.Structure` into `[base, base + S.span)`. -/
noncomputable def Structure.writeMem (toGlobal : Fin k → ℕ) (uTableBase base : ℕ) (bg : ℕ → ℕ) :
    ℕ → ℕ :=
  let m0 := writeRange base (S.headerWords uTableBase base) bg
  if cap ≤ 10 then
    let m1 := writeRange (S.parentBase base) ((List.finRange k).map fun u => (M.parent u).val) m0
    let m2 := writeRange (S.wtBase base) ((List.finRange k).map wt) m1
    writeRange (S.globalBase0 base) ((List.finRange k).map toGlobal) m2
  else
    let m1 := writeRange (S.globalBase1 base) ((List.finRange k).map toGlobal) m0
    let m2 := writeRange (S.ftBase base)
      (encode (parameterWords w) (S.ftBase base) (wtFusionTree w wt)) m1
    S.wtToRank.writeMem (S.fksBase base) m2

theorem Structure.writeMem_outside (toGlobal : Fin k → ℕ) (uTableBase base : ℕ) (bg : ℕ → ℕ)
    {a : ℕ} (ha : a < base ∨ base + S.span ≤ a) :
    S.writeMem toGlobal uTableBase base bg a = bg a := by
  unfold Structure.writeMem
  by_cases hc : cap ≤ 10
  · rw [ite_eq_left hc]
    have hsp : S.span = 8 + 3 * k := by unfold Structure.span; rw [ite_eq_left hc]
    rw [writeRange_outside (S.globalBase0 base) _ _
          (by simp [Structure.globalBase0]; omega),
        writeRange_outside (S.wtBase base) _ _ (by simp [Structure.wtBase]; omega),
        writeRange_outside (S.parentBase base) _ _ (by simp [Structure.parentBase]; omega),
        writeRange_outside base _ _ (by simp [Structure.headerWords]; omega)]
  · rw [ite_eq_right hc]
    have hsp : S.span = 8 + k + WordRAM.span (wtFusionTree w wt) + S.wtToRank.span := by
      unfold Structure.span; rw [ite_eq_right hc]
    rw [S.wtToRank.writeMem_outside (S.fksBase base) _ (by unfold Structure.fksBase; omega),
        writeRange_outside (S.ftBase base) _ _
          (by rw [encode_length]; unfold Structure.ftBase; omega),
        writeRange_outside (S.globalBase1 base) _ _ (by simp [Structure.globalBase1]; omega),
        writeRange_outside base _ _ (by simp [Structure.headerWords]; omega)]

theorem Structure.rep_writeMem (toGlobal : Fin k → ℕ) (uTableBase base : ℕ) (bg : ℕ → ℕ) :
    S.Rep toGlobal uTableBase base (S.writeMem toGlobal uTableBase base bg) := by
  unfold Structure.writeMem
  set m0 := writeRange base (S.headerWords uTableBase base) bg
  by_cases hc : cap ≤ 10
  · rw [ite_eq_left hc]
    set m1 := writeRange (S.parentBase base) ((List.finRange k).map fun u => (M.parent u).val) m0
    set m2 := writeRange (S.wtBase base) ((List.finRange k).map wt) m1
    set m3 := writeRange (S.globalBase0 base) ((List.finRange k).map toGlobal) m2
    have hhdr : ∀ j (hj : j < 8), m3 (base + j) = (S.headerWords uTableBase base)[j]'(by
        simp [Structure.headerWords]; omega) := fun j hj => by
      dsimp only [m3, m2, m1, m0]
      rw [writeRange_outside (S.globalBase0 base) _ _
            (Or.inl (by unfold Structure.globalBase0; omega)),
          writeRange_outside (S.wtBase base) _ _ (Or.inl (by unfold Structure.wtBase; omega)),
          writeRange_outside (S.parentBase base) _ _
            (Or.inl (by unfold Structure.parentBase; omega))]
      exact writeRange_get base _ bg (by simp [Structure.headerWords]; omega)
    refine ⟨by simpa [Structure.headerWords] using hhdr 0 (by omega),
      by simpa [Structure.headerWords] using hhdr 1 (by omega),
      by simpa [Structure.headerWords] using hhdr 2 (by omega),
      by simpa [Structure.headerWords] using hhdr 3 (by omega),
      by simpa [Structure.headerWords] using hhdr 4 (by omega),
      by simpa [Structure.headerWords] using hhdr 5 (by omega),
      by simpa [Structure.headerWords] using hhdr 6 (by omega),
      ?_, ?_, ?_, fun h => absurd hc h, fun h => absurd hc h, fun h => absurd hc h⟩
    · intro _ u
      dsimp only [m3, m2, m1]
      rw [writeRange_outside (S.globalBase0 base) _ _
            (Or.inl (by unfold Structure.parentBase Structure.globalBase0; omega)),
          writeRange_outside (S.wtBase base) _ _
            (Or.inl (by unfold Structure.parentBase Structure.wtBase; omega)),
          writeRange_get (S.parentBase base) ((List.finRange k).map fun v => (M.parent v).val) m0
            (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
    · intro _ u
      dsimp only [m3, m2]
      rw [writeRange_outside (S.globalBase0 base) _ _
            (Or.inl (by unfold Structure.wtBase Structure.globalBase0; omega)),
          writeRange_get (S.wtBase base) ((List.finRange k).map wt) m1
            (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
    · intro _ u
      dsimp only [m3]
      rw [writeRange_get (S.globalBase0 base) ((List.finRange k).map toGlobal) m2
        (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
  · rw [ite_eq_right hc]
    set m1 := writeRange (S.globalBase1 base) ((List.finRange k).map toGlobal) m0
    set m2 := writeRange (S.ftBase base)
      (encode (parameterWords w) (S.ftBase base) (wtFusionTree w wt)) m1
    set m3 := S.wtToRank.writeMem (S.fksBase base) m2
    have hhdr : ∀ j (hj : j < 8), m3 (base + j) = (S.headerWords uTableBase base)[j]'(by
        simp [Structure.headerWords]; omega) := fun j hj => by
      dsimp only [m3, m2, m1, m0]
      rw [S.wtToRank.writeMem_outside (S.fksBase base) _
            (Or.inl (by unfold Structure.fksBase; omega)),
          writeRange_outside (S.ftBase base) _ _ (Or.inl (by unfold Structure.ftBase; omega)),
          writeRange_outside (S.globalBase1 base) _ _
            (Or.inl (by unfold Structure.globalBase1; omega))]
      exact writeRange_get base _ bg (by simp [Structure.headerWords]; omega)
    refine ⟨by simpa [Structure.headerWords] using hhdr 0 (by omega),
      by simpa [Structure.headerWords] using hhdr 1 (by omega),
      by simpa [Structure.headerWords] using hhdr 2 (by omega),
      by simpa [Structure.headerWords] using hhdr 3 (by omega),
      by simpa [Structure.headerWords] using hhdr 4 (by omega),
      by simpa [Structure.headerWords] using hhdr 5 (by omega),
      by simpa [Structure.headerWords] using hhdr 6 (by omega),
      fun h => absurd h hc, fun h => absurd h hc, fun h => absurd h hc, ?_, ?_, ?_⟩
    · intro _ u
      dsimp only [m3, m2, m1]
      rw [S.wtToRank.writeMem_outside (S.fksBase base) _
            (Or.inl (by unfold Structure.globalBase1 Structure.fksBase; omega)),
          writeRange_outside (S.ftBase base) _ _
            (Or.inl (by unfold Structure.globalBase1 Structure.ftBase; omega)),
          writeRange_get (S.globalBase1 base) ((List.finRange k).map toGlobal) m0
            (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
    · intro _
      refine Block.HoldsList.frame (writeRange_holdsList (S.ftBase base) _ m1) fun a ha1 ha2 => ?_
      rw [encode_length] at ha2
      exact S.wtToRank.writeMem_outside (S.fksBase base) m2
        (Or.inl (by unfold Structure.ftBase Structure.fksBase at *; omega))
    · intro _
      exact S.wtToRank.rep_writeMem (S.fksBase base) m2

theorem Structure.writeMem_fits (hw : 4 ≤ w) (hk : k ≤ cap)
    {toGlobal : Fin k → ℕ} {uTableBase base : ℕ} {bg : ℕ → ℕ}
    (hbg : ∀ a, Fits w (bg a))
    (hwt_fit : ∀ u : Fin k, Fits w (wt u))
    (hg_fit : ∀ u : Fin k, Fits w (toGlobal u))
    (harena : Fits w (base + S.span))
    (hu_arena : ¬ cap ≤ 10 → Fits w (uTableBase + universalTableSize cap)) :
    ∀ a, Fits w (S.writeMem toGlobal uTableBase base bg a) := by
  have h8 : 8 ≤ S.span := by unfold Structure.span; split_ifs <;> omega
  have hhdr_fit : ∀ v ∈ S.headerWords uTableBase base, Fits w v := by
    intro v hv
    simp only [Structure.headerWords, List.mem_cons, List.not_mem_nil, or_false] at hv
    by_cases hc : cap ≤ 10
    · have hsp := S.span_of_le hc
      simp only [hc, ↓reduceIte] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fits_zero w
      · exact harena.of_le (by omega)
      · exact harena.of_le (by unfold Structure.parentBase; omega)
      · exact harena.of_le (by unfold Structure.wtBase; omega)
      · exact harena.of_le (by unfold Structure.globalBase0; omega)
      · exact fits_zero w
      · exact fits_zero w
      · exact fits_zero w
    · have hua := hu_arena hc
      have hcap1_le : cap + 1 ≤ universalTableSize cap :=
        le_trans (by omega) (two_mul_le_universalTableSize cap (by omega))
      simp only [hc, ↓reduceIte] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact harena.of_le (by omega)
      · exact hua.of_le (by omega)
      · have hmul : encodeTiny cap M wt * (cap + 1) ^ 2 ≤ universalTableSize cap := by
          unfold universalTableSize
          exact Nat.mul_le_mul_right _ (Nat.le_of_lt (encodeTiny_lt hk M wt))
        exact hua.of_le (by omega)
      · exact harena.of_le
          (by unfold Structure.globalBase1 Structure.span; rw [ite_eq_right hc]; omega)
      · exact harena.of_le (by unfold Structure.ftBase Structure.span; rw [ite_eq_right hc]; omega)
      · exact harena.of_le (by unfold Structure.fksBase Structure.span; rw [ite_eq_right hc]; omega)
      · exact hua.of_le (by omega)
      · exact fits_zero w
  unfold Structure.writeMem
  have hm0 := writeRange_fits base (S.headerWords uTableBase base) bg hbg hhdr_fit
  by_cases hc : cap ≤ 10
  · rw [ite_eq_left hc]
    have hsp := S.span_of_le hc
    have hk_fit : Fits w k := harena.of_le (by omega)
    have hmem_map {f : Fin k → ℕ} (hf : ∀ u, Fits w (f u)) :
        ∀ v ∈ (List.finRange k).map f, Fits w v := by
      intro v hv; rcases List.mem_map.mp hv with ⟨u, _, rfl⟩; exact hf u
    have hm1 := writeRange_fits (S.parentBase base)
      ((List.finRange k).map fun u => (M.parent u).val) _ hm0
      (hmem_map fun u => hk_fit.of_le (Nat.le_of_lt (M.parent u).isLt))
    have hm2 := writeRange_fits (S.wtBase base) ((List.finRange k).map wt) _ hm1 (hmem_map hwt_fit)
    exact writeRange_fits (S.globalBase0 base) ((List.finRange k).map toGlobal) _ hm2
      (hmem_map hg_fit)
  · rw [ite_eq_right hc]
    have hk_fit : Fits w k := harena.of_le (by unfold Structure.span; rw [ite_eq_right hc]; omega)
    have hm1 := writeRange_fits (S.globalBase1 base) ((List.finRange k).map toGlobal) _ hm0 (by
      intro v hv; rcases List.mem_map.mp hv with ⟨u, _, rfl⟩; exact hg_fit u)
    have hkf : ∀ v ∈ sortedDistinctWts wt, Fits w v := by
      intro v hv; obtain ⟨u, rfl⟩ := sortedDistinctWts_mem_exists wt hv; exact hwt_fit u
    have hfta : ArenaFits w (S.ftBase base) (wtFusionTree w wt) :=
      harena.of_le (by unfold Structure.ftBase Structure.span; rw [ite_eq_right hc]; omega)
    have hm2 := writeRange_fits (S.ftBase base)
      (encode (parameterWords w) (S.ftBase base) (wtFusionTree w wt)) _ hm1
      (encode_build_fits hkf hfta)
    exact S.wtToRank.writeMem_fits hw hm2 (by
      intro e he; unfold wtRankEntries at he; rw [List.mem_map] at he
      obtain ⟨i, _, rfl⟩ := he
      have hlen := sortedDistinctWts_length_le wt; have hi := i.isLt
      exact ⟨hkf _ (List.getElem_mem i.isLt), hk_fit.of_le (by dsimp only; omega), fits_zero w⟩)
      (harena.of_le (by unfold Structure.fksBase Structure.span; rw [ite_eq_right hc]; omega))

end Layout

/-! ## Word-RAM `O(1)` query program for `TinyWA.Structure` -/

/- Caller-visible register interface for `TinyWA.queryCode w : Code .standard 1088`. -/
namespace Reg
/-- Input register: base address of `TinyWA.Structure` (preserved). -/
abbrev base : Fin 1088 := 0
/-- Input register: local vertex index `u.val` (preserved). -/
abbrev node : Fin 1088 := 1
/-- Input register: threshold `t` (preserved). -/
abbrev target : Fin 1088 := 2
/-- Output register: `1` if weighted ancestor exists, `0` otherwise. -/
abbrev found : Fin 1088 := 3
/-- Output register: translated global vertex id `toGlobal a` when `found = 1`. -/
abbrev ans : Fin 1088 := 4
end Reg

private abbrev rZero : Fin 1088 := 5
private abbrev rOne : Fin 1088 := 6
private abbrev rMode : Fin 1088 := 7
private abbrev rH1 : Fin 1088 := 8
private abbrev rH2 : Fin 1088 := 9
private abbrev rH3 : Fin 1088 := 10
private abbrev rH4 : Fin 1088 := 11
private abbrev rH5 : Fin 1088 := 12
private abbrev rH6 : Fin 1088 := 13
private abbrev rCur : Fin 1088 := 14
private abbrev rDone : Fin 1088 := 15
private abbrev rF : Fin 1088 := 16
private abbrev rV : Fin 1088 := 17
private abbrev rTmp : Fin 1088 := 18
private abbrev rTmp2 : Fin 1088 := 19

private def embedFT : Fin QueryProgram.registers → Fin 1088 := fun i =>
  ⟨32 + i.val, by dsimp [QueryProgram.registers]; omega⟩
private def embedFKS : Fin 24 → Fin 1088 := fun i => ⟨32 + i.val, by omega⟩

private theorem embedFT_inj : Function.Injective embedFT := by
  intro i j h; apply Fin.ext; have := congrArg Fin.val h; dsimp [embedFT] at this; omega

private theorem embedFKS_inj : Function.Injective embedFKS := by
  intro i j h; apply Fin.ext; have := congrArg Fin.val h; dsimp [embedFKS] at this; omega

private def callFT (w : ℕ) (rPtr rQ rFOut rVOut : Fin 1088) : Code .standard 1088 :=
  .seq (.op (.copy (embedFT QueryProgram.pointer) rPtr)) <|
  .seq (.op (.copy (embedFT QueryProgram.query) rQ)) <|
  .seq ((QueryProgram.code w).rename embedFT) <|
  .seq (.op (.copy rFOut (embedFT QueryProgram.found))) <|
  .op (.copy rVOut (embedFT QueryProgram.value))

private def callFKS (rTbl rKey rFOut rV1Out rV2Out : Fin 1088) : Code .standard 1088 :=
  .seq (.op (.copy (embedFKS FKS.Reg.base) rTbl)) <|
  .seq (.op (.copy (embedFKS FKS.Reg.key) rKey)) <|
  .seq (FKS.lookupCode.rename embedFKS) <|
  .seq (.op (.copy rFOut (embedFKS FKS.Reg.found))) <|
  .seq (.op (.copy rV1Out (embedFKS FKS.Reg.val1))) <|
  .op (.copy rV2Out (embedFKS FKS.Reg.val2))

private def walkBody : Code .standard 1088 :=
  ram[
    rTmp ← rH3 + rCur; rTmp ← *rTmp;
    if Reg.target < rTmp then [
      if rCur = rH1 then [ Reg.found ← rZero; rDone ← rOne ]
      else [ rTmp2 ← rH2 + rCur; rCur ← *rTmp2 ]
    ] else [
      rTmp2 ← rH4 + rCur; Reg.ans ← *rTmp2; Reg.found ← rOne; rDone ← rOne
    ]
  ]

private def mode0Code : Code .standard 1088 :=
  .seq (ram[ rCur ← Reg.node; rDone ← rZero ]) (.loop (.eq rDone rZero) walkBody)

private def mode1Code (w : ℕ) : Code .standard 1088 :=
  .seq (callFT w rH4 Reg.target rF rV) <|
  .seq (.branch (.eq rF rZero) (ram[ rV ← rZero ]) (callFKS rH5 rV rF rV rTmp)) <|
  ram[
    rTmp ← Reg.node * rH6; rTmp ← rTmp + rV; rTmp ← rH2 + rTmp; rCur ← *rTmp;
    if rCur = rH1 then [ Reg.found ← rZero ]
    else [ rTmp ← rH3 + rCur; Reg.ans ← *rTmp; Reg.found ← rOne ]
  ]

/-- `O(1)` standard word-RAM weighted ancestor query program for `TinyWA.Structure`. -/
def queryCode (w : ℕ) : Code .standard 1088 :=
  .seq (ram[
    rZero ← #0; rOne ← #1; Reg.found ← rZero; Reg.ans ← rZero; rMode ← *Reg.base;
    rTmp ← Reg.base + rOne; rH1 ← *rTmp; rTmp ← rTmp + rOne; rH2 ← *rTmp;
    rTmp ← rTmp + rOne; rH3 ← *rTmp; rTmp ← rTmp + rOne; rH4 ← *rTmp;
    rTmp ← rTmp + rOne; rH5 ← *rTmp; rTmp ← rTmp + rOne; rH6 ← *rTmp
  ]) <|
  .branch (.eq rMode rZero) mode0Code (mode1Code w)

private theorem log_le_one_of_le {w n : ℕ} (hw : 2 ≤ w) (hn : n ≤ w) : Nat.log w n ≤ 1 := by
  by_cases h0 : n = 0
  · simp [h0]
  · have hlt : n < w ^ 2 := by nlinarith
    have := Nat.log_lt_of_lt_pow h0 hlt
    omega

private theorem callFT_spec {w p q : ℕ} (hw : 4 ≤ w) {xs : List ℕ}
    (hlen : xs.length ≤ w) (hs : xs.Pairwise (· < ·)) (hk : ∀ k ∈ xs, Fits w k)
    (rPtr rQ rF rV : Fin 1088)
    (hrQ : rQ.val < 32) (hrF : rF.val < 32) (hdisj : rF ≠ rV)
    {x : Data 1088}
    (hxp : x.regs rPtr = p) (hxq : x.regs rQ = q)
    (hr : WordRAM.Rep (parameterWords w) (Tree.build (branching w) xs) p x.mem)
    (ha : ArenaFits w p (Tree.build (branching w) xs)) (hq : Fits w q) :
    ∃ y, ExecWithin w (callFT w rPtr rQ rF rV) x y 6200004 ∧
      y.mem = x.mem ∧
      (∀ i : Fin 1088, i.val < 32 → i ≠ rF → i ≠ rV → y.regs i = x.regs i) ∧
      ((y.regs rF = 0 ∧ ∀ k ∈ xs, q < k) ∨
       (y.regs rF = 1 ∧ y.regs rV ∈ xs ∧ y.regs rV ≤ q ∧ ∀ k ∈ xs, k ≤ q → k ≤ y.regs rV)) := by
  let x1a := x.set (embedFT QueryProgram.pointer) p
  let x1 := x1a.set (embedFT QueryProgram.query) q
  have h1a : ExecWithin (B := .standard) w
      (.op (.copy (embedFT QueryProgram.pointer) rPtr)) x x1a 1 := by
    simpa [x1a, hxp] using ExecWithin.copy (B := .standard) (w := w)
      (d := embedFT QueryProgram.pointer) (s := rPtr) (x := x)
  have h1b : ExecWithin (B := .standard) w
      (.op (.copy (embedFT QueryProgram.query) rQ)) x1a x1 1 := by
    have hne : rQ ≠ embedFT QueryProgram.pointer := by
      intro h; have := congrArg Fin.val h; dsimp [embedFT] at this; omega
    simpa [x1, x1a, Data.set_regs, Function.update_of_ne hne, hxq] using
      ExecWithin.copy (B := .standard) (w := w)
        (d := embedFT QueryProgram.query) (s := rQ) (x := x1a)
  have hcp : (x1.comap embedFT).regs QueryProgram.pointer = p := by
    change x1.regs (embedFT QueryProgram.pointer) = p
    simp [x1, x1a, embedFT, QueryProgram.pointer, QueryProgram.query]
  have hcq : (x1.comap embedFT).regs QueryProgram.query = q := by
    change x1.regs (embedFT QueryProgram.query) = q
    simp [x1, embedFT]
  obtain ⟨yc, hexc, hdone⟩ := QueryProgram.exec_build (by omega) hcq hcp hs hk hr ha hq
  have hlog := log_le_one_of_le (by omega) hlen
  have hexc' : ExecWithin w (QueryProgram.code w) (x1.comap embedFT) yc 6200000 :=
    hexc.mono (by omega)
  obtain ⟨x2, hex2, hcomap, hframe⟩ := ExecWithin.rename_post_of_exec embedFT_inj hexc'
  have hx2m : x2.mem = x.mem := (congrArg Data.mem hcomap).trans hdone.mem_eq
  have hx2f : x2.regs (embedFT QueryProgram.found) = yc.regs QueryProgram.found :=
    congrArg (fun d => d.regs QueryProgram.found) hcomap
  have hx2v : x2.regs (embedFT QueryProgram.value) = yc.regs QueryProgram.value :=
    congrArg (fun d => d.regs QueryProgram.value) hcomap
  let x3a := x2.set rF (yc.regs QueryProgram.found)
  let y := x3a.set rV (yc.regs QueryProgram.value)
  have h3a : ExecWithin (B := .standard) w
      (.op (.copy rF (embedFT QueryProgram.found))) x2 x3a 1 := by
    simpa [x3a, hx2f] using ExecWithin.copy (B := .standard) (w := w)
      (d := rF) (s := embedFT QueryProgram.found) (x := x2)
  have h3b : ExecWithin (B := .standard) w
      (.op (.copy rV (embedFT QueryProgram.value))) x3a y 1 := by
    have hne : embedFT QueryProgram.value ≠ rF := by
      intro h; have := congrArg Fin.val h; dsimp [embedFT] at this; omega
    simpa [y, x3a, Data.set_regs, Function.update_of_ne hne, hx2v] using
      ExecWithin.copy (B := .standard) (w := w)
        (d := rV) (s := embedFT QueryProgram.value) (x := x3a)
  refine ⟨y, (h1a.seq (h1b.seq (hex2.seq (h3a.seq h3b)))).mono (by omega),
    by simpa [y, x3a] using hx2m, ?_, ?_⟩
  · intro i hi h1 h2
    have hnot : ∀ j, embedFT j ≠ i := fun j h => by
      have := congrArg Fin.val h; dsimp [embedFT] at this; omega
    have h1x : x1.regs i = x.regs i := by
      simp [x1, x1a, Data.set_regs, Function.update_of_ne (Ne.symm (hnot QueryProgram.query)),
        Function.update_of_ne (Ne.symm (hnot QueryProgram.pointer))]
    simp [y, x3a, Data.set_regs, Function.update_of_ne h2, Function.update_of_ne h1,
      hframe i hnot, h1x]
  · have hfle := hdone.found_le
    by_cases hf0 : yc.regs QueryProgram.found = 0
    · left
      have hans : QueryProgram.answer yc = none := by simp [QueryProgram.answer, hf0]
      exact ⟨by simp [y, x3a, Data.set_regs, Function.update_of_ne hdisj, hf0],
        (QueryProgram.answer_none_iff hs hdone).mp hans⟩
    · right
      have hf1 : yc.regs QueryProgram.found = 1 := by omega
      have hans : QueryProgram.answer yc = some (yc.regs QueryProgram.value) := by
        simp [QueryProgram.answer, hf0]
      have hspec := (QueryProgram.answer_some_iff hs hdone).mp hans
      exact ⟨by simp [y, x3a, Data.set_regs, Function.update_of_ne hdisj, hf1],
        by simpa [y] using hspec.1, by simpa [y] using hspec.2.1,
        by simpa [y] using hspec.2.2⟩

private theorem callFKS_spec {w tblAddr k : ℕ} (hw : 4 ≤ w) {entries : List Entry}
    (hnodup : (entries.map Entry.key).Nodup) (F : FKS.Table w entries)
    (rTbl rKey rF rV1 rV2 : Fin 1088)
    (hrK : rKey.val < 32) (hrF : rF.val < 32) (hrV1 : rV1.val < 32)
    (hdisj : rF ≠ rV1 ∧ rF ≠ rV2 ∧ rV1 ≠ rV2)
    {x : Data 1088}
    (hxt : x.regs rTbl = tblAddr) (hxk : x.regs rKey = k)
    (hk : Fits w k) (harena : Fits w (tblAddr + F.span)) (hrep : F.Rep tblAddr x.mem) :
    ∃ y, ExecWithin w (callFKS rTbl rKey rF rV1 rV2) x y 120 ∧
      y.mem = x.mem ∧
      (∀ i : Fin 1088, i.val < 32 → i ≠ rF → i ≠ rV1 → i ≠ rV2 → y.regs i = x.regs i) ∧
      (match listLookup entries k with
       | some (v1, v2) => y.regs rF = 1 ∧ y.regs rV1 = v1 ∧ y.regs rV2 = v2
       | none => y.regs rF = 0) := by
  let x1a := x.set (embedFKS FKS.Reg.base) tblAddr
  let x1 := x1a.set (embedFKS FKS.Reg.key) k
  have h1a : ExecWithin (B := .standard) w
      (.op (.copy (embedFKS FKS.Reg.base) rTbl)) x x1a 1 := by
    simpa [x1a, hxt] using ExecWithin.copy (B := .standard) (w := w)
      (d := embedFKS FKS.Reg.base) (s := rTbl) (x := x)
  have h1b : ExecWithin (B := .standard) w
      (.op (.copy (embedFKS FKS.Reg.key) rKey)) x1a x1 1 := by
    have hne : rKey ≠ embedFKS FKS.Reg.base := by
      intro h; have := congrArg Fin.val h; dsimp [embedFKS] at this; omega
    simpa [x1, x1a, Data.set_regs, Function.update_of_ne hne, hxk] using
      ExecWithin.copy (B := .standard) (w := w)
        (d := embedFKS FKS.Reg.key) (s := rKey) (x := x1a)
  have hcb : (x1.comap embedFKS).regs FKS.Reg.base = tblAddr := by
    change x1.regs (embedFKS FKS.Reg.base) = tblAddr
    have hne : embedFKS FKS.Reg.base ≠ embedFKS FKS.Reg.key := embedFKS_inj.ne (by decide)
    simp [x1, x1a, Data.set_regs, Function.update_of_ne hne]
  have hck : (x1.comap embedFKS).regs FKS.Reg.key = k := by
    change x1.regs (embedFKS FKS.Reg.key) = k
    simp [x1, embedFKS]
  obtain ⟨yc, hexc, hycm, _, _, hyres⟩ :=
    FKS.lookupCode_spec hw hnodup F hcb hck hk harena hrep
  obtain ⟨x2, hex2, hcomap, hframe⟩ := ExecWithin.rename_post_of_exec embedFKS_inj hexc
  have hx2m : x2.mem = x.mem := (congrArg Data.mem hcomap).trans hycm
  have hx2f : x2.regs (embedFKS FKS.Reg.found) = yc.regs FKS.Reg.found :=
    congrArg (fun d => d.regs FKS.Reg.found) hcomap
  have hx2v1 : x2.regs (embedFKS FKS.Reg.val1) = yc.regs FKS.Reg.val1 :=
    congrArg (fun d => d.regs FKS.Reg.val1) hcomap
  have hx2v2 : x2.regs (embedFKS FKS.Reg.val2) = yc.regs FKS.Reg.val2 :=
    congrArg (fun d => d.regs FKS.Reg.val2) hcomap
  let x3a := x2.set rF (yc.regs FKS.Reg.found)
  let x3b := x3a.set rV1 (yc.regs FKS.Reg.val1)
  let y := x3b.set rV2 (yc.regs FKS.Reg.val2)
  have h3a : ExecWithin (B := .standard) w
      (.op (.copy rF (embedFKS FKS.Reg.found))) x2 x3a 1 := by
    simpa [x3a, hx2f] using ExecWithin.copy (B := .standard) (w := w)
      (d := rF) (s := embedFKS FKS.Reg.found) (x := x2)
  have h3b : ExecWithin (B := .standard) w
      (.op (.copy rV1 (embedFKS FKS.Reg.val1))) x3a x3b 1 := by
    have hne1 : embedFKS FKS.Reg.val1 ≠ rF := by
      intro h; have := congrArg Fin.val h; dsimp [embedFKS] at this; omega
    simpa [x3b, x3a, Data.set_regs, Function.update_of_ne hne1, hx2v1] using
      ExecWithin.copy (B := .standard) (w := w)
        (d := rV1) (s := embedFKS FKS.Reg.val1) (x := x3a)
  have h3c : ExecWithin (B := .standard) w
      (.op (.copy rV2 (embedFKS FKS.Reg.val2))) x3b y 1 := by
    have hne2a : embedFKS FKS.Reg.val2 ≠ rV1 := by
      intro h; have := congrArg Fin.val h; dsimp [embedFKS] at this; omega
    have hne2b : embedFKS FKS.Reg.val2 ≠ rF := by
      intro h; have := congrArg Fin.val h; dsimp [embedFKS] at this; omega
    simpa [y, x3b, x3a, Data.set_regs, Function.update_of_ne hne2a,
      Function.update_of_ne hne2b, hx2v2] using
      ExecWithin.copy (B := .standard) (w := w)
        (d := rV2) (s := embedFKS FKS.Reg.val2) (x := x3b)
  refine ⟨y, (h1a.seq (h1b.seq (hex2.seq (h3a.seq (h3b.seq h3c))))).mono (by omega),
    by simpa [y, x3b, x3a] using hx2m, ?_, ?_⟩
  · intro i hi h1 h2 h3
    have hnot : ∀ j, embedFKS j ≠ i := fun j h => by
      have := congrArg Fin.val h; dsimp [embedFKS] at this; omega
    have h1x : x1.regs i = x.regs i := by
      simp [x1, x1a, Data.set_regs, Function.update_of_ne (Ne.symm (hnot FKS.Reg.key)),
        Function.update_of_ne (Ne.symm (hnot FKS.Reg.base))]
    simp [y, x3b, x3a, Data.set_regs, Function.update_of_ne h3, Function.update_of_ne h2,
      Function.update_of_ne h1, hframe i hnot, h1x]
  · cases hl : listLookup entries k with
    | none =>
      rw [hl] at hyres
      simp [y, x3b, x3a, Data.set_regs, Function.update_of_ne hdisj.2.1,
        Function.update_of_ne hdisj.1, hyres]
    | some pr =>
      rw [hl] at hyres
      exact ⟨by simp [y, x3b, x3a, Data.set_regs, Function.update_of_ne hdisj.2.1,
          Function.update_of_ne hdisj.1, hyres.1],
        by simp [y, x3b, x3a, Data.set_regs, Function.update_of_ne hdisj.2.2, hyres.2.1],
        by simp [y, Data.set_regs, hyres.2.2]⟩

private theorem walkLoop_spec {w cap k uTableBase baseAddr t : ℕ}
    {M : RootedTree k} {wt : Fin k → ℕ} {toGlobal : Fin k → ℕ}
    (hc : cap ≤ 10) (hmono : M.WeaklyIncreasing wt)
    (S : Structure w cap M wt) (u : Fin k)
    (harena : Fits w (baseAddr + S.span)) :
    ∀ (d : ℕ) (v : Fin k) (x : Data 1088),
      M.depth v = d →
      x.regs Reg.base = baseAddr → x.regs Reg.node = u.val → x.regs Reg.target = t →
      x.regs rZero = 0 → x.regs rOne = 1 → x.regs rDone = 0 →
      x.regs rCur = v.val → x.regs rH1 = M.root.val →
      x.regs rH2 = S.parentBase baseAddr → x.regs rH3 = S.wtBase baseAddr →
      x.regs rH4 = S.globalBase0 baseAddr →
      S.Rep toGlobal uTableBase baseAddr x.mem →
      ∃ y, ExecWithin w (.loop (.eq rDone rZero) walkBody) x y (20 * (d + 1) + 4) ∧
        y.mem = x.mem ∧
        y.regs Reg.base = baseAddr ∧ y.regs Reg.node = u.val ∧ y.regs Reg.target = t ∧
        (match M.weightedAncestor wt v t with
         | some a => y.regs Reg.found = 1 ∧ y.regs Reg.ans = toGlobal a
         | none => y.regs Reg.found = 0) := by
  intro d
  induction d with
  | zero =>
    intro v x hd hxb hxn hxt hxz hxo hxd hxcur hxh1 hxh2 hxh3 hxh4 hrep
    have hvr : v = M.root := (M.depth_eq_zero_iff v).mp hd
    subst hvr
    have hcond : (Cond.eq rDone rZero).Holds x := by simp [Cond.holds_eq, hxd, hxz]
    have hf_wt : Fits w (S.wtBase baseAddr + M.root.val) :=
      harena.of_le (by unfold Structure.wtBase Structure.span; rw [ite_eq_left hc]; omega)
    have hm_wt : x.mem (S.wtBase baseAddr + M.root.val) = wt M.root := hrep.wt_rep hc M.root
    by_cases hlt : t < wt M.root
    · have hbody : ∃ x₁, ExecWithin (B := .standard) w walkBody x x₁ 14 ∧
          x₁.mem = x.mem ∧ x₁.regs Reg.base = baseAddr ∧ x₁.regs Reg.node = u.val ∧
          x₁.regs Reg.target = t ∧ x₁.regs rZero = 0 ∧ x₁.regs rDone = 1 ∧
          x₁.regs Reg.found = 0 := by
        refine WP.exists_execWithin ?_; unfold walkBody
        wram_exec [hxh3, hxcur, hf_wt, hm_wt, hxt, hlt, hxh1, hxz, hxo]
        exact ⟨rfl, by wram_simp [hxb], by wram_simp [hxn], by wram_simp [hxt],
          by wram_simp [hxz], by wram_simp, by wram_simp⟩
      obtain ⟨x₁, hex1, hx1m, hx1b, hx1n, hx1t, hx1z, hx1d, hx1f⟩ := hbody
      have hcexit : ¬(Cond.eq rDone rZero).Holds x₁ := by simp [Cond.holds_eq, hx1d, hx1z]
      obtain ⟨m1, hm1, he1⟩ := hex1
      refine ⟨x₁, ⟨m1 + 4, by omega, Exec.loop_once hcond he1 hcexit⟩, hx1m, hx1b, hx1n, hx1t, ?_⟩
      rw [(M.weightedAncestor_eq_none_iff hmono).mpr hlt]; exact hx1f
    · have hf_g : Fits w (S.globalBase0 baseAddr + M.root.val) :=
        harena.of_le (by unfold Structure.globalBase0 Structure.span; rw [ite_eq_left hc]; omega)
      have hm_g : x.mem (S.globalBase0 baseAddr + M.root.val) = toGlobal M.root :=
        hrep.global0_rep hc M.root
      have hbody : ∃ x₁, ExecWithin (B := .standard) w walkBody x x₁ 14 ∧
          x₁.mem = x.mem ∧ x₁.regs Reg.base = baseAddr ∧ x₁.regs Reg.node = u.val ∧
          x₁.regs Reg.target = t ∧ x₁.regs rZero = 0 ∧ x₁.regs rDone = 1 ∧
          x₁.regs Reg.found = 1 ∧ x₁.regs Reg.ans = toGlobal M.root := by
        refine WP.exists_execWithin ?_; unfold walkBody
        wram_exec [hxh3, hxcur, hf_wt, hm_wt, hxt, hlt, hxh4, hf_g, hm_g, hxo]
        exact ⟨rfl, by wram_simp [hxb], by wram_simp [hxn], by wram_simp [hxt],
          by wram_simp [hxz], by wram_simp, by wram_simp, by wram_simp⟩
      obtain ⟨x₁, hex1, hx1m, hx1b, hx1n, hx1t, hx1z, hx1d, hx1f, hx1a⟩ := hbody
      have hcexit : ¬(Cond.eq rDone rZero).Holds x₁ := by simp [Cond.holds_eq, hx1d, hx1z]
      obtain ⟨m1, hm1, he1⟩ := hex1
      have hwa : M.IsWeightedAncestor wt M.root t M.root :=
        ⟨M.isAncestor_refl _, by omega, fun b hb _ => by
          have := hb.1; rw [M.depth_root] at this
          have hb0 : b = M.root := (M.depth_eq_zero_iff b).mp (by omega)
          subst hb0; exact M.isAncestor_refl _⟩
      refine ⟨x₁, ⟨m1 + 4, by omega, Exec.loop_once hcond he1 hcexit⟩, hx1m, hx1b, hx1n, hx1t, ?_⟩
      rw [(M.weightedAncestor_eq_some_iff hmono).mpr hwa]; exact ⟨hx1f, hx1a⟩
  | succ d ih =>
    intro v x hd hxb hxn hxt hxz hxo hxd hxcur hxh1 hxh2 hxh3 hxh4 hrep
    have hne : v ≠ M.root := by intro hr; subst hr; rw [M.depth_root] at hd; omega
    have hne_val : v.val ≠ M.root.val := fun h => hne (Fin.ext h)
    have hdp : M.depth (M.parent v) = d := by have := M.depth_parent v hne; omega
    have hcond : (Cond.eq rDone rZero).Holds x := by simp [Cond.holds_eq, hxd, hxz]
    have hf_wt : Fits w (S.wtBase baseAddr + v.val) :=
      harena.of_le (by unfold Structure.wtBase Structure.span; rw [ite_eq_left hc]; omega)
    have hm_wt : x.mem (S.wtBase baseAddr + v.val) = wt v := hrep.wt_rep hc v
    by_cases hlt : t < wt v
    · have hf_par : Fits w (S.parentBase baseAddr + v.val) :=
        harena.of_le (by unfold Structure.parentBase Structure.span; rw [ite_eq_left hc]; omega)
      have hm_par : x.mem (S.parentBase baseAddr + v.val) = (M.parent v).val :=
        hrep.parent_rep hc v
      have hbody : ∃ x₁, ExecWithin (B := .standard) w walkBody x x₁ 14 ∧
          x₁.mem = x.mem ∧ x₁.regs Reg.base = baseAddr ∧ x₁.regs Reg.node = u.val ∧
          x₁.regs Reg.target = t ∧ x₁.regs rZero = 0 ∧ x₁.regs rOne = 1 ∧
          x₁.regs rDone = 0 ∧ x₁.regs rCur = (M.parent v).val ∧
          x₁.regs rH1 = M.root.val ∧ x₁.regs rH2 = S.parentBase baseAddr ∧
          x₁.regs rH3 = S.wtBase baseAddr ∧ x₁.regs rH4 = S.globalBase0 baseAddr := by
        refine WP.exists_execWithin ?_; unfold walkBody
        wram_exec [hxh3, hxcur, hf_wt, hm_wt, hxt, hlt, hxh1, hne_val, hxh2, hf_par, hm_par]
        exact ⟨rfl, by wram_simp [hxb], by wram_simp [hxn], by wram_simp [hxt],
          by wram_simp [hxz], by wram_simp [hxo], by wram_simp [hxd], by wram_simp,
          by wram_simp [hxh1], by wram_simp [hxh2], by wram_simp [hxh3], by wram_simp [hxh4]⟩
      obtain ⟨x₁, hex1, hx1m, hx1b, hx1n, hx1t, hx1z, hx1o, hx1d, hx1cur, hx1h1, hx1h2, hx1h3,
        hx1h4⟩ := hbody
      obtain ⟨y, hexl, hym, hyb, hyn, hyt, hyres⟩ := ih (M.parent v) x₁ hdp hx1b hx1n hx1t hx1z
        hx1o hx1d hx1cur hx1h1 hx1h2 hx1h3 hx1h4 (by rw [hx1m]; exact hrep)
      obtain ⟨m1, hm1, he1⟩ := hex1
      obtain ⟨m2, hm2, he2⟩ := hexl
      refine ⟨y, ⟨m1 + m2 + 2, by omega, Exec.loop_iter hcond he1 he2⟩,
        hym.trans hx1m, hyb, hyn, hyt, ?_⟩
      cases hp : M.weightedAncestor wt (M.parent v) t with
      | none =>
        rw [hp] at hyres
        have hlt_root := (M.weightedAncestor_eq_none_iff hmono).mp hp
        rw [(M.weightedAncestor_eq_none_iff hmono).mpr hlt_root]; exact hyres
      | some a =>
        rw [hp] at hyres
        have hwa_p := (M.weightedAncestor_eq_some_iff hmono).mp hp
        have hwa_v : M.IsWeightedAncestor wt v t a :=
          ⟨M.isAncestor_trans hwa_p.1 (M.isAncestor_parent v), hwa_p.2.1, fun b hbv hbt =>
            hwa_p.2.2 b (M.isAncestor_parent_of_strict hbv (by intro heq; subst heq; omega)) hbt⟩
        rw [(M.weightedAncestor_eq_some_iff hmono).mpr hwa_v]; exact hyres
    · have hf_g : Fits w (S.globalBase0 baseAddr + v.val) :=
        harena.of_le (by unfold Structure.globalBase0 Structure.span; rw [ite_eq_left hc]; omega)
      have hm_g : x.mem (S.globalBase0 baseAddr + v.val) = toGlobal v := hrep.global0_rep hc v
      have hbody : ∃ x₁, ExecWithin (B := .standard) w walkBody x x₁ 14 ∧
          x₁.mem = x.mem ∧ x₁.regs Reg.base = baseAddr ∧ x₁.regs Reg.node = u.val ∧
          x₁.regs Reg.target = t ∧ x₁.regs rZero = 0 ∧ x₁.regs rDone = 1 ∧
          x₁.regs Reg.found = 1 ∧ x₁.regs Reg.ans = toGlobal v := by
        refine WP.exists_execWithin ?_; unfold walkBody
        wram_exec [hxh3, hxcur, hf_wt, hm_wt, hxt, hlt, hxh4, hf_g, hm_g, hxo]
        exact ⟨rfl, by wram_simp [hxb], by wram_simp [hxn], by wram_simp [hxt],
          by wram_simp [hxz], by wram_simp, by wram_simp, by wram_simp⟩
      obtain ⟨x₁, hex1, hx1m, hx1b, hx1n, hx1t, hx1z, hx1d, hx1f, hx1a⟩ := hbody
      have hcexit : ¬(Cond.eq rDone rZero).Holds x₁ := by simp [Cond.holds_eq, hx1d, hx1z]
      obtain ⟨m1, hm1, he1⟩ := hex1
      have hwa : M.IsWeightedAncestor wt v t v :=
        ⟨M.isAncestor_refl _, by omega, fun b hb _ => hb⟩
      refine ⟨x₁, ⟨m1 + 4, by omega, Exec.loop_once hcond he1 hcexit⟩, hx1m, hx1b, hx1n, hx1t, ?_⟩
      rw [(M.weightedAncestor_eq_some_iff hmono).mpr hwa]; exact ⟨hx1f, hx1a⟩

/-- **`O(1)`-time weighted ancestor query on `TinyWA.Structure`.** -/
theorem queryCode_spec {w cap k uTableBase baseAddr t : ℕ} (hw : 4 ≤ w)
    (hk : k ≤ cap) (hcapw : ¬ cap ≤ 10 → cap ≤ w)
    {M : RootedTree k} {wt : Fin k → ℕ} {toGlobal : Fin k → ℕ}
    (hmono : M.WeaklyIncreasing wt) (hwt_fit : ∀ v : Fin k, Fits w (wt v))
    (S : Structure w cap M wt) (u : Fin k) (ht : Fits w t)
    (harena : Fits w (baseAddr + S.span))
    (hu_arena : ¬ cap ≤ 10 → Fits w (uTableBase + universalTableSize cap))
    {x : Data 1088}
    (hxb : x.regs Reg.base = baseAddr) (hxn : x.regs Reg.node = u.val)
    (hxt : x.regs Reg.target = t)
    (hrep : S.Rep toGlobal uTableBase baseAddr x.mem)
    (hurep : ¬ cap ≤ 10 → UniversalTableRep cap uTableBase x.mem) :
    ∃ y, ExecWithin w (queryCode w) x y 6250000 ∧
      y.mem = x.mem ∧
      y.regs Reg.base = baseAddr ∧ y.regs Reg.node = u.val ∧ y.regs Reg.target = t ∧
      (match M.weightedAncestor wt u t with
       | some a => y.regs Reg.found = 1 ∧ y.regs Reg.ans = toGlobal a
       | none => y.regs Reg.found = 0) := by
  have h8 : 8 ≤ S.span := by unfold Structure.span; split_ifs <;> omega
  have hf0 : Fits w 0 := fits_zero w; have hf1 : Fits w 1 := harena.of_le (by omega)
  have hf_b1 : Fits w (baseAddr + 1) := harena.of_le (by omega)
  have hf_b2 : Fits w (baseAddr + 1 + 1) := harena.of_le (by omega)
  have hf_b3 : Fits w (baseAddr + 1 + 1 + 1) := harena.of_le (by omega)
  have hf_b4 : Fits w (baseAddr + 1 + 1 + 1 + 1) := harena.of_le (by omega)
  have hf_b5 : Fits w (baseAddr + 1 + 1 + 1 + 1 + 1) := harena.of_le (by omega)
  have hf_b6 : Fits w (baseAddr + 1 + 1 + 1 + 1 + 1 + 1) := harena.of_le (by omega)
  have hm0 := hrep.hdr_mode; have hm1 := hrep.hdr1
  have hm2 := hrep.hdr2; rw [show baseAddr + 2 = baseAddr + 1 + 1 by omega] at hm2
  have hm3 := hrep.hdr3; rw [show baseAddr + 3 = baseAddr + 1 + 1 + 1 by omega] at hm3
  have hm4 := hrep.hdr4; rw [show baseAddr + 4 = baseAddr + 1 + 1 + 1 + 1 by omega] at hm4
  have hm5 := hrep.hdr5; rw [show baseAddr + 5 = baseAddr + 1 + 1 + 1 + 1 + 1 by omega] at hm5
  have hm6 := hrep.hdr6; rw [show baseAddr + 6 = baseAddr + 1 + 1 + 1 + 1 + 1 + 1 by omega] at hm6
  have hinit : ∃ x₁, ExecWithin (B := .standard) w (ram[
      rZero ← #0; rOne ← #1; Reg.found ← rZero; Reg.ans ← rZero;
      rMode ← *Reg.base;
      rTmp ← Reg.base + rOne; rH1 ← *rTmp;
      rTmp ← rTmp + rOne; rH2 ← *rTmp;
      rTmp ← rTmp + rOne; rH3 ← *rTmp;
      rTmp ← rTmp + rOne; rH4 ← *rTmp;
      rTmp ← rTmp + rOne; rH5 ← *rTmp;
      rTmp ← rTmp + rOne; rH6 ← *rTmp ]) x x₁ 17 ∧
      x₁.mem = x.mem ∧ x₁.regs Reg.base = baseAddr ∧ x₁.regs Reg.node = u.val ∧
      x₁.regs Reg.target = t ∧ x₁.regs rZero = 0 ∧ x₁.regs rOne = 1 ∧
      x₁.regs rMode = (if cap ≤ 10 then 0 else 1) ∧
      x₁.regs rH1 = (if cap ≤ 10 then M.root.val else cap) ∧
      x₁.regs rH2 = (if cap ≤ 10 then S.parentBase baseAddr
        else uTableBase + encodeTiny cap M wt * (cap + 1) ^ 2) ∧
      x₁.regs rH3 = (if cap ≤ 10 then S.wtBase baseAddr else S.globalBase1 baseAddr) ∧
      x₁.regs rH4 = (if cap ≤ 10 then S.globalBase0 baseAddr else S.ftBase baseAddr) ∧
      x₁.regs rH5 = (if cap ≤ 10 then 0 else S.fksBase baseAddr) ∧
      x₁.regs rH6 = (if cap ≤ 10 then 0 else cap + 1) := by
    refine WP.exists_execWithin ?_
    wram_exec [hxb, hxn, hxt, hf0, hf1, hm0, hm1, hm2, hm3, hm4, hm5, hm6,
      hf_b1, hf_b2, hf_b3, hf_b4, hf_b5, hf_b6]
    exact ⟨rfl, by wram_simp [hxb], by wram_simp [hxn], by wram_simp [hxt],
      by wram_simp, by wram_simp, by wram_simp, by wram_simp, by wram_simp,
      by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
  obtain ⟨x₁, hex1, hx1m, hx1b, hx1n, hx1t, hx1z, hx1o, hx1m0, hx1h1, hx1h2, hx1h3, hx1h4,
    hx1h5, hx1h6⟩ := hinit
  unfold queryCode
  by_cases hc : cap ≤ 10
  · have hcond : (Cond.eq rMode rZero).Holds x₁ := by simp [Cond.holds_eq, hx1m0, hx1z, hc]
    simp only [hc, ↓reduceIte] at hx1h1 hx1h2 hx1h3 hx1h4
    let x₂ := (x₁.set rCur u.val).set rDone 0
    have hex2 : ExecWithin (B := .standard) w (ram[ rCur ← Reg.node; rDone ← rZero ]) x₁ x₂ 2 := by
      have hrun : ∃ y', ExecWithin (B := .standard) w (ram[ rCur ← Reg.node; rDone ← rZero ])
          x₁ y' 2 ∧ y' = x₂ := WP.exists_execWithin (by wram_exec [hx1n, hx1z]; rfl)
      obtain ⟨_, hy', rfl⟩ := hrun; exact hy'
    obtain ⟨y, hex3, hym, hyb, hyn, hyt, hyres⟩ :=
      walkLoop_spec (t := t) hc hmono S u harena (M.depth u) u x₂
      rfl (by wram_simp [x₂, hx1b]) (by wram_simp [x₂, hx1n]) (by wram_simp [x₂, hx1t])
      (by wram_simp [x₂, hx1z]) (by wram_simp [x₂, hx1o]) (by simp [x₂])
      (by wram_simp [x₂]) (by wram_simp [x₂, hx1h1]) (by wram_simp [x₂, hx1h2])
      (by wram_simp [x₂, hx1h3]) (by wram_simp [x₂, hx1h4]) (by simpa [x₂, hx1m] using hrep)
    have hd_le : M.depth u ≤ 10 := by have := M.depth_lt u; omega
    have hm0code : ExecWithin w mode0Code x₁ y (2 + (20 * (M.depth u + 1) + 4)) := hex2.seq hex3
    exact ⟨y, (hex1.seq (ExecWithin.branch_pos hcond hm0code)).mono (by omega),
      by simpa [x₂, hx1m] using hym, hyb, hyn, hyt, hyres⟩
  · have hcond : ¬(Cond.eq rMode rZero).Holds x₁ := by simp [Cond.holds_eq, hx1m0, hx1z, hc]
    simp only [hc, ↓reduceIte] at hx1h1 hx1h2 hx1h3 hx1h4 hx1h5 hx1h6
    have hft_len : (sortedDistinctWts wt).length ≤ w :=
      le_trans (sortedDistinctWts_length_le wt) (le_trans hk (hcapw hc))
    have hft_fit : ∀ v ∈ sortedDistinctWts wt, Fits w v := by
      intro v hv; obtain ⟨z, rfl⟩ := sortedDistinctWts_mem_exists wt hv; exact hwt_fit z
    have hft_arena : ArenaFits w (S.ftBase baseAddr) (wtFusionTree w wt) :=
      harena.of_le (by unfold Structure.ftBase Structure.span; rw [ite_eq_right hc]; omega)
    obtain ⟨x₂, hex2, hx2m, hx2pres, hx2res⟩ := callFT_spec hw hft_len
      (sortedDistinctWts_pairwise_lt wt) hft_fit rH4 Reg.target rF rV
      (by decide) (by decide) (by decide) hx1h4 hx1t
      (by rw [hx1m]; exact hrep.ft_rep hc) hft_arena ht
    rw [hx1m] at hx2m
    have hx2b := (hx2pres Reg.base (by decide) (by decide) (by decide)).trans hx1b
    have hx2n := (hx2pres Reg.node (by decide) (by decide) (by decide)).trans hx1n
    have hx2t := (hx2pres Reg.target (by decide) (by decide) (by decide)).trans hx1t
    have hx2z := (hx2pres rZero (by decide) (by decide) (by decide)).trans hx1z
    have hx2o := (hx2pres rOne (by decide) (by decide) (by decide)).trans hx1o
    have hx2h1 := (hx2pres rH1 (by decide) (by decide) (by decide)).trans hx1h1
    have hx2h2 := (hx2pres rH2 (by decide) (by decide) (by decide)).trans hx1h2
    have hx2h3 := (hx2pres rH3 (by decide) (by decide) (by decide)).trans hx1h3
    have hx2h5 := (hx2pres rH5 (by decide) (by decide) (by decide)).trans hx1h5
    have hx2h6 := (hx2pres rH6 (by decide) (by decide) (by decide)).trans hx1h6
    have hrank_step : ∃ x₃ tRank,
        ExecWithin w (.branch (.eq rF rZero) (ram[ rV ← rZero ])
          (callFKS rH5 rV rF rV rTmp)) x₂ x₃ 125 ∧
        x₃.mem = x.mem ∧ x₃.regs Reg.base = baseAddr ∧ x₃.regs Reg.node = u.val ∧
        x₃.regs Reg.target = t ∧ x₃.regs rOne = 1 ∧ x₃.regs rZero = 0 ∧
        x₃.regs rH1 = cap ∧ x₃.regs rH2 = uTableBase + encodeTiny cap M wt * (cap + 1) ^ 2 ∧
        x₃.regs rH3 = S.globalBase1 baseAddr ∧ x₃.regs rH6 = cap + 1 ∧
        x₃.regs rV = tRank ∧ tRank < cap + 1 ∧
        (∀ v : Fin k, weightRank wt v ≤ tRank ↔ wt v ≤ t) := by
      rcases hx2res with ⟨hf0', hnone⟩ | ⟨hf1', hw_mem, hw_le, hw_max⟩
      · have hcf : (Cond.eq rF rZero).Holds x₂ := by simp [Cond.holds_eq, hf0', hx2z]
        let x₃ := x₂.set rV 0
        have hcp : ExecWithin (B := .standard) w (ram[ rV ← rZero ]) x₂ x₃ 1 := by
          simpa [x₃, hx2z] using ExecWithin.copy (B := .standard) (w := w)
            (d := rV) (s := rZero) (x := x₂)
        refine ⟨x₃, 0, (ExecWithin.branch_pos hcf hcp).mono (by omega),
          by simpa [x₃] using hx2m, by wram_simp [x₃, hx2b], by wram_simp [x₃, hx2n],
          by wram_simp [x₃, hx2t], by wram_simp [x₃, hx2o], by wram_simp [x₃, hx2z],
          by wram_simp [x₃, hx2h1], by wram_simp [x₃, hx2h2], by wram_simp [x₃, hx2h3],
          by wram_simp [x₃, hx2h6], by simp [x₃], by omega, fun v => ?_⟩
        have hpos := weightRank_pos wt v; have hgt := hnone _ (mem_sortedDistinctWts wt v); omega
      · have hcf : ¬(Cond.eq rF rZero).Holds x₂ := by simp [Cond.holds_eq, hf1', hx2z]
        have hfks_arena : Fits w (S.fksBase baseAddr + S.wtToRank.span) :=
          harena.of_le (by unfold Structure.fksBase Structure.span; rw [ite_eq_right hc]; omega)
        obtain ⟨x₃, hex3, hx3m, hx3pres, hx3res⟩ := callFKS_spec hw (wtRankEntries_nodup wt)
          S.wtToRank rH5 rV rF rV rTmp (by decide) (by decide) (by decide)
          ⟨by decide, by decide, by decide⟩ hx2h5 rfl (ht.of_le hw_le) hfks_arena
          (by rw [hx2m]; exact hrep.fks_rep hc)
        rw [listLookup_wtRankEntries wt hw_mem] at hx3res
        set tRank := (sortedDistinctWts wt).idxOf (x₂.regs rV) + 1
        have htr_lt : tRank < cap + 1 := by
          have h1 := List.idxOf_lt_length_iff.mpr hw_mem
          have h2 := sortedDistinctWts_length_le wt; omega
        refine ⟨x₃, tRank, (ExecWithin.branch_neg hcf hex3).mono (by omega), hx3m.trans hx2m,
          by rw [hx3pres _ (by decide) (by decide) (by decide) (by decide), hx2b],
          by rw [hx3pres _ (by decide) (by decide) (by decide) (by decide), hx2n],
          by rw [hx3pres _ (by decide) (by decide) (by decide) (by decide), hx2t],
          by rw [hx3pres _ (by decide) (by decide) (by decide) (by decide), hx2o],
          by rw [hx3pres _ (by decide) (by decide) (by decide) (by decide), hx2z],
          by rw [hx3pres _ (by decide) (by decide) (by decide) (by decide), hx2h1],
          by rw [hx3pres _ (by decide) (by decide) (by decide) (by decide), hx2h2],
          by rw [hx3pres _ (by decide) (by decide) (by decide) (by decide), hx2h3],
          by rw [hx3pres _ (by decide) (by decide) (by decide) (by decide), hx2h6],
          hx3res.2.1, htr_lt, fun v => ?_⟩
        obtain ⟨z, hz⟩ := sortedDistinctWts_mem_exists wt hw_mem
        have htr_eq : tRank = weightRank wt z := by simp [tRank, weightRank, hz]
        rw [htr_eq, weightRank_le_iff]
        exact ⟨fun h => by omega,
          fun h => by rw [hz]; exact hw_max _ (mem_sortedDistinctWts wt v) h⟩
    obtain ⟨x₃, tRank, hex3, hx3m, hx3b, hx3n, hx3t, hx3o, hx3z, hx3h1, hx3h2, hx3h3, hx3h6,
      hx3v, htr_lt, hrk_iff⟩ := hrank_step
    have hua := hu_arena hc
    have hcode_lt := encodeTiny_lt hk M wt
    have hidx_lt : universalTableIdx cap (encodeTiny cap M wt) u.val tRank <
        universalTableSize cap := by
      have hrem : u.val * (cap + 1) + tRank < (cap + 1) ^ 2 := by
        rw [sq]
        have h1 : (u.val + 1) * (cap + 1) ≤ (cap + 1) * (cap + 1) :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega
      have h1 : (encodeTiny cap M wt + 1) * (cap + 1) ^ 2 ≤ numCodes cap * (cap + 1) ^ 2 :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at h1
      unfold universalTableIdx universalTableSize; omega
    have hf_mul : Fits w (u.val * (cap + 1)) :=
      hua.of_le (by unfold universalTableIdx at hidx_lt; omega)
    have hf_rem : Fits w (u.val * (cap + 1) + tRank) :=
      hua.of_le (by unfold universalTableIdx at hidx_lt; omega)
    have hf_addr : Fits w (uTableBase + encodeTiny cap M wt * (cap + 1) ^ 2 +
        (u.val * (cap + 1) + tRank)) :=
      hua.of_le (by unfold universalTableIdx at hidx_lt; omega)
    have hm_ut : x₃.mem (uTableBase + encodeTiny cap M wt * (cap + 1) ^ 2 +
        (u.val * (cap + 1) + tRank)) =
        universalTableEval cap (encodeTiny cap M wt) u.val tRank := by
      have heq : uTableBase + encodeTiny cap M wt * (cap + 1) ^ 2 + (u.val * (cap + 1) + tRank) =
          uTableBase + universalTableIdx cap (encodeTiny cap M wt) u.val tRank := by
        unfold universalTableIdx; omega
      rw [heq, hx3m, (hurep hc) _ hidx_lt, universalTableAt_idx (by omega) htr_lt]
    have heval := universalTableEval_encodeTiny hk M wt hmono u hrk_iff
    cases hwa : M.weightedAncestor wt u t with
    | none =>
      rw [hwa] at heval
      rw [heval] at hm_ut
      have hfin : ∃ y, ExecWithin (B := .standard) w (ram[
          rTmp ← Reg.node * rH6; rTmp ← rTmp + rV; rTmp ← rH2 + rTmp; rCur ← *rTmp;
          if rCur = rH1 then [ Reg.found ← rZero ]
          else [ rTmp ← rH3 + rCur; Reg.ans ← *rTmp; Reg.found ← rOne ] ]) x₃ y 12 ∧
          y.mem = x.mem ∧ y.regs Reg.base = baseAddr ∧ y.regs Reg.node = u.val ∧
          y.regs Reg.target = t ∧ y.regs Reg.found = 0 := by
        refine WP.exists_execWithin ?_
        wram_exec [hx3n, hx3h6, hf_mul, hx3v, hf_rem, hx3h2, hf_addr, hm_ut, hx3h1, hx3z]
        exact ⟨hx3m, by wram_simp [hx3b], by wram_simp [hx3n], by wram_simp [hx3t], by wram_simp⟩
      obtain ⟨y, hex4, hym, hyb, hyn, hyt, hyf⟩ := hfin
      have hm1 : ExecWithin w (mode1Code w) x₁ y (6200004 + (125 + 12)) :=
        hex2.seq (hex3.seq hex4)
      exact ⟨y, (hex1.seq (ExecWithin.branch_neg hcond hm1)).mono (by omega),
        hym, hyb, hyn, hyt, hyf⟩
    | some a =>
      rw [hwa] at heval
      rw [heval] at hm_ut
      have hne_cap : a.val ≠ cap := by omega
      have hf_ga : Fits w (S.globalBase1 baseAddr + a.val) :=
        harena.of_le (by unfold Structure.globalBase1 Structure.span; rw [ite_eq_right hc]; omega)
      have hm_ga : x₃.mem (S.globalBase1 baseAddr + a.val) = toGlobal a := by
        rw [hx3m]; exact hrep.global1_rep hc a
      have hfin : ∃ y, ExecWithin (B := .standard) w (ram[
          rTmp ← Reg.node * rH6; rTmp ← rTmp + rV; rTmp ← rH2 + rTmp; rCur ← *rTmp;
          if rCur = rH1 then [ Reg.found ← rZero ]
          else [ rTmp ← rH3 + rCur; Reg.ans ← *rTmp; Reg.found ← rOne ] ]) x₃ y 12 ∧
          y.mem = x.mem ∧ y.regs Reg.base = baseAddr ∧ y.regs Reg.node = u.val ∧
          y.regs Reg.target = t ∧ y.regs Reg.found = 1 ∧ y.regs Reg.ans = toGlobal a := by
        refine WP.exists_execWithin ?_
        wram_exec [hx3n, hx3h6, hf_mul, hx3v, hf_rem, hx3h2, hf_addr, hm_ut, hx3h1, hne_cap,
          hx3h3, hf_ga, hm_ga, hx3o]
        exact ⟨hx3m, by wram_simp [hx3b], by wram_simp [hx3n], by wram_simp [hx3t],
          by wram_simp, by wram_simp⟩
      obtain ⟨y, hex4, hym, hyb, hyn, hyt, hyf, hya⟩ := hfin
      have hm1 : ExecWithin w (mode1Code w) x₁ y (6200004 + (125 + 12)) :=
        hex2.seq (hex3.seq hex4)
      exact ⟨y, (hex1.seq (ExecWithin.branch_neg hcond hm1)).mono (by omega),
        hym, hyb, hyn, hyt, ⟨hyf, hya⟩⟩

end Papers.arxiv_2606_31030.TinyWA
