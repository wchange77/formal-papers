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

public import Papers.arxiv_2606_31030.LevelAncestorLadder
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Space Three-Level Level Ancestor Structure

This module builds the 3-level `O(N)`-space Level Ancestor structure on top of
`LevelAncestorLadder.lean` (long-path doubled ladders and macro-leaf jump pointers) and
`WeightedAncestor.lean` (Level-0/1/2 subtree-size pruning).

## Main definitions

* `Papers.arxiv_2606_31030.LevelAncestor.TinyLARep`, `tinyLAWriteMem`: Mode-0 (`cap ≤ 10`) direct
  parent walk and Mode-1 (`10 < cap`) universal-table tiny-tree level ancestor.
* `Papers.arxiv_2606_31030.LevelAncestor.Structure`: 3-level `O(N)`-space level ancestor layout.

## Main results

* `Papers.arxiv_2606_31030.LevelAncestor.Structure.span_le`: `S.span ≤ 50 * N + 40`.
* `Papers.arxiv_2606_31030.LevelAncestor.Structure.rep_writeMem`, `Structure.writeMem_fits`:
  bounded flat word-RAM realization.
-/

public section

namespace Papers.arxiv_2606_31030.LevelAncestor

open Cslib.WordRAM
open Papers.arxiv_2606_31030.DistPred
open Papers.arxiv_2606_31030.WeightedAncestor
open Finset

/-! ## Level-2 tiny-tree level ancestor (`TinyLA`) and shared universal table -/

section TinyLA

/-- Number of parent-only encodings for capacity `cap`: `2 ^ (cap * digitBits cap)`. -/
@[expose] def numLACodes (cap : ℕ) : ℕ := 2 ^ (cap * TinyWA.digitBits cap)

/-- Shared universal level-ancestor table size for capacity `cap`. -/
@[expose] def universalLATableSize (cap : ℕ) : ℕ := numLACodes cap * (cap + 1) ^ 2

theorem universalLATableSize_le (cap : ℕ) :
    universalLATableSize cap ≤ TinyWA.universalTableSize cap := by
  unfold universalLATableSize numLACodes
  exact TinyWA.pow_mul_le_universalTableSize cap

/-- Size of the shared universal LA table for a tree of `N` nodes (`0` when `thresh2 N ≤ 10`). -/
@[expose] def uTableLASize (N : ℕ) : ℕ :=
  if thresh2 N ≤ 10 then 0 else universalLATableSize (thresh2 N)

theorem uTableLASize_le {N : ℕ} (hN : 1 ≤ N) : uTableLASize N ≤ N := by
  unfold uTableLASize
  split_ifs with h
  · exact Nat.zero_le N
  · exact le_trans (universalLATableSize_le _) (by
      have := uTableSize_le hN; rwa [uTableSize_of_gt h] at this)

/-- Pure parent-walk for tiny level ancestor: walks `steps` parent hops from `cur`. -/
def tinyAncWalk (par : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, cur => cur
  | s + 1, cur => tinyAncWalk par s (par cur)

/-- Decoded parent of local vertex `i` from a packed parent-only encoding `code`. -/
def decodeLAParent (cap code i : ℕ) : ℕ :=
  (code / TinyWA.digitRadix cap ^ i) % TinyWA.digitRadix cap

/-- Pure specification of the universal LA table entry `(code, uIdx, steps)`. -/
def universalLATableEval (cap code uIdx steps : ℕ) : ℕ :=
  tinyAncWalk (decodeLAParent cap code) steps uIdx

/-- Flat index into the universal LA table. -/
@[expose] def universalLATableIdx (cap code uIdx steps : ℕ) : ℕ :=
  code * (cap + 1) ^ 2 + uIdx * (cap + 1) + steps

theorem universalLATableIdx_eq (cap code uIdx steps : ℕ) :
    universalLATableIdx cap code uIdx steps =
      code * (cap + 1) ^ 2 + (uIdx * (cap + 1) + steps) := by
  unfold universalLATableIdx; omega

theorem universalLATableIdx_lt_size {cap code uIdx steps : ℕ}
    (hc : code < numLACodes cap) (hu : uIdx < cap + 1) (hs : steps < cap + 1) :
    universalLATableIdx cap code uIdx steps < universalLATableSize cap := by
  have hsq : (cap + 1) ^ 2 = (cap + 1) * (cap + 1) := sq (cap + 1)
  have hrem_lt : uIdx * (cap + 1) + steps < (cap + 1) ^ 2 := by rw [hsq]; nlinarith
  have h1 : (code + 1) * (cap + 1) ^ 2 ≤ numLACodes cap * (cap + 1) ^ 2 :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, one_mul] at h1
  unfold universalLATableIdx universalLATableSize; omega

/-- Entry at flat offset `idx` of the universal LA table. -/
def universalLATableAt (cap idx : ℕ) : ℕ :=
  let stride := (cap + 1) ^ 2
  let code := idx / stride
  let rem := idx % stride
  universalLATableEval cap code (rem / (cap + 1)) (rem % (cap + 1))

theorem universalLATableAt_idx {cap code uIdx steps : ℕ}
    (hu : uIdx < cap + 1) (hs : steps < cap + 1) :
    universalLATableAt cap (universalLATableIdx cap code uIdx steps) =
      universalLATableEval cap code uIdx steps := by
  unfold universalLATableAt universalLATableIdx
  dsimp only
  have hpos : 0 < cap + 1 := Nat.succ_pos cap
  have hsq : (cap + 1) ^ 2 = (cap + 1) * (cap + 1) := sq (cap + 1)
  have hrem_lt : uIdx * (cap + 1) + steps < (cap + 1) ^ 2 := by rw [hsq]; nlinarith
  have hdiv1 : (code * (cap + 1) ^ 2 + uIdx * (cap + 1) + steps) / (cap + 1) ^ 2 = code := by
    rw [add_assoc, mul_comm code, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt hrem_lt,
      add_zero]
  have hmod1 : (code * (cap + 1) ^ 2 + uIdx * (cap + 1) + steps) % (cap + 1) ^ 2 =
      uIdx * (cap + 1) + steps := by
    rw [add_assoc, mul_comm code, Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
  have hdiv2 : (uIdx * (cap + 1) + steps) / (cap + 1) = uIdx := by
    rw [mul_comm uIdx, Nat.mul_add_div hpos, Nat.div_eq_of_lt hs, add_zero]
  have hmod2 : (uIdx * (cap + 1) + steps) % (cap + 1) = steps := by
    rw [mul_comm uIdx, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  rw [hdiv1, hmod1, hdiv2, hmod2]

theorem universalLATableAt_le (cap idx : ℕ) :
    universalLATableAt cap idx ≤ TinyWA.digitRadix cap := by
  unfold universalLATableAt universalLATableEval
  dsimp only
  have haux : ∀ s cur, cur ≤ TinyWA.digitRadix cap →
      tinyAncWalk (decodeLAParent cap (idx / (cap + 1) ^ 2)) s cur ≤ TinyWA.digitRadix cap := by
    intro s
    induction s with
    | zero => intro cur hc; exact hc
    | succ s ih =>
      intro cur _; exact ih _ (le_of_lt (Nat.mod_lt _ (TinyWA.digitRadix_pos cap)))
  have hlt : idx % (cap + 1) ^ 2 / (cap + 1) < cap + 1 := by
    refine Nat.div_lt_of_lt_mul ?_
    calc idx % (cap + 1) ^ 2 < (cap + 1) ^ 2 := Nat.mod_lt _ (by positivity)
      _ = (cap + 1) * (cap + 1) := sq (cap + 1)
  have hcap := TinyWA.cap_lt_digitRadix cap
  exact haux _ _ (by omega)

/-- Memory representation predicate for the shared universal LA table. -/
@[expose] def UniversalLARep (cap uTableBase : ℕ) (mem : ℕ → ℕ) : Prop :=
  ∀ idx < universalLATableSize cap, mem (uTableBase + idx) = universalLATableAt cap idx

theorem UniversalLARep.congr {cap uTableBase : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h : UniversalLARep cap uTableBase mem₁)
    (heq : ∀ a, uTableBase ≤ a → a < uTableBase + universalLATableSize cap → mem₂ a = mem₁ a) :
    UniversalLARep cap uTableBase mem₂ := fun idx hidx => by
  rw [heq (uTableBase + idx) (by omega) (by omega)]; exact h idx hidx

/-- Memory writer for the shared universal LA table. -/
def writeUniversalLATable (cap uTableBase : ℕ) (bg : ℕ → ℕ) (a : ℕ) : ℕ :=
  if uTableBase ≤ a ∧ a < uTableBase + universalLATableSize cap then
    universalLATableAt cap (a - uTableBase)
  else bg a

theorem writeUniversalLATable_outside (cap uTableBase : ℕ) (bg : ℕ → ℕ) {a : ℕ}
    (ha : a < uTableBase ∨ uTableBase + universalLATableSize cap ≤ a) :
    writeUniversalLATable cap uTableBase bg a = bg a := by
  unfold writeUniversalLATable; rw [ite_eq_right (by omega)]

theorem rep_writeUniversalLATable (cap uTableBase : ℕ) (bg : ℕ → ℕ) :
    UniversalLARep cap uTableBase (writeUniversalLATable cap uTableBase bg) := by
  intro idx hidx; unfold writeUniversalLATable; rw [ite_eq_left (by omega)]; congr 1; omega

theorem writeUniversalLATable_fits {w : ℕ} (cap uTableBase : ℕ) (bg : ℕ → ℕ)
    (hbg : ∀ a, Fits w (bg a)) (hrad : Fits w (TinyWA.digitRadix cap)) :
    ∀ a, Fits w (writeUniversalLATable cap uTableBase bg a) := by
  intro a; unfold writeUniversalLATable; split_ifs
  · exact hrad.of_le (universalLATableAt_le cap _)
  · exact hbg a

private theorem la_base_sum_lt {B : ℕ} :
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

private theorem la_base_sum_extract {B : ℕ} (hB : 0 < B) (L : ℕ) (d : ℕ → ℕ)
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
    rw [h1, Finset.sum_union hdisj1]; congr 1
    have h2 : Finset.Ico j L = insert j (Finset.Ico (j + 1) L) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hnot : j ∉ Finset.Ico (j + 1) L := by simp
    rw [h2, Finset.sum_insert hnot, add_mul]; congr 1
    have h3 : ∑ i ∈ Finset.Ico (j + 1) L, d i * B ^ i =
        ∑ r ∈ Finset.range (L - (j + 1)), d (j + 1 + r) * B ^ (j + 1 + r) := by
      refine Finset.sum_bij (fun i _ => i - (j + 1)) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_Ico, Finset.mem_range] at hi ⊢; omega
      · intro i₁ hi₁ i₂ hi₂ heq; simp only [Finset.mem_Ico] at hi₁ hi₂; omega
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
  have hlo : lo < B ^ j := la_base_sum_lt j d (fun i hi' => hd i (by omega))
  have hpow_pos : 0 < B ^ j := pow_pos hB j
  rw [add_comm, mul_comm (d j + B * hi), Nat.mul_add_div hpow_pos, Nat.div_eq_of_lt hlo, add_zero,
    Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hd j hj)]

/-- Base-`digitRadix cap` encoding of the parent array of tiny tree `M`. -/
def encodeTinyLA (cap : ℕ) {k : ℕ} (M : RootedTree k) : ℕ :=
  ∑ i ∈ Finset.range cap,
    (if h : i < k then (M.parent ⟨i, h⟩).val else 0) * TinyWA.digitRadix cap ^ i

theorem encodeTinyLA_lt {cap k : ℕ} (hk : k ≤ cap) (M : RootedTree k) :
    encodeTinyLA cap M < numLACodes cap := by
  unfold encodeTinyLA numLACodes
  rw [← TinyWA.digitRadix_pow_eq cap]
  refine la_base_sum_lt cap _ fun i _ => ?_
  have hlt := TinyWA.cap_lt_digitRadix cap
  split_ifs with h
  · exact lt_trans (M.parent ⟨i, h⟩).isLt (by omega)
  · exact TinyWA.digitRadix_pos cap

theorem decodeLAParent_encodeTinyLA {cap k : ℕ} (hk : k ≤ cap) (M : RootedTree k) (u : Fin k) :
    decodeLAParent cap (encodeTinyLA cap M) u.val = (M.parent u).val := by
  unfold decodeLAParent encodeTinyLA
  have hB : 0 < TinyWA.digitRadix cap := TinyWA.digitRadix_pos cap
  have hlt := TinyWA.cap_lt_digitRadix cap
  have hd : ∀ i < cap,
      (if h : i < k then (M.parent ⟨i, h⟩).val else 0) < TinyWA.digitRadix cap := by
    intro i _
    split_ifs with h
    · exact lt_trans (M.parent ⟨i, h⟩).isLt (by omega)
    · exact hB
  rw [la_base_sum_extract hB cap _ hd (by omega), dite_eq_left u.isLt]

theorem universalLATableEval_encodeTinyLA {cap k : ℕ} (hk : k ≤ cap) (M : RootedTree k) :
    ∀ steps (u : Fin k),
      universalLATableEval cap (encodeTinyLA cap M) u.val steps = (M.ancestor steps u).val := by
  intro steps
  induction steps with
  | zero => intro u; simp [universalLATableEval, tinyAncWalk]
  | succ s ih =>
    intro u
    unfold universalLATableEval tinyAncWalk
    rw [decodeLAParent_encodeTinyLA hk M u, RootedTree.ancestor_succ]
    exact ih (M.parent u)

/-! ### Flat RAM layout for `TinyLA` -/

/-- Header size (8 words) for `TinyLA`. -/
@[expose] def tinyLAHeaderSize : ℕ := 8
/-- Total word span of `TinyLA` for subtree size `k` and threshold `cap`. -/
@[expose] def tinyLASpan (cap k : ℕ) : ℕ := if cap ≤ 10 then 8 + 3 * k else 8 + 2 * k
/-- Base address of the local depth array in `TinyLA`. -/
@[expose] def tinyLADepthBase (base : ℕ) : ℕ := base + 8
/-- Base address of the global node-id array in `TinyLA`. -/
@[expose] def tinyLAGlobalBase (k base : ℕ) : ℕ := base + 8 + k
/-- Base address of the parent-pointer array in `TinyLA` (small-tree mode). -/
@[expose] def tinyLAParentBase (k base : ℕ) : ℕ := base + 8 + 2 * k

/-- Flat Word-RAM representation predicate for `TinyLA` on `M`. -/
structure TinyLARep (cap : ℕ) {k : ℕ} (M : RootedTree k) (toGlobal : Fin k → ℕ)
    (uTableBase base : ℕ) (mem : ℕ → ℕ) : Prop where
  hdr_mode : mem base = if cap ≤ 10 then 0 else 1
  hdr1 : mem (base + 1) = tinyLADepthBase base
  hdr2 : mem (base + 2) = tinyLAGlobalBase k base
  hdr3 : mem (base + 3) =
    if cap ≤ 10 then tinyLAParentBase k base else uTableBase + encodeTinyLA cap M * (cap + 1) ^ 2
  hdr4 : mem (base + 4) = if cap ≤ 10 then 0 else cap + 1
  depth_rep : ∀ u : Fin k, mem (tinyLADepthBase base + u.val) = M.depth u
  global_rep : ∀ u : Fin k, mem (tinyLAGlobalBase k base + u.val) = toGlobal u
  parent_rep : cap ≤ 10 → ∀ u : Fin k, mem (tinyLAParentBase k base + u.val) = (M.parent u).val

theorem TinyLARep.congr {cap k : ℕ} {M : RootedTree k} {toGlobal : Fin k → ℕ}
    {uTableBase base : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h : TinyLARep cap M toGlobal uTableBase base mem₁)
    (heq : ∀ a, base ≤ a → a < base + tinyLASpan cap k → mem₂ a = mem₁ a) :
    TinyLARep cap M toGlobal uTableBase base mem₂ := by
  have h8 : 8 ≤ tinyLASpan cap k := by unfold tinyLASpan; split_ifs <;> omega
  refine ⟨by rw [heq base (by omega) (by omega)]; exact h.hdr_mode,
    by rw [heq (base + 1) (by omega) (by omega)]; exact h.hdr1,
    by rw [heq (base + 2) (by omega) (by omega)]; exact h.hdr2,
    by rw [heq (base + 3) (by omega) (by omega)]; exact h.hdr3,
    by rw [heq (base + 4) (by omega) (by omega)]; exact h.hdr4,
    fun u => by
      rw [heq _ (by unfold tinyLADepthBase; omega)
        (by unfold tinyLADepthBase tinyLASpan; split_ifs <;> omega)]
      exact h.depth_rep u,
    fun u => by
      rw [heq _ (by unfold tinyLAGlobalBase; omega)
        (by unfold tinyLAGlobalBase tinyLASpan; split_ifs <;> omega)]
      exact h.global_rep u,
    fun hc u => by
      rw [heq _ (by unfold tinyLAParentBase; omega)
        (by unfold tinyLAParentBase tinyLASpan; rw [ite_eq_left hc]; omega)]
      exact h.parent_rep hc u⟩

private def tinyLAHeaderWords (cap : ℕ) {k : ℕ} (M : RootedTree k)
    (uTableBase base : ℕ) : List ℕ :=
  [ if cap ≤ 10 then 0 else 1,
    tinyLADepthBase base,
    tinyLAGlobalBase k base,
    if cap ≤ 10 then tinyLAParentBase k base else uTableBase + encodeTinyLA cap M * (cap + 1) ^ 2,
    if cap ≤ 10 then 0 else cap + 1,
    0, 0, 0 ]

/-- Flat RAM serializer for `TinyLA`. -/
def tinyLAWriteMem (cap : ℕ) {k : ℕ} (M : RootedTree k) (toGlobal : Fin k → ℕ)
    (uTableBase base : ℕ) (bg : ℕ → ℕ) : ℕ → ℕ :=
  let m0 := writeRange base (tinyLAHeaderWords cap M uTableBase base) bg
  let m1 := writeRange (tinyLADepthBase base) ((List.finRange k).map M.depth) m0
  let m2 := writeRange (tinyLAGlobalBase k base) ((List.finRange k).map toGlobal) m1
  if cap ≤ 10 then
    writeRange (tinyLAParentBase k base) ((List.finRange k).map fun u => (M.parent u).val) m2
  else m2

theorem tinyLAWriteMem_outside (cap : ℕ) {k : ℕ} (M : RootedTree k) (toGlobal : Fin k → ℕ)
    (uTableBase base : ℕ) (bg : ℕ → ℕ) {a : ℕ} (ha : a < base ∨ base + tinyLASpan cap k ≤ a) :
    tinyLAWriteMem cap M toGlobal uTableBase base bg a = bg a := by
  unfold tinyLAWriteMem
  by_cases hc : cap ≤ 10
  · rw [ite_eq_left hc]
    have hsp : tinyLASpan cap k = 8 + 3 * k := by unfold tinyLASpan; rw [ite_eq_left hc]
    rw [writeRange_outside (tinyLAParentBase k base) _ _ (by simp [tinyLAParentBase]; omega),
        writeRange_outside (tinyLAGlobalBase k base) _ _ (by simp [tinyLAGlobalBase]; omega),
        writeRange_outside (tinyLADepthBase base) _ _ (by simp [tinyLADepthBase]; omega),
        writeRange_outside base _ _ (by simp [tinyLAHeaderWords]; omega)]
  · rw [ite_eq_right hc]
    have hsp : tinyLASpan cap k = 8 + 2 * k := by unfold tinyLASpan; rw [ite_eq_right hc]
    rw [writeRange_outside (tinyLAGlobalBase k base) _ _ (by simp [tinyLAGlobalBase]; omega),
        writeRange_outside (tinyLADepthBase base) _ _ (by simp [tinyLADepthBase]; omega),
        writeRange_outside base _ _ (by simp [tinyLAHeaderWords]; omega)]

theorem tinyLARep_writeMem (cap : ℕ) {k : ℕ} (M : RootedTree k) (toGlobal : Fin k → ℕ)
    (uTableBase base : ℕ) (bg : ℕ → ℕ) :
    TinyLARep cap M toGlobal uTableBase base
      (tinyLAWriteMem cap M toGlobal uTableBase base bg) := by
  unfold tinyLAWriteMem
  set m0 := writeRange base (tinyLAHeaderWords cap M uTableBase base) bg
  set m1 := writeRange (tinyLADepthBase base) ((List.finRange k).map M.depth) m0
  set m2 := writeRange (tinyLAGlobalBase k base) ((List.finRange k).map toGlobal) m1
  set m3 := if cap ≤ 10 then
      writeRange (tinyLAParentBase k base) ((List.finRange k).map fun u => (M.parent u).val) m2
    else m2
  have hm3_out : ∀ a < tinyLAParentBase k base, m3 a = m2 a := fun a ha => by
    dsimp only [m3]; split_ifs
    · exact writeRange_outside _ _ m2 (Or.inl ha)
    · rfl
  have hm2_lt : ∀ a < tinyLAGlobalBase k base, m2 a = m1 a := fun a ha =>
    writeRange_outside _ _ m1 (Or.inl ha)
  have hm1_lt : ∀ a < tinyLADepthBase base, m1 a = m0 a := fun a ha =>
    writeRange_outside _ _ m0 (Or.inl ha)
  have hhdr : ∀ j (hj : j < 8), m3 (base + j) = (tinyLAHeaderWords cap M uTableBase base)[j]'(by
      simp [tinyLAHeaderWords]; omega) := fun j hj => by
    rw [hm3_out _ (by unfold tinyLAParentBase; omega),
        hm2_lt _ (by unfold tinyLAGlobalBase; omega),
        hm1_lt _ (by unfold tinyLADepthBase; omega)]
    exact writeRange_get base _ bg (by simp [tinyLAHeaderWords]; omega)
  refine ⟨by simpa [tinyLAHeaderWords] using hhdr 0 (by omega),
    by simpa [tinyLAHeaderWords] using hhdr 1 (by omega),
    by simpa [tinyLAHeaderWords] using hhdr 2 (by omega),
    by simpa [tinyLAHeaderWords] using hhdr 3 (by omega),
    by simpa [tinyLAHeaderWords] using hhdr 4 (by omega),
    fun u => by
      rw [hm3_out _ (by unfold tinyLADepthBase tinyLAParentBase; omega),
          hm2_lt _ (by unfold tinyLADepthBase tinyLAGlobalBase; omega)]
      dsimp only [m1]
      rw [writeRange_get _ _ m0
        (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp,
    fun u => by
      rw [hm3_out _ (by unfold tinyLAGlobalBase tinyLAParentBase; omega)]
      dsimp only [m2]
      rw [writeRange_get _ _ m1
        (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp,
    fun hc u => by
      dsimp only [m3]; rw [ite_eq_left hc]
      rw [writeRange_get _ _ m2
        (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp⟩

theorem tinyLAWriteMem_fits {w cap k : ℕ} (hk : k ≤ cap) (M : RootedTree k)
    (toGlobal : Fin k → ℕ) {uTableBase base : ℕ} {bg : ℕ → ℕ}
    (hbg : ∀ a, Fits w (bg a)) (hg_fit : ∀ u : Fin k, Fits w (toGlobal u))
    (harena : Fits w (base + tinyLASpan cap k))
    (hu_arena : ¬ cap ≤ 10 → Fits w (uTableBase + universalLATableSize cap)) :
    ∀ a, Fits w (tinyLAWriteMem cap M toGlobal uTableBase base bg a) := by
  have hk_fit : Fits w k := harena.of_le (by unfold tinyLASpan; split_ifs <;> omega)
  have hhdr_fit : ∀ v ∈ tinyLAHeaderWords cap M uTableBase base, Fits w v := by
    intro v hv
    simp only [tinyLAHeaderWords, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · split_ifs with hc
      · exact fits_zero w
      · exact harena.of_le (by unfold tinyLASpan; rw [ite_eq_right hc]; omega)
    · exact harena.of_le (by unfold tinyLADepthBase tinyLASpan; split_ifs <;> omega)
    · exact harena.of_le (by unfold tinyLAGlobalBase tinyLASpan; split_ifs <;> omega)
    · split_ifs with hc
      · exact harena.of_le (by unfold tinyLAParentBase tinyLASpan; rw [ite_eq_left hc]; omega)
      · have hua := hu_arena hc
        have hlt := encodeTinyLA_lt hk M
        have hmul : encodeTinyLA cap M * (cap + 1) ^ 2 ≤ universalLATableSize cap := by
          unfold universalLATableSize; exact Nat.mul_le_mul_right _ (Nat.le_of_lt hlt)
        exact hua.of_le (by omega)
    · split_ifs with hc
      · exact fits_zero w
      · have hua := hu_arena hc
        have hcap1 : cap + 1 ≤ universalLATableSize cap := by
          unfold universalLATableSize numLACodes
          have hpos : 1 ≤ 2 ^ (cap * TinyWA.digitBits cap) := Nat.one_le_two_pow
          have hsq : cap + 1 ≤ (cap + 1) ^ 2 := by rw [sq]; exact Nat.le_mul_self _
          exact le_trans hsq (Nat.le_mul_of_pos_left _ hpos)
        exact hua.of_le (by omega)
    · exact fits_zero w
    · exact fits_zero w
    · exact fits_zero w
  unfold tinyLAWriteMem
  have hm0 := writeRange_fits base (tinyLAHeaderWords cap M uTableBase base) bg hbg hhdr_fit
  have hm1 := writeRange_fits (tinyLADepthBase base) ((List.finRange k).map M.depth) _ hm0 (by
    intro v hv; rw [List.mem_map] at hv; obtain ⟨u, _, rfl⟩ := hv
    exact hk_fit.of_le (Nat.le_of_lt (M.depth_lt u)))
  have hm2 := writeRange_fits (tinyLAGlobalBase k base) ((List.finRange k).map toGlobal) _ hm1 (by
    intro v hv; rw [List.mem_map] at hv; obtain ⟨u, _, rfl⟩ := hv; exact hg_fit u)
  split_ifs
  · exact writeRange_fits (tinyLAParentBase k base)
      ((List.finRange k).map fun u => (M.parent u).val) _ hm2 (by
        intro v hv; rw [List.mem_map] at hv; obtain ⟨u, _, rfl⟩ := hv
        exact hk_fit.of_le (Nat.le_of_lt (M.parent u).isLt))
  · exact hm2

end TinyLA

/-- All fixed per-node arrays of `TinyLA` fit inside `[base, base + tinyLASpan cap k)`. -/
theorem tinyLA_array_bounds (cap k base : ℕ) :
    8 ≤ tinyLASpan cap k ∧ k ≤ tinyLASpan cap k ∧
    tinyLADepthBase base + k ≤ base + tinyLASpan cap k ∧
    tinyLAGlobalBase k base + k ≤ base + tinyLASpan cap k ∧
    (cap ≤ 10 → tinyLAParentBase k base + k ≤ base + tinyLASpan cap k) := by
  unfold tinyLASpan tinyLADepthBase tinyLAGlobalBase tinyLAParentBase
  refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega,
    by split_ifs <;> omega, fun hc => by rw [ite_eq_left hc]; omega⟩

/-! ## Three-level linear-space `LevelAncestor` layout -/

section FullLayout

variable {N : ℕ} (T : RootedTree N)

/-- Header size for the top-level `LevelAncestor` structure. -/
@[expose] def laHeaderSize : ℕ := 10

/-- Pruned-tree depth equals ambient depth in `T`. -/
theorem prunedTree_depth {s : ℕ} (hs : s < N) (i : Fin (T.macroCount s)) :
    (T.prunedTree s hs).depth i = T.depth (T.macroNode s i) := by
  generalize hd : (T.prunedTree s hs).depth i = d
  induction d generalizing i with
  | zero =>
    have hir : i = (T.prunedTree s hs).root := ((T.prunedTree s hs).depth_eq_zero_iff i).mp hd
    rw [hir, T.prunedTree_macroNode_root hs, T.depth_root]
  | succ d ih =>
    have hne : i ≠ (T.prunedTree s hs).root := fun h => by
      rw [h, (T.prunedTree s hs).depth_root] at hd; omega
    have hne_T : T.macroNode s i ≠ T.root := fun h =>
      hne (T.macroNode_inj s (h.trans (T.prunedTree_macroNode_root hs).symm))
    have hdp := (T.prunedTree s hs).depth_parent i hne
    have hih := ih ((T.prunedTree s hs).parent i) (by omega)
    rw [T.prunedTree_macroNode_parent hs i] at hih
    have hdpT := T.depth_parent (T.macroNode s i) hne_T
    omega

/-- Subtree depth equals ambient depth minus `T.depth r`. -/
theorem subTree_depth (r : Fin N) (i : Fin (T.subtreeList r).length) :
    (T.subTree r).depth i = T.depth (T.subNode r i) - T.depth r := by
  generalize hd : (T.subTree r).depth i = d
  induction d generalizing i with
  | zero =>
    have hir : i = (T.subTree r).root := ((T.subTree r).depth_eq_zero_iff i).mp hd
    rw [hir, T.subTree_subNode_root r, Nat.sub_self]
  | succ d ih =>
    have hne : i ≠ (T.subTree r).root := fun h => by
      rw [h, (T.subTree r).depth_root] at hd; omega
    have hne_T : T.subNode r i ≠ T.root := by
      intro h
      have hanc := T.subNode_isAncestor r i
      have hr0 : T.depth r = 0 := by have := hanc.1; rw [h, T.depth_root] at this; omega
      have hrr : r = T.root := (T.depth_eq_zero_iff r).mp hr0
      exact hne (T.subNode_inj r (h.trans (hrr.symm.trans (T.subTree_subNode_root r).symm)))
    have hdp := (T.subTree r).depth_parent i hne
    have hih := ih ((T.subTree r).parent i) (by omega)
    rw [T.subTree_subNode_parent r i hne] at hih
    have hdpT := T.depth_parent (T.subNode r i) hne_T
    have hanc_p := (T.subNode_isAncestor r ((T.subTree r).parent i)).1
    rw [T.subTree_subNode_parent r i hne] at hanc_p
    omega

/-- Exact level-ancestor reduction for macro vertices inside `T.prunedTree s hs`. -/
theorem levelAncestor_pruned_of_macro {s : ℕ} (hs : s < N) {u : Fin N}
    (hu : T.isMacro s u = true) {d : ℕ} (hd : d ≤ T.depth u) :
    let u' : Fin (T.macroCount s) :=
      ⟨T.macroIdx s u, T.macroIdx_lt ((T.mem_macroList_iff s u).mpr
        ((T.isMacro_eq_true_iff s u).mp hu))⟩
    d ≤ (T.prunedTree s hs).depth u' ∧
    T.macroNode s ((T.prunedTree s hs).levelAncestor u' d) = T.levelAncestor u d := by
  intro u'
  have hum : u ∈ T.macroList s :=
    (T.mem_macroList_iff s u).mpr ((T.isMacro_eq_true_iff s u).mp hu)
  have hu' : T.macroNode s u' = u := T.macroNode_macroIdx hum
  have hd_eq : (T.prunedTree s hs).depth u' = T.depth u := by
    rw [prunedTree_depth T hs, hu']
  refine ⟨by omega, ?_⟩
  set a_pr := (T.prunedTree s hs).levelAncestor u' d
  have hanc_pr := (T.prunedTree s hs).isAncestor_levelAncestor u' d
  have hda : (T.prunedTree s hs).depth a_pr = d :=
    (T.prunedTree s hs).depth_levelAncestor (by omega)
  have hanc : T.IsAncestor (T.macroNode s a_pr) u := by
    have := (T.prunedTree_isAncestor_iff hs a_pr u').mp hanc_pr
    rwa [hu'] at this
  have hda' : T.depth (T.macroNode s a_pr) = d := by rw [← prunedTree_depth T hs, hda]
  have h := T.isAncestor_eq_levelAncestor hanc
  rw [hda'] at h; exact h.symm

/-- Exact level-ancestor reduction inside `T.subTree r` when `T.depth r ≤ d ≤ T.depth u`. -/
theorem levelAncestor_subTree_of_ge {r u : Fin N} (hru : T.IsAncestor r u) {d : ℕ}
    (hge : T.depth r ≤ d) (hle : d ≤ T.depth u) :
    let u' : Fin (T.subtreeList r).length := ⟨T.subIdx r u, T.subIdx_lt hru⟩
    d - T.depth r ≤ (T.subTree r).depth u' ∧
    T.subNode r ((T.subTree r).levelAncestor u' (d - T.depth r)) = T.levelAncestor u d := by
  intro u'
  have hu' : T.subNode r u' = u := T.subNode_subIdx hru
  have hdu' : (T.subTree r).depth u' = T.depth u - T.depth r := by
    rw [subTree_depth T r, hu']
  refine ⟨by omega, ?_⟩
  set a_sub := (T.subTree r).levelAncestor u' (d - T.depth r)
  have hanc_sub := (T.subTree r).isAncestor_levelAncestor u' (d - T.depth r)
  have hda : (T.subTree r).depth a_sub = d - T.depth r :=
    (T.subTree r).depth_levelAncestor (by omega)
  have hanc_T : T.IsAncestor (T.subNode r a_sub) u := by
    have := (T.subTree_isAncestor_iff r a_sub u').mp hanc_sub
    rwa [hu'] at this
  have hr_a : T.IsAncestor r (T.subNode r a_sub) := T.subNode_isAncestor r a_sub
  have hda' : T.depth (T.subNode r a_sub) = d := by
    have h1 := subTree_depth T r a_sub
    have h2 := hr_a.1
    omega
  have h := T.isAncestor_eq_levelAncestor hanc_T
  rw [hda'] at h; exact h.symm

/-- Exact level-ancestor reduction to `parent r` when `d < T.depth r`. -/
theorem levelAncestor_eq_parent_of_lt {r u : Fin N} (hru : T.IsAncestor r u) (hne : r ≠ T.root)
    {d : ℕ} (hlt : d < T.depth r) :
    d ≤ T.depth (T.parent r) ∧ T.levelAncestor (T.parent r) d = T.levelAncestor u d := by
  have hdp := T.depth_parent r hne
  have hle_p : d ≤ T.depth (T.parent r) := by omega
  refine ⟨hle_p, ?_⟩
  have ha1 := T.isAncestor_levelAncestor (T.parent r) d
  have ha2 := T.isAncestor_trans ha1 (T.isAncestor_trans (T.isAncestor_parent r) hru)
  have hda : T.depth (T.levelAncestor (T.parent r) d) = d := T.depth_levelAncestor hle_p
  have h := T.isAncestor_eq_levelAncestor ha2
  rw [hda] at h; exact h.symm

/-! ### Offsets, linear space bound, and flat RAM serializer for `LevelAncestor` -/

section LargeLA

variable (hn : 10 < N)

/-- Base address of the per-node level-kind array (`0` = L0, `1` = L1, `2` = L2). -/
@[expose] def laKindBase (base : ℕ) : ℕ := base + laHeaderSize
/-- Base address of the per-node L0/L1 threshold-depth array. -/
@[expose] def laT1Base (N base : ℕ) : ℕ := base + laHeaderSize + N
/-- Base address of the per-node L1/L2 threshold-depth array. -/
@[expose] def laT2Base (N base : ℕ) : ℕ := base + laHeaderSize + 2 * N
/-- Base address of the per-node L0 proxy-node array. -/
@[expose] def laN0Base (N base : ℕ) : ℕ := base + laHeaderSize + 3 * N
/-- Base address of the per-node L1 substructure-pointer array. -/
@[expose] def laB1Base (N base : ℕ) : ℕ := base + laHeaderSize + 4 * N
/-- Base address of the per-node L1 local-node array. -/
@[expose] def laN1Base (N base : ℕ) : ℕ := base + laHeaderSize + 5 * N
/-- Base address of the per-node L2 substructure-pointer array. -/
@[expose] def laB2Base (N base : ℕ) : ℕ := base + laHeaderSize + 6 * N
/-- Base address of the per-node L2 local-node array. -/
@[expose] def laN2Base (N base : ℕ) : ℕ := base + laHeaderSize + 7 * N
/-- Base address of the L0 `LadderJump` macro-tree structure. -/
@[expose] def laL0Base (N base : ℕ) : ℕ := base + laHeaderSize + 8 * N
/-- Base address of the contiguous L1 `LadderJump` region. -/
@[expose] def laL1RegionBase (T : RootedTree N) (hn : 10 < N) (base : ℕ) : ℕ :=
  laL0Base N base + ljSpan (T.prunedTree (thresh1 N) (thresh1_lt hn))
/-- Starting address of the `i`-th L1 `LadderJump` substructure. -/
@[expose] def laL1Base (T : RootedTree N) (hn : 10 < N) (base : ℕ)
    (i : Fin (l1Roots T).length) : ℕ :=
  laL1RegionBase T hn base +
    ∑ j ∈ Finset.univ.filter (· < i), ljSpan (l1PrunedTree T j)
/-- Base address of the contiguous L2 `TinyLA` micro-tree region. -/
@[expose] def laL2RegionBase (T : RootedTree N) (hn : 10 < N) (base : ℕ) : ℕ :=
  laL1RegionBase T hn base + ∑ i : Fin (l1Roots T).length, ljSpan (l1PrunedTree T i)
/-- Starting address of the `i`-th L2 `TinyLA` substructure. -/
@[expose] def laL2Base (T : RootedTree N) (hn : 10 < N) (base : ℕ)
    (i : Fin (l2Roots T).length) : ℕ :=
  laL2RegionBase T hn base +
    ∑ j ∈ Finset.univ.filter (· < i), tinyLASpan (thresh2 N) (T.subtreeList (l2Root T j)).length
/-- Base address of the shared universal micro-tree lookup table. -/
@[expose] def laUTableBase (T : RootedTree N) (hn : 10 < N) (base : ℕ) : ℕ :=
  laL2RegionBase T hn base +
    ∑ i : Fin (l2Roots T).length, tinyLASpan (thresh2 N) (T.subtreeList (l2Root T i)).length

/-- Total word footprint of the 3-level `LevelAncestor` structure when `10 < N`. -/
@[expose] def laLargeSpan (T : RootedTree N) (hn : 10 < N) : ℕ :=
  laHeaderSize + 8 * N + ljSpan (T.prunedTree (thresh1 N) (thresh1_lt hn)) +
    (∑ i : Fin (l1Roots T).length, ljSpan (l1PrunedTree T i)) +
    (∑ i : Fin (l2Roots T).length, tinyLASpan (thresh2 N) (T.subtreeList (l2Root T i)).length) +
    uTableLASize N

theorem laLargeSpan_le (T : RootedTree N) (hn : 10 < N) :
    laLargeSpan T hn ≤ 46 * N + 20 := by
  have hl0 : ljSpan (T.prunedTree (thresh1 N) (thresh1_lt hn)) ≤ 9 * N + 8 := by
    have hsp := ljSpan_le (T.prunedTree (thresh1 N) (thresh1_lt hn))
    have hm0 := T.macroCount_le (thresh1 N)
    have hlog : Nat.log 2 (T.macroCount (thresh1 N)) + 1 ≤ thresh1 N + 1 := by
      have h1 : Nat.log 2 (T.macroCount (thresh1 N)) ≤ Nat.log 2 N :=
        Nat.log_mono_right (b := 2) hm0
      have h2 : thresh1 N = Nat.log 2 N + 1 := rfl
      omega
    have hnl : numLeaves (T.prunedTree (thresh1 N) (thresh1_lt hn)) ≤ N / (thresh1 N + 1) := by
      rw [numLeaves_eq_card]; exact T.card_pruned_leaves_le (thresh1_lt hn)
    have hmul : numLeaves (T.prunedTree (thresh1 N) (thresh1_lt hn)) * (thresh1 N + 1) ≤ N :=
      (Nat.le_div_iff_mul_le (by omega)).mp hnl
    have hterm : numLeaves (T.prunedTree (thresh1 N) (thresh1_lt hn)) *
        (Nat.log 2 (T.macroCount (thresh1 N)) + 1) ≤ N :=
      le_trans (Nat.mul_le_mul_left _ hlog) hmul
    omega
  have hl1 : ∑ i : Fin (l1Roots T).length, ljSpan (l1PrunedTree T i) ≤ 17 * N := by
    have hper : ∀ i : Fin (l1Roots T).length,
        ljSpan (l1PrunedTree T i) ≤ 17 * (T.subtreeList (l1Root T i)).length := by
      intro i
      set k₁ := (T.subtreeList (l1Root T i)).length
      have hk1_pos : 1 ≤ k₁ := by have := l1Root_size_gt T i; omega
      have hk1_le : k₁ ≤ thresh1 N := l1Root_size_le T i
      have hm1 := (T.subTree (l1Root T i)).macroCount_le (thresh2 N)
      have hlog : Nat.log 2 ((T.subTree (l1Root T i)).macroCount (thresh2 N)) + 1 ≤
          thresh2 N + 1 := by
        have hmono := Nat.log_mono_right (b := 2) (le_trans hm1 hk1_le)
        have hth2 : thresh2 N = Nat.log 2 (thresh1 N) + 1 := rfl
        omega
      have hnl : numLeaves (l1PrunedTree T i) ≤ k₁ / (thresh2 N + 1) := by
        rw [numLeaves_eq_card]
        exact (T.subTree (l1Root T i)).card_pruned_leaves_le (l1Root_size_gt T i)
      have hmul : numLeaves (l1PrunedTree T i) * (thresh2 N + 1) ≤ k₁ :=
        (Nat.le_div_iff_mul_le (by omega)).mp hnl
      have hterm : numLeaves (l1PrunedTree T i) *
          (Nat.log 2 ((T.subTree (l1Root T i)).macroCount (thresh2 N)) + 1) ≤ k₁ :=
        le_trans (Nat.mul_le_mul_left _ hlog) hmul
      have hsp := ljSpan_le (l1PrunedTree T i); omega
    calc ∑ i : Fin (l1Roots T).length, ljSpan (l1PrunedTree T i)
        ≤ ∑ i : Fin (l1Roots T).length, 17 * (T.subtreeList (l1Root T i)).length :=
          Finset.sum_le_sum fun i _ => hper i
      _ = 17 * ∑ i : Fin (l1Roots T).length, (T.subtreeList (l1Root T i)).length :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 17 * N := Nat.mul_le_mul_left 17 (sum_l1Roots_size_le T)
  have hl2 : ∑ i : Fin (l2Roots T).length,
      tinyLASpan (thresh2 N) (T.subtreeList (l2Root T i)).length ≤ 11 * N := by
    have hper : ∀ i : Fin (l2Roots T).length,
        tinyLASpan (thresh2 N) (T.subtreeList (l2Root T i)).length ≤
          11 * (T.subtreeList (l2Root T i)).length := by
      intro i
      have hpos : 1 ≤ (T.subtreeList (l2Root T i)).length := by
        rw [T.subtreeList_length]; exact T.subtreeSize_pos _
      unfold tinyLASpan; split_ifs <;> omega
    calc ∑ i : Fin (l2Roots T).length, tinyLASpan (thresh2 N) (T.subtreeList (l2Root T i)).length
        ≤ ∑ i : Fin (l2Roots T).length, 11 * (T.subtreeList (l2Root T i)).length :=
          Finset.sum_le_sum fun i _ => hper i
      _ = 11 * ∑ i : Fin (l2Roots T).length, (T.subtreeList (l2Root T i)).length :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 11 * N := Nat.mul_le_mul_left 11 (sum_l2Roots_size_le T)
  have hut : uTableLASize N ≤ N := uTableLASize_le (by omega)
  unfold laLargeSpan laHeaderSize; omega

theorem laL0Base_add_le (T : RootedTree N) (hn : 10 < N) (base : ℕ) :
    laL0Base N base + ljSpan (T.prunedTree (thresh1 N) (thresh1_lt hn)) ≤
      base + laLargeSpan T hn := by
  unfold laL0Base laLargeSpan; omega

theorem laL1Base_add_le (T : RootedTree N) (hn : 10 < N) (base : ℕ) (i : Fin (l1Roots T).length) :
    laL1Base T hn base i + ljSpan (l1PrunedTree T i) ≤ base + laLargeSpan T hn := by
  unfold laL1Base laL1RegionBase laL0Base laLargeSpan
  have := prefix_sum_le_total (fun j : Fin (l1Roots T).length => ljSpan (l1PrunedTree T j)) i; omega

theorem laL2Base_add_le (T : RootedTree N) (hn : 10 < N) (base : ℕ) (i : Fin (l2Roots T).length) :
    laL2Base T hn base i + tinyLASpan (thresh2 N) (T.subtreeList (l2Root T i)).length ≤
      base + laLargeSpan T hn := by
  unfold laL2Base laL2RegionBase laL1RegionBase laL0Base laLargeSpan
  have := prefix_sum_le_total (fun j : Fin (l2Roots T).length =>
    tinyLASpan (thresh2 N) (T.subtreeList (l2Root T j)).length) i; omega

theorem laUTableBase_add_le (T : RootedTree N) (hn : 10 < N) (base : ℕ) :
    laUTableBase T hn base + uTableLASize N ≤ base + laLargeSpan T hn := by
  unfold laUTableBase laL2RegionBase laL1RegionBase laL0Base laLargeSpan; omega

theorem laUTableBase_add_universal_le (T : RootedTree N) (hn : 10 < N) (base : ℕ)
    (hc : ¬ thresh2 N ≤ 10) :
    laUTableBase T hn base + universalLATableSize (thresh2 N) ≤ base + laLargeSpan T hn := by
  have := laUTableBase_add_le T hn base; unfold uTableLASize at this
  rw [ite_eq_right hc] at this; exact this

/-- All fixed per-node dispatch arrays of large `LevelAncestor` fit inside `laLargeSpan`. -/
theorem la_array_bounds (T : RootedTree N) (hn : 10 < N) (base : ℕ) :
    10 ≤ laLargeSpan T hn ∧ N ≤ laLargeSpan T hn ∧
    laKindBase base + N ≤ base + laLargeSpan T hn ∧
    laT1Base N base + N ≤ base + laLargeSpan T hn ∧
    laT2Base N base + N ≤ base + laLargeSpan T hn ∧
    laN0Base N base + N ≤ base + laLargeSpan T hn ∧
    laB1Base N base + N ≤ base + laLargeSpan T hn ∧
    laN1Base N base + N ≤ base + laLargeSpan T hn ∧
    laB2Base N base + N ≤ base + laLargeSpan T hn ∧
    laN2Base N base + N ≤ base + laLargeSpan T hn := by
  unfold laLargeSpan laKindBase laT1Base laT2Base laN0Base laB1Base laN1Base
    laB2Base laN2Base laHeaderSize
  omega

/-- Stored L1 substructure pointer for node `u` (`0` when unused). -/
@[expose] def laNodeL1Base (T : RootedTree N) (hn : 10 < N) (base : ℕ) (u : Fin N) : ℕ :=
  if T.isMacro (thresh1 N) u then 0
  else if T.isMacro (thresh2 N) u then
    if h : l1TreeIdxOf T u < (l1Roots T).length then laL1Base T hn base ⟨l1TreeIdxOf T u, h⟩ else 0
  else if T.isMacro (thresh1 N) (T.parent (T.microRoot (thresh2 N) u)) then 0
  else
    let p₂ := T.parent (T.microRoot (thresh2 N) u)
    if h : l1TreeIdxOf T p₂ < (l1Roots T).length then laL1Base T hn base ⟨l1TreeIdxOf T p₂, h⟩
    else 0

/-- Stored L2 micro-tree substructure pointer for node `u` (`0` when `u` is macro). -/
@[expose] def laNodeL2Base (T : RootedTree N) (hn : 10 < N) (base : ℕ) (u : Fin N) : ℕ :=
  if T.isMacro (thresh2 N) u then 0
  else if h : l2TreeIdxOf T u < (l2Roots T).length then laL2Base T hn base ⟨l2TreeIdxOf T u, h⟩
  else 0

theorem laNodeL1Base_case2 (T : RootedTree N) (hn : 10 < N) (base : ℕ) {u : Fin N}
    (h1f : T.isMacro (thresh1 N) u = false) (h2 : T.isMacro (thresh2 N) u = true) :
    laNodeL1Base T hn base u =
      laL1Base T hn base ⟨l1TreeIdxOf T u, l1TreeIdxOf_lt hn h1f h2⟩ := by
  have hi := l1TreeIdxOf_lt hn h1f h2
  unfold laNodeL1Base; simp [h1f, h2, hi]

theorem laNodeL1Base_case4 (T : RootedTree N) (hn : 10 < N) (base : ℕ) {u : Fin N}
    (h1f : T.isMacro (thresh1 N) u = false) (h2f : T.isMacro (thresh2 N) u = false)
    (hp2f : T.isMacro (thresh1 N) (T.parent (T.microRoot (thresh2 N) u)) = false)
    (hp2m2 : T.isMacro (thresh2 N) (T.parent (T.microRoot (thresh2 N) u)) = true) :
    laNodeL1Base T hn base u =
      laL1Base T hn base
        ⟨l1TreeIdxOf T (T.parent (T.microRoot (thresh2 N) u)), l1TreeIdxOf_lt hn hp2f hp2m2⟩ := by
  have hi := l1TreeIdxOf_lt hn hp2f hp2m2
  unfold laNodeL1Base; simp [h1f, h2f, hp2f, hi]

theorem laNodeL2Base_of_not_macro2 (T : RootedTree N) (hn : 10 < N) (base : ℕ) {u : Fin N}
    (h2f : T.isMacro (thresh2 N) u = false) :
    laNodeL2Base T hn base u =
      laL2Base T hn base ⟨l2TreeIdxOf T u, l2TreeIdxOf_lt hn h2f⟩ := by
  have hi := l2TreeIdxOf_lt hn h2f
  unfold laNodeL2Base; simp [h2f, hi]

/-- Flat Word-RAM representation predicate for large (`10 < N`) `LevelAncestor`. -/
structure LargeLARep (T : RootedTree N) (hn : 10 < N) (base : ℕ) (mem : ℕ → ℕ) : Prop where
  hdr_mode : mem base = 1
  hdr_l0 : mem (base + 1) = laL0Base N base
  hdr_kind : mem (base + 2) = laKindBase base
  hdr_t1 : mem (base + 3) = laT1Base N base
  hdr_t2 : mem (base + 4) = laT2Base N base
  hdr_n0 : mem (base + 5) = laN0Base N base
  hdr_b1 : mem (base + 6) = laB1Base N base
  hdr_n1 : mem (base + 7) = laN1Base N base
  hdr_b2 : mem (base + 8) = laB2Base N base
  hdr_n2 : mem (base + 9) = laN2Base N base
  kind_rep : ∀ u : Fin N, mem (laKindBase base + u.val) = nodeKind T u
  t1_rep : ∀ u : Fin N, mem (laT1Base N base + u.val) = nodeThresh1 T T.depth u
  t2_rep : ∀ u : Fin N, mem (laT2Base N base + u.val) = nodeThresh2 T T.depth u
  n0_rep : ∀ u : Fin N, mem (laN0Base N base + u.val) = nodeL0Idx T u
  b1_rep : ∀ u : Fin N, mem (laB1Base N base + u.val) = laNodeL1Base T hn base u
  n1_rep : ∀ u : Fin N, mem (laN1Base N base + u.val) = nodeL1Idx T u
  b2_rep : ∀ u : Fin N, mem (laB2Base N base + u.val) = laNodeL2Base T hn base u
  n2_rep : ∀ u : Fin N, mem (laN2Base N base + u.val) = nodeL2Idx T u
  l0_rep : LJRep (T.prunedTree (thresh1 N) (thresh1_lt hn))
    (fun i => (T.macroNode (thresh1 N) i).val) (laL0Base N base) mem
  l1_rep : ∀ i : Fin (l1Roots T).length,
    LJRep (l1PrunedTree T i) (l1PrunedToGlobal T i) (laL1Base T hn base i) mem
  l2_rep : ∀ i : Fin (l2Roots T).length,
    TinyLARep (thresh2 N) (l2SubTree T i) (l2SubToGlobal T i) (laUTableBase T hn base)
      (laL2Base T hn base i) mem
  ut_rep : ¬ thresh2 N ≤ 10 → UniversalLARep (thresh2 N) (laUTableBase T hn base) mem

theorem LargeLARep.congr {T : RootedTree N} {hn : 10 < N} {base : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h : LargeLARep T hn base mem₁)
    (heq : ∀ a, base ≤ a → a < base + laLargeSpan T hn → mem₂ a = mem₁ a) :
    LargeLARep T hn base mem₂ := by
  have h10 : 10 ≤ laLargeSpan T hn := by unfold laLargeSpan laHeaderSize; omega
  refine ⟨by rw [heq base (by omega) (by omega)]; exact h.hdr_mode,
    by rw [heq (base + 1) (by omega) (by omega)]; exact h.hdr_l0,
    by rw [heq (base + 2) (by omega) (by omega)]; exact h.hdr_kind,
    by rw [heq (base + 3) (by omega) (by omega)]; exact h.hdr_t1,
    by rw [heq (base + 4) (by omega) (by omega)]; exact h.hdr_t2,
    by rw [heq (base + 5) (by omega) (by omega)]; exact h.hdr_n0,
    by rw [heq (base + 6) (by omega) (by omega)]; exact h.hdr_b1,
    by rw [heq (base + 7) (by omega) (by omega)]; exact h.hdr_n1,
    by rw [heq (base + 8) (by omega) (by omega)]; exact h.hdr_b2,
    by rw [heq (base + 9) (by omega) (by omega)]; exact h.hdr_n2,
    fun u => by
      rw [heq _ (by unfold laKindBase laHeaderSize; omega)
        (by unfold laKindBase laLargeSpan laHeaderSize; omega)]
      exact h.kind_rep u,
    fun u => by
      rw [heq _ (by unfold laT1Base laHeaderSize; omega)
        (by unfold laT1Base laLargeSpan laHeaderSize; omega)]
      exact h.t1_rep u,
    fun u => by
      rw [heq _ (by unfold laT2Base laHeaderSize; omega)
        (by unfold laT2Base laLargeSpan laHeaderSize; omega)]
      exact h.t2_rep u,
    fun u => by
      rw [heq _ (by unfold laN0Base laHeaderSize; omega)
        (by unfold laN0Base laLargeSpan laHeaderSize; omega)]
      exact h.n0_rep u,
    fun u => by
      rw [heq _ (by unfold laB1Base laHeaderSize; omega)
        (by unfold laB1Base laLargeSpan laHeaderSize; omega)]
      exact h.b1_rep u,
    fun u => by
      rw [heq _ (by unfold laN1Base laHeaderSize; omega)
        (by unfold laN1Base laLargeSpan laHeaderSize; omega)]
      exact h.n1_rep u,
    fun u => by
      rw [heq _ (by unfold laB2Base laHeaderSize; omega)
        (by unfold laB2Base laLargeSpan laHeaderSize; omega)]
      exact h.b2_rep u,
    fun u => by
      rw [heq _ (by unfold laN2Base laHeaderSize; omega)
        (by unfold laN2Base laLargeSpan laHeaderSize; omega)]
      exact h.n2_rep u,
    h.l0_rep.congr fun a ha1 ha2 =>
      heq a (by unfold laL0Base at ha1; omega) (by have := laL0Base_add_le T hn base; omega),
    fun i => (h.l1_rep i).congr fun a ha1 ha2 =>
      heq a (by unfold laL1Base laL1RegionBase laL0Base at ha1; omega)
        (by have := laL1Base_add_le T hn base i; omega),
    fun i => (h.l2_rep i).congr fun a ha1 ha2 =>
      heq a (by unfold laL2Base laL2RegionBase laL1RegionBase laL0Base at ha1; omega)
        (by have := laL2Base_add_le T hn base i; omega),
    fun hc => (h.ut_rep hc).congr fun a ha1 ha2 =>
      heq a (by unfold laUTableBase laL2RegionBase laL1RegionBase laL0Base at ha1; omega)
        (by have := laUTableBase_add_le T hn base; unfold uTableLASize at this
            rw [ite_eq_right hc] at this; omega)⟩

private def laLargeHeaderWords (N base : ℕ) : List ℕ :=
  [ 1, laL0Base N base, laKindBase base, laT1Base N base, laT2Base N base, laN0Base N base,
    laB1Base N base, laN1Base N base, laB2Base N base, laN2Base N base ]

/-- Flat RAM serializer for large (`10 < N`) `LevelAncestor`. -/
def laLargeWriteMem (T : RootedTree N) (hn : 10 < N) (base : ℕ) (bg : ℕ → ℕ) : ℕ → ℕ :=
  let m0 := writeRange base (laLargeHeaderWords N base) bg
  let m1 := writeRange (laKindBase base) ((List.finRange N).map (nodeKind T)) m0
  let m2 := writeRange (laT1Base N base) ((List.finRange N).map (nodeThresh1 T T.depth)) m1
  let m3 := writeRange (laT2Base N base) ((List.finRange N).map (nodeThresh2 T T.depth)) m2
  let m4 := writeRange (laN0Base N base) ((List.finRange N).map (nodeL0Idx T)) m3
  let m5 := writeRange (laB1Base N base) ((List.finRange N).map (laNodeL1Base T hn base)) m4
  let m6 := writeRange (laN1Base N base) ((List.finRange N).map (nodeL1Idx T)) m5
  let m7 := writeRange (laB2Base N base) ((List.finRange N).map (laNodeL2Base T hn base)) m6
  let m8 := writeRange (laN2Base N base) ((List.finRange N).map (nodeL2Idx T)) m7
  let m9 := ljWriteMem (T.prunedTree (thresh1 N) (thresh1_lt hn))
    (fun i => (T.macroNode (thresh1 N) i).val) (laL0Base N base) m8
  let m10 := foldWrites (List.finRange (l1Roots T).length)
    (fun i mem => ljWriteMem (l1PrunedTree T i) (l1PrunedToGlobal T i) (laL1Base T hn base i) mem)
    m9
  let m11 := foldWrites (List.finRange (l2Roots T).length)
    (fun i mem => tinyLAWriteMem (thresh2 N) (l2SubTree T i) (l2SubToGlobal T i)
      (laUTableBase T hn base) (laL2Base T hn base i) mem) m10
  if thresh2 N ≤ 10 then m11 else writeUniversalLATable (thresh2 N) (laUTableBase T hn base) m11

theorem laLargeWriteMem_outside (T : RootedTree N) (hn : 10 < N) (base : ℕ) (bg : ℕ → ℕ)
    {a : ℕ} (ha : a < base ∨ base + laLargeSpan T hn ≤ a) :
    laLargeWriteMem T hn base bg a = bg a := by
  unfold laLargeWriteMem
  have hut_out : ∀ m, (if thresh2 N ≤ 10 then m else
      writeUniversalLATable (thresh2 N) (laUTableBase T hn base) m) a = m a := by
    intro m; split_ifs with hc
    · rfl
    · exact writeUniversalLATable_outside _ _ m (by
        have := laUTableBase_add_le T hn base; unfold uTableLASize at this
        rw [ite_eq_right hc] at this
        unfold laUTableBase laL2RegionBase laL1RegionBase laL0Base at *; omega)
  rw [hut_out]
  rw [foldWrites_outside (List.finRange (l2Roots T).length) _ (laL2Base T hn base)
    (fun i => laL2Base T hn base i + tinyLASpan (thresh2 N) (T.subtreeList (l2Root T i)).length)
    (fun i _ m _ hx => tinyLAWriteMem_outside _ _ _ _ _ m hx) _
    (fun i _ => by
      have := laL2Base_add_le T hn base i
      unfold laL2Base laL2RegionBase laL1RegionBase laL0Base at *; omega)]
  rw [foldWrites_outside (List.finRange (l1Roots T).length) _ (laL1Base T hn base)
    (fun i => laL1Base T hn base i + ljSpan (l1PrunedTree T i))
    (fun i _ m _ hx => ljWriteMem_outside _ _ _ m hx) _
    (fun i _ => by
      have := laL1Base_add_le T hn base i; unfold laL1Base laL1RegionBase laL0Base at *; omega)]
  rw [ljWriteMem_outside _ _ _ _ (by
    have := laL0Base_add_le T hn base; unfold laL0Base at *; omega)]
  rw [writeRange_outside (laN2Base N base) _ _ (by
    simp only [List.length_map, List.length_finRange]; unfold laN2Base laLargeSpan laHeaderSize at *
    omega)]
  rw [writeRange_outside (laB2Base N base) _ _ (by
    simp only [List.length_map, List.length_finRange]; unfold laB2Base laLargeSpan laHeaderSize at *
    omega)]
  rw [writeRange_outside (laN1Base N base) _ _ (by
    simp only [List.length_map, List.length_finRange]; unfold laN1Base laLargeSpan laHeaderSize at *
    omega)]
  rw [writeRange_outside (laB1Base N base) _ _ (by
    simp only [List.length_map, List.length_finRange]; unfold laB1Base laLargeSpan laHeaderSize at *
    omega)]
  rw [writeRange_outside (laN0Base N base) _ _ (by
    simp only [List.length_map, List.length_finRange]; unfold laN0Base laLargeSpan laHeaderSize at *
    omega)]
  rw [writeRange_outside (laT2Base N base) _ _ (by
    simp only [List.length_map, List.length_finRange]; unfold laT2Base laLargeSpan laHeaderSize at *
    omega)]
  rw [writeRange_outside (laT1Base N base) _ _ (by
    simp only [List.length_map, List.length_finRange]; unfold laT1Base laLargeSpan laHeaderSize at *
    omega)]
  rw [writeRange_outside (laKindBase base) _ _ (by
    simp only [List.length_map, List.length_finRange]
    unfold laKindBase laLargeSpan laHeaderSize at *; omega)]
  rw [writeRange_outside base _ _ (by
    simp only [laLargeHeaderWords, List.length_cons, List.length_nil]
    unfold laLargeSpan laHeaderSize at *; omega)]

theorem laLargeRep_writeMem (T : RootedTree N) (hn : 10 < N) (base : ℕ) (bg : ℕ → ℕ) :
    LargeLARep T hn base (laLargeWriteMem T hn base bg) := by
  unfold laLargeWriteMem
  set m0 := writeRange base (laLargeHeaderWords N base) bg
  set m1 := writeRange (laKindBase base) ((List.finRange N).map (nodeKind T)) m0
  set m2 := writeRange (laT1Base N base) ((List.finRange N).map (nodeThresh1 T T.depth)) m1
  set m3 := writeRange (laT2Base N base) ((List.finRange N).map (nodeThresh2 T T.depth)) m2
  set m4 := writeRange (laN0Base N base) ((List.finRange N).map (nodeL0Idx T)) m3
  set m5 := writeRange (laB1Base N base) ((List.finRange N).map (laNodeL1Base T hn base)) m4
  set m6 := writeRange (laN1Base N base) ((List.finRange N).map (nodeL1Idx T)) m5
  set m7 := writeRange (laB2Base N base) ((List.finRange N).map (laNodeL2Base T hn base)) m6
  set m8 := writeRange (laN2Base N base) ((List.finRange N).map (nodeL2Idx T)) m7
  set m9 := ljWriteMem (T.prunedTree (thresh1 N) (thresh1_lt hn))
    (fun i => (T.macroNode (thresh1 N) i).val) (laL0Base N base) m8
  set m10 := foldWrites (List.finRange (l1Roots T).length)
    (fun i mem => ljWriteMem (l1PrunedTree T i) (l1PrunedToGlobal T i) (laL1Base T hn base i) mem)
    m9
  set m11 := foldWrites (List.finRange (l2Roots T).length)
    (fun i mem => tinyLAWriteMem (thresh2 N) (l2SubTree T i) (l2SubToGlobal T i)
      (laUTableBase T hn base) (laL2Base T hn base i) mem) m10
  set m12 := if thresh2 N ≤ 10 then m11
    else writeUniversalLATable (thresh2 N) (laUTableBase T hn base) m11
  have hm12_out : ∀ a < laUTableBase T hn base, m12 a = m11 a := fun a ha => by
    dsimp only [m12]; split_ifs
    · rfl
    · exact writeUniversalLATable_outside _ _ _ (Or.inl ha)
  have hm11_out : ∀ a < laL2RegionBase T hn base, m11 a = m10 a := fun a ha =>
    foldWrites_outside (List.finRange (l2Roots T).length) _ (laL2Base T hn base)
      (fun i => laL2Base T hn base i + tinyLASpan (thresh2 N) (T.subtreeList (l2Root T i)).length)
      (fun i _ m _ hx => tinyLAWriteMem_outside _ _ _ _ _ m hx) m10
      (fun i _ => Or.inl (by unfold laL2Base; omega))
  have hm10_out : ∀ a < laL1RegionBase T hn base, m10 a = m9 a := fun a ha =>
    foldWrites_outside (List.finRange (l1Roots T).length) _ (laL1Base T hn base)
      (fun i => laL1Base T hn base i + ljSpan (l1PrunedTree T i))
      (fun i _ m _ hx => ljWriteMem_outside _ _ _ m hx) m9
      (fun i _ => Or.inl (by unfold laL1Base; omega))
  have hm9_out : ∀ a < laL0Base N base, m9 a = m8 a := fun a ha =>
    ljWriteMem_outside _ _ _ _ (Or.inl ha)
  have hpre : ∀ a < laL0Base N base, m12 a = m8 a := fun a ha => by
    have h1 : a < laUTableBase T hn base := by
      unfold laUTableBase laL2RegionBase laL1RegionBase; omega
    have h2 : a < laL2RegionBase T hn base := by unfold laL2RegionBase laL1RegionBase; omega
    have h3 : a < laL1RegionBase T hn base := by unfold laL1RegionBase; omega
    rw [hm12_out a h1, hm11_out a h2, hm10_out a h3, hm9_out a ha]
  have hm8_lt : ∀ a < laN2Base N base, m8 a = m7 a := fun _ ha =>
    writeRange_outside _ _ m7 (Or.inl ha)
  have hm7_lt : ∀ a < laB2Base N base, m7 a = m6 a := fun _ ha =>
    writeRange_outside _ _ m6 (Or.inl ha)
  have hm6_lt : ∀ a < laN1Base N base, m6 a = m5 a := fun _ ha =>
    writeRange_outside _ _ m5 (Or.inl ha)
  have hm5_lt : ∀ a < laB1Base N base, m5 a = m4 a := fun _ ha =>
    writeRange_outside _ _ m4 (Or.inl ha)
  have hm4_lt : ∀ a < laN0Base N base, m4 a = m3 a := fun _ ha =>
    writeRange_outside _ _ m3 (Or.inl ha)
  have hm3_lt : ∀ a < laT2Base N base, m3 a = m2 a := fun _ ha =>
    writeRange_outside _ _ m2 (Or.inl ha)
  have hm2_lt : ∀ a < laT1Base N base, m2 a = m1 a := fun _ ha =>
    writeRange_outside _ _ m1 (Or.inl ha)
  have hm1_lt : ∀ a < laKindBase base, m1 a = m0 a := fun _ ha =>
    writeRange_outside _ _ m0 (Or.inl ha)
  have hhdr : ∀ k (hk : k < 10), m12 (base + k) = (laLargeHeaderWords N base)[k]'(by
      simp [laLargeHeaderWords]; omega) := fun k hk => by
    rw [hpre _ (by unfold laL0Base laHeaderSize; omega),
        hm8_lt _ (by unfold laN2Base laHeaderSize; omega),
        hm7_lt _ (by unfold laB2Base laHeaderSize; omega),
        hm6_lt _ (by unfold laN1Base laHeaderSize; omega),
        hm5_lt _ (by unfold laB1Base laHeaderSize; omega),
        hm4_lt _ (by unfold laN0Base laHeaderSize; omega),
        hm3_lt _ (by unfold laT2Base laHeaderSize; omega),
        hm2_lt _ (by unfold laT1Base laHeaderSize; omega),
        hm1_lt _ (by unfold laKindBase laHeaderSize; omega)]
    exact writeRange_get base _ bg (by simp [laLargeHeaderWords]; omega)
  refine ⟨by simpa [laLargeHeaderWords] using hhdr 0 (by omega),
    by simpa [laLargeHeaderWords] using hhdr 1 (by omega),
    by simpa [laLargeHeaderWords] using hhdr 2 (by omega),
    by simpa [laLargeHeaderWords] using hhdr 3 (by omega),
    by simpa [laLargeHeaderWords] using hhdr 4 (by omega),
    by simpa [laLargeHeaderWords] using hhdr 5 (by omega),
    by simpa [laLargeHeaderWords] using hhdr 6 (by omega),
    by simpa [laLargeHeaderWords] using hhdr 7 (by omega),
    by simpa [laLargeHeaderWords] using hhdr 8 (by omega),
    by simpa [laLargeHeaderWords] using hhdr 9 (by omega),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    rw [hpre _ (by unfold laKindBase laL0Base laHeaderSize; omega),
        hm8_lt _ (by unfold laKindBase laN2Base laHeaderSize; omega),
        hm7_lt _ (by unfold laKindBase laB2Base laHeaderSize; omega),
        hm6_lt _ (by unfold laKindBase laN1Base laHeaderSize; omega),
        hm5_lt _ (by unfold laKindBase laB1Base laHeaderSize; omega),
        hm4_lt _ (by unfold laKindBase laN0Base laHeaderSize; omega),
        hm3_lt _ (by unfold laKindBase laT2Base laHeaderSize; omega),
        hm2_lt _ (by unfold laKindBase laT1Base laHeaderSize; omega)]
    dsimp only [m1]
    rw [writeRange_get _ _ m0
      (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
  · intro u
    rw [hpre _ (by unfold laT1Base laL0Base laHeaderSize; omega),
        hm8_lt _ (by unfold laT1Base laN2Base laHeaderSize; omega),
        hm7_lt _ (by unfold laT1Base laB2Base laHeaderSize; omega),
        hm6_lt _ (by unfold laT1Base laN1Base laHeaderSize; omega),
        hm5_lt _ (by unfold laT1Base laB1Base laHeaderSize; omega),
        hm4_lt _ (by unfold laT1Base laN0Base laHeaderSize; omega),
        hm3_lt _ (by unfold laT1Base laT2Base laHeaderSize; omega)]
    dsimp only [m2]
    rw [writeRange_get _ _ m1
      (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
  · intro u
    rw [hpre _ (by unfold laT2Base laL0Base laHeaderSize; omega),
        hm8_lt _ (by unfold laT2Base laN2Base laHeaderSize; omega),
        hm7_lt _ (by unfold laT2Base laB2Base laHeaderSize; omega),
        hm6_lt _ (by unfold laT2Base laN1Base laHeaderSize; omega),
        hm5_lt _ (by unfold laT2Base laB1Base laHeaderSize; omega),
        hm4_lt _ (by unfold laT2Base laN0Base laHeaderSize; omega)]
    dsimp only [m3]
    rw [writeRange_get _ _ m2
      (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
  · intro u
    rw [hpre _ (by unfold laN0Base laL0Base laHeaderSize; omega),
        hm8_lt _ (by unfold laN0Base laN2Base laHeaderSize; omega),
        hm7_lt _ (by unfold laN0Base laB2Base laHeaderSize; omega),
        hm6_lt _ (by unfold laN0Base laN1Base laHeaderSize; omega),
        hm5_lt _ (by unfold laN0Base laB1Base laHeaderSize; omega)]
    dsimp only [m4]
    rw [writeRange_get _ _ m3
      (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
  · intro u
    rw [hpre _ (by unfold laB1Base laL0Base laHeaderSize; omega),
        hm8_lt _ (by unfold laB1Base laN2Base laHeaderSize; omega),
        hm7_lt _ (by unfold laB1Base laB2Base laHeaderSize; omega),
        hm6_lt _ (by unfold laB1Base laN1Base laHeaderSize; omega)]
    dsimp only [m5]
    rw [writeRange_get _ _ m4
      (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
  · intro u
    rw [hpre _ (by unfold laN1Base laL0Base laHeaderSize; omega),
        hm8_lt _ (by unfold laN1Base laN2Base laHeaderSize; omega),
        hm7_lt _ (by unfold laN1Base laB2Base laHeaderSize; omega)]
    dsimp only [m6]
    rw [writeRange_get _ _ m5
      (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
  · intro u
    rw [hpre _ (by unfold laB2Base laL0Base laHeaderSize; omega),
        hm8_lt _ (by unfold laB2Base laN2Base laHeaderSize; omega)]
    dsimp only [m7]
    rw [writeRange_get _ _ m6
      (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
  · intro u
    rw [hpre _ (by unfold laN2Base laL0Base laHeaderSize; omega)]
    dsimp only [m8]
    rw [writeRange_get _ _ m7
      (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
  · refine (ljRep_writeMem _ _ (laL0Base N base) m8).congr fun a ha1 ha2 => ?_
    have h1 : a < laUTableBase T hn base := by
      unfold laUTableBase laL2RegionBase laL1RegionBase; omega
    have h2 : a < laL2RegionBase T hn base := by unfold laL2RegionBase laL1RegionBase; omega
    have h3 : a < laL1RegionBase T hn base := by unfold laL1RegionBase; omega
    rw [hm12_out a h1, hm11_out a h2, hm10_out a h3]
  · intro i
    have hdisj : ∀ j₁ j₂ : Fin (l1Roots T).length, j₁ ≠ j₂ →
        laL1Base T hn base j₁ + ljSpan (l1PrunedTree T j₁) ≤ laL1Base T hn base j₂ ∨
        laL1Base T hn base j₂ + ljSpan (l1PrunedTree T j₂) ≤ laL1Base T hn base j₁ := by
      intro j₁ j₂ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; unfold laL1Base
        have := prefix_sum_mono (fun r : Fin (l1Roots T).length => ljSpan (l1PrunedTree T r)) hlt
        omega
      · right; unfold laL1Base
        have := prefix_sum_mono (fun r : Fin (l1Roots T).length => ljSpan (l1PrunedTree T r)) hgt
        omega
    obtain ⟨m', hm'⟩ := foldWrites_exists_mem (List.finRange (l1Roots T).length)
      (fun j mem => ljWriteMem (l1PrunedTree T j) (l1PrunedToGlobal T j) (laL1Base T hn base j) mem)
      (laL1Base T hn base) (fun j => laL1Base T hn base j + ljSpan (l1PrunedTree T j))
      (List.nodup_finRange _) (fun j _ mem _ ha => ljWriteMem_outside _ _ _ mem ha)
      (fun j₁ _ j₂ _ hne => hdisj j₁ j₂ hne) m9 (List.mem_finRange i)
    have hle_l2 : laL1Base T hn base i + ljSpan (l1PrunedTree T i) ≤ laL2RegionBase T hn base := by
      unfold laL1Base laL2RegionBase
      have := prefix_sum_le_total (fun r : Fin (l1Roots T).length => ljSpan (l1PrunedTree T r)) i
      omega
    refine (ljRep_writeMem _ _ (laL1Base T hn base i) m').congr fun a ha1 ha2 => ?_
    rw [hm12_out a (by unfold laUTableBase; omega), hm11_out a (by omega)]
    exact hm' a ha1 ha2
  · intro i
    have hdisj : ∀ j₁ j₂ : Fin (l2Roots T).length, j₁ ≠ j₂ →
        laL2Base T hn base j₁ + tinyLASpan (thresh2 N) (T.subtreeList (l2Root T j₁)).length ≤
          laL2Base T hn base j₂ ∨
        laL2Base T hn base j₂ + tinyLASpan (thresh2 N) (T.subtreeList (l2Root T j₂)).length ≤
          laL2Base T hn base j₁ := by
      intro j₁ j₂ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; unfold laL2Base
        have := prefix_sum_mono (fun r : Fin (l2Roots T).length =>
          tinyLASpan (thresh2 N) (T.subtreeList (l2Root T r)).length) hlt
        omega
      · right; unfold laL2Base
        have := prefix_sum_mono (fun r : Fin (l2Roots T).length =>
          tinyLASpan (thresh2 N) (T.subtreeList (l2Root T r)).length) hgt
        omega
    obtain ⟨m', hm'⟩ := foldWrites_exists_mem (List.finRange (l2Roots T).length)
      (fun j mem => tinyLAWriteMem (thresh2 N) (l2SubTree T j) (l2SubToGlobal T j)
        (laUTableBase T hn base) (laL2Base T hn base j) mem)
      (laL2Base T hn base)
      (fun j => laL2Base T hn base j + tinyLASpan (thresh2 N) (T.subtreeList (l2Root T j)).length)
      (List.nodup_finRange _) (fun j _ mem _ ha => tinyLAWriteMem_outside _ _ _ _ _ mem ha)
      (fun j₁ _ j₂ _ hne => hdisj j₁ j₂ hne) m10 (List.mem_finRange i)
    have hle_ut : laL2Base T hn base i +
        tinyLASpan (thresh2 N) (T.subtreeList (l2Root T i)).length ≤ laUTableBase T hn base := by
      unfold laL2Base laUTableBase
      have := prefix_sum_le_total (fun r : Fin (l2Roots T).length =>
        tinyLASpan (thresh2 N) (T.subtreeList (l2Root T r)).length) i
      omega
    refine (tinyLARep_writeMem _ _ _ (laUTableBase T hn base) (laL2Base T hn base i) m').congr
      fun a ha1 ha2 => ?_
    rw [hm12_out a (by omega)]
    exact hm' a ha1 ha2
  · intro hc
    dsimp only [m12]; rw [ite_eq_right hc]
    exact rep_writeUniversalLATable (thresh2 N) (laUTableBase T hn base) m11

theorem laLargeWriteMem_fits {w : ℕ} (T : RootedTree N) (hn : 10 < N) {base : ℕ} {bg : ℕ → ℕ}
    (hbg : ∀ a, Fits w (bg a)) (harena : Fits w (base + laLargeSpan T hn)) :
    ∀ a, Fits w (laLargeWriteMem T hn base bg a) := by
  have hN_fit : Fits w N := harena.of_le (by unfold laLargeSpan laHeaderSize; omega)
  have hhdr_fit : ∀ v ∈ laLargeHeaderWords N base, Fits w v := by
    intro v hv
    simp only [laLargeHeaderWords, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact harena.of_le (by unfold laLargeSpan laHeaderSize; omega)
    · exact harena.of_le (by unfold laL0Base laLargeSpan laHeaderSize; omega)
    · exact harena.of_le (by unfold laKindBase laLargeSpan laHeaderSize; omega)
    · exact harena.of_le (by unfold laT1Base laLargeSpan laHeaderSize; omega)
    · exact harena.of_le (by unfold laT2Base laLargeSpan laHeaderSize; omega)
    · exact harena.of_le (by unfold laN0Base laLargeSpan laHeaderSize; omega)
    · exact harena.of_le (by unfold laB1Base laLargeSpan laHeaderSize; omega)
    · exact harena.of_le (by unfold laN1Base laLargeSpan laHeaderSize; omega)
    · exact harena.of_le (by unfold laB2Base laLargeSpan laHeaderSize; omega)
    · exact harena.of_le (by unfold laN2Base laLargeSpan laHeaderSize; omega)
  unfold laLargeWriteMem
  have hdb : ∀ u : Fin N, Fits w (nodeKind T u) ∧ Fits w (nodeThresh1 T T.depth u) ∧
      Fits w (nodeThresh2 T T.depth u) ∧ Fits w (nodeL0Idx T u) ∧
      Fits w (nodeL1Idx T u) ∧ Fits w (nodeL2Idx T u) := fun u => by
    have hd := dispatch_bounds (T := T) (fun v => Nat.le_of_lt (T.depth_lt v)) u
    exact ⟨hN_fit.of_le (by omega), hN_fit.of_le hd.2.1, hN_fit.of_le hd.2.2.1,
      hN_fit.of_le hd.2.2.2.1, hN_fit.of_le hd.2.2.2.2.1, hN_fit.of_le hd.2.2.2.2.2⟩
  have hmap_fit {f : Fin N → ℕ} (hf : ∀ u, Fits w (f u)) :
      ∀ v ∈ (List.finRange N).map f, Fits w v := fun v hv => by
    rcases List.mem_map.mp hv with ⟨u, _, rfl⟩; exact hf u
  have hm0 := writeRange_fits base (laLargeHeaderWords N base) bg hbg hhdr_fit
  have hm1 := writeRange_fits (laKindBase base) ((List.finRange N).map (nodeKind T)) _ hm0
    (hmap_fit fun u => (hdb u).1)
  have hm2 := writeRange_fits (laT1Base N base) ((List.finRange N).map (nodeThresh1 T T.depth))
    _ hm1 (hmap_fit fun u => (hdb u).2.1)
  have hm3 := writeRange_fits (laT2Base N base) ((List.finRange N).map (nodeThresh2 T T.depth))
    _ hm2 (hmap_fit fun u => (hdb u).2.2.1)
  have hm4 := writeRange_fits (laN0Base N base) ((List.finRange N).map (nodeL0Idx T)) _ hm3
    (hmap_fit fun u => (hdb u).2.2.2.1)
  have hm5 := writeRange_fits (laB1Base N base) ((List.finRange N).map (laNodeL1Base T hn base))
    _ hm4 (hmap_fit fun u => by
    unfold laNodeL1Base; dsimp only; split_ifs with h1 h2 h3 h4 h5
    · exact fits_zero w
    · exact harena.of_le (by have := laL1Base_add_le T hn base ⟨_, h3⟩; omega)
    · exact fits_zero w
    · exact fits_zero w
    · exact harena.of_le (by have := laL1Base_add_le T hn base ⟨_, h5⟩; omega)
    · exact fits_zero w)
  have hm6 := writeRange_fits (laN1Base N base) ((List.finRange N).map (nodeL1Idx T)) _ hm5
    (hmap_fit fun u => (hdb u).2.2.2.2.1)
  have hm7 := writeRange_fits (laB2Base N base) ((List.finRange N).map (laNodeL2Base T hn base))
    _ hm6 (hmap_fit fun u => by
    unfold laNodeL2Base; split_ifs with h1 h2
    · exact fits_zero w
    · exact harena.of_le (by have := laL2Base_add_le T hn base ⟨_, h2⟩; omega)
    · exact fits_zero w)
  have hm8 := writeRange_fits (laN2Base N base) ((List.finRange N).map (nodeL2Idx T)) _ hm7
    (hmap_fit fun u => (hdb u).2.2.2.2.2)
  have hm9 := ljWriteMem_fits (T.prunedTree (thresh1 N) (thresh1_lt hn))
    (fun i => (T.macroNode (thresh1 N) i).val) hm8
    (fun i => hN_fit.of_le (Nat.le_of_lt (T.macroNode _ i).isLt))
    (harena.of_le (laL0Base_add_le T hn base))
  have hm10 := foldWrites_fits (List.finRange (l1Roots T).length)
    (fun i mem => ljWriteMem (l1PrunedTree T i) (l1PrunedToGlobal T i) (laL1Base T hn base i) mem)
    (fun i _ mem hmem => ljWriteMem_fits (l1PrunedTree T i) (l1PrunedToGlobal T i) hmem
      (fun j => hN_fit.of_le (Nat.le_of_lt (T.subNode _ _).isLt))
      (harena.of_le (laL1Base_add_le T hn base i))) _ hm9
  have hm11 := foldWrites_fits (List.finRange (l2Roots T).length)
    (fun i mem => tinyLAWriteMem (thresh2 N) (l2SubTree T i) (l2SubToGlobal T i)
      (laUTableBase T hn base) (laL2Base T hn base i) mem)
    (fun i _ mem hmem => tinyLAWriteMem_fits (l2Root_size_le T i)
      (l2SubTree T i) (l2SubToGlobal T i) hmem
      (fun j => hN_fit.of_le (Nat.le_of_lt (T.subNode _ _).isLt))
      (harena.of_le (laL2Base_add_le T hn base i))
      (fun hc => harena.of_le (laUTableBase_add_universal_le T hn base hc))) _ hm10
  split_ifs with hc
  · exact hm11
  · have hrad : Fits w (TinyWA.digitRadix (thresh2 N)) := by
      have h1 := TinyWA.digitRadix_le (thresh2 N)
      have h2 : 2 * (thresh2 N + 1) ≤ universalLATableSize (thresh2 N) := by
        unfold universalLATableSize numLACodes
        have hpos : 1 ≤ 2 ^ (thresh2 N * TinyWA.digitBits (thresh2 N)) := Nat.one_le_two_pow
        have hsq : 2 * (thresh2 N + 1) ≤ (thresh2 N + 1) ^ 2 := by
          rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
        exact le_trans hsq (Nat.le_mul_of_pos_left _ hpos)
      have h3 := laUTableBase_add_universal_le T hn base hc
      exact harena.of_le (by omega)
    exact writeUniversalLATable_fits (thresh2 N) (laUTableBase T hn base) _ hm11 hrad

end LargeLA

/-! ### Unified `LevelAncestor` footprint, `Rep`, and serializer -/

/-- Total word footprint of the linear-space `LevelAncestor` data structure on `T`. -/
@[expose] def span (T : RootedTree N) : ℕ :=
  if hn : 10 < N then laLargeSpan T hn else laHeaderSize + tinyLASpan 10 N

theorem span_of_gt {T : RootedTree N} (hn : 10 < N) : span T = laLargeSpan T hn := by
  unfold span; rw [dite_eq_left hn]

theorem span_of_le {T : RootedTree N} (hn : ¬ 10 < N) : span T = 10 + tinyLASpan 10 N := by
  unfold span laHeaderSize; rw [dite_eq_right hn]

theorem span_le (T : RootedTree N) : span T ≤ 46 * N + 20 := by
  unfold span
  split_ifs with hn
  · exact laLargeSpan_le T hn
  · unfold laHeaderSize tinyLASpan; rw [ite_eq_left (by omega)]; omega

/-- Flat Word-RAM representation predicate for `LevelAncestor` on `T` at `base`. -/
@[expose] def Rep (T : RootedTree N) (base : ℕ) (mem : ℕ → ℕ) : Prop :=
  if hn : 10 < N then LargeLARep T hn base mem
  else mem base = 0 ∧ mem (base + 1) = base + laHeaderSize ∧
    TinyLARep 10 T (fun u => u.val) 0 (base + laHeaderSize) mem

theorem rep_of_gt_iff {T : RootedTree N} (hn : 10 < N) (base : ℕ) (mem : ℕ → ℕ) :
    Rep T base mem ↔ LargeLARep T hn base mem := by
  unfold Rep; rw [dite_eq_left hn]

theorem rep_of_le_iff {T : RootedTree N} (hn : ¬ 10 < N) (base : ℕ) (mem : ℕ → ℕ) :
    Rep T base mem ↔
      mem base = 0 ∧ mem (base + 1) = base + 10 ∧
      TinyLARep 10 T (fun u => u.val) 0 (base + 10) mem := by
  unfold Rep laHeaderSize; rw [dite_eq_right hn]

theorem Rep.congr {T : RootedTree N} {base : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h : Rep T base mem₁) (heq : ∀ a, base ≤ a → a < base + span T → mem₂ a = mem₁ a) :
    Rep T base mem₂ := by
  unfold Rep at h ⊢; unfold span at heq
  split_ifs with hn
  · rw [dite_eq_left hn] at h heq; exact h.congr heq
  · rw [dite_eq_right hn] at h heq
    obtain ⟨h0, h1, ht⟩ := h
    refine ⟨by rw [heq base (by omega) (by unfold laHeaderSize; omega)]; exact h0,
      by rw [heq (base + 1) (by omega) (by unfold laHeaderSize; omega)]; exact h1,
      ht.congr fun a ha1 ha2 => heq a (by omega) (by omega)⟩

/-- Flat RAM serializer for `LevelAncestor` on `T`. -/
def writeMem (T : RootedTree N) (base : ℕ) (bg : ℕ → ℕ) : ℕ → ℕ :=
  if hn : 10 < N then laLargeWriteMem T hn base bg
  else
    let m0 := writeRange base [0, base + laHeaderSize, 0, 0, 0, 0, 0, 0, 0, 0] bg
    tinyLAWriteMem 10 T (fun u => u.val) 0 (base + laHeaderSize) m0

theorem writeMem_outside (T : RootedTree N) (base : ℕ) (bg : ℕ → ℕ) {a : ℕ}
    (ha : a < base ∨ base + span T ≤ a) :
    writeMem T base bg a = bg a := by
  unfold writeMem; unfold span at ha
  split_ifs with hn
  · rw [dite_eq_left hn] at ha; exact laLargeWriteMem_outside T hn base bg ha
  · rw [dite_eq_right hn] at ha
    rw [tinyLAWriteMem_outside _ _ _ _ _ _ (by unfold laHeaderSize at *; omega),
        writeRange_outside base _ _ (by simp [laHeaderSize] at *; omega)]

theorem rep_writeMem (T : RootedTree N) (base : ℕ) (bg : ℕ → ℕ) :
    Rep T base (writeMem T base bg) := by
  unfold Rep writeMem
  split_ifs with hn
  · exact laLargeRep_writeMem T hn base bg
  · set m0 := writeRange base [0, base + laHeaderSize, 0, 0, 0, 0, 0, 0, 0, 0] bg
    refine ⟨?_, ?_, tinyLARep_writeMem _ _ _ 0 (base + laHeaderSize) m0⟩
    · rw [tinyLAWriteMem_outside _ _ _ _ _ _ (Or.inl (by unfold laHeaderSize; omega))]
      simpa using writeRange_get base [0, base + laHeaderSize, 0, 0, 0, 0, 0, 0, 0, 0] bg (i := 0)
        (by simp)
    · rw [tinyLAWriteMem_outside _ _ _ _ _ _ (Or.inl (by unfold laHeaderSize; omega))]
      simpa using writeRange_get base [0, base + laHeaderSize, 0, 0, 0, 0, 0, 0, 0, 0] bg (i := 1)
        (by simp)

theorem writeMem_fits {w : ℕ} (T : RootedTree N) {base : ℕ} {bg : ℕ → ℕ}
    (hbg : ∀ a, Fits w (bg a)) (harena : Fits w (base + span T)) :
    ∀ a, Fits w (writeMem T base bg a) := by
  unfold writeMem; unfold span at harena
  split_ifs with hn
  · rw [dite_eq_left hn] at harena; exact laLargeWriteMem_fits T hn hbg harena
  · rw [dite_eq_right hn] at harena
    have hhdr : ∀ v ∈ [0, base + laHeaderSize, 0, 0, 0, 0, 0, 0, 0, 0], Fits w v := by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact fits_zero w
      · exact harena.of_le (by omega)
      · exact fits_zero w
      · exact fits_zero w
      · exact fits_zero w
      · exact fits_zero w
      · exact fits_zero w
      · exact fits_zero w
      · exact fits_zero w
      · exact fits_zero w
    have hm0 := writeRange_fits base _ bg hbg hhdr
    have hN_fit : Fits w N := by
      have hsp : tinyLASpan 10 N = 8 + 3 * N := by unfold tinyLASpan; rw [ite_eq_left (by omega)]
      exact harena.of_le (by unfold laHeaderSize at *; omega)
    exact tinyLAWriteMem_fits (by omega) T (fun u => u.val) hm0
      (fun u => hN_fit.of_le (Nat.le_of_lt u.isLt)) (harena.of_le (by omega))
      (fun h => absurd (le_refl 10) h)

end FullLayout

end Papers.arxiv_2606_31030.LevelAncestor
