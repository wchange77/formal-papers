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
public import Papers.arxiv_2606_31030.TinyWA
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear-Space Three-Level Weighted Ancestor Structure (Section 5)

This module constructs the three-level linear-space distance-sensitive weighted ancestor data
structure of Section 5 (`arXiv:2606.31030`, Theorem 3):

* Level 0: heavy-path weighted ancestor (`HeavyPathWA`) on `T.prunedTree s₁`, where
  `s₁ = Nat.log 2 n + 1`, with at most `n / (s₁ + 1)` leaves and space `O(n)`.
* Level 1: heavy-path weighted ancestor (`HeavyPathWA`) on `(T.subTree r₁).prunedTree s₂` for
  each Level-1 detached subtree of size `> s₂`, where `s₂ = Nat.log 2 s₁ + 1`, with total
  space `O(n)` across all Level-1 subtrees.
* Level 2: `TinyWA` structures on all detached tiny subtrees of size `≤ s₂`, sharing a single
  universal lookup table of size `≤ n` words whenever `10 < s₂` (and using direct parent walk
  with `0` table space whenever `s₂ ≤ 10`), plus a direct Mode-0 fallback for `n ≤ 10`.

## Main definitions

* `Papers.arxiv_2606_31030.WeightedAncestor.thresh1`, `thresh2`: two-level pruning thresholds.
* `Papers.arxiv_2606_31030.WeightedAncestor.Structure`: linear-space 3-level data structure.
* `Papers.arxiv_2606_31030.WeightedAncestor.Structure.Rep`, `Structure.writeMem`: flat RAM layout.

## Main results

* `Papers.arxiv_2606_31030.WeightedAncestor.exists_structure`: unconditional existence.
* `Papers.arxiv_2606_31030.WeightedAncestor.Structure.span_le`: `S.span ≤ 1700 * n + 40`.
* `Papers.arxiv_2606_31030.WeightedAncestor.Structure.rep_writeMem`, `Structure.writeMem_fits`:
  bounded flat word-RAM realization.
-/

public section

namespace Papers.arxiv_2606_31030.WeightedAncestor

open Cslib.WordRAM
open Papers.arxiv_2606_31030.DistPred
open Finset

/-! ## Pruning thresholds and size bounds -/

/-- Level-0 pruning threshold `s₁(n) = ⌊log₂ n⌋ + 1`. -/
@[expose] def thresh1 (n : ℕ) : ℕ := Nat.log 2 n + 1

/-- Level-1 pruning threshold `s₂(n) = ⌊log₂ s₁(n)⌋ + 1`. -/
@[expose] def thresh2 (n : ℕ) : ℕ := Nat.log 2 (thresh1 n) + 1

theorem thresh1_lt {n : ℕ} (hn : 10 < n) : thresh1 n < n := by
  unfold thresh1
  by_cases h4 : Nat.log 2 n < 4
  · omega
  · have haux : ∀ k, 4 ≤ k → k + 1 < 2 ^ k := by
      intro k
      induction k with
      | zero => omega
      | succ m ih =>
        intro hm
        by_cases h4' : 4 ≤ m
        · have := ih h4'; rw [pow_succ]; omega
        · have : m = 3 := by omega
          subst this; decide
    have hpow := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    have := haux (Nat.log 2 n) (by omega)
    omega

theorem thresh2_le_thresh1 (n : ℕ) : thresh2 n ≤ thresh1 n := by
  unfold thresh2 thresh1
  have : Nat.log 2 (Nat.log 2 n + 1) < Nat.log 2 n + 1 := Nat.log_lt_self 2 (by omega)
  omega

theorem thresh2_lt {n : ℕ} (hn : 10 < n) : thresh2 n < n :=
  lt_of_le_of_lt (thresh2_le_thresh1 n) (thresh1_lt hn)

theorem thresh1_le_w_of_fits {w n : ℕ} (hn : 1 ≤ n) (hf : Fits w n) : thresh1 n ≤ w := by
  unfold thresh1
  have hlt : Nat.log 2 n < w := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr hf
  omega

theorem thresh2_le_w_of_fits {w n : ℕ} (hn : 1 ≤ n) (hf : Fits w n) : thresh2 n ≤ w :=
  le_trans (thresh2_le_thresh1 n) (thresh1_le_w_of_fits hn hf)

/-- Size of the shared Level-2 universal lookup table (`0` when `thresh2 n ≤ 10`). -/
@[expose] def uTableSize (n : ℕ) : ℕ :=
  if thresh2 n ≤ 10 then 0 else TinyWA.universalTableSize (thresh2 n)

theorem uTableSize_of_gt {n : ℕ} (hc : ¬ thresh2 n ≤ 10) :
    uTableSize n = TinyWA.universalTableSize (thresh2 n) := by
  unfold uTableSize; rw [ite_eq_right hc]

theorem uTableSize_le {n : ℕ} (hn : 1 ≤ n) : uTableSize n ≤ n := by
  unfold uTableSize
  split_ifs with h
  · exact Nat.zero_le n
  · have hs₂ : 10 ≤ Nat.log 2 (Nat.log 2 n + 1) + 1 := by unfold thresh2 thresh1 at h; omega
    have hbound := RootedTree.tinyTableSize_le hn hs₂
    dsimp only at hbound
    rw [TinyWA.universalTableSize_eq_formula]
    simpa [thresh2, thresh1] using hbound

/-! ## Micro-root decomposition and exact weighted-ancestor reductions -/

section TreeReductions

variable {n : ℕ} (T : RootedTree n) (wt : Fin n → ℕ)

/-- All micro roots of `T` under threshold `s`: vertices `r` with `subtreeSize r ≤ s` whose parent
has `subtreeSize > s`. -/
def microRoots (s : ℕ) : List (Fin n) :=
  (List.finRange n).filter (fun r => !T.isMacro s r && T.isMacro s (T.parent r))

theorem microRoots_nodup (s : ℕ) : (microRoots T s).Nodup :=
  (List.nodup_finRange n).filter _

theorem mem_microRoots_iff (s : ℕ) (r : Fin n) :
    r ∈ microRoots T s ↔ T.isMacro s r = false ∧ T.isMacro s (T.parent r) = true := by
  simp [microRoots]

theorem microRoot_mem_microRoots {s : ℕ} (hs : s < n) {u : Fin n} (hmic : T.isMacro s u = false) :
    T.microRoot s u ∈ microRoots T s := by
  rw [mem_microRoots_iff]
  have hsp := T.microRoot_spec hs hmic
  exact ⟨hsp.2.1, hsp.2.2⟩

theorem microRoots_subtree_disjoint {s : ℕ} {r₁ r₂ : Fin n}
    (hr₁ : r₁ ∈ microRoots T s) (hr₂ : r₂ ∈ microRoots T s) (hne : r₁ ≠ r₂) :
    Disjoint (T.subtree r₁) (T.subtree r₂) := by
  rw [mem_microRoots_iff] at hr₁ hr₂
  have h1a := (T.isMacro_eq_false_iff s r₁).mp hr₁.1
  have h1b := (T.isMacro_eq_true_iff s (T.parent r₁)).mp hr₁.2
  have h2a := (T.isMacro_eq_false_iff s r₂).mp hr₂.1
  have h2b := (T.isMacro_eq_true_iff s (T.parent r₂)).mp hr₂.2
  refine T.subtree_disjoint_of_incomparable ?_ ?_
  · intro hanc
    have hp := T.isAncestor_parent_of_strict hanc hne
    have hle := T.subtreeSize_le_of_isAncestor hp; omega
  · intro hanc
    have hp := T.isAncestor_parent_of_strict hanc (Ne.symm hne)
    have hle := T.subtreeSize_le_of_isAncestor hp; omega

theorem sum_sublist_subtreeSize_le {s : ℕ} (rs : List (Fin n)) (hnd : rs.Nodup)
    (hsub : ∀ r ∈ rs, r ∈ microRoots T s) :
    ∑ i : Fin rs.length, (T.subtreeList (rs[i.val]'i.isLt)).length ≤ n := by
  have hdisj : Set.PairwiseDisjoint ((Finset.univ : Finset (Fin rs.length)) : Set (Fin rs.length))
      (fun i => T.subtree (rs[i.val]'i.isLt)) := by
    intro i _ j _ hij
    have hne : rs[i.val]'i.isLt ≠ rs[j.val]'j.isLt := fun heq =>
      hij (Fin.ext (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) heq)))
    exact microRoots_subtree_disjoint T (hsub _ (List.getElem_mem i.isLt))
      (hsub _ (List.getElem_mem j.isLt)) hne
  have hrew : ∑ i : Fin rs.length, (T.subtreeList (rs[i.val]'i.isLt)).length =
      ∑ i : Fin rs.length, (T.subtree (rs[i.val]'i.isLt)).card :=
    Finset.sum_congr rfl fun i _ => by rw [T.subtreeList_length, T.card_subtree]
  rw [hrew, ← Finset.card_biUnion hdisj]
  simpa [Fintype.card_fin] using Finset.card_le_univ (Finset.univ.biUnion
    (fun i : Fin rs.length => T.subtree (rs[i.val]'i.isLt)))

/-- Subtree sizes inside an induced subtree `T.subTree r` coincide with subtree sizes in `T`. -/
theorem subTree_subtreeSize_eq (r : Fin n) (i : Fin (T.subtreeList r).length) :
    (T.subTree r).subtreeSize i = T.subtreeSize (T.subNode r i) := by
  rw [← (T.subTree r).card_subtree i, ← T.card_subtree (T.subNode r i)]
  refine Finset.card_bij (fun j _ => T.subNode r j) ?_ ?_ ?_
  · intro j hj
    rw [(T.subTree r).mem_subtree_iff] at hj
    rw [T.mem_subtree_iff]
    exact (T.subTree_isAncestor_iff r i j).mp hj
  · intro j₁ _ j₂ _ heq; exact T.subNode_inj r heq
  · intro v hv
    rw [T.mem_subtree_iff] at hv
    have hrv : T.IsAncestor r v := T.isAncestor_trans (T.subNode_isAncestor r i) hv
    refine ⟨⟨T.subIdx r v, T.subIdx_lt hrv⟩, ?_, T.subNode_subIdx hrv⟩
    rw [(T.subTree r).mem_subtree_iff, T.subTree_isAncestor_iff, T.subNode_subIdx hrv]
    exact hv

theorem subTree_isMacro_eq (s : ℕ) (r : Fin n) (i : Fin (T.subtreeList r).length) :
    (T.subTree r).isMacro s i = T.isMacro s (T.subNode r i) := by
  apply Bool.eq_iff_iff.mpr
  rw [(T.subTree r).isMacro_eq_true_iff, T.isMacro_eq_true_iff, subTree_subtreeSize_eq]

theorem prunedTree_weaklyIncreasing (hw : T.WeaklyIncreasing wt) {s : ℕ} (hs : s < n) :
    (T.prunedTree s hs).WeaklyIncreasing (fun i => wt (T.macroNode s i)) := by
  intro i hi; dsimp only
  rw [T.prunedTree_macroNode_parent hs i]
  have hne : T.macroNode s i ≠ T.root := fun hr =>
    hi (T.macroNode_inj s (hr.trans (T.prunedTree_macroNode_root hs).symm))
  exact hw _ hne

theorem subTree_weaklyIncreasing (hw : T.WeaklyIncreasing wt) (r : Fin n) :
    (T.subTree r).WeaklyIncreasing (fun i => wt (T.subNode r i)) := by
  intro i hi; dsimp only
  rw [T.subTree_subNode_parent r i hi]
  have hne : T.subNode r i ≠ T.root := by
    intro hr
    have hanc := T.subNode_isAncestor r i
    have hd := hanc.1; rw [hr, T.depth_root] at hd
    have hrr : r = T.root := (T.depth_eq_zero_iff r).mp (by omega)
    exact hi (T.subNode_inj r (hr.trans (hrr.symm.trans (T.subTree_subNode_root r).symm)))
  exact hw _ hne

/-- Weighted ancestor on a macro node in `T.prunedTree s hs` maps to the exact weighted ancestor
in `T`. -/
theorem weightedAncestor_pruned_of_macro (hw : T.WeaklyIncreasing wt) {s : ℕ} (hs : s < n)
    {u : Fin n} (hu : T.isMacro s u = true) (t : ℕ) :
    ((T.prunedTree s hs).weightedAncestor (fun i => wt (T.macroNode s i))
      ⟨T.macroIdx s u, T.macroIdx_lt ((T.mem_macroList_iff s u).mpr
        ((T.isMacro_eq_true_iff s u).mp hu))⟩ t).map (T.macroNode s) =
      T.weightedAncestor wt u t := by
  have hum : u ∈ T.macroList s := (T.mem_macroList_iff s u).mpr ((T.isMacro_eq_true_iff s u).mp hu)
  let u' : Fin (T.macroCount s) := ⟨T.macroIdx s u, T.macroIdx_lt hum⟩
  have hu' : T.macroNode s u' = u := T.macroNode_macroIdx hum
  have hwp := prunedTree_weaklyIncreasing T wt hw hs
  cases hp : (T.prunedTree s hs).weightedAncestor (fun i => wt (T.macroNode s i)) u' t with
  | none =>
    have hlt := ((T.prunedTree s hs).weightedAncestor_eq_none_iff hwp).mp hp
    rw [T.prunedTree_macroNode_root hs] at hlt
    rw [(T.weightedAncestor_eq_none_iff hw).mpr hlt]; rfl
  | some a =>
    have hwa_p := ((T.prunedTree s hs).weightedAncestor_eq_some_iff hwp).mp hp
    have hanc : T.IsAncestor (T.macroNode s a) u := by
      rw [← hu']; exact (T.prunedTree_isAncestor_iff hs a u').mp hwa_p.1
    have hwa : T.IsWeightedAncestor wt u t (T.macroNode s a) := by
      refine ⟨hanc, hwa_p.2.1, fun b hbu hbt => ?_⟩
      have hbm : b ∈ T.macroList s := by
        rw [T.mem_macroList_iff]
        have h1 := T.subtreeSize_le_of_isAncestor hbu
        have h2 := (T.mem_macroList_iff s u).mp hum; omega
      let b' : Fin (T.macroCount s) := ⟨T.macroIdx s b, T.macroIdx_lt hbm⟩
      have hb' : T.macroNode s b' = b := T.macroNode_macroIdx hbm
      have hbp' : (T.prunedTree s hs).IsAncestor b' u' :=
        (T.prunedTree_isAncestor_iff hs b' u').mpr (by rw [hb', hu']; exact hbu)
      have hba' := hwa_p.2.2 b' hbp' (by dsimp only; rw [hb']; exact hbt)
      rw [← hb']; exact (T.prunedTree_isAncestor_iff hs b' a).mp hba'
    rw [(T.weightedAncestor_eq_some_iff hw).mpr hwa]; rfl

/-- Weighted ancestor on an induced subtree `T.subTree r` when `wt r ≤ t` maps to the exact
weighted ancestor in `T`. -/
theorem weightedAncestor_subTree_of_ge (hw : T.WeaklyIncreasing wt) {r u : Fin n}
    (hru : T.IsAncestor r u) {t : ℕ} (hge : wt r ≤ t) :
    ((T.subTree r).weightedAncestor (fun i => wt (T.subNode r i))
      ⟨T.subIdx r u, T.subIdx_lt hru⟩ t).map (T.subNode r) =
      T.weightedAncestor wt u t := by
  let u' : Fin (T.subtreeList r).length := ⟨T.subIdx r u, T.subIdx_lt hru⟩
  have hu' : T.subNode r u' = u := T.subNode_subIdx hru
  have hws := subTree_weaklyIncreasing T wt hw r
  cases hs : (T.subTree r).weightedAncestor (fun i => wt (T.subNode r i)) u' t with
  | none =>
    have hlt := ((T.subTree r).weightedAncestor_eq_none_iff hws).mp hs
    rw [T.subTree_subNode_root r] at hlt; omega
  | some a =>
    have hwa_s := ((T.subTree r).weightedAncestor_eq_some_iff hws).mp hs
    have hanc : T.IsAncestor (T.subNode r a) u := by
      rw [← hu']; exact (T.subTree_isAncestor_iff r a u').mp hwa_s.1
    have hwa : T.IsWeightedAncestor wt u t (T.subNode r a) := by
      refine ⟨hanc, hwa_s.2.1, fun b hbu hbt => ?_⟩
      by_cases hrb : T.IsAncestor r b
      · let b' : Fin (T.subtreeList r).length := ⟨T.subIdx r b, T.subIdx_lt hrb⟩
        have hb' : T.subNode r b' = b := T.subNode_subIdx hrb
        have hbu' : (T.subTree r).IsAncestor b' u' :=
          (T.subTree_isAncestor_iff r b' u').mpr (by rw [hb', hu']; exact hbu)
        have hba' := hwa_s.2.2 b' hbu' (by dsimp only; rw [hb']; exact hbt)
        rw [← hb']; exact (T.subTree_isAncestor_iff r b' a).mp hba'
      · have hbr : T.IsAncestor b r := by
          by_cases hd : T.depth b ≤ T.depth r
          · exact (T.isAncestor_iff_depth_le_of_ancestors hbu hru).mpr hd
          · exact absurd ((T.isAncestor_iff_depth_le_of_ancestors hru hbu).mpr (by omega)) hrb
        exact T.isAncestor_trans hbr (T.subNode_isAncestor r a)
    rw [(T.weightedAncestor_eq_some_iff hw).mpr hwa]; rfl

/-- When `t < wt r` for an ancestor `r ≠ root` of `u`, the weighted ancestor of `u` equals the
weighted ancestor of `parent r`. -/
theorem weightedAncestor_eq_parent_of_lt (hw : T.WeaklyIncreasing wt) {r u : Fin n}
    (hru : T.IsAncestor r u) (hne : r ≠ T.root) {t : ℕ} (hlt : t < wt r) :
    T.weightedAncestor wt u t = T.weightedAncestor wt (T.parent r) t := by
  have hpu : T.IsAncestor (T.parent r) u := T.isAncestor_trans (T.isAncestor_parent r) hru
  cases hp : T.weightedAncestor wt (T.parent r) t with
  | none =>
    have hlt_root := (T.weightedAncestor_eq_none_iff hw).mp hp
    exact (T.weightedAncestor_eq_none_iff hw).mpr hlt_root
  | some a =>
    have hwa_p := (T.weightedAncestor_eq_some_iff hw).mp hp
    have hwa_u : T.IsWeightedAncestor wt u t a := by
      refine ⟨T.isAncestor_trans hwa_p.1 hpu, hwa_p.2.1, fun b hbu hbt => ?_⟩
      have hnot_rb : ¬ T.IsAncestor r b := fun hrb => by
        have := hw.ancestor_le hrb; omega
      have hbr : T.IsAncestor b r := by
        by_cases hd : T.depth b ≤ T.depth r
        · exact (T.isAncestor_iff_depth_le_of_ancestors hbu hru).mpr hd
        · exact absurd ((T.isAncestor_iff_depth_le_of_ancestors hru hbu).mpr (by omega)) hnot_rb
      have hbne : b ≠ r := by intro heq; subst heq; omega
      exact hwa_p.2.2 b (T.isAncestor_parent_of_strict hbr hbne) hbt
    exact (T.weightedAncestor_eq_some_iff hw).mpr hwa_u

/-! ## Level-1 and Level-2 subtree enumerations -/

/-- Level-1 micro roots whose subtree size strictly exceeds `thresh2 n` (so they are pruned again
into a Level-1 `HeavyPathWA` tree). -/
def l1Roots : List (Fin n) :=
  (microRoots T (thresh1 n)).filter (fun r => decide (thresh2 n < (T.subtreeList r).length))

theorem l1Roots_nodup : (l1Roots T).Nodup := (microRoots_nodup T _).filter _

theorem mem_l1Roots_iff (r : Fin n) :
    r ∈ l1Roots T ↔ r ∈ microRoots T (thresh1 n) ∧ thresh2 n < (T.subtreeList r).length := by
  simp [l1Roots]

/-- The `i`-th Level-1 root vertex. -/
def l1Root (i : Fin (l1Roots T).length) : Fin n := (l1Roots T)[i.val]'i.isLt

theorem l1Root_size_gt (i : Fin (l1Roots T).length) :
    thresh2 n < (T.subtreeList (l1Root T i)).length :=
  ((mem_l1Roots_iff T _).mp (List.getElem_mem i.isLt)).2

theorem l1Root_size_le (i : Fin (l1Roots T).length) :
    (T.subtreeList (l1Root T i)).length ≤ thresh1 n := by
  have hm := ((mem_microRoots_iff T _ _).mp
    ((mem_l1Roots_iff T _).mp (List.getElem_mem i.isLt)).1).1
  rw [T.subtreeList_length]
  exact (T.isMacro_eq_false_iff _ _).mp hm

/-- Level-1 pruned tree associated with `l1Root T i`. -/
@[expose] def l1PrunedTree (i : Fin (l1Roots T).length) :
    RootedTree ((T.subTree (l1Root T i)).macroCount (thresh2 n)) :=
  (T.subTree (l1Root T i)).prunedTree (thresh2 n) (l1Root_size_gt T i)

/-- Weight function on `l1PrunedTree T i`. -/
@[expose] def l1PrunedWt (i : Fin (l1Roots T).length)
    (j : Fin ((T.subTree (l1Root T i)).macroCount (thresh2 n))) : ℕ :=
  wt (T.subNode (l1Root T i) ((T.subTree (l1Root T i)).macroNode (thresh2 n) j))

/-- Global vertex id map for `l1PrunedTree T i`. -/
@[expose] def l1PrunedToGlobal (i : Fin (l1Roots T).length)
    (j : Fin ((T.subTree (l1Root T i)).macroCount (thresh2 n))) : ℕ :=
  (T.subNode (l1Root T i) ((T.subTree (l1Root T i)).macroNode (thresh2 n) j)).val

theorem l1PrunedWt_eq_wt (i : Fin (l1Roots T).length)
    (j : Fin ((T.subTree (l1Root T i)).macroCount (thresh2 n))) :
    l1PrunedWt T wt i j =
      wt (T.subNode (l1Root T i) ((T.subTree (l1Root T i)).macroNode (thresh2 n) j)) := rfl

theorem l1PrunedToGlobal_eq (i : Fin (l1Roots T).length)
    (j : Fin ((T.subTree (l1Root T i)).macroCount (thresh2 n))) :
    l1PrunedToGlobal T i j =
      (T.subNode (l1Root T i) ((T.subTree (l1Root T i)).macroNode (thresh2 n) j)).val := rfl

theorem l1PrunedTree_weaklyIncreasing (hw : T.WeaklyIncreasing wt) (i : Fin (l1Roots T).length) :
    (l1PrunedTree T i).WeaklyIncreasing (l1PrunedWt T wt i) :=
  prunedTree_weaklyIncreasing (T.subTree (l1Root T i)) (fun k => wt (T.subNode (l1Root T i) k))
    (subTree_weaklyIncreasing T wt hw (l1Root T i)) (l1Root_size_gt T i)

theorem sum_l1Roots_size_le :
    ∑ i : Fin (l1Roots T).length, (T.subtreeList (l1Root T i)).length ≤ n :=
  sum_sublist_subtreeSize_le T (l1Roots T) (l1Roots_nodup T)
    (fun r hr => ((mem_l1Roots_iff T r).mp hr).1)

/-- Level-2 tiny-tree roots: all micro roots of `T` under `thresh2 n`. -/
def l2Roots : List (Fin n) := microRoots T (thresh2 n)

theorem l2Roots_nodup : (l2Roots T).Nodup := microRoots_nodup T _

/-- The `i`-th Level-2 tiny-tree root vertex. -/
def l2Root (i : Fin (l2Roots T).length) : Fin n := (l2Roots T)[i.val]'i.isLt

theorem l2Root_size_le (i : Fin (l2Roots T).length) :
    (T.subtreeList (l2Root T i)).length ≤ thresh2 n := by
  have hm := ((mem_microRoots_iff T _ _).mp (List.getElem_mem i.isLt)).1
  rw [T.subtreeList_length]
  exact (T.isMacro_eq_false_iff _ _).mp hm

/-- Induced Level-2 tiny tree rooted at `l2Root T i`. -/
@[expose] def l2SubTree (i : Fin (l2Roots T).length) :
    RootedTree (T.subtreeList (l2Root T i)).length :=
  T.subTree (l2Root T i)

/-- Weight function on `l2SubTree T i`. -/
@[expose] def l2SubWt (i : Fin (l2Roots T).length) (j : Fin (T.subtreeList (l2Root T i)).length) :
    ℕ :=
  wt (T.subNode (l2Root T i) j)

/-- Global vertex id map for `l2SubTree T i`. -/
@[expose] def l2SubToGlobal (i : Fin (l2Roots T).length)
    (j : Fin (T.subtreeList (l2Root T i)).length) : ℕ :=
  (T.subNode (l2Root T i) j).val

theorem l2SubToGlobal_eq (i : Fin (l2Roots T).length)
    (j : Fin (T.subtreeList (l2Root T i)).length) :
    l2SubToGlobal T i j = (T.subNode (l2Root T i) j).val := rfl

theorem l2SubTree_weaklyIncreasing (hw : T.WeaklyIncreasing wt) (i : Fin (l2Roots T).length) :
    (l2SubTree T i).WeaklyIncreasing (l2SubWt T wt i) :=
  subTree_weaklyIncreasing T wt hw (l2Root T i)

theorem sum_l2Roots_size_le :
    ∑ i : Fin (l2Roots T).length, (T.subtreeList (l2Root T i)).length ≤ n :=
  sum_sublist_subtreeSize_le T (l2Roots T) (l2Roots_nodup T) (fun _ hr => hr)

end TreeReductions

/-! ## Three-level structure, linear space bound, and flat Word-RAM layout -/

/-- Three-level weighted ancestor structure when `10 < n`. -/
structure LargeStructure (w : ℕ) {n : ℕ} (T : RootedTree n) (wt : Fin n → ℕ)
    (hw_pos : 0 < w) (hn : 10 < n) where
  /-- Level-0 heavy-path weighted ancestor structure on `T.prunedTree (thresh1 n)`. -/
  l0 : HeavyPathWA.Structure w (T.prunedTree (thresh1 n) (thresh1_lt hn))
    (fun i => wt (T.macroNode (thresh1 n) i)) hw_pos
  /-- Level-1 heavy-path weighted ancestor structures on each large detached subtree. -/
  l1 : ∀ i : Fin (l1Roots T).length,
    HeavyPathWA.Structure w (l1PrunedTree T i) (l1PrunedWt T wt i) hw_pos
  /-- Level-2 tiny-tree weighted ancestor structures on each tiny subtree of size `≤ thresh2 n`. -/
  l2 : ∀ i : Fin (l2Roots T).length,
    TinyWA.Structure w (thresh2 n) (l2SubTree T i) (l2SubWt T wt i)

/-- Complete linear-space distance-sensitive weighted ancestor data structure on `(T, wt)`. -/
inductive Structure (w : ℕ) {n : ℕ} (T : RootedTree n) (wt : Fin n → ℕ) (hw_pos : 0 < w) where
  /-- Direct Mode-0 tiny-tree structure when `n ≤ 10`. -/
  | small (hn : n ≤ 10) (tiny : TinyWA.Structure w 10 T wt)
  /-- Full three-level structure when `10 < n`. -/
  | large (hn : 10 < n) (body : LargeStructure w T wt hw_pos hn)

theorem exists_structure {w n : ℕ} (hw : 4 ≤ w) (T : RootedTree n) (wt : Fin n → ℕ)
    (hmono : T.WeaklyIncreasing wt) (hfit : ∀ u : Fin n, Fits w (wt u))
    (hsize : 6 * n ≤ 2 ^ w) :
    Nonempty (Structure w T wt (by omega)) := by
  by_cases hn : n ≤ 10
  · obtain ⟨tiny⟩ := TinyWA.exists_structure (cap := 10) hw T wt hfit hsize
    exact ⟨Structure.small hn tiny⟩
  · have hn10 : 10 < n := by omega
    have hn_fit : Fits w n := by unfold Fits; omega
    have hlogw : Nat.log 2 n + 1 ≤ w := thresh1_le_w_of_fits (by omega) hn_fit
    have hm0_le : T.macroCount (thresh1 n) ≤ n := T.macroCount_le _
    obtain ⟨l0⟩ := HeavyPathWA.exists_structure hw
      (T.prunedTree (thresh1 n) (thresh1_lt hn10)) (fun i => wt (T.macroNode (thresh1 n) i))
      (prunedTree_weaklyIncreasing T wt hmono (thresh1_lt hn10))
      (fun i => hfit _) (le_trans (Nat.add_le_add_right (Nat.log_mono_right hm0_le) 1) hlogw)
      (by omega)
    have hl1_ex : ∀ i : Fin (l1Roots T).length,
        ∃ s : HeavyPathWA.Structure w (l1PrunedTree T i) (l1PrunedWt T wt i) (by omega), True := by
      intro i
      have hsz_le : (T.subtreeList (l1Root T i)).length ≤ n := by
        rw [T.subtreeList_length]; exact T.subtreeSize_le _
      have hm1_le : (T.subTree (l1Root T i)).macroCount (thresh2 n) ≤ n :=
        le_trans ((T.subTree (l1Root T i)).macroCount_le _) hsz_le
      obtain ⟨s⟩ := HeavyPathWA.exists_structure hw (l1PrunedTree T i) (l1PrunedWt T wt i)
        (l1PrunedTree_weaklyIncreasing T wt hmono i) (fun j => hfit _)
        (le_trans (Nat.add_le_add_right (Nat.log_mono_right hm1_le) 1) hlogw) (by omega)
      exact ⟨s, trivial⟩
    have hl2_ex : ∀ i : Fin (l2Roots T).length,
        ∃ s : TinyWA.Structure w (thresh2 n) (l2SubTree T i) (l2SubWt T wt i), True := by
      intro i
      have hsz_le : (T.subtreeList (l2Root T i)).length ≤ n := by
        rw [T.subtreeList_length]; exact T.subtreeSize_le _
      obtain ⟨s⟩ := TinyWA.exists_structure (cap := thresh2 n) hw (l2SubTree T i) (l2SubWt T wt i)
        (fun j => hfit _) (by omega)
      exact ⟨s, trivial⟩
    choose l1 _ using hl1_ex
    choose l2 _ using hl2_ex
    exact ⟨Structure.large hn10 ⟨l0, l1, l2⟩⟩

/-! ### Exact memory offsets and linear space bound -/

section Layout

variable {w n : ℕ} {T : RootedTree n} {wt : Fin n → ℕ} {hw_pos : 0 < w}

private theorem prefix_sum_le_total {k : ℕ} (f : Fin k → ℕ) (j : Fin k) :
    (∑ i ∈ Finset.univ.filter (· < j), f i) + f j ≤ ∑ i : Fin k, f i := by
  have hnot : j ∉ Finset.univ.filter (· < j) := by simp
  rw [Nat.add_comm, ← Finset.sum_insert hnot]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

private theorem prefix_sum_mono {k : ℕ} (f : Fin k → ℕ) {i j : Fin k} (hij : i < j) :
    (∑ r ∈ Finset.univ.filter (· < i), f r) + f i ≤ ∑ r ∈ Finset.univ.filter (· < j), f r := by
  have hnot : i ∉ Finset.univ.filter (· < i) := by simp
  rw [Nat.add_comm, ← Finset.sum_insert hnot]
  refine Finset.sum_le_sum_of_subset fun r hr => ?_
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  rcases hr with rfl | hri
  · exact hij
  · exact lt_trans hri hij

/-- Header size (in machine words) of `WeightedAncestor.Structure`. -/
@[expose] def headerSize : ℕ := 10

section LargeLayout

variable {hn : 10 < n} (B : LargeStructure w T wt hw_pos hn)

/-- Base address of the per-node level-kind array (`0` = L0, `1` = L1, `2` = L2). -/
@[expose] def LargeStructure.kindBase (_B : LargeStructure w T wt hw_pos hn) (base : ℕ) : ℕ :=
  base + headerSize
/-- Base address of the per-node L0/L1 weight-threshold array. -/
@[expose] def LargeStructure.thresh1ArrBase (_B : LargeStructure w T wt hw_pos hn) (base : ℕ) : ℕ :=
  base + headerSize + n
/-- Base address of the per-node L1/L2 weight-threshold array. -/
@[expose] def LargeStructure.thresh2ArrBase (_B : LargeStructure w T wt hw_pos hn) (base : ℕ) : ℕ :=
  base + headerSize + 2 * n
/-- Base address of the per-node L0 proxy-node array. -/
@[expose] def LargeStructure.node0ArrBase (_B : LargeStructure w T wt hw_pos hn) (base : ℕ) : ℕ :=
  base + headerSize + 3 * n
/-- Base address of the per-node L1 substructure-pointer array. -/
@[expose] def LargeStructure.base1ArrBase (_B : LargeStructure w T wt hw_pos hn) (base : ℕ) : ℕ :=
  base + headerSize + 4 * n
/-- Base address of the per-node L1 local-node array. -/
@[expose] def LargeStructure.node1ArrBase (_B : LargeStructure w T wt hw_pos hn) (base : ℕ) : ℕ :=
  base + headerSize + 5 * n
/-- Base address of the per-node L2 substructure-pointer array. -/
@[expose] def LargeStructure.base2ArrBase (_B : LargeStructure w T wt hw_pos hn) (base : ℕ) : ℕ :=
  base + headerSize + 6 * n
/-- Base address of the per-node L2 local-node array. -/
@[expose] def LargeStructure.node2ArrBase (_B : LargeStructure w T wt hw_pos hn) (base : ℕ) : ℕ :=
  base + headerSize + 7 * n
/-- Base address of the L0 `HeavyPathWA` macro-tree structure. -/
@[expose] def LargeStructure.l0Base (_B : LargeStructure w T wt hw_pos hn) (base : ℕ) : ℕ :=
  base + headerSize + 8 * n
/-- Base address of the contiguous L1 `HeavyPathWA` region. -/
@[expose] def LargeStructure.l1RegionBase (base : ℕ) : ℕ :=
  B.l0Base base + B.l0.span
/-- Starting address of the `i`-th L1 `HeavyPathWA` substructure. -/
@[expose] def LargeStructure.l1Base (base : ℕ) (i : Fin (l1Roots T).length) : ℕ :=
  B.l1RegionBase base + ∑ j ∈ Finset.univ.filter (· < i), (B.l1 j).span
/-- Base address of the contiguous L2 `TinyWA` micro-tree region. -/
@[expose] def LargeStructure.l2RegionBase (base : ℕ) : ℕ :=
  B.l1RegionBase base + ∑ i : Fin (l1Roots T).length, (B.l1 i).span
/-- Starting address of the `i`-th L2 `TinyWA` substructure. -/
@[expose] def LargeStructure.l2Base (base : ℕ) (i : Fin (l2Roots T).length) : ℕ :=
  B.l2RegionBase base + ∑ j ∈ Finset.univ.filter (· < i), (B.l2 j).span
/-- Base address of the shared universal `TinyWA` lookup table. -/
@[expose] def LargeStructure.uTableBase (base : ℕ) : ℕ :=
  B.l2RegionBase base + ∑ i : Fin (l2Roots T).length, (B.l2 i).span

/-- Total word footprint of `LargeStructure`. -/
@[expose] def LargeStructure.span : ℕ :=
  headerSize + 8 * n + B.l0.span +
    (∑ i : Fin (l1Roots T).length, (B.l1 i).span) +
    (∑ i : Fin (l2Roots T).length, (B.l2 i).span) +
    uTableSize n

/-- Linear space bound for `LargeStructure`: `B.span ≤ 1630 * n + 30`. -/
theorem LargeStructure.span_le : B.span ≤ 1630 * n + 30 := by
  have hl0 : B.l0.span ≤ 690 * n + 10 := by
    have hsp := B.l0.span_le
    have hm0_le : T.macroCount (thresh1 n) ≤ n := T.macroCount_le _
    have hlog_le : Nat.log 2 (T.macroCount (thresh1 n)) + 1 ≤ thresh1 n := by
      unfold thresh1; exact Nat.add_le_add_right (Nat.log_mono_right hm0_le) 1
    have hnp_eq := HeavyPathWA.numPaths_eq_card_leaves (T.prunedTree (thresh1 n) (thresh1_lt hn))
    have hnp_le_div : HeavyPathWA.numPaths (T.prunedTree (thresh1 n) (thresh1_lt hn)) ≤
        n / (thresh1 n + 1) := by
      rw [hnp_eq]; exact T.card_pruned_leaves_le (thresh1_lt hn)
    have hmul : HeavyPathWA.numPaths (T.prunedTree (thresh1 n) (thresh1_lt hn)) *
        (thresh1 n + 1) ≤ n :=
      (Nat.le_div_iff_mul_le (by omega)).mp hnp_le_div
    have hnp_le_n : HeavyPathWA.numPaths (T.prunedTree (thresh1 n) (thresh1_lt hn)) ≤ n :=
      le_trans (HeavyPathWA.numPaths_le _) hm0_le
    have hterm : HeavyPathWA.numPaths (T.prunedTree (thresh1 n) (thresh1_lt hn)) *
        (180 * (Nat.log 2 (T.macroCount (thresh1 n)) + 1) + 75) ≤ 255 * n := by
      have h1 : 180 * (Nat.log 2 (T.macroCount (thresh1 n)) + 1) ≤ 180 * (thresh1 n + 1) := by
        omega
      calc HeavyPathWA.numPaths _ * (180 * (Nat.log 2 (T.macroCount (thresh1 n)) + 1) + 75)
          ≤ HeavyPathWA.numPaths _ * (180 * (thresh1 n + 1) + 75) :=
            Nat.mul_le_mul_left _ (by omega)
        _ = 180 * (HeavyPathWA.numPaths _ * (thresh1 n + 1)) + 75 * HeavyPathWA.numPaths _ := by
            ring
        _ ≤ 180 * n + 75 * n := by omega
        _ = 255 * n := by ring
    omega
  have hl1 : ∑ i : Fin (l1Roots T).length, (B.l1 i).span ≤ 700 * n := by
    have hper : ∀ i : Fin (l1Roots T).length,
        (B.l1 i).span ≤ 700 * (T.subtreeList (l1Root T i)).length := by
      intro i
      set k₁ := (T.subtreeList (l1Root T i)).length
      have hk1_pos : 1 ≤ k₁ := by
        have := l1Root_size_gt T i; omega
      have hk1_le : k₁ ≤ thresh1 n := l1Root_size_le T i
      have hm1_le : (T.subTree (l1Root T i)).macroCount (thresh2 n) ≤ k₁ :=
        (T.subTree (l1Root T i)).macroCount_le _
      have hlog_le : Nat.log 2 ((T.subTree (l1Root T i)).macroCount (thresh2 n)) + 1 ≤
          thresh2 n := by
        unfold thresh2
        exact Nat.add_le_add_right (Nat.log_mono_right (le_trans hm1_le hk1_le)) 1
      have hnp_eq := HeavyPathWA.numPaths_eq_card_leaves (l1PrunedTree T i)
      have hnp_le_div : HeavyPathWA.numPaths (l1PrunedTree T i) ≤ k₁ / (thresh2 n + 1) := by
        rw [hnp_eq]; exact (T.subTree (l1Root T i)).card_pruned_leaves_le (l1Root_size_gt T i)
      have hmul : HeavyPathWA.numPaths (l1PrunedTree T i) * (thresh2 n + 1) ≤ k₁ :=
        (Nat.le_div_iff_mul_le (by omega)).mp hnp_le_div
      have hnp_le_k1 : HeavyPathWA.numPaths (l1PrunedTree T i) ≤ k₁ :=
        le_trans (HeavyPathWA.numPaths_le _) hm1_le
      have hsp := (B.l1 i).span_le
      have hterm : HeavyPathWA.numPaths (l1PrunedTree T i) *
          (180 * (Nat.log 2 ((T.subTree (l1Root T i)).macroCount (thresh2 n)) + 1) + 75) ≤
          255 * k₁ := by
        calc HeavyPathWA.numPaths (l1PrunedTree T i) *
              (180 * (Nat.log 2 ((T.subTree (l1Root T i)).macroCount (thresh2 n)) + 1) + 75)
            ≤ HeavyPathWA.numPaths (l1PrunedTree T i) * (180 * (thresh2 n + 1) + 75) :=
              Nat.mul_le_mul_left _ (by omega)
          _ = 180 * (HeavyPathWA.numPaths (l1PrunedTree T i) * (thresh2 n + 1)) +
              75 * HeavyPathWA.numPaths (l1PrunedTree T i) := by ring
          _ ≤ 180 * k₁ + 75 * k₁ := by omega
          _ = 255 * k₁ := by ring
      omega
    calc ∑ i : Fin (l1Roots T).length, (B.l1 i).span
        ≤ ∑ i : Fin (l1Roots T).length, 700 * (T.subtreeList (l1Root T i)).length :=
          Finset.sum_le_sum fun i _ => hper i
      _ = 700 * ∑ i : Fin (l1Roots T).length, (T.subtreeList (l1Root T i)).length :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 700 * n := Nat.mul_le_mul_left 700 (sum_l1Roots_size_le T)
  have hl2 : ∑ i : Fin (l2Roots T).length, (B.l2 i).span ≤ 222 * n := by
    have hper : ∀ i : Fin (l2Roots T).length,
        (B.l2 i).span ≤ 222 * (T.subtreeList (l2Root T i)).length := by
      intro i
      have hpos : 1 ≤ (T.subtreeList (l2Root T i)).length := by
        rw [T.subtreeList_length]; exact T.subtreeSize_pos _
      have hsp := (B.l2 i).span_le; omega
    calc ∑ i : Fin (l2Roots T).length, (B.l2 i).span
        ≤ ∑ i : Fin (l2Roots T).length, 222 * (T.subtreeList (l2Root T i)).length :=
          Finset.sum_le_sum fun i _ => hper i
      _ = 222 * ∑ i : Fin (l2Roots T).length, (T.subtreeList (l2Root T i)).length :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 222 * n := Nat.mul_le_mul_left 222 (sum_l2Roots_size_le T)
  have hut : uTableSize n ≤ n := uTableSize_le (by omega)
  unfold LargeStructure.span headerSize; omega

theorem LargeStructure.l0Base_add_le (base : ℕ) :
    B.l0Base base + B.l0.span ≤ base + B.span := by
  unfold LargeStructure.l0Base LargeStructure.span; omega

theorem LargeStructure.l1Base_add_le (base : ℕ) (i : Fin (l1Roots T).length) :
    B.l1Base base i + (B.l1 i).span ≤ base + B.span := by
  unfold LargeStructure.l1Base LargeStructure.l1RegionBase LargeStructure.l0Base
    LargeStructure.span
  have := prefix_sum_le_total (fun j : Fin (l1Roots T).length => (B.l1 j).span) i; omega

theorem LargeStructure.l2Base_add_le (base : ℕ) (i : Fin (l2Roots T).length) :
    B.l2Base base i + (B.l2 i).span ≤ base + B.span := by
  unfold LargeStructure.l2Base LargeStructure.l2RegionBase LargeStructure.l1RegionBase
    LargeStructure.l0Base LargeStructure.span
  have := prefix_sum_le_total (fun j : Fin (l2Roots T).length => (B.l2 j).span) i; omega

theorem LargeStructure.uTableBase_add_le (base : ℕ) :
    B.uTableBase base + uTableSize n ≤ base + B.span := by
  unfold LargeStructure.uTableBase LargeStructure.l2RegionBase LargeStructure.l1RegionBase
    LargeStructure.l0Base LargeStructure.span; omega

theorem LargeStructure.uTableBase_add_universal_le (base : ℕ) (hc : ¬ thresh2 n ≤ 10) :
    B.uTableBase base + TinyWA.universalTableSize (thresh2 n) ≤ base + B.span := by
  have := B.uTableBase_add_le base; unfold uTableSize at this; rw [ite_eq_right hc] at this
  exact this

/-- All fixed per-node dispatch arrays fit inside `[base, base + B.span)`. -/
theorem LargeStructure.array_bounds (base : ℕ) :
    10 ≤ B.span ∧ n ≤ B.span ∧
    B.kindBase base + n ≤ base + B.span ∧
    B.thresh1ArrBase base + n ≤ base + B.span ∧
    B.thresh2ArrBase base + n ≤ base + B.span ∧
    B.node0ArrBase base + n ≤ base + B.span ∧
    B.base1ArrBase base + n ≤ base + B.span ∧
    B.node1ArrBase base + n ≤ base + B.span ∧
    B.base2ArrBase base + n ≤ base + B.span ∧
    B.node2ArrBase base + n ≤ base + B.span := by
  unfold LargeStructure.span LargeStructure.kindBase LargeStructure.thresh1ArrBase
    LargeStructure.thresh2ArrBase LargeStructure.node0ArrBase LargeStructure.base1ArrBase
    LargeStructure.node1ArrBase LargeStructure.base2ArrBase LargeStructure.node2ArrBase headerSize
  omega

/-! ### Per-node dispatch descriptors for `LargeStructure` -/

/-- Dispatch kind of vertex `u` in `LargeStructure`:
* `1`: Level-0 macro (`isMacro s₁ u`).
* `2`: Level-1 macro (`¬ isMacro s₁ u ∧ isMacro s₂ u`).
* `3`: Level-2 tiny whose micro-root's parent is Level-0 macro.
* `4`: Level-2 tiny whose micro-root's parent is Level-1 macro. -/
@[expose] def nodeKind (T : RootedTree n) (u : Fin n) : ℕ :=
  if T.isMacro (thresh1 n) u then 1
  else if T.isMacro (thresh2 n) u then 2
  else if T.isMacro (thresh1 n) (T.parent (T.microRoot (thresh2 n) u)) then 3
  else 4

/-- Level-1 threshold weight `wt r₁` for vertices of kind 2 or 4 (`0` otherwise). -/
@[expose] def nodeThresh1 (T : RootedTree n) (wt : Fin n → ℕ) (u : Fin n) : ℕ :=
  if T.isMacro (thresh1 n) u then 0
  else if T.isMacro (thresh2 n) u then wt (T.microRoot (thresh1 n) u)
  else if T.isMacro (thresh1 n) (T.parent (T.microRoot (thresh2 n) u)) then 0
  else wt (T.microRoot (thresh1 n) (T.parent (T.microRoot (thresh2 n) u)))

/-- Level-2 threshold weight `wt r₂` for vertices of kind 3 or 4 (`0` otherwise). -/
@[expose] def nodeThresh2 (T : RootedTree n) (wt : Fin n → ℕ) (u : Fin n) : ℕ :=
  if T.isMacro (thresh2 n) u then 0 else wt (T.microRoot (thresh2 n) u)

/-- Target local vertex index inside Level-0 `HeavyPathWA` for vertex `u`. -/
@[expose] def nodeL0Idx (T : RootedTree n) (u : Fin n) : ℕ :=
  if T.isMacro (thresh1 n) u then T.macroIdx (thresh1 n) u
  else if T.isMacro (thresh2 n) u then
    T.macroIdx (thresh1 n) (T.parent (T.microRoot (thresh1 n) u))
  else if T.isMacro (thresh1 n) (T.parent (T.microRoot (thresh2 n) u)) then
    T.macroIdx (thresh1 n) (T.parent (T.microRoot (thresh2 n) u))
  else
    T.macroIdx (thresh1 n)
      (T.parent (T.microRoot (thresh1 n) (T.parent (T.microRoot (thresh2 n) u))))

/-- Level-1 tree index of a vertex `v` with `isMacro s₁ v = false` and `isMacro s₂ v = true`. -/
def l1TreeIdxOf (T : RootedTree n) (v : Fin n) : ℕ :=
  (l1Roots T).idxOf (T.microRoot (thresh1 n) v)

theorem l1TreeIdxOf_lt (hn : 10 < n) {v : Fin n} (h1 : T.isMacro (thresh1 n) v = false)
    (h2 : T.isMacro (thresh2 n) v = true) :
    l1TreeIdxOf T v < (l1Roots T).length := by
  refine List.idxOf_lt_length_iff.mpr ((mem_l1Roots_iff T _).mpr ⟨?_, ?_⟩)
  · exact microRoot_mem_microRoots T (thresh1_lt hn) h1
  · have hanc := (T.microRoot_spec (thresh1_lt hn) h1).1
    have hle := T.subtreeSize_le_of_isAncestor hanc
    rw [T.subtreeList_length]
    have h2' := (T.isMacro_eq_true_iff _ _).mp h2
    omega

theorem l1Root_l1TreeIdxOf (hn : 10 < n) {v : Fin n} (h1 : T.isMacro (thresh1 n) v = false)
    (h2 : T.isMacro (thresh2 n) v = true) :
    l1Root T ⟨l1TreeIdxOf T v, l1TreeIdxOf_lt hn h1 h2⟩ = T.microRoot (thresh1 n) v :=
  List.getElem_idxOf (l1TreeIdxOf_lt hn h1 h2)

/-- Local vertex index of a Level-1 macro vertex `v` inside `l1PrunedTree T i`. -/
@[expose] def l1LocalIdxOf (T : RootedTree n) (v : Fin n) : ℕ :=
  let r₁ := T.microRoot (thresh1 n) v
  if h : T.IsAncestor r₁ v then
    (T.subTree r₁).macroIdx (thresh2 n) ⟨T.subIdx r₁ v, T.subIdx_lt h⟩
  else 0

/-- Level-1 `HeavyPathWA` base address for vertex `u` (`0` for kinds 1 and 3). -/
@[expose] def LargeStructure.nodeL1Base (base : ℕ) (u : Fin n) : ℕ :=
  if T.isMacro (thresh1 n) u then 0
  else if T.isMacro (thresh2 n) u then
    if h : l1TreeIdxOf T u < (l1Roots T).length then B.l1Base base ⟨l1TreeIdxOf T u, h⟩ else 0
  else if T.isMacro (thresh1 n) (T.parent (T.microRoot (thresh2 n) u)) then 0
  else
    let p₂ := T.parent (T.microRoot (thresh2 n) u)
    if h : l1TreeIdxOf T p₂ < (l1Roots T).length then B.l1Base base ⟨l1TreeIdxOf T p₂, h⟩ else 0

/-- Level-1 local vertex index for vertex `u` (`0` for kinds 1 and 3). -/
@[expose] def nodeL1Idx (T : RootedTree n) (u : Fin n) : ℕ :=
  if T.isMacro (thresh1 n) u then 0
  else if T.isMacro (thresh2 n) u then l1LocalIdxOf T u
  else if T.isMacro (thresh1 n) (T.parent (T.microRoot (thresh2 n) u)) then 0
  else l1LocalIdxOf T (T.parent (T.microRoot (thresh2 n) u))

/-- Level-2 tiny-tree index of a tiny vertex `u` (`isMacro s₂ u = false`). -/
def l2TreeIdxOf (T : RootedTree n) (u : Fin n) : ℕ :=
  (l2Roots T).idxOf (T.microRoot (thresh2 n) u)

theorem l2TreeIdxOf_lt (hn : 10 < n) {u : Fin n} (h2 : T.isMacro (thresh2 n) u = false) :
    l2TreeIdxOf T u < (l2Roots T).length :=
  List.idxOf_lt_length_iff.mpr (microRoot_mem_microRoots T (thresh2_lt hn) h2)

theorem l2Root_l2TreeIdxOf (hn : 10 < n) {u : Fin n} (h2 : T.isMacro (thresh2 n) u = false) :
    l2Root T ⟨l2TreeIdxOf T u, l2TreeIdxOf_lt hn h2⟩ = T.microRoot (thresh2 n) u :=
  List.getElem_idxOf (l2TreeIdxOf_lt hn h2)

/-- Level-2 `TinyWA` base address for vertex `u` (`0` for kinds 1 and 2). -/
@[expose] def LargeStructure.nodeL2Base (base : ℕ) (u : Fin n) : ℕ :=
  if T.isMacro (thresh2 n) u then 0
  else if h : l2TreeIdxOf T u < (l2Roots T).length then B.l2Base base ⟨l2TreeIdxOf T u, h⟩ else 0

/-- Level-2 local vertex index for vertex `u` (`0` for kinds 1 and 2). -/
@[expose] def nodeL2Idx (T : RootedTree n) (u : Fin n) : ℕ :=
  if T.isMacro (thresh2 n) u then 0 else T.subIdx (T.microRoot (thresh2 n) u) u

theorem l1LocalIdxOf_of_isAncestor {T : RootedTree n} {v : Fin n}
    (hanc : T.IsAncestor (T.microRoot (thresh1 n) v) v) :
    l1LocalIdxOf T v = (T.subTree (T.microRoot (thresh1 n) v)).macroIdx (thresh2 n)
      ⟨T.subIdx (T.microRoot (thresh1 n) v) v, T.subIdx_lt hanc⟩ := by
  unfold l1LocalIdxOf; dsimp only; rw [dite_eq_left hanc]

theorem dispatch_case1 {T : RootedTree n} {u : Fin n} (h1 : T.isMacro (thresh1 n) u = true) :
    nodeKind T u = 1 ∧ nodeL0Idx T u = T.macroIdx (thresh1 n) u := by
  unfold nodeKind nodeL0Idx; simp [h1]

theorem dispatch_bounds {T : RootedTree n} {wt : Fin n → ℕ} {M : ℕ} (hwt : ∀ v, wt v ≤ M)
    (u : Fin n) :
    nodeKind T u ≤ 4 ∧ nodeThresh1 T wt u ≤ M ∧ nodeThresh2 T wt u ≤ M ∧
    nodeL0Idx T u ≤ n ∧ nodeL1Idx T u ≤ n ∧ nodeL2Idx T u ≤ n := by
  have hl1 : ∀ v : Fin n, l1LocalIdxOf T v ≤ n := fun v => by
    unfold l1LocalIdxOf; dsimp only; split_ifs
    · have hsz : (T.subtreeList (T.microRoot (thresh1 n) v)).length ≤ n := by
        rw [T.subtreeList_length]; exact T.subtreeSize_le _
      exact le_trans ((T.subTree _).macroIdx_le _ _) hsz
    · exact Nat.zero_le n
  unfold nodeKind nodeThresh1 nodeThresh2 nodeL0Idx nodeL1Idx nodeL2Idx
  refine ⟨by split_ifs <;> omega,
    by split_ifs <;> first | exact Nat.zero_le _ | exact hwt _,
    by split_ifs <;> first | exact Nat.zero_le _ | exact hwt _,
    by split_ifs <;> exact T.macroIdx_le _ _,
    by split_ifs <;> first | exact Nat.zero_le _ | exact hl1 _,
    by split_ifs <;> first | exact Nat.zero_le _ | exact T.subIdx_le _ _⟩

theorem node_dispatch_case2 {T : RootedTree n} {wt : Fin n → ℕ} {u : Fin n}
    (h1f : T.isMacro (thresh1 n) u = false) (h2 : T.isMacro (thresh2 n) u = true) :
    nodeKind T u = 2 ∧ nodeThresh1 T wt u = wt (T.microRoot (thresh1 n) u) ∧
    nodeL0Idx T u = T.macroIdx (thresh1 n) (T.parent (T.microRoot (thresh1 n) u)) ∧
    nodeL1Idx T u = l1LocalIdxOf T u := by
  unfold nodeKind nodeThresh1 nodeL0Idx nodeL1Idx; simp [h1f, h2]

theorem node_dispatch_case3 {T : RootedTree n} {wt : Fin n → ℕ} {u : Fin n}
    (h1f : T.isMacro (thresh1 n) u = false) (h2f : T.isMacro (thresh2 n) u = false)
    (hp2m : T.isMacro (thresh1 n) (T.parent (T.microRoot (thresh2 n) u)) = true) :
    nodeKind T u = 3 ∧ nodeThresh2 T wt u = wt (T.microRoot (thresh2 n) u) ∧
    nodeL2Idx T u = T.subIdx (T.microRoot (thresh2 n) u) u ∧
    nodeL0Idx T u = T.macroIdx (thresh1 n) (T.parent (T.microRoot (thresh2 n) u)) := by
  unfold nodeKind nodeThresh2 nodeL2Idx nodeL0Idx; simp [h1f, h2f, hp2m]

theorem node_dispatch_case4 {T : RootedTree n} {wt : Fin n → ℕ} {u : Fin n}
    (h1f : T.isMacro (thresh1 n) u = false) (h2f : T.isMacro (thresh2 n) u = false)
    (hp2f : T.isMacro (thresh1 n) (T.parent (T.microRoot (thresh2 n) u)) = false) :
    let p₂ := T.parent (T.microRoot (thresh2 n) u)
    nodeKind T u = 4 ∧ nodeThresh2 T wt u = wt (T.microRoot (thresh2 n) u) ∧
    nodeL2Idx T u = T.subIdx (T.microRoot (thresh2 n) u) u ∧
    nodeThresh1 T wt u = wt (T.microRoot (thresh1 n) p₂) ∧
    nodeL0Idx T u = T.macroIdx (thresh1 n) (T.parent (T.microRoot (thresh1 n) p₂)) ∧
    nodeL1Idx T u = l1LocalIdxOf T p₂ := by
  unfold nodeKind nodeThresh2 nodeL2Idx nodeThresh1 nodeL0Idx nodeL1Idx; simp [h1f, h2f, hp2f]

theorem LargeStructure.dispatch_case2 (base : ℕ) {u : Fin n}
    (h1f : T.isMacro (thresh1 n) u = false) (h2 : T.isMacro (thresh2 n) u = true) :
    nodeKind T u = 2 ∧
    nodeThresh1 T wt u = wt (T.microRoot (thresh1 n) u) ∧
    nodeL0Idx T u = T.macroIdx (thresh1 n) (T.parent (T.microRoot (thresh1 n) u)) ∧
    B.nodeL1Base base u = B.l1Base base ⟨l1TreeIdxOf T u, l1TreeIdxOf_lt hn h1f h2⟩ ∧
    nodeL1Idx T u = l1LocalIdxOf T u := by
  obtain ⟨h1, h2', h3, h4⟩ := node_dispatch_case2 (wt := wt) h1f h2
  have hi := l1TreeIdxOf_lt hn h1f h2
  exact ⟨h1, h2', h3, by unfold LargeStructure.nodeL1Base; simp [h1f, h2, hi], h4⟩

theorem LargeStructure.dispatch_case3 (base : ℕ) {u : Fin n}
    (h1f : T.isMacro (thresh1 n) u = false) (h2f : T.isMacro (thresh2 n) u = false)
    (hp2m : T.isMacro (thresh1 n) (T.parent (T.microRoot (thresh2 n) u)) = true) :
    nodeKind T u = 3 ∧
    nodeThresh2 T wt u = wt (T.microRoot (thresh2 n) u) ∧
    B.nodeL2Base base u = B.l2Base base ⟨l2TreeIdxOf T u, l2TreeIdxOf_lt hn h2f⟩ ∧
    nodeL2Idx T u = T.subIdx (T.microRoot (thresh2 n) u) u ∧
    nodeL0Idx T u = T.macroIdx (thresh1 n) (T.parent (T.microRoot (thresh2 n) u)) := by
  obtain ⟨h1, h2', h3, h4⟩ := node_dispatch_case3 (wt := wt) h1f h2f hp2m
  have hi := l2TreeIdxOf_lt hn h2f
  exact ⟨h1, h2', by unfold LargeStructure.nodeL2Base; simp [h2f, hi], h3, h4⟩

theorem LargeStructure.dispatch_case4 (base : ℕ) {u : Fin n}
    (h1f : T.isMacro (thresh1 n) u = false) (h2f : T.isMacro (thresh2 n) u = false)
    (hp2f : T.isMacro (thresh1 n) (T.parent (T.microRoot (thresh2 n) u)) = false)
    (hp2m2 : T.isMacro (thresh2 n) (T.parent (T.microRoot (thresh2 n) u)) = true) :
    let p₂ := T.parent (T.microRoot (thresh2 n) u)
    nodeKind T u = 4 ∧
    nodeThresh2 T wt u = wt (T.microRoot (thresh2 n) u) ∧
    B.nodeL2Base base u = B.l2Base base ⟨l2TreeIdxOf T u, l2TreeIdxOf_lt hn h2f⟩ ∧
    nodeL2Idx T u = T.subIdx (T.microRoot (thresh2 n) u) u ∧
    nodeThresh1 T wt u = wt (T.microRoot (thresh1 n) p₂) ∧
    nodeL0Idx T u = T.macroIdx (thresh1 n) (T.parent (T.microRoot (thresh1 n) p₂)) ∧
    B.nodeL1Base base u = B.l1Base base ⟨l1TreeIdxOf T p₂, l1TreeIdxOf_lt hn hp2f hp2m2⟩ ∧
    nodeL1Idx T u = l1LocalIdxOf T p₂ := by
  obtain ⟨h1, h2', h3, h4, h5, h6⟩ := node_dispatch_case4 (wt := wt) h1f h2f hp2f
  have hi2 := l2TreeIdxOf_lt hn h2f
  have hi1 := l1TreeIdxOf_lt hn hp2f hp2m2
  exact ⟨h1, h2', by unfold LargeStructure.nodeL2Base; simp [h2f, hi2], h3, h4, h5,
    by unfold LargeStructure.nodeL1Base; simp [h1f, h2f, hp2f, hi1], h6⟩

/-- Flat Word-RAM representation predicate for `LargeStructure`. -/
structure LargeStructure.Rep (base : ℕ) (mem : ℕ → ℕ) : Prop where
  hdr_mode : mem base = 1
  hdr_l0 : mem (base + 1) = B.l0Base base
  hdr_kind : mem (base + 2) = B.kindBase base
  hdr_t1 : mem (base + 3) = B.thresh1ArrBase base
  hdr_t2 : mem (base + 4) = B.thresh2ArrBase base
  hdr_n0 : mem (base + 5) = B.node0ArrBase base
  hdr_b1 : mem (base + 6) = B.base1ArrBase base
  hdr_n1 : mem (base + 7) = B.node1ArrBase base
  hdr_b2 : mem (base + 8) = B.base2ArrBase base
  hdr_n2 : mem (base + 9) = B.node2ArrBase base
  kind_rep : ∀ u : Fin n, mem (B.kindBase base + u.val) = nodeKind T u
  t1_rep : ∀ u : Fin n, mem (B.thresh1ArrBase base + u.val) = nodeThresh1 T wt u
  t2_rep : ∀ u : Fin n, mem (B.thresh2ArrBase base + u.val) = nodeThresh2 T wt u
  n0_rep : ∀ u : Fin n, mem (B.node0ArrBase base + u.val) = nodeL0Idx T u
  b1_rep : ∀ u : Fin n, mem (B.base1ArrBase base + u.val) = B.nodeL1Base base u
  n1_rep : ∀ u : Fin n, mem (B.node1ArrBase base + u.val) = nodeL1Idx T u
  b2_rep : ∀ u : Fin n, mem (B.base2ArrBase base + u.val) = B.nodeL2Base base u
  n2_rep : ∀ u : Fin n, mem (B.node2ArrBase base + u.val) = nodeL2Idx T u
  l0_rep : B.l0.Rep (fun i => (T.macroNode (thresh1 n) i).val) (B.l0Base base) mem
  l1_rep : ∀ i : Fin (l1Roots T).length,
    (B.l1 i).Rep (l1PrunedToGlobal T i) (B.l1Base base i) mem
  l2_rep : ∀ i : Fin (l2Roots T).length,
    (B.l2 i).Rep (l2SubToGlobal T i) (B.uTableBase base) (B.l2Base base i) mem
  ut_rep : ¬ thresh2 n ≤ 10 → TinyWA.UniversalTableRep (thresh2 n) (B.uTableBase base) mem

theorem LargeStructure.Rep.congr {base : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h : B.Rep base mem₁) (heq : ∀ a, base ≤ a → a < base + B.span → mem₂ a = mem₁ a) :
    B.Rep base mem₂ := by
  have h10 : 10 ≤ B.span := by unfold LargeStructure.span headerSize; omega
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
      rw [heq _ (by unfold LargeStructure.kindBase headerSize; omega)
        (by unfold LargeStructure.kindBase LargeStructure.span headerSize; omega)]
      exact h.kind_rep u,
    fun u => by
      rw [heq _ (by unfold LargeStructure.thresh1ArrBase headerSize; omega)
        (by unfold LargeStructure.thresh1ArrBase LargeStructure.span headerSize; omega)]
      exact h.t1_rep u,
    fun u => by
      rw [heq _ (by unfold LargeStructure.thresh2ArrBase headerSize; omega)
        (by unfold LargeStructure.thresh2ArrBase LargeStructure.span headerSize; omega)]
      exact h.t2_rep u,
    fun u => by
      rw [heq _ (by unfold LargeStructure.node0ArrBase headerSize; omega)
        (by unfold LargeStructure.node0ArrBase LargeStructure.span headerSize; omega)]
      exact h.n0_rep u,
    fun u => by
      rw [heq _ (by unfold LargeStructure.base1ArrBase headerSize; omega)
        (by unfold LargeStructure.base1ArrBase LargeStructure.span headerSize; omega)]
      exact h.b1_rep u,
    fun u => by
      rw [heq _ (by unfold LargeStructure.node1ArrBase headerSize; omega)
        (by unfold LargeStructure.node1ArrBase LargeStructure.span headerSize; omega)]
      exact h.n1_rep u,
    fun u => by
      rw [heq _ (by unfold LargeStructure.base2ArrBase headerSize; omega)
        (by unfold LargeStructure.base2ArrBase LargeStructure.span headerSize; omega)]
      exact h.b2_rep u,
    fun u => by
      rw [heq _ (by unfold LargeStructure.node2ArrBase headerSize; omega)
        (by unfold LargeStructure.node2ArrBase LargeStructure.span headerSize; omega)]
      exact h.n2_rep u,
    (HeavyPathWA.Structure.Rep.congr B.l0 h.l0_rep fun a ha1 ha2 =>
      heq a (by unfold LargeStructure.l0Base at ha1; omega)
        (by have := B.l0Base_add_le base; omega)),
    (fun i => HeavyPathWA.Structure.Rep.congr (B.l1 i) (h.l1_rep i) fun a ha1 ha2 =>
      heq a (by
        unfold LargeStructure.l1Base LargeStructure.l1RegionBase LargeStructure.l0Base at ha1
        omega)
        (by have := B.l1Base_add_le base i; omega)),
    (fun i => TinyWA.Structure.Rep.congr (B.l2 i) (h.l2_rep i) fun a ha1 ha2 =>
      heq a (by
        unfold LargeStructure.l2Base LargeStructure.l2RegionBase LargeStructure.l1RegionBase
          LargeStructure.l0Base at ha1
        omega)
        (by have := B.l2Base_add_le base i; omega)),
    (fun hc => (h.ut_rep hc).congr fun a ha1 ha2 =>
      heq a (by
        unfold LargeStructure.uTableBase LargeStructure.l2RegionBase LargeStructure.l1RegionBase
          LargeStructure.l0Base at ha1
        omega)
        (by have := B.uTableBase_add_le base; unfold uTableSize at this
            rw [ite_eq_right hc] at this; omega))⟩

private def LargeStructure.headerWords (base : ℕ) : List ℕ :=
  [ 1, B.l0Base base, B.kindBase base, B.thresh1ArrBase base, B.thresh2ArrBase base,
    B.node0ArrBase base, B.base1ArrBase base, B.node1ArrBase base, B.base2ArrBase base,
    B.node2ArrBase base ]

/-- Flat RAM serializer for `LargeStructure`. -/
noncomputable def LargeStructure.writeMem (base : ℕ) (bg : ℕ → ℕ) : ℕ → ℕ :=
  let m0 := writeRange base (B.headerWords base) bg
  let m1 := writeRange (B.kindBase base) ((List.finRange n).map (nodeKind T)) m0
  let m2 := writeRange (B.thresh1ArrBase base) ((List.finRange n).map (nodeThresh1 T wt)) m1
  let m3 := writeRange (B.thresh2ArrBase base) ((List.finRange n).map (nodeThresh2 T wt)) m2
  let m4 := writeRange (B.node0ArrBase base) ((List.finRange n).map (nodeL0Idx T)) m3
  let m5 := writeRange (B.base1ArrBase base) ((List.finRange n).map (B.nodeL1Base base)) m4
  let m6 := writeRange (B.node1ArrBase base) ((List.finRange n).map (nodeL1Idx T)) m5
  let m7 := writeRange (B.base2ArrBase base) ((List.finRange n).map (B.nodeL2Base base)) m6
  let m8 := writeRange (B.node2ArrBase base) ((List.finRange n).map (nodeL2Idx T)) m7
  let m9 := B.l0.writeMem (fun i => (T.macroNode (thresh1 n) i).val) (B.l0Base base) m8
  let m10 := foldWrites (List.finRange (l1Roots T).length)
    (fun i mem => (B.l1 i).writeMem (l1PrunedToGlobal T i) (B.l1Base base i) mem) m9
  let m11 := foldWrites (List.finRange (l2Roots T).length)
    (fun i mem => (B.l2 i).writeMem (l2SubToGlobal T i) (B.uTableBase base) (B.l2Base base i) mem)
    m10
  if thresh2 n ≤ 10 then m11
  else TinyWA.writeUniversalTable (thresh2 n) (B.uTableBase base) m11

theorem LargeStructure.writeMem_outside (base : ℕ) (bg : ℕ → ℕ) {a : ℕ}
    (ha : a < base ∨ base + B.span ≤ a) :
    B.writeMem base bg a = bg a := by
  unfold LargeStructure.writeMem
  have hut_out : ∀ m, (if thresh2 n ≤ 10 then m else
      TinyWA.writeUniversalTable (thresh2 n) (B.uTableBase base) m) a = m a := by
    intro m; split_ifs with hc
    · rfl
    · exact TinyWA.writeUniversalTable_outside (thresh2 n) (B.uTableBase base) m (by
        have := B.uTableBase_add_le base; unfold uTableSize at this; rw [ite_eq_right hc] at this
        unfold LargeStructure.uTableBase LargeStructure.l2RegionBase LargeStructure.l1RegionBase
          LargeStructure.l0Base at *; omega)
  rw [hut_out]
  rw [foldWrites_outside (List.finRange (l2Roots T).length) _
    (B.l2Base base) (fun i => B.l2Base base i + (B.l2 i).span)
    (fun i _ m _ hx => (B.l2 i).writeMem_outside _ _ _ _ hx) _
    (fun i _ => by
      have := B.l2Base_add_le base i
      unfold LargeStructure.l2Base LargeStructure.l2RegionBase LargeStructure.l1RegionBase
        LargeStructure.l0Base at *; omega)]
  rw [foldWrites_outside (List.finRange (l1Roots T).length) _
    (B.l1Base base) (fun i => B.l1Base base i + (B.l1 i).span)
    (fun i _ m _ hx => (B.l1 i).writeMem_outside _ _ _ hx) _
    (fun i _ => by
      have := B.l1Base_add_le base i
      unfold LargeStructure.l1Base LargeStructure.l1RegionBase LargeStructure.l0Base at *; omega)]
  rw [B.l0.writeMem_outside _ _ _ (by
    have := B.l0Base_add_le base; unfold LargeStructure.l0Base at *; omega)]
  rw [writeRange_outside (B.node2ArrBase base) _ _ (by
    simp only [List.length_map, List.length_finRange]
    unfold LargeStructure.node2ArrBase LargeStructure.span headerSize at *; omega)]
  rw [writeRange_outside (B.base2ArrBase base) _ _ (by
    simp only [List.length_map, List.length_finRange]
    unfold LargeStructure.base2ArrBase LargeStructure.span headerSize at *; omega)]
  rw [writeRange_outside (B.node1ArrBase base) _ _ (by
    simp only [List.length_map, List.length_finRange]
    unfold LargeStructure.node1ArrBase LargeStructure.span headerSize at *; omega)]
  rw [writeRange_outside (B.base1ArrBase base) _ _ (by
    simp only [List.length_map, List.length_finRange]
    unfold LargeStructure.base1ArrBase LargeStructure.span headerSize at *; omega)]
  rw [writeRange_outside (B.node0ArrBase base) _ _ (by
    simp only [List.length_map, List.length_finRange]
    unfold LargeStructure.node0ArrBase LargeStructure.span headerSize at *; omega)]
  rw [writeRange_outside (B.thresh2ArrBase base) _ _ (by
    simp only [List.length_map, List.length_finRange]
    unfold LargeStructure.thresh2ArrBase LargeStructure.span headerSize at *; omega)]
  rw [writeRange_outside (B.thresh1ArrBase base) _ _ (by
    simp only [List.length_map, List.length_finRange]
    unfold LargeStructure.thresh1ArrBase LargeStructure.span headerSize at *; omega)]
  rw [writeRange_outside (B.kindBase base) _ _ (by
    simp only [List.length_map, List.length_finRange]
    unfold LargeStructure.kindBase LargeStructure.span headerSize at *; omega)]
  rw [writeRange_outside base _ _ (by
    simp only [LargeStructure.headerWords, List.length_cons, List.length_nil]
    unfold LargeStructure.span headerSize at *; omega)]

theorem LargeStructure.rep_writeMem (base : ℕ) (bg : ℕ → ℕ) :
    B.Rep base (B.writeMem base bg) := by
  unfold LargeStructure.writeMem
  set m0 := writeRange base (B.headerWords base) bg
  set m1 := writeRange (B.kindBase base) ((List.finRange n).map (nodeKind T)) m0
  set m2 := writeRange (B.thresh1ArrBase base) ((List.finRange n).map (nodeThresh1 T wt)) m1
  set m3 := writeRange (B.thresh2ArrBase base) ((List.finRange n).map (nodeThresh2 T wt)) m2
  set m4 := writeRange (B.node0ArrBase base) ((List.finRange n).map (nodeL0Idx T)) m3
  set m5 := writeRange (B.base1ArrBase base) ((List.finRange n).map (B.nodeL1Base base)) m4
  set m6 := writeRange (B.node1ArrBase base) ((List.finRange n).map (nodeL1Idx T)) m5
  set m7 := writeRange (B.base2ArrBase base) ((List.finRange n).map (B.nodeL2Base base)) m6
  set m8 := writeRange (B.node2ArrBase base) ((List.finRange n).map (nodeL2Idx T)) m7
  set m9 := B.l0.writeMem (fun i => (T.macroNode (thresh1 n) i).val) (B.l0Base base) m8
  set m10 := foldWrites (List.finRange (l1Roots T).length)
    (fun i mem => (B.l1 i).writeMem (l1PrunedToGlobal T i) (B.l1Base base i) mem) m9
  set m11 := foldWrites (List.finRange (l2Roots T).length)
    (fun i mem => (B.l2 i).writeMem (l2SubToGlobal T i) (B.uTableBase base) (B.l2Base base i) mem)
    m10
  set m12 := if thresh2 n ≤ 10 then m11
    else TinyWA.writeUniversalTable (thresh2 n) (B.uTableBase base) m11
  have hm12_out : ∀ a < B.uTableBase base, m12 a = m11 a := fun a ha => by
    dsimp only [m12]; split_ifs
    · rfl
    · exact TinyWA.writeUniversalTable_outside _ _ _ (Or.inl ha)
  have hm11_out : ∀ a < B.l2RegionBase base, m11 a = m10 a := fun a ha =>
    foldWrites_outside (List.finRange (l2Roots T).length) _ (B.l2Base base)
      (fun i => B.l2Base base i + (B.l2 i).span)
      (fun i _ m _ hx => (B.l2 i).writeMem_outside _ _ _ _ hx) m10
      (fun i _ => Or.inl (by unfold LargeStructure.l2Base; omega))
  have hm10_out : ∀ a < B.l1RegionBase base, m10 a = m9 a := fun a ha =>
    foldWrites_outside (List.finRange (l1Roots T).length) _ (B.l1Base base)
      (fun i => B.l1Base base i + (B.l1 i).span)
      (fun i _ m _ hx => (B.l1 i).writeMem_outside _ _ _ hx) m9
      (fun i _ => Or.inl (by unfold LargeStructure.l1Base; omega))
  have hm9_out : ∀ a < B.l0Base base, m9 a = m8 a := fun a ha =>
    B.l0.writeMem_outside _ _ _ (Or.inl ha)
  have hpre : ∀ a < B.l0Base base, m12 a = m8 a := fun a ha => by
    have hlt1 : a < B.uTableBase base := by
      unfold LargeStructure.uTableBase LargeStructure.l2RegionBase LargeStructure.l1RegionBase
      omega
    have hlt2 : a < B.l2RegionBase base := by
      unfold LargeStructure.l2RegionBase LargeStructure.l1RegionBase; omega
    have hlt3 : a < B.l1RegionBase base := by unfold LargeStructure.l1RegionBase; omega
    rw [hm12_out a hlt1, hm11_out a hlt2, hm10_out a hlt3, hm9_out a ha]
  have hm8_lt : ∀ a < B.node2ArrBase base, m8 a = m7 a := fun a ha =>
    writeRange_outside _ _ m7 (Or.inl ha)
  have hm7_lt : ∀ a < B.base2ArrBase base, m7 a = m6 a := fun a ha =>
    writeRange_outside _ _ m6 (Or.inl ha)
  have hm6_lt : ∀ a < B.node1ArrBase base, m6 a = m5 a := fun a ha =>
    writeRange_outside _ _ m5 (Or.inl ha)
  have hm5_lt : ∀ a < B.base1ArrBase base, m5 a = m4 a := fun a ha =>
    writeRange_outside _ _ m4 (Or.inl ha)
  have hm4_lt : ∀ a < B.node0ArrBase base, m4 a = m3 a := fun a ha =>
    writeRange_outside _ _ m3 (Or.inl ha)
  have hm3_lt : ∀ a < B.thresh2ArrBase base, m3 a = m2 a := fun a ha =>
    writeRange_outside _ _ m2 (Or.inl ha)
  have hm2_lt : ∀ a < B.thresh1ArrBase base, m2 a = m1 a := fun a ha =>
    writeRange_outside _ _ m1 (Or.inl ha)
  have hm1_lt : ∀ a < B.kindBase base, m1 a = m0 a := fun a ha =>
    writeRange_outside _ _ m0 (Or.inl ha)
  have hhdr : ∀ k (hk : k < 10), m12 (base + k) = (B.headerWords base)[k]'(by
      simp [LargeStructure.headerWords]; omega) := fun k hk => by
    rw [hpre _ (by unfold LargeStructure.l0Base headerSize; omega),
        hm8_lt _ (by unfold LargeStructure.node2ArrBase headerSize; omega),
        hm7_lt _ (by unfold LargeStructure.base2ArrBase headerSize; omega),
        hm6_lt _ (by unfold LargeStructure.node1ArrBase headerSize; omega),
        hm5_lt _ (by unfold LargeStructure.base1ArrBase headerSize; omega),
        hm4_lt _ (by unfold LargeStructure.node0ArrBase headerSize; omega),
        hm3_lt _ (by unfold LargeStructure.thresh2ArrBase headerSize; omega),
        hm2_lt _ (by unfold LargeStructure.thresh1ArrBase headerSize; omega),
        hm1_lt _ (by unfold LargeStructure.kindBase headerSize; omega)]
    exact writeRange_get base _ bg (by simp [LargeStructure.headerWords]; omega)
  refine ⟨by simpa [LargeStructure.headerWords] using hhdr 0 (by omega),
    by simpa [LargeStructure.headerWords] using hhdr 1 (by omega),
    by simpa [LargeStructure.headerWords] using hhdr 2 (by omega),
    by simpa [LargeStructure.headerWords] using hhdr 3 (by omega),
    by simpa [LargeStructure.headerWords] using hhdr 4 (by omega),
    by simpa [LargeStructure.headerWords] using hhdr 5 (by omega),
    by simpa [LargeStructure.headerWords] using hhdr 6 (by omega),
    by simpa [LargeStructure.headerWords] using hhdr 7 (by omega),
    by simpa [LargeStructure.headerWords] using hhdr 8 (by omega),
    by simpa [LargeStructure.headerWords] using hhdr 9 (by omega),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    rw [hpre _ (by unfold LargeStructure.kindBase LargeStructure.l0Base headerSize; omega),
        hm8_lt _ (by unfold LargeStructure.kindBase LargeStructure.node2ArrBase headerSize; omega),
        hm7_lt _ (by unfold LargeStructure.kindBase LargeStructure.base2ArrBase headerSize; omega),
        hm6_lt _ (by unfold LargeStructure.kindBase LargeStructure.node1ArrBase headerSize; omega),
        hm5_lt _ (by unfold LargeStructure.kindBase LargeStructure.base1ArrBase headerSize; omega),
        hm4_lt _ (by unfold LargeStructure.kindBase LargeStructure.node0ArrBase headerSize; omega),
        hm3_lt _
          (by unfold LargeStructure.kindBase LargeStructure.thresh2ArrBase headerSize; omega),
        hm2_lt _
          (by unfold LargeStructure.kindBase LargeStructure.thresh1ArrBase headerSize; omega)]
    dsimp only [m1]
    rw [writeRange_get (B.kindBase base) ((List.finRange n).map (nodeKind T)) m0
      (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
  · intro u
    rw [hpre _ (by unfold LargeStructure.thresh1ArrBase LargeStructure.l0Base headerSize; omega),
        hm8_lt _
          (by unfold LargeStructure.thresh1ArrBase LargeStructure.node2ArrBase headerSize; omega),
        hm7_lt _
          (by unfold LargeStructure.thresh1ArrBase LargeStructure.base2ArrBase headerSize; omega),
        hm6_lt _
          (by unfold LargeStructure.thresh1ArrBase LargeStructure.node1ArrBase headerSize; omega),
        hm5_lt _
          (by unfold LargeStructure.thresh1ArrBase LargeStructure.base1ArrBase headerSize; omega),
        hm4_lt _
          (by unfold LargeStructure.thresh1ArrBase LargeStructure.node0ArrBase headerSize; omega),
        hm3_lt _
          (by unfold LargeStructure.thresh1ArrBase LargeStructure.thresh2ArrBase headerSize; omega)]
    dsimp only [m2]
    rw [writeRange_get (B.thresh1ArrBase base) ((List.finRange n).map (nodeThresh1 T wt)) m1
      (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
  · intro u
    rw [hpre _ (by unfold LargeStructure.thresh2ArrBase LargeStructure.l0Base headerSize; omega),
        hm8_lt _
          (by unfold LargeStructure.thresh2ArrBase LargeStructure.node2ArrBase headerSize; omega),
        hm7_lt _
          (by unfold LargeStructure.thresh2ArrBase LargeStructure.base2ArrBase headerSize; omega),
        hm6_lt _
          (by unfold LargeStructure.thresh2ArrBase LargeStructure.node1ArrBase headerSize; omega),
        hm5_lt _
          (by unfold LargeStructure.thresh2ArrBase LargeStructure.base1ArrBase headerSize; omega),
        hm4_lt _
          (by unfold LargeStructure.thresh2ArrBase LargeStructure.node0ArrBase headerSize; omega)]
    dsimp only [m3]
    rw [writeRange_get (B.thresh2ArrBase base) ((List.finRange n).map (nodeThresh2 T wt)) m2
      (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
  · intro u
    rw [hpre _ (by unfold LargeStructure.node0ArrBase LargeStructure.l0Base headerSize; omega),
        hm8_lt _
          (by unfold LargeStructure.node0ArrBase LargeStructure.node2ArrBase headerSize; omega),
        hm7_lt _
          (by unfold LargeStructure.node0ArrBase LargeStructure.base2ArrBase headerSize; omega),
        hm6_lt _
          (by unfold LargeStructure.node0ArrBase LargeStructure.node1ArrBase headerSize; omega),
        hm5_lt _
          (by unfold LargeStructure.node0ArrBase LargeStructure.base1ArrBase headerSize; omega)]
    dsimp only [m4]
    rw [writeRange_get (B.node0ArrBase base) ((List.finRange n).map (nodeL0Idx T)) m3
      (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
  · intro u
    rw [hpre _ (by unfold LargeStructure.base1ArrBase LargeStructure.l0Base headerSize; omega),
        hm8_lt _
          (by unfold LargeStructure.base1ArrBase LargeStructure.node2ArrBase headerSize; omega),
        hm7_lt _
          (by unfold LargeStructure.base1ArrBase LargeStructure.base2ArrBase headerSize; omega),
        hm6_lt _
          (by unfold LargeStructure.base1ArrBase LargeStructure.node1ArrBase headerSize; omega)]
    dsimp only [m5]
    rw [writeRange_get (B.base1ArrBase base) ((List.finRange n).map (B.nodeL1Base base)) m4
      (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
  · intro u
    rw [hpre _ (by unfold LargeStructure.node1ArrBase LargeStructure.l0Base headerSize; omega),
        hm8_lt _
          (by unfold LargeStructure.node1ArrBase LargeStructure.node2ArrBase headerSize; omega),
        hm7_lt _
          (by unfold LargeStructure.node1ArrBase LargeStructure.base2ArrBase headerSize; omega)]
    dsimp only [m6]
    rw [writeRange_get (B.node1ArrBase base) ((List.finRange n).map (nodeL1Idx T)) m5
      (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
  · intro u
    rw [hpre _ (by unfold LargeStructure.base2ArrBase LargeStructure.l0Base headerSize; omega),
        hm8_lt _
          (by unfold LargeStructure.base2ArrBase LargeStructure.node2ArrBase headerSize; omega)]
    dsimp only [m7]
    rw [writeRange_get (B.base2ArrBase base) ((List.finRange n).map (B.nodeL2Base base)) m6
      (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
  · intro u
    rw [hpre _ (by unfold LargeStructure.node2ArrBase LargeStructure.l0Base headerSize; omega)]
    dsimp only [m8]
    rw [writeRange_get (B.node2ArrBase base) ((List.finRange n).map (nodeL2Idx T)) m7
      (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
  · refine HeavyPathWA.Structure.Rep.congr B.l0 (B.l0.rep_writeMem _ (B.l0Base base) m8)
      fun a ha1 ha2 => ?_
    have hlt1 : a < B.uTableBase base := by
      unfold LargeStructure.uTableBase LargeStructure.l2RegionBase LargeStructure.l1RegionBase
      omega
    have hlt2 : a < B.l2RegionBase base := by
      unfold LargeStructure.l2RegionBase LargeStructure.l1RegionBase; omega
    have hlt3 : a < B.l1RegionBase base := by unfold LargeStructure.l1RegionBase; omega
    rw [hm12_out a hlt1, hm11_out a hlt2, hm10_out a hlt3]
  · intro i
    have hdisj : ∀ j₁ j₂ : Fin (l1Roots T).length, j₁ ≠ j₂ →
        B.l1Base base j₁ + (B.l1 j₁).span ≤ B.l1Base base j₂ ∨
        B.l1Base base j₂ + (B.l1 j₂).span ≤ B.l1Base base j₁ := by
      intro j₁ j₂ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; unfold LargeStructure.l1Base
        have := prefix_sum_mono (fun r : Fin (l1Roots T).length => (B.l1 r).span) hlt; omega
      · right; unfold LargeStructure.l1Base
        have := prefix_sum_mono (fun r : Fin (l1Roots T).length => (B.l1 r).span) hgt; omega
    obtain ⟨m', hm'⟩ := foldWrites_exists_mem (List.finRange (l1Roots T).length)
      (fun j mem => (B.l1 j).writeMem (l1PrunedToGlobal T j) (B.l1Base base j) mem)
      (B.l1Base base) (fun j => B.l1Base base j + (B.l1 j).span)
      (List.nodup_finRange _) (fun j _ mem a ha => (B.l1 j).writeMem_outside _ _ mem ha)
      (fun j₁ _ j₂ _ hne => hdisj j₁ j₂ hne) m9 (List.mem_finRange i)
    have hle_l2 : B.l1Base base i + (B.l1 i).span ≤ B.l2RegionBase base := by
      unfold LargeStructure.l1Base LargeStructure.l2RegionBase
      have := prefix_sum_le_total (fun r : Fin (l1Roots T).length => (B.l1 r).span) i; omega
    refine HeavyPathWA.Structure.Rep.congr (B.l1 i)
      ((B.l1 i).rep_writeMem _ (B.l1Base base i) m') fun a ha1 ha2 => ?_
    rw [hm12_out a (by unfold LargeStructure.uTableBase; omega), hm11_out a (by omega)]
    exact hm' a ha1 ha2
  · intro i
    have hdisj : ∀ j₁ j₂ : Fin (l2Roots T).length, j₁ ≠ j₂ →
        B.l2Base base j₁ + (B.l2 j₁).span ≤ B.l2Base base j₂ ∨
        B.l2Base base j₂ + (B.l2 j₂).span ≤ B.l2Base base j₁ := by
      intro j₁ j₂ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; unfold LargeStructure.l2Base
        have := prefix_sum_mono (fun r : Fin (l2Roots T).length => (B.l2 r).span) hlt; omega
      · right; unfold LargeStructure.l2Base
        have := prefix_sum_mono (fun r : Fin (l2Roots T).length => (B.l2 r).span) hgt; omega
    obtain ⟨m', hm'⟩ := foldWrites_exists_mem (List.finRange (l2Roots T).length)
      (fun j mem => (B.l2 j).writeMem (l2SubToGlobal T j) (B.uTableBase base) (B.l2Base base j) mem)
      (B.l2Base base) (fun j => B.l2Base base j + (B.l2 j).span)
      (List.nodup_finRange _) (fun j _ mem a ha => (B.l2 j).writeMem_outside _ _ _ mem ha)
      (fun j₁ _ j₂ _ hne => hdisj j₁ j₂ hne) m10 (List.mem_finRange i)
    have hle_ut : B.l2Base base i + (B.l2 i).span ≤ B.uTableBase base := by
      unfold LargeStructure.l2Base LargeStructure.uTableBase
      have := prefix_sum_le_total (fun r : Fin (l2Roots T).length => (B.l2 r).span) i; omega
    refine TinyWA.Structure.Rep.congr (B.l2 i)
      ((B.l2 i).rep_writeMem _ (B.uTableBase base) (B.l2Base base i) m') fun a ha1 ha2 => ?_
    rw [hm12_out a (by omega)]
    exact hm' a ha1 ha2
  · intro hc
    dsimp only [m12]
    rw [ite_eq_right hc]
    exact TinyWA.rep_writeUniversalTable (thresh2 n) (B.uTableBase base) m11

theorem LargeStructure.writeMem_fits (hw : 4 ≤ w) {base : ℕ} {bg : ℕ → ℕ}
    (hbg : ∀ a, Fits w (bg a))
    (hwt_fit : ∀ u : Fin n, Fits w (wt u))
    (harena : Fits w (base + B.span)) :
    ∀ a, Fits w (B.writeMem base bg a) := by
  have hab := B.array_bounds base
  have hn_fit : Fits w n := harena.of_le (by omega)
  have hhdr_fit : ∀ v ∈ B.headerWords base, Fits w v := by
    intro v hv
    simp only [LargeStructure.headerWords, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact harena.of_le (by omega)
    · exact harena.of_le (by have := B.l0Base_add_le base; omega)
    · exact harena.of_le (by omega)
    · exact harena.of_le (by omega)
    · exact harena.of_le (by omega)
    · exact harena.of_le (by omega)
    · exact harena.of_le (by omega)
    · exact harena.of_le (by omega)
    · exact harena.of_le (by omega)
    · exact harena.of_le (by omega)
  have hdb : ∀ u : Fin n, Fits w (nodeKind T u) ∧ Fits w (nodeThresh1 T wt u) ∧
      Fits w (nodeThresh2 T wt u) ∧ Fits w (nodeL0Idx T u) ∧
      Fits w (nodeL1Idx T u) ∧ Fits w (nodeL2Idx T u) := fun u => by
    have hwt_le : ∀ v : Fin n, wt v ≤ 2 ^ w - 1 := fun v => by
      have := hwt_fit v; change wt v < 2 ^ w at this; omega
    have hd := dispatch_bounds (T := T) hwt_le u
    have hfmax : Fits w (2 ^ w - 1) := by
      change 2 ^ w - 1 < 2 ^ w; have := Nat.two_pow_pos w; omega
    exact ⟨hn_fit.of_le (by omega), hfmax.of_le hd.2.1, hfmax.of_le hd.2.2.1,
      hn_fit.of_le hd.2.2.2.1, hn_fit.of_le hd.2.2.2.2.1, hn_fit.of_le hd.2.2.2.2.2⟩
  have hmap_fit {f : Fin n → ℕ} (hf : ∀ u, Fits w (f u)) :
      ∀ v ∈ (List.finRange n).map f, Fits w v := fun v hv => by
    rcases List.mem_map.mp hv with ⟨u, _, rfl⟩; exact hf u
  unfold LargeStructure.writeMem
  have hm0 := writeRange_fits base (B.headerWords base) bg hbg hhdr_fit
  have hm1 := writeRange_fits (B.kindBase base) ((List.finRange n).map (nodeKind T)) _ hm0
    (hmap_fit fun u => (hdb u).1)
  have hm2 := writeRange_fits (B.thresh1ArrBase base) ((List.finRange n).map (nodeThresh1 T wt))
    _ hm1 (hmap_fit fun u => (hdb u).2.1)
  have hm3 := writeRange_fits (B.thresh2ArrBase base) ((List.finRange n).map (nodeThresh2 T wt))
    _ hm2 (hmap_fit fun u => (hdb u).2.2.1)
  have hm4 := writeRange_fits (B.node0ArrBase base) ((List.finRange n).map (nodeL0Idx T)) _ hm3
    (hmap_fit fun u => (hdb u).2.2.2.1)
  have hm5 := writeRange_fits (B.base1ArrBase base) ((List.finRange n).map (B.nodeL1Base base))
    _ hm4 (hmap_fit fun u => by
    unfold LargeStructure.nodeL1Base; dsimp only; split_ifs with h1 h2 h3 h4 h5
    · exact fits_zero w
    · exact harena.of_le (by have := B.l1Base_add_le base ⟨l1TreeIdxOf T u, h3⟩; omega)
    · exact fits_zero w
    · exact fits_zero w
    · exact harena.of_le (by have := B.l1Base_add_le base ⟨_, h5⟩; omega)
    · exact fits_zero w)
  have hm6 := writeRange_fits (B.node1ArrBase base) ((List.finRange n).map (nodeL1Idx T)) _ hm5
    (hmap_fit fun u => (hdb u).2.2.2.2.1)
  have hm7 := writeRange_fits (B.base2ArrBase base) ((List.finRange n).map (B.nodeL2Base base))
    _ hm6 (hmap_fit fun u => by
    unfold LargeStructure.nodeL2Base; split_ifs with h1 h2
    · exact fits_zero w
    · exact harena.of_le (by have := B.l2Base_add_le base ⟨l2TreeIdxOf T u, h2⟩; omega)
    · exact fits_zero w)
  have hm8 := writeRange_fits (B.node2ArrBase base) ((List.finRange n).map (nodeL2Idx T)) _ hm7
    (hmap_fit fun u => (hdb u).2.2.2.2.2)
  have hm9 := B.l0.writeMem_fits hw hm8 (fun i => hwt_fit _)
    (fun i => hn_fit.of_le (Nat.le_of_lt (T.macroNode (thresh1 n) i).isLt))
    (harena.of_le (B.l0Base_add_le base))
  have hm10 := foldWrites_fits (List.finRange (l1Roots T).length)
    (fun i mem => (B.l1 i).writeMem (l1PrunedToGlobal T i) (B.l1Base base i) mem)
    (fun i _ mem hmem => (B.l1 i).writeMem_fits hw hmem (fun j => hwt_fit _)
      (fun j => hn_fit.of_le (Nat.le_of_lt (T.subNode _ _).isLt))
      (harena.of_le (B.l1Base_add_le base i))) _ hm9
  have hm11 := foldWrites_fits (List.finRange (l2Roots T).length)
    (fun i mem => (B.l2 i).writeMem (l2SubToGlobal T i) (B.uTableBase base) (B.l2Base base i) mem)
    (fun i _ mem hmem => (B.l2 i).writeMem_fits hw (l2Root_size_le T i) hmem (fun j => hwt_fit _)
      (fun j => hn_fit.of_le (Nat.le_of_lt (T.subNode _ _).isLt))
      (harena.of_le (B.l2Base_add_le base i))
      (fun hc => harena.of_le (by
        have := B.uTableBase_add_le base; unfold uTableSize at this
        rw [ite_eq_right hc] at this; exact this))) _ hm10
  split_ifs with hc
  · exact hm11
  · have hrad : Fits w (TinyWA.digitRadix (thresh2 n)) := by
      have h1 := TinyWA.digitRadix_le (thresh2 n)
      have h2 := TinyWA.two_mul_le_universalTableSize (thresh2 n) (by omega)
      have h3 := B.uTableBase_add_universal_le base hc
      exact harena.of_le (by omega)
    exact TinyWA.writeUniversalTable_fits (thresh2 n) (B.uTableBase base) _ hm11 hrad

end LargeLayout

/-! ### Unified `Structure` footprint, `Rep`, and serializer -/

/-- Total word footprint of `WeightedAncestor.Structure`. -/
@[expose] def Structure.span : Structure w T wt hw_pos → ℕ
  | .small _ tiny => headerSize + tiny.span
  | .large _ body => body.span

theorem Structure.span_small (hn : n ≤ 10) (tiny : TinyWA.Structure w 10 T wt) :
    (Structure.small (hw_pos := hw_pos) hn tiny).span = 10 + tiny.span := rfl

theorem Structure.span_large (hn : 10 < n) (body : LargeStructure w T wt hw_pos hn) :
    (Structure.large hn body).span = body.span := rfl

/-- **Linear space bound** for the 3-level weighted ancestor structure: `S.span ≤ 1630 * n + 40`. -/
theorem Structure.span_le (S : Structure w T wt hw_pos) : S.span ≤ 1630 * n + 40 := by
  cases S with
  | small hn tiny =>
    have hsp := tiny.span_of_le (le_refl 10)
    dsimp only [Structure.span, headerSize]; omega
  | large hn body =>
    have := body.span_le; dsimp only [Structure.span]; omega

/-- Flat Word-RAM representation predicate for `WeightedAncestor.Structure`. -/
@[expose] def Structure.Rep : Structure w T wt hw_pos → ℕ → (ℕ → ℕ) → Prop
  | .small _ tiny, base, mem =>
      mem base = 0 ∧ mem (base + 1) = base + headerSize ∧
      tiny.Rep (fun u => u.val) 0 (base + headerSize) mem
  | .large _ body, base, mem => body.Rep base mem

theorem Structure.rep_small_iff (hn : n ≤ 10) (tiny : TinyWA.Structure w 10 T wt)
    (base : ℕ) (mem : ℕ → ℕ) :
    (Structure.small (hw_pos := hw_pos) hn tiny).Rep base mem ↔
      mem base = 0 ∧ mem (base + 1) = base + 10 ∧
      tiny.Rep (fun u => u.val) 0 (base + 10) mem := Iff.rfl

theorem Structure.rep_large_iff (hn : 10 < n) (body : LargeStructure w T wt hw_pos hn)
    (base : ℕ) (mem : ℕ → ℕ) :
    (Structure.large hn body).Rep base mem ↔ body.Rep base mem := Iff.rfl

theorem Structure.Rep.congr {S : Structure w T wt hw_pos} {base : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h : S.Rep base mem₁) (heq : ∀ a, base ≤ a → a < base + S.span → mem₂ a = mem₁ a) :
    S.Rep base mem₂ := by
  cases S with
  | small hn tiny =>
    dsimp only [Structure.Rep, Structure.span] at h heq ⊢
    obtain ⟨h0, h1, hrep⟩ := h
    refine ⟨by rw [heq base (by omega) (by unfold headerSize; omega)]; exact h0,
      by rw [heq (base + 1) (by omega) (by unfold headerSize; omega)]; exact h1,
      TinyWA.Structure.Rep.congr tiny hrep fun a ha1 ha2 => heq a (by omega) (by omega)⟩
  | large hn body =>
    exact LargeStructure.Rep.congr body h heq

/-- Flat RAM serializer for `WeightedAncestor.Structure`. -/
noncomputable def Structure.writeMem : Structure w T wt hw_pos → ℕ → (ℕ → ℕ) → ℕ → ℕ
  | .small _ tiny, base, bg =>
      let m0 := writeRange base [0, base + headerSize, 0, 0, 0, 0, 0, 0, 0, 0] bg
      tiny.writeMem (fun u => u.val) 0 (base + headerSize) m0
  | .large _ body, base, bg => body.writeMem base bg

theorem Structure.writeMem_outside (S : Structure w T wt hw_pos) (base : ℕ) (bg : ℕ → ℕ)
    {a : ℕ} (ha : a < base ∨ base + S.span ≤ a) :
    S.writeMem base bg a = bg a := by
  cases S with
  | small hn tiny =>
    dsimp only [Structure.writeMem, Structure.span] at ha ⊢
    rw [tiny.writeMem_outside _ _ _ _ (by unfold headerSize at *; omega),
        writeRange_outside base _ _ (by simp [headerSize] at *; omega)]
  | large hn body =>
    exact body.writeMem_outside base bg ha

theorem Structure.rep_writeMem (S : Structure w T wt hw_pos) (base : ℕ) (bg : ℕ → ℕ) :
    S.Rep base (S.writeMem base bg) := by
  cases S with
  | small hn tiny =>
    dsimp only [Structure.Rep, Structure.writeMem]
    set m0 := writeRange base [0, base + headerSize, 0, 0, 0, 0, 0, 0, 0, 0] bg
    refine ⟨?_, ?_, tiny.rep_writeMem _ 0 (base + headerSize) m0⟩
    · rw [tiny.writeMem_outside _ _ _ _ (Or.inl (by unfold headerSize; omega))]
      simpa using writeRange_get base [0, base + headerSize, 0, 0, 0, 0, 0, 0, 0, 0] bg (i := 0)
        (by simp)
    · rw [tiny.writeMem_outside _ _ _ _ (Or.inl (by unfold headerSize; omega))]
      simpa using writeRange_get base [0, base + headerSize, 0, 0, 0, 0, 0, 0, 0, 0] bg (i := 1)
        (by simp)
  | large hn body =>
    exact body.rep_writeMem base bg

theorem Structure.writeMem_fits (hw : 4 ≤ w) (S : Structure w T wt hw_pos)
    {base : ℕ} {bg : ℕ → ℕ}
    (hbg : ∀ a, Fits w (bg a))
    (hwt_fit : ∀ u : Fin n, Fits w (wt u))
    (harena : Fits w (base + S.span)) :
    ∀ a, Fits w (S.writeMem base bg a) := by
  cases S with
  | small hn tiny =>
    dsimp only [Structure.writeMem, Structure.span] at harena ⊢
    have hhdr : ∀ v ∈ [0, base + headerSize, 0, 0, 0, 0, 0, 0, 0, 0], Fits w v := by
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
    have hn_fit : Fits w n := by
      have hsp := tiny.span_of_le (le_refl 10)
      exact harena.of_le (by unfold headerSize at *; omega)
    exact tiny.writeMem_fits hw hn hm0 hwt_fit (fun u => hn_fit.of_le (Nat.le_of_lt u.isLt))
      (harena.of_le (by omega)) (fun h => absurd (le_refl 10) h)
  | large hn body =>
    exact body.writeMem_fits hw hbg hwt_fit harena

end Layout

end Papers.arxiv_2606_31030.WeightedAncestor
