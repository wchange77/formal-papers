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

public import Papers.arxiv_2606_31030.WeightedAncestor
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Long-Path Decomposition, Doubled Ladders, and Jump Pointers

This module constructs a deterministic `O(N)`-space, `O(1)`-time word-RAM Level Ancestor data
structure on any rooted tree `RootedTree N`, following the Bender–Farach-Colton long-path ladder,
macro-leaf jump pointer, and universal micro-tree table architecture (used by the Belazzougui–Cunial
CDAWG grammar prefix extractor in `CDAWGGrammar.lean`).

## Main definitions

* `Papers.arxiv_2606_31030.LevelAncestor.height`, `longChild`, `longTop`, `longBot`: long-path
  decomposition of a rooted tree.
* `Papers.arxiv_2606_31030.LevelAncestor.LadderJump`: doubled ladders + macro-leaf jump pointers
  in `8 * m + (#leaves) * (Nat.log 2 m + 1) + 8` words.
* `Papers.arxiv_2606_31030.LevelAncestor.LJRep`, `ljWriteMem`: flat word-RAM realization.

## Main results

* `Papers.arxiv_2606_31030.LevelAncestor.ladder_jump_correct`: doubling + ladder exactness.
* `Papers.arxiv_2606_31030.LevelAncestor.ljSpan_le`, `ljRep_writeMem`, `ljWriteMem_fits`:
  space bound and bounded flat word-RAM realization.
-/

public section

namespace Papers.arxiv_2606_31030.LevelAncestor

open Cslib.WordRAM
open Papers.arxiv_2606_31030.DistPred
open Papers.arxiv_2606_31030.WeightedAncestor
open Finset

/-! ## Long-path decomposition and doubled ladders -/

section LongPath

variable {m : ℕ} (T : RootedTree m)

/-- Height of `u` in `T`: maximum distance from `u` down to a leaf in `T.subtree u`. -/
def height (u : Fin m) : ℕ := (T.subtree u).sup T.depth - T.depth u

theorem depth_le_sup_subtree (u : Fin m) : T.depth u ≤ (T.subtree u).sup T.depth :=
  Finset.le_sup (f := T.depth) (T.mem_subtree_self u)

theorem depth_le_depth_add_height {a u : Fin m} (h : T.IsAncestor a u) :
    T.depth u ≤ T.depth a + height T a := by
  have hmem : u ∈ T.subtree a := T.mem_subtree_iff.mpr h
  have hle : T.depth u ≤ (T.subtree a).sup T.depth := Finset.le_sup (f := T.depth) hmem
  have hbase := depth_le_sup_subtree T a
  unfold height; omega

theorem height_le_of_isAncestor {a u : Fin m} (h : T.IsAncestor a u) :
    height T u ≤ height T a := by
  have hsub : T.subtree u ⊆ T.subtree a := fun x hx =>
    T.mem_subtree_iff.mpr (T.isAncestor_trans h (T.mem_subtree_iff.mp hx))
  have hsup : (T.subtree u).sup T.depth ≤ (T.subtree a).sup T.depth := Finset.sup_mono hsub
  have hd := h.1
  unfold height; omega

theorem height_child_lt {u c : Fin m} (hc : c ∈ T.children u) :
    height T c + 1 ≤ height T u := by
  have hne : c ≠ T.root := (T.mem_children_iff.mp hc).1
  have hpar : T.parent c = u := (T.mem_children_iff.mp hc).2
  have hdp := T.depth_parent c hne; rw [hpar] at hdp
  have hanc : T.IsAncestor u c := by rw [← hpar]; exact T.isAncestor_parent c
  have hsup : (T.subtree c).sup T.depth ≤ (T.subtree u).sup T.depth :=
    Finset.sup_mono fun x hx =>
      T.mem_subtree_iff.mpr (T.isAncestor_trans hanc (T.mem_subtree_iff.mp hx))
  have hbase := depth_le_sup_subtree T c
  unfold height; omega

theorem height_eq_zero_of_isLeaf {u : Fin m} (hl : T.isLeaf u = true) : height T u = 0 := by
  have hle : (T.subtree u).sup T.depth ≤ T.depth u := by
    refine Finset.sup_le fun v hv => ?_
    rw [T.mem_subtree_iff] at hv
    by_contra hgt
    have hne : v ≠ u := by intro heq; subst heq; omega
    obtain ⟨k, hk⟩ := T.isAncestor_iff_exists.mp hv
    have hk_pos : 0 < T.depth v - T.depth u := by omega
    let c := T.ancestor (T.depth v - T.depth u - 1) v
    have hpc : T.parent c = u := by
      have h1 : T.parent c = T.ancestor (T.depth v - T.depth u) v := by
        dsimp [c]; rw [← RootedTree.ancestor_succ']; congr 1; omega
      rw [h1, hv.2]
    have hcne : c ≠ T.root := by
      intro hcr
      have h2 : T.depth c + (T.depth v - T.depth u - 1) = T.depth v :=
        T.depth_ancestor_of_le (by omega)
      rw [hcr, T.depth_root] at h2; omega
    have hcmem : c ∈ T.children u := T.mem_children_iff.mpr ⟨hcne, hpc⟩
    rw [T.isLeaf_iff] at hl; rw [hl] at hcmem; exact Finset.notMem_empty c hcmem
  unfold height; omega

theorem exists_long_child {u : Fin m} (hnl : T.isLeaf u = false) :
    ∃ c ∈ T.children u, height T c + 1 = height T u := by
  have hne_ch : (T.children u).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp; have := (T.isLeaf_iff u).mpr hemp; rw [this] at hnl; exact Bool.noConfusion hnl
  obtain ⟨c0, hc0⟩ := hne_ch
  have hsub_ne : (T.subtree u).Nonempty := ⟨u, T.mem_subtree_self u⟩
  obtain ⟨w, hw_mem, hw_eq⟩ := Finset.exists_mem_eq_sup (T.subtree u) hsub_ne T.depth
  have hanc_w : T.IsAncestor u w := T.mem_subtree_iff.mp hw_mem
  have hdepth_gt : T.depth u < T.depth w := by
    have h1 := height_child_lt T hc0
    have h2 := depth_le_sup_subtree T u
    unfold height at h1; rw [hw_eq] at h1; omega
  let c := T.ancestor (T.depth w - T.depth u - 1) w
  have hdc : T.depth c = T.depth u + 1 := by
    have h2 : T.depth c + (T.depth w - T.depth u - 1) = T.depth w :=
      T.depth_ancestor_of_le (by omega)
    omega
  have hpc : T.parent c = u := by
    have h1 : T.parent c = T.ancestor (T.depth w - T.depth u) w := by
      dsimp [c]; rw [← RootedTree.ancestor_succ']; congr 1; omega
    rw [h1, hanc_w.2]
  have hcne : c ≠ T.root := by intro hr; rw [hr, T.depth_root] at hdc; omega
  have hcmem : c ∈ T.children u := T.mem_children_iff.mpr ⟨hcne, hpc⟩
  have hcw : T.IsAncestor c w := by
    refine ⟨by omega, ?_⟩
    have : T.depth w - T.depth c = T.depth w - T.depth u - 1 := by omega
    rw [this]
  have hle1 := height_child_lt T hcmem
  have hle2 := depth_le_depth_add_height T hcw
  have hbase := depth_le_sup_subtree T u
  have hhu : height T u = T.depth w - T.depth u := by unfold height; rw [hw_eq]
  exact ⟨c, hcmem, by omega⟩

/-- Chosen height-maximizing child of `u` (or `none` if `u` is a leaf). -/
def longChild (u : Fin m) : Option (Fin m) :=
  ((List.finRange m).filter (fun c =>
    decide (c ∈ T.children u ∧ height T c + 1 = height T u))).head?

theorem longChild_spec {u c : Fin m} (h : longChild T u = some c) :
    c ∈ T.children u ∧ height T c + 1 = height T u := by
  have hmem := List.mem_of_head? h
  simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at hmem
  exact hmem

theorem longChild_eq_none_iff (u : Fin m) : longChild T u = none ↔ T.isLeaf u = true := by
  constructor
  · intro h
    by_contra hnl
    have hnl' : T.isLeaf u = false := Bool.eq_false_iff.mpr hnl
    obtain ⟨c, hc1, hc2⟩ := exists_long_child T hnl'
    have hmem : c ∈ (List.finRange m).filter
        (fun x => decide (x ∈ T.children u ∧ height T x + 1 = height T u)) := by
      simp [hc1, hc2]
    have hne : ((List.finRange m).filter
        (fun x => decide (x ∈ T.children u ∧ height T x + 1 = height T u))) ≠ [] :=
      List.ne_nil_of_mem hmem
    unfold longChild at h
    exact hne (List.head?_eq_none_iff.mp h)
  · intro hl
    unfold longChild
    rw [List.head?_eq_none_iff, List.filter_eq_nil_iff]
    intro c _
    simp only [decide_eq_true_eq, not_and]
    intro hc; rw [T.isLeaf_iff] at hl; rw [hl] at hc; exact (Finset.notMem_empty c hc).elim

/-- `true` iff `(parent u, u)` is a long edge. -/
def isLongEdge (u : Fin m) : Bool := decide (u ≠ T.root ∧ longChild T (T.parent u) = some u)

/-- `true` iff `u` is the top of its long path. -/
def isLongTop (u : Fin m) : Bool := !isLongEdge T u

private def longTopWalk : ℕ → Fin m → Fin m
  | 0, u => u
  | k + 1, u => if isLongEdge T u then longTopWalk k (T.parent u) else u

/-- Top vertex of the long path containing `u`. -/
def longTop (u : Fin m) : Fin m := longTopWalk T (T.depth u) u

private def longBotWalk : ℕ → Fin m → Fin m
  | 0, u => u
  | k + 1, u => match longChild T u with
    | none => u
    | some c => longBotWalk k c

/-- Bottom leaf of the long path containing `u`. -/
def longBot (u : Fin m) : Fin m := longBotWalk T (height T u) u

private theorem longTopWalk_spec :
    ∀ k (u : Fin m), T.depth u = k →
      T.IsAncestor (longTopWalk T k u) u ∧
      isLongTop T (longTopWalk T k u) = true ∧
      (∀ v, T.IsAncestor (longTopWalk T k u) v → T.IsAncestor v u →
        v ≠ longTopWalk T k u → isLongEdge T v = true) := by
  intro k
  induction k with
  | zero =>
    intro u hu
    have hr : u = T.root := (T.depth_eq_zero_iff u).mp hu
    subst hr
    refine ⟨T.isAncestor_refl _, by simp [longTopWalk, isLongTop, isLongEdge], ?_⟩
    intro v hv1 hv2 hne
    have := hv2.1; rw [T.depth_root] at this
    exact absurd ((T.depth_eq_zero_iff v).mp (by omega)) hne
  | succ k ih =>
    intro u hu
    have hne : u ≠ T.root := by intro hr; subst hr; rw [T.depth_root] at hu; omega
    have hdp : T.depth (T.parent u) = k := by have := T.depth_parent u hne; omega
    unfold longTopWalk
    by_cases he : isLongEdge T u = true
    · rw [ite_eq_left he]
      have hrec := ih (T.parent u) hdp
      refine ⟨T.isAncestor_trans hrec.1 (T.isAncestor_parent u), hrec.2.1, fun v hv1 hv2 hvn => ?_⟩
      by_cases hvu : v = u
      · subst hvu; exact he
      · exact hrec.2.2 v hv1 (T.isAncestor_parent_of_strict hv2 hvu) hvn
    · rw [ite_eq_right he]
      have hf : isLongEdge T u = false := Bool.eq_false_iff.mpr he
      refine ⟨T.isAncestor_refl _, by simp [isLongTop, hf], fun v hv1 hv2 hvn => ?_⟩
      exact absurd (T.isAncestor_antisymm hv2 hv1) hvn

theorem longTop_spec (u : Fin m) :
    T.IsAncestor (longTop T u) u ∧
    isLongTop T (longTop T u) = true ∧
    (∀ v, T.IsAncestor (longTop T u) v → T.IsAncestor v u →
      v ≠ longTop T u → isLongEdge T v = true) :=
  longTopWalk_spec T (T.depth u) u rfl

private theorem longBotWalk_spec :
    ∀ h (u : Fin m), height T u = h →
      T.IsAncestor u (longBotWalk T h u) ∧
      T.isLeaf (longBotWalk T h u) = true ∧
      T.depth (longBotWalk T h u) = T.depth u + h ∧
      (∀ v, T.IsAncestor u v → T.IsAncestor v (longBotWalk T h u) →
        v ≠ u → isLongEdge T v = true) := by
  intro h
  induction h with
  | zero =>
    intro u hu
    have hl : T.isLeaf u = true := by
      by_contra hnl
      obtain ⟨c, hc1, hc2⟩ := exists_long_child T (Bool.eq_false_iff.mpr hnl)
      omega
    refine ⟨T.isAncestor_refl _, hl, by simp [longBotWalk], fun v hv1 hv2 hne => ?_⟩
    exact absurd (T.isAncestor_antisymm hv2 hv1) hne
  | succ h ih =>
    intro u hu
    have hnl : T.isLeaf u = false := by
      by_contra hlf
      have hl : T.isLeaf u = true := by cases hx : T.isLeaf u <;> simp_all
      have := height_eq_zero_of_isLeaf T hl; omega
    unfold longBotWalk
    cases hc : longChild T u with
    | none =>
      have := (longChild_eq_none_iff T u).mp hc
      rw [this] at hnl; exact Bool.noConfusion hnl
    | some c =>
      have ⟨hcmem, hch⟩ := longChild_spec T hc
      have ⟨hcne, hcpar⟩ := T.mem_children_iff.mp hcmem
      have hdp := T.depth_parent c hcne; rw [hcpar] at hdp
      have hce : isLongEdge T c = true := by simp [isLongEdge, hcne, hcpar, hc]
      have hrec := ih c (by omega)
      have hrec_d := hrec.2.2.1
      have huc : T.IsAncestor u c := by rw [← hcpar]; exact T.isAncestor_parent c
      refine ⟨T.isAncestor_trans huc hrec.1, hrec.2.1, ?_, fun v hv1 hv2 hvn => ?_⟩
      · dsimp only; omega
      by_cases hvc : v = c
      · subst hvc; exact hce
      · have hcv : T.IsAncestor c v := by
          have hd_gt : T.depth u < T.depth v := by
            have := hv1.1
            by_contra hle
            have : v = u := by
              have h1 := hv1.2
              have : T.depth v - T.depth u = 0 := by omega
              rw [this, RootedTree.ancestor_zero] at h1; exact h1
            exact hvn this
          exact (T.isAncestor_iff_depth_le_of_ancestors hrec.1 hv2).mpr (by omega)
        exact hrec.2.2.2 v hcv hv2 hvc

theorem longBot_spec (u : Fin m) :
    T.IsAncestor u (longBot T u) ∧
    T.isLeaf (longBot T u) = true ∧
    T.depth (longBot T u) = T.depth u + height T u ∧
    (∀ v, T.IsAncestor u v → T.IsAncestor v (longBot T u) →
      v ≠ u → isLongEdge T v = true) :=
  longBotWalk_spec T (height T u) u rfl

theorem longTop_longBot (u : Fin m) : longTop T (longBot T u) = longTop T u := by
  have ht1 := longTop_spec T u
  have hb := longBot_spec T u
  have ht2 := longTop_spec T (longBot T u)
  have hanc_top : T.IsAncestor (longTop T u) (longBot T u) := T.isAncestor_trans ht1.1 hb.1
  by_contra hne
  by_cases hd : T.depth (longTop T (longBot T u)) ≤ T.depth (longTop T u)
  · have hanc : T.IsAncestor (longTop T (longBot T u)) (longTop T u) :=
      (T.isAncestor_iff_depth_le_of_ancestors ht2.1 hanc_top).mpr hd
    have he := ht2.2.2 (longTop T u) hanc hanc_top (Ne.symm hne)
    have hnt := ht1.2.1; simp [isLongTop, he] at hnt
  · have hanc : T.IsAncestor (longTop T u) (longTop T (longBot T u)) :=
      (T.isAncestor_iff_depth_le_of_ancestors hanc_top ht2.1).mpr (by omega)
    have he : isLongEdge T (longTop T (longBot T u)) = true := by
      by_cases hdu : T.depth (longTop T (longBot T u)) ≤ T.depth u
      · exact ht1.2.2 _ hanc ((T.isAncestor_iff_depth_le_of_ancestors ht2.1 hb.1).mpr hdu) hne
      · have huv : T.IsAncestor u (longTop T (longBot T u)) :=
          (T.isAncestor_iff_depth_le_of_ancestors hb.1 ht2.1).mpr (by omega)
        have hne_u : longTop T (longBot T u) ≠ u := by intro h; rw [h] at hdu; omega
        exact hb.2.2.2 _ huv ht2.1 hne_u
    have hnt := ht2.2.1; simp [isLongTop, he] at hnt

theorem longBot_longTop (u : Fin m) : longBot T (longTop T u) = longBot T u := by
  have ht := longTop_spec T u
  have hb1 := longBot_spec T (longTop T u)
  have hb2 := longBot_spec T u
  have hwalk : ∀ k (x y : Fin m), T.depth x = T.depth y →
      T.IsAncestor (longTop T u) x → T.IsAncestor x (longBot T (longTop T u)) →
      T.IsAncestor (longTop T u) y → T.IsAncestor y (longBot T u) →
      T.depth x - T.depth (longTop T u) = k → x = y := by
    intro k
    induction k with
    | zero =>
      intro x y _ hx1 _ hy1 _ hk
      have hx : x = longTop T u := by
        have h := hx1.2; rw [hk, RootedTree.ancestor_zero] at h; exact h
      have hy : y = longTop T u := by
        have h := hy1.2; have : T.depth y - T.depth (longTop T u) = 0 := by omega
        rw [this, RootedTree.ancestor_zero] at h; exact h
      rw [hx, hy]
    | succ k ih =>
      intro x y hdeq hx1 hx2 hy1 hy2 hk
      have hxne : x ≠ longTop T u := by intro h; subst h; omega
      have hyne : y ≠ longTop T u := by intro h; subst h; omega
      have hxe : isLongEdge T x = true := hb1.2.2.2 x hx1 hx2 hxne
      have hye : isLongEdge T y = true := by
        by_cases hxu : T.depth y ≤ T.depth u
        · exact ht.2.2 y hy1 ((T.isAncestor_iff_depth_le_of_ancestors hy2 hb2.1).mpr hxu) hyne
        · have huy : T.IsAncestor u y :=
            (T.isAncestor_iff_depth_le_of_ancestors hb2.1 hy2).mpr (by omega)
          exact hb2.2.2.2 y huy hy2 (by intro h; subst h; omega)
      simp only [isLongEdge, decide_eq_true_eq] at hxe hye
      have hpx := T.depth_parent x hxe.1
      have hpy := T.depth_parent y hye.1
      have hpx1 := T.isAncestor_parent_of_strict hx1 hxne.symm
      have hpy1 := T.isAncestor_parent_of_strict hy1 hyne.symm
      have hpar_eq : T.parent x = T.parent y := ih (T.parent x) (T.parent y) (by omega)
        hpx1 (T.isAncestor_trans (T.isAncestor_parent x) hx2)
        hpy1 (T.isAncestor_trans (T.isAncestor_parent y) hy2) (by omega)
      rw [hpar_eq] at hxe
      have hs := hxe.2.symm.trans hye.2
      exact Option.some.inj hs
  have hmin : min (T.depth (longBot T (longTop T u))) (T.depth (longBot T u)) ≥
      T.depth (longTop T u) := by
    have := hb1.1.1; have := (T.isAncestor_trans ht.1 hb2.1).1; omega
  let d := min (T.depth (longBot T (longTop T u))) (T.depth (longBot T u))
  have hd_ge : T.depth (longTop T u) ≤ d := hmin
  let x := T.levelAncestor (longBot T (longTop T u)) d
  let y := T.levelAncestor (longBot T u) d
  have hdx : T.depth x = d := T.depth_levelAncestor (Nat.min_le_left _ _)
  have hdy : T.depth y = d := T.depth_levelAncestor (Nat.min_le_right _ _)
  have hxy : x = y := hwalk (d - T.depth (longTop T u)) x y (by omega)
    ((T.isAncestor_iff_depth_le_of_ancestors hb1.1
      (T.isAncestor_levelAncestor _ _)).mpr (by rw [hdx]; exact hd_ge))
    (T.isAncestor_levelAncestor _ _)
    ((T.isAncestor_iff_depth_le_of_ancestors (T.isAncestor_trans ht.1 hb2.1)
      (T.isAncestor_levelAncestor _ _)).mpr (by rw [hdy]; exact hd_ge))
    (T.isAncestor_levelAncestor _ _) (by omega)
  by_cases hle : T.depth (longBot T (longTop T u)) ≤ T.depth (longBot T u)
  · have hx_eq : x = longBot T (longTop T u) := by
      have hd' : d = T.depth (longBot T (longTop T u)) := Nat.min_eq_left hle
      dsimp [x]; rw [hd', T.levelAncestor_self]
    rw [hx_eq] at hxy
    have hanc : T.IsAncestor (longBot T (longTop T u)) (longBot T u) := by
      rw [hxy]; exact T.isAncestor_levelAncestor _ _
    by_contra hne
    have hgt : T.depth (longBot T (longTop T u)) < T.depth (longBot T u) := by
      have := hanc.1
      by_contra hge
      have h := hanc.2; have : T.depth (longBot T u) - T.depth (longBot T (longTop T u)) = 0 := by
        omega
      rw [this, RootedTree.ancestor_zero] at h; exact hne h.symm
    have hhz := height_eq_zero_of_isLeaf T hb1.2.1
    have := depth_le_depth_add_height T hanc; omega
  · have hy_eq : y = longBot T u := by
      have hd' : d = T.depth (longBot T u) := Nat.min_eq_right (by omega)
      dsimp [y]; rw [hd', T.levelAncestor_self]
    rw [hy_eq] at hxy
    have hanc : T.IsAncestor (longBot T u) (longBot T (longTop T u)) := by
      rw [← hxy]; exact T.isAncestor_levelAncestor _ _
    have hhz := height_eq_zero_of_isLeaf T hb2.2.1
    have := depth_le_depth_add_height T hanc; omega

theorem sum_longPathLen_eq :
    ∑ top ∈ Finset.univ.filter (fun u : Fin m => isLongTop T u = true),
      (height T top + 1) = m := by
  have hpart : ∑ top ∈ Finset.univ.filter (fun u : Fin m => isLongTop T u = true),
      (Finset.univ.filter (fun v : Fin m => longTop T v = top)).card = m := by
    rw [← Finset.card_biUnion]
    · have huniv : (Finset.univ.filter (fun u : Fin m => isLongTop T u = true)).biUnion
          (fun top => Finset.univ.filter (fun v : Fin m => longTop T v = top)) = Finset.univ := by
        ext v; simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact ⟨longTop T v, (longTop_spec T v).2.1, rfl⟩
      rw [huniv]; simp
    · intro a _ b _ hab
      change Disjoint _ _
      rw [Finset.disjoint_left]; intro v hv1 hv2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv1 hv2
      exact hab (hv1.symm.trans hv2)
  refine Eq.trans ?_ hpart
  refine Finset.sum_congr rfl fun top htop => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htop
  have hb := longBot_spec T top
  have hcard : (Finset.univ.filter (fun v : Fin m => longTop T v = top)).card =
      (Finset.range (height T top + 1)).card := by
    refine Finset.card_bij (fun v _ => T.depth v - T.depth top) ?_ ?_ ?_
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      have htv := longTop_spec T v; rw [hv] at htv
      have hdv := depth_le_depth_add_height T htv.1
      simp only [Finset.mem_range]; omega
    · intro v₁ hv₁ v₂ hv₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv₁ hv₂
      have ht1 := longTop_spec T v₁; rw [hv₁] at ht1
      have ht2 := longTop_spec T v₂; rw [hv₂] at ht2
      have hb1 : T.IsAncestor v₁ (longBot T top) := by
        have := longBot_longTop T v₁; rw [hv₁] at this; rw [this]; exact (longBot_spec T v₁).1
      have hb2 : T.IsAncestor v₂ (longBot T top) := by
        have := longBot_longTop T v₂; rw [hv₂] at this; rw [this]; exact (longBot_spec T v₂).1
      have hdeq : T.depth v₁ = T.depth v₂ := by have := ht1.1.1; have := ht2.1.1; omega
      have h1 := hb1.2; have h2 := hb2.2; rw [hdeq] at h1; exact h1.symm.trans h2
    · intro k hk
      simp only [Finset.mem_range] at hk
      let v := T.levelAncestor (longBot T top) (T.depth top + k)
      have hdv : T.depth v = T.depth top + k := T.depth_levelAncestor (by omega)
      have hvb : T.IsAncestor v (longBot T top) := T.isAncestor_levelAncestor _ _
      have htv : T.IsAncestor top v :=
        (T.isAncestor_iff_depth_le_of_ancestors hb.1 hvb).mpr (by omega)
      have hlt_top : longTop T top = top := by
        have h := longTop_spec T top
        by_contra hne
        have he := h.2.2 top h.1 (T.isAncestor_refl top) (Ne.symm hne)
        simp [isLongTop, he] at htop
      have hlt_v : longTop T v = top := by
        have hv_lt := longTop_spec T v
        have hblt := longTop_longBot T top; rw [hlt_top] at hblt
        by_contra hne
        by_cases hd : T.depth (longTop T v) ≤ T.depth top
        · have hanc : T.IsAncestor (longTop T v) top :=
            (T.isAncestor_iff_depth_le_of_ancestors hv_lt.1 htv).mpr hd
          have he := hv_lt.2.2 top hanc htv (Ne.symm hne)
          simp [isLongTop, he] at htop
        · have hanc : T.IsAncestor top (longTop T v) :=
            (T.isAncestor_iff_depth_le_of_ancestors htv hv_lt.1).mpr (by omega)
          have he := hb.2.2.2 (longTop T v) hanc (T.isAncestor_trans hv_lt.1 hvb) hne
          have hnt := hv_lt.2.1; simp [isLongTop, he] at hnt
      refine ⟨v, by simp [hlt_v], by omega⟩
  rw [hcard, Finset.card_range]

/-! ## Doubled ladders and jump pointers (`LadderJump`) -/

/-- Canonical list of all long-path tops of `T`. -/
def longTops : List (Fin m) := (List.finRange m).filter (isLongTop T)

/-- Number of long paths of `T`. -/
def numLongPaths : ℕ := (longTops T).length

theorem longTops_nodup : (longTops T).Nodup := (List.nodup_finRange m).filter _

theorem mem_longTops_iff (u : Fin m) : u ∈ longTops T ↔ isLongTop T u = true := by
  simp [longTops]

/-- The `p`-th long-path top. -/
def longTopOf (p : Fin (numLongPaths T)) : Fin m := (longTops T)[p.val]'p.isLt

theorem isLongTop_longTopOf (p : Fin (numLongPaths T)) : isLongTop T (longTopOf T p) = true :=
  (mem_longTops_iff T _).mp (List.getElem_mem p.isLt)

/-- Long-path index of `u`. -/
def longPathIdOf (u : Fin m) : ℕ := (longTops T).idxOf (longTop T u)

theorem longPathIdOf_lt (u : Fin m) : longPathIdOf T u < numLongPaths T :=
  List.idxOf_lt_length_iff.mpr ((mem_longTops_iff T _).mpr (longTop_spec T u).2.1)

theorem longTopOf_longPathIdOf (u : Fin m) :
    longTopOf T ⟨longPathIdOf T u, longPathIdOf_lt T u⟩ = longTop T u :=
  List.getElem_idxOf (longPathIdOf_lt T u)

/-- Minimum depth stored on the doubled ladder of long path `top`. -/
def ladMinDepth (top : Fin m) : ℕ := T.depth top - (height T top + 1)

/-- Vertices stored on the doubled ladder of long path `top` (`≤ 2 * (height top + 1)`). -/
def ladLen (top : Fin m) : ℕ := T.depth top + height T top + 1 - ladMinDepth T top

theorem ladLen_le (top : Fin m) : ladLen T top ≤ 2 * (height T top + 1) := by
  unfold ladLen ladMinDepth; omega

/-- Word list for the doubled ladder of long path `p` (translated by `toGlobal`). -/
def ladderWords (toGlobal : Fin m → ℕ) (p : Fin (numLongPaths T)) : List ℕ :=
  let top := longTopOf T p
  (List.range (ladLen T top)).map fun k =>
    toGlobal (T.levelAncestor (longBot T top) (ladMinDepth T top + k))

theorem ladderWords_length (toGlobal : Fin m → ℕ) (p : Fin (numLongPaths T)) :
    (ladderWords T toGlobal p).length = ladLen T (longTopOf T p) := by
  simp [ladderWords]

theorem sum_ladLen_le :
    ∑ p : Fin (numLongPaths T), ladLen T (longTopOf T p) ≤ 2 * m := by
  have hbij : ∑ p : Fin (numLongPaths T), (height T (longTopOf T p) + 1) =
      ∑ top ∈ Finset.univ.filter (fun u : Fin m => isLongTop T u = true),
        (height T top + 1) := by
    refine Finset.sum_bij (fun p _ => longTopOf T p) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p _; simp [isLongTop_longTopOf]
    · intro p₁ _ p₂ _ heq
      exact Fin.ext (congrArg Fin.val
        ((List.nodup_iff_injective_getElem.mp (longTops_nodup T)) heq))
    · intro top htop
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htop
      have hlt : (longTops T).idxOf top < numLongPaths T :=
        List.idxOf_lt_length_iff.mpr ((mem_longTops_iff T top).mpr htop)
      exact ⟨⟨(longTops T).idxOf top, hlt⟩, Finset.mem_univ _, List.getElem_idxOf hlt⟩
  calc ∑ p : Fin (numLongPaths T), ladLen T (longTopOf T p)
      ≤ ∑ p : Fin (numLongPaths T), 2 * (height T (longTopOf T p) + 1) :=
        Finset.sum_le_sum fun p _ => ladLen_le T _
    _ = 2 * ∑ p : Fin (numLongPaths T), (height T (longTopOf T p) + 1) :=
        (Finset.mul_sum _ _ _).symm
    _ = 2 * m := by rw [hbij, sum_longPathLen_eq T]

/-- Canonical list of all leaves of `T`. -/
def leafList : List (Fin m) := (List.finRange m).filter (fun u => T.isLeaf u)

/-- Number of leaves of `T`. -/
def numLeaves : ℕ := (leafList T).length

theorem leafList_nodup : (leafList T).Nodup := (List.nodup_finRange m).filter _

theorem mem_leafList_iff (u : Fin m) : u ∈ leafList T ↔ T.isLeaf u = true := by
  simp [leafList]

theorem numLeaves_eq_card :
    numLeaves T = (Finset.univ.filter (fun u : Fin m => T.isLeaf u = true)).card := by
  unfold numLeaves
  rw [← List.toFinset_card_of_nodup (leafList_nodup T)]
  congr 1; ext u; simp [mem_leafList_iff]

/-- The `i`-th leaf of `T`. -/
def leafOf (i : Fin (numLeaves T)) : Fin m := (leafList T)[i.val]'i.isLt

/-- Leaf index of `longBot T u` in `Fin (numLeaves T)`. -/
def leafIdOf (u : Fin m) : ℕ := (leafList T).idxOf (longBot T u)

theorem leafIdOf_lt (u : Fin m) : leafIdOf T u < numLeaves T :=
  List.idxOf_lt_length_iff.mpr ((mem_leafList_iff T _).mpr (longBot_spec T u).2.1)

theorem leafOf_leafIdOf (u : Fin m) : leafOf T ⟨leafIdOf T u, leafIdOf_lt T u⟩ = longBot T u :=
  List.getElem_idxOf (leafIdOf_lt T u)

/-- Jump-pointer table stride per leaf: `Nat.log 2 m + 1`. -/
@[expose] def jumpStride (m : ℕ) : ℕ := Nat.log 2 m + 1

/-- Jump-pointer row for leaf `i`: `[ancestor (2^0) ℓ, ..., ancestor (2^(J-1)) ℓ]`. -/
def leafJumpRow (i : Fin (numLeaves T)) : List ℕ :=
  (List.range (jumpStride m)).map fun j => (T.ancestor (2 ^ j) (leafOf T i)).val

/-- **Core Bender–Farach-Colton ladder + jump-pointer correctness theorem**:
For any `u : Fin m` and `d < T.depth u`, let `ℓ = longBot T u`, `k = T.depth ℓ - d`,
`j = k.log2`, `w = T.ancestor (2 ^ j) ℓ`, and `top = longTop T w`. Then:
1. `j < jumpStride m`;
2. `ladMinDepth T top ≤ d` and `d - ladMinDepth T top < ladLen T top`;
3. `(ladderWords T toGlobal ⟨longPathIdOf T w, _⟩)[d - ladMinDepth T top]` equals
   `toGlobal (T.levelAncestor u d)`. -/
theorem ladder_jump_correct (toGlobal : Fin m → ℕ) {u : Fin m} {d : ℕ} (hd : d < T.depth u) :
    let ℓ := longBot T u
    let k := T.depth ℓ - d
    let j := k.log2
    let w := T.ancestor (2 ^ j) ℓ
    let p : Fin (numLongPaths T) := ⟨longPathIdOf T w, longPathIdOf_lt T w⟩
    let top := longTopOf T p
    1 ≤ k ∧ j < jumpStride m ∧
    ladMinDepth T top ≤ d ∧ d - ladMinDepth T top < ladLen T top ∧
    (∀ h : d - ladMinDepth T top < ladLen T top,
      (ladderWords T toGlobal p)[d - ladMinDepth T top]'(by
        rw [ladderWords_length]; exact h) = toGlobal (T.levelAncestor u d)) := by
  intro ℓ k j w p top
  have hb := longBot_spec T u
  have hd_le_l : T.depth u ≤ T.depth ℓ := hb.1.1
  have hk_pos : 1 ≤ k := by omega
  have hk_lt_m : k < m := by have := T.depth_lt ℓ; omega
  have hj_eq : j = Nat.log 2 k := by simp [j, Nat.log2_eq_log_two]
  have hj_lt : j < jumpStride m := by
    unfold jumpStride; rw [hj_eq]
    have := Nat.log_mono_right (b := 2) (le_of_lt hk_lt_m); omega
  have hpow_le : 2 ^ j ≤ k := by rw [hj_eq]; exact Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : k < 2 ^ (j + 1) := by rw [hj_eq]; exact Nat.lt_pow_succ_log_self (by omega) k
  have hdw0 : T.depth w + 2 ^ j = T.depth ℓ := T.depth_ancestor_of_le (by omega)
  have hdw : T.depth w = T.depth ℓ - 2 ^ j := by omega
  have hwl : T.IsAncestor w ℓ := by
    refine ⟨by omega, ?_⟩
    have : T.depth ℓ - T.depth w = 2 ^ j := by omega
    rw [this]
  have hhw : 2 ^ j ≤ height T w := by
    have := depth_le_depth_add_height T hwl; omega
  have htop_eq : top = longTop T w := longTopOf_longPathIdOf T w
  have htw := longTop_spec T w
  have hht_ge : height T w ≤ height T top := by rw [htop_eq]; exact height_le_of_isAncestor T htw.1
  have htop_d : T.depth top ≤ T.depth w := by rw [htop_eq]; exact htw.1.1
  have hd_w_diff : T.depth w - d < 2 ^ j := by rw [pow_succ] at hlt_pow; omega
  have hmin_le : ladMinDepth T top ≤ d := by
    unfold ladMinDepth; omega
  have hoff_lt : d - ladMinDepth T top < ladLen T top := by
    unfold ladLen ladMinDepth
    have : d ≤ T.depth w := by omega
    have : T.depth w ≤ T.depth top + height T top := by
      rw [htop_eq]; exact depth_le_depth_add_height T htw.1
    omega
  refine ⟨hk_pos, hj_lt, hmin_le, hoff_lt, fun _ => ?_⟩
  simp only [ladderWords, List.getElem_map, List.getElem_range]
  have hadd : ladMinDepth T top + (d - ladMinDepth T top) = d := Nat.add_sub_cancel' hmin_le
  dsimp only [top] at hadd ⊢
  rw [hadd]
  congr 1
  have hwb_top : T.IsAncestor w (longBot T top) := by
    rw [htop_eq, longBot_longTop T w]; exact (longBot_spec T w).1
  have hanc1 : T.IsAncestor (T.levelAncestor (longBot T top) d) (longBot T top) :=
    T.isAncestor_levelAncestor _ _
  have hanc_w1 : T.IsAncestor (T.levelAncestor (longBot T top) d) w :=
    (T.isAncestor_iff_depth_le_of_ancestors hanc1 hwb_top).mpr
      (by rw [T.depth_levelAncestor (by have := hwb_top.1; omega)]; omega)
  have hanc_l1 : T.IsAncestor (T.levelAncestor (longBot T top) d) ℓ :=
    T.isAncestor_trans hanc_w1 hwl
  have hanc_u1 : T.IsAncestor (T.levelAncestor (longBot T top) d) u :=
    (T.isAncestor_iff_depth_le_of_ancestors hanc_l1 hb.1).mpr
      (by rw [T.depth_levelAncestor (by have := hwb_top.1; omega)]; omega)
  have hdep1 : T.depth (T.levelAncestor (longBot T top) d) = d :=
    T.depth_levelAncestor (by have := hwb_top.1; omega)
  have h1 := T.isAncestor_eq_levelAncestor hanc_u1
  rw [hdep1] at h1
  exact h1.symm

/-! ### Flat RAM layout for `LadderJump` -/

/-- Header size for `LadderJump` layout. -/
@[expose] def ljHeaderSize : ℕ := 8

/-- Base address of the per-node depth array in `LadderJump`. -/
@[expose] def ljDepthBase (base : ℕ) : ℕ := base + ljHeaderSize
/-- Base address of the per-node global-id array in `LadderJump`. -/
@[expose] def ljGlobalBase (m base : ℕ) : ℕ := base + ljHeaderSize + m
/-- Base address of the descendant-leaf depth array in `LadderJump`. -/
@[expose] def ljLeafDepthBase (m base : ℕ) : ℕ := base + ljHeaderSize + 2 * m
/-- Base address of the jump-row index array in `LadderJump`. -/
@[expose] def ljJumpRowBase (m base : ℕ) : ℕ := base + ljHeaderSize + 3 * m
/-- Base address of the per-node ladder-pointer array in `LadderJump`. -/
@[expose] def ljLadPtrBase (m base : ℕ) : ℕ := base + ljHeaderSize + 4 * m
/-- Base address of the per-node ladder minimum-depth array in `LadderJump`. -/
@[expose] def ljLadMinBase (m base : ℕ) : ℕ := base + ljHeaderSize + 5 * m
/-- Base address of the flattened jump-pointer table in `LadderJump`. -/
@[expose] def ljJumpTableBase (m base : ℕ) : ℕ := base + ljHeaderSize + 6 * m
/-- Address of jump-pointer row `i` in `LadderJump`. -/
@[expose] def ljJumpRowAddr (m base i : ℕ) : ℕ := ljJumpTableBase m base + i * jumpStride m
/-- Base address of the contiguous ladder-arrays region in `LadderJump`. -/
@[expose] def ljLadRegionBase (T : RootedTree m) (base : ℕ) : ℕ :=
  ljJumpTableBase m base + numLeaves T * jumpStride m
/-- Starting address of ladder `p` inside `LadderJump`. -/
@[expose] def ljLadBase (T : RootedTree m) (base : ℕ) (p : Fin (numLongPaths T)) : ℕ :=
  ljLadRegionBase T base + ∑ q ∈ Finset.univ.filter (· < p), ladLen T (longTopOf T q)

/-- Total word footprint of `LadderJump` on `T`. -/
@[expose] def ljSpan (T : RootedTree m) : ℕ :=
  ljHeaderSize + 6 * m + numLeaves T * jumpStride m +
    ∑ p : Fin (numLongPaths T), ladLen T (longTopOf T p)

theorem ljSpan_le (T : RootedTree m) :
    ljSpan T ≤ 8 * m + numLeaves T * (Nat.log 2 m + 1) + 8 := by
  have := sum_ladLen_le T
  unfold ljSpan ljHeaderSize jumpStride; omega

/-- All fixed per-node arrays of `LadderJump` fit inside `[base, base + ljSpan T)`. -/
theorem lj_array_bounds (T : RootedTree m) (base : ℕ) :
    8 ≤ ljSpan T ∧ m ≤ ljSpan T ∧
    ljDepthBase base + m ≤ base + ljSpan T ∧
    ljGlobalBase m base + m ≤ base + ljSpan T ∧
    ljLeafDepthBase m base + m ≤ base + ljSpan T ∧
    ljJumpRowBase m base + m ≤ base + ljSpan T ∧
    ljLadPtrBase m base + m ≤ base + ljSpan T ∧
    ljLadMinBase m base + m ≤ base + ljSpan T := by
  unfold ljSpan ljDepthBase ljGlobalBase ljLeafDepthBase ljJumpRowBase
    ljLadPtrBase ljLadMinBase ljHeaderSize
  omega

/-- Every jump-table cell `(i, j)` fits strictly inside `[base, base + ljSpan T)`. -/
theorem ljJumpRowAddr_add_lt_span (T : RootedTree m) (base : ℕ) {i j : ℕ}
    (hi : i < numLeaves T) (hj : j < jumpStride m) :
    ljJumpRowAddr m base i + j < base + ljSpan T := by
  have hmul : (i + 1) * jumpStride m ≤ numLeaves T * jumpStride m :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, one_mul] at hmul
  unfold ljJumpRowAddr ljJumpTableBase ljSpan ljHeaderSize; omega

theorem prefix_sum_le_total {k : ℕ} (f : Fin k → ℕ) (j : Fin k) :
    (∑ i ∈ Finset.univ.filter (· < j), f i) + f j ≤ ∑ i : Fin k, f i := by
  have hnot : j ∉ Finset.univ.filter (· < j) := by simp
  rw [Nat.add_comm, ← Finset.sum_insert hnot]
  exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)

/-- Every ladder entry `(p, off)` fits strictly inside `[base, base + ljSpan T)`. -/
theorem ljLadBase_add_lt_span (T : RootedTree m) (base : ℕ) (p : Fin (numLongPaths T))
    {off : ℕ} (hoff : off < ladLen T (longTopOf T p)) :
    ljLadBase T base p + off < base + ljSpan T := by
  have hsum := prefix_sum_le_total (fun q : Fin (numLongPaths T) => ladLen T (longTopOf T q)) p
  unfold ljLadBase ljLadRegionBase ljJumpTableBase ljSpan ljHeaderSize; omega

theorem prefix_sum_mono {k : ℕ} (f : Fin k → ℕ) {i j : Fin k} (hij : i < j) :
    (∑ r ∈ Finset.univ.filter (· < i), f r) + f i ≤ ∑ r ∈ Finset.univ.filter (· < j), f r := by
  have hnot : i ∉ Finset.univ.filter (· < i) := by simp
  rw [Nat.add_comm, ← Finset.sum_insert hnot]
  refine Finset.sum_le_sum_of_subset fun r hr => ?_
  simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
  rcases hr with rfl | hri
  · exact hij
  · exact lt_trans hri hij

/-- Flat Word-RAM representation predicate for `LadderJump` on `T`. -/
structure LJRep (T : RootedTree m) (toGlobal : Fin m → ℕ) (base : ℕ) (mem : ℕ → ℕ) : Prop where
  hdr0 : mem base = ljDepthBase base
  hdr1 : mem (base + 1) = ljGlobalBase m base
  hdr2 : mem (base + 2) = ljLeafDepthBase m base
  hdr3 : mem (base + 3) = ljJumpRowBase m base
  hdr4 : mem (base + 4) = ljLadPtrBase m base
  hdr5 : mem (base + 5) = ljLadMinBase m base
  depth_rep : ∀ u : Fin m, mem (ljDepthBase base + u.val) = T.depth u
  global_rep : ∀ u : Fin m, mem (ljGlobalBase m base + u.val) = toGlobal u
  leafDepth_rep : ∀ u : Fin m, mem (ljLeafDepthBase m base + u.val) = T.depth (longBot T u)
  jumpRow_rep : ∀ u : Fin m,
    mem (ljJumpRowBase m base + u.val) = ljJumpRowAddr m base (leafIdOf T u)
  ladPtr_rep : ∀ u : Fin m,
    mem (ljLadPtrBase m base + u.val) = ljLadBase T base ⟨longPathIdOf T u, longPathIdOf_lt T u⟩
  ladMin_rep : ∀ u : Fin m, mem (ljLadMinBase m base + u.val) = ladMinDepth T (longTop T u)
  jump_rep : ∀ (i : Fin (numLeaves T)) (j : Fin (jumpStride m)),
    mem (ljJumpRowAddr m base i.val + j.val) = (T.ancestor (2 ^ j.val) (leafOf T i)).val
  lad_rep : ∀ (p : Fin (numLongPaths T)) (k : Fin (ladLen T (longTopOf T p))),
    mem (ljLadBase T base p + k.val) =
      (ladderWords T toGlobal p)[k.val]'(by rw [ladderWords_length]; exact k.isLt)

theorem LJRep.congr {T : RootedTree m} {toGlobal : Fin m → ℕ} {base : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h : LJRep T toGlobal base mem₁)
    (heq : ∀ a, base ≤ a → a < base + ljSpan T → mem₂ a = mem₁ a) :
    LJRep T toGlobal base mem₂ := by
  have h8 : 8 ≤ ljSpan T := by unfold ljSpan ljHeaderSize; omega
  refine ⟨by rw [heq base (by omega) (by omega)]; exact h.hdr0,
    by rw [heq (base + 1) (by omega) (by omega)]; exact h.hdr1,
    by rw [heq (base + 2) (by omega) (by omega)]; exact h.hdr2,
    by rw [heq (base + 3) (by omega) (by omega)]; exact h.hdr3,
    by rw [heq (base + 4) (by omega) (by omega)]; exact h.hdr4,
    by rw [heq (base + 5) (by omega) (by omega)]; exact h.hdr5,
    fun u => by
      rw [heq _ (by unfold ljDepthBase ljHeaderSize; omega)
        (by unfold ljDepthBase ljSpan ljHeaderSize; omega)]
      exact h.depth_rep u,
    fun u => by
      rw [heq _ (by unfold ljGlobalBase ljHeaderSize; omega)
        (by unfold ljGlobalBase ljSpan ljHeaderSize; omega)]
      exact h.global_rep u,
    fun u => by
      rw [heq _ (by unfold ljLeafDepthBase ljHeaderSize; omega)
        (by unfold ljLeafDepthBase ljSpan ljHeaderSize; omega)]
      exact h.leafDepth_rep u,
    fun u => by
      rw [heq _ (by unfold ljJumpRowBase ljHeaderSize; omega)
        (by unfold ljJumpRowBase ljSpan ljHeaderSize; omega)]
      exact h.jumpRow_rep u,
    fun u => by
      rw [heq _ (by unfold ljLadPtrBase ljHeaderSize; omega)
        (by unfold ljLadPtrBase ljSpan ljHeaderSize; omega)]
      exact h.ladPtr_rep u,
    fun u => by
      rw [heq _ (by unfold ljLadMinBase ljHeaderSize; omega)
        (by unfold ljLadMinBase ljSpan ljHeaderSize; omega)]
      exact h.ladMin_rep u,
    fun i j => by
      have hmul : (i.val + 1) * jumpStride m ≤ numLeaves T * jumpStride m :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hmul
      rw [heq _ (by unfold ljJumpRowAddr ljJumpTableBase ljHeaderSize; omega)
        (by unfold ljJumpRowAddr ljJumpTableBase ljSpan ljHeaderSize; omega)]
      exact h.jump_rep i j,
    fun p k => by
      have hsum := prefix_sum_le_total (fun q : Fin (numLongPaths T) => ladLen T (longTopOf T q)) p
      rw [heq _ (by unfold ljLadBase ljLadRegionBase ljJumpTableBase ljHeaderSize; omega)
        (by unfold ljLadBase ljLadRegionBase ljJumpTableBase ljSpan ljHeaderSize; omega)]
      exact h.lad_rep p k⟩

private def ljHeaderWords (m base : ℕ) : List ℕ :=
  [ ljDepthBase base, ljGlobalBase m base, ljLeafDepthBase m base, ljJumpRowBase m base,
    ljLadPtrBase m base, ljLadMinBase m base, 0, 0 ]

/-- Flat RAM serializer for `LadderJump` on `T`. -/
def ljWriteMem (T : RootedTree m) (toGlobal : Fin m → ℕ) (base : ℕ) (bg : ℕ → ℕ) : ℕ → ℕ :=
  let m0 := writeRange base (ljHeaderWords m base) bg
  let m1 := writeRange (ljDepthBase base) ((List.finRange m).map T.depth) m0
  let m2 := writeRange (ljGlobalBase m base) ((List.finRange m).map toGlobal) m1
  let m3 := writeRange (ljLeafDepthBase m base)
    ((List.finRange m).map fun u => T.depth (longBot T u)) m2
  let m4 := writeRange (ljJumpRowBase m base)
    ((List.finRange m).map fun u => ljJumpRowAddr m base (leafIdOf T u)) m3
  let m5 := writeRange (ljLadPtrBase m base)
    ((List.finRange m).map fun u => ljLadBase T base ⟨longPathIdOf T u, longPathIdOf_lt T u⟩) m4
  let m6 := writeRange (ljLadMinBase m base)
    ((List.finRange m).map fun u => ladMinDepth T (longTop T u)) m5
  let m7 := foldWrites (List.finRange (numLeaves T))
    (fun i mem => writeRange (ljJumpRowAddr m base i.val) (leafJumpRow T i) mem) m6
  foldWrites (List.finRange (numLongPaths T))
    (fun p mem => writeRange (ljLadBase T base p) (ladderWords T toGlobal p) mem) m7

theorem ljWriteMem_outside (T : RootedTree m) (toGlobal : Fin m → ℕ) (base : ℕ) (bg : ℕ → ℕ)
    {a : ℕ} (ha : a < base ∨ base + ljSpan T ≤ a) :
    ljWriteMem T toGlobal base bg a = bg a := by
  unfold ljWriteMem
  rw [foldWrites_outside (List.finRange (numLongPaths T)) _ (ljLadBase T base)
    (fun p => ljLadBase T base p + ladLen T (longTopOf T p))
    (fun p _ mem _ hx => writeRange_outside _ _ mem (by rw [ladderWords_length]; exact hx)) _
    (fun p _ => by
      have hsum := prefix_sum_le_total (fun q : Fin (numLongPaths T) => ladLen T (longTopOf T q)) p
      unfold ljLadBase ljLadRegionBase ljJumpTableBase ljSpan ljHeaderSize at *; omega)]
  rw [foldWrites_outside (List.finRange (numLeaves T)) _
    (fun i => ljJumpRowAddr m base i.val) (fun i => ljJumpRowAddr m base i.val + jumpStride m)
    (fun i _ mem _ hx => writeRange_outside _ _ mem (by
      simp only [leafJumpRow, List.length_map, List.length_range]; exact hx)) _
    (fun i _ => by
      have hmul : (i.val + 1) * jumpStride m ≤ numLeaves T * jumpStride m :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at hmul
      unfold ljJumpRowAddr ljJumpTableBase ljSpan ljHeaderSize at *; omega)]
  rw [writeRange_outside (ljLadMinBase m base) _ _ (by
    simp only [List.length_map, List.length_finRange]
    unfold ljLadMinBase ljSpan ljHeaderSize at *; omega)]
  rw [writeRange_outside (ljLadPtrBase m base) _ _ (by
    simp only [List.length_map, List.length_finRange]
    unfold ljLadPtrBase ljSpan ljHeaderSize at *; omega)]
  rw [writeRange_outside (ljJumpRowBase m base) _ _ (by
    simp only [List.length_map, List.length_finRange]
    unfold ljJumpRowBase ljSpan ljHeaderSize at *; omega)]
  rw [writeRange_outside (ljLeafDepthBase m base) _ _ (by
    simp only [List.length_map, List.length_finRange]
    unfold ljLeafDepthBase ljSpan ljHeaderSize at *; omega)]
  rw [writeRange_outside (ljGlobalBase m base) _ _ (by
    simp only [List.length_map, List.length_finRange]
    unfold ljGlobalBase ljSpan ljHeaderSize at *; omega)]
  rw [writeRange_outside (ljDepthBase base) _ _ (by
    simp only [List.length_map, List.length_finRange]
    unfold ljDepthBase ljSpan ljHeaderSize at *; omega)]
  rw [writeRange_outside base _ _ (by
    simp only [ljHeaderWords, List.length_cons, List.length_nil]
    unfold ljSpan ljHeaderSize at *; omega)]

theorem ljRep_writeMem (T : RootedTree m) (toGlobal : Fin m → ℕ) (base : ℕ) (bg : ℕ → ℕ) :
    LJRep T toGlobal base (ljWriteMem T toGlobal base bg) := by
  unfold ljWriteMem
  set m0 := writeRange base (ljHeaderWords m base) bg
  set m1 := writeRange (ljDepthBase base) ((List.finRange m).map T.depth) m0
  set m2 := writeRange (ljGlobalBase m base) ((List.finRange m).map toGlobal) m1
  set m3 := writeRange (ljLeafDepthBase m base)
    ((List.finRange m).map fun u => T.depth (longBot T u)) m2
  set m4 := writeRange (ljJumpRowBase m base)
    ((List.finRange m).map fun u => ljJumpRowAddr m base (leafIdOf T u)) m3
  set m5 := writeRange (ljLadPtrBase m base)
    ((List.finRange m).map fun u => ljLadBase T base ⟨longPathIdOf T u, longPathIdOf_lt T u⟩) m4
  set m6 := writeRange (ljLadMinBase m base)
    ((List.finRange m).map fun u => ladMinDepth T (longTop T u)) m5
  set m7 := foldWrites (List.finRange (numLeaves T))
    (fun i mem => writeRange (ljJumpRowAddr m base i.val) (leafJumpRow T i) mem) m6
  set m8 := foldWrites (List.finRange (numLongPaths T))
    (fun p mem => writeRange (ljLadBase T base p) (ladderWords T toGlobal p) mem) m7
  have hm8_out : ∀ a < ljLadRegionBase T base, m8 a = m7 a := fun a ha =>
    foldWrites_outside (List.finRange (numLongPaths T)) _ (ljLadBase T base)
      (fun p => ljLadBase T base p + ladLen T (longTopOf T p))
      (fun p _ mem _ hx => writeRange_outside _ _ mem (by rw [ladderWords_length]; exact hx)) m7
      (fun p _ => Or.inl (by unfold ljLadBase; omega))
  have hm7_out : ∀ a < ljJumpTableBase m base, m7 a = m6 a := fun a ha =>
    foldWrites_outside (List.finRange (numLeaves T)) _
      (fun i => ljJumpRowAddr m base i.val) (fun i => ljJumpRowAddr m base i.val + jumpStride m)
      (fun i _ mem _ hx => writeRange_outside _ _ mem (by
        simp only [leafJumpRow, List.length_map, List.length_range]; exact hx)) m6
      (fun i _ => Or.inl (by unfold ljJumpRowAddr; omega))
  have hpre : ∀ a < ljJumpTableBase m base, m8 a = m6 a := fun a ha => by
    rw [hm8_out a (by unfold ljLadRegionBase; omega), hm7_out a ha]
  have hm6_lt : ∀ a < ljLadMinBase m base, m6 a = m5 a := fun a ha =>
    writeRange_outside _ _ m5 (Or.inl ha)
  have hm5_lt : ∀ a < ljLadPtrBase m base, m5 a = m4 a := fun a ha =>
    writeRange_outside _ _ m4 (Or.inl ha)
  have hm4_lt : ∀ a < ljJumpRowBase m base, m4 a = m3 a := fun a ha =>
    writeRange_outside _ _ m3 (Or.inl ha)
  have hm3_lt : ∀ a < ljLeafDepthBase m base, m3 a = m2 a := fun a ha =>
    writeRange_outside _ _ m2 (Or.inl ha)
  have hm2_lt : ∀ a < ljGlobalBase m base, m2 a = m1 a := fun a ha =>
    writeRange_outside _ _ m1 (Or.inl ha)
  have hm1_lt : ∀ a < ljDepthBase base, m1 a = m0 a := fun a ha =>
    writeRange_outside _ _ m0 (Or.inl ha)
  have hhdr : ∀ k (hk : k < 8), m8 (base + k) = (ljHeaderWords m base)[k]'(by
      simp [ljHeaderWords]; omega) := fun k hk => by
    rw [hpre _ (by unfold ljJumpTableBase ljHeaderSize; omega),
        hm6_lt _ (by unfold ljLadMinBase ljHeaderSize; omega),
        hm5_lt _ (by unfold ljLadPtrBase ljHeaderSize; omega),
        hm4_lt _ (by unfold ljJumpRowBase ljHeaderSize; omega),
        hm3_lt _ (by unfold ljLeafDepthBase ljHeaderSize; omega),
        hm2_lt _ (by unfold ljGlobalBase ljHeaderSize; omega),
        hm1_lt _ (by unfold ljDepthBase ljHeaderSize; omega)]
    exact writeRange_get base _ bg (by simp [ljHeaderWords]; omega)
  refine ⟨by simpa [ljHeaderWords] using hhdr 0 (by omega),
    by simpa [ljHeaderWords] using hhdr 1 (by omega),
    by simpa [ljHeaderWords] using hhdr 2 (by omega),
    by simpa [ljHeaderWords] using hhdr 3 (by omega),
    by simpa [ljHeaderWords] using hhdr 4 (by omega),
    by simpa [ljHeaderWords] using hhdr 5 (by omega),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    rw [hpre _ (by unfold ljDepthBase ljJumpTableBase ljHeaderSize; omega),
        hm6_lt _ (by unfold ljDepthBase ljLadMinBase ljHeaderSize; omega),
        hm5_lt _ (by unfold ljDepthBase ljLadPtrBase ljHeaderSize; omega),
        hm4_lt _ (by unfold ljDepthBase ljJumpRowBase ljHeaderSize; omega),
        hm3_lt _ (by unfold ljDepthBase ljLeafDepthBase ljHeaderSize; omega),
        hm2_lt _ (by unfold ljDepthBase ljGlobalBase ljHeaderSize; omega)]
    dsimp only [m1]
    rw [writeRange_get (ljDepthBase base) _ m0
      (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
  · intro u
    rw [hpre _ (by unfold ljGlobalBase ljJumpTableBase ljHeaderSize; omega),
        hm6_lt _ (by unfold ljGlobalBase ljLadMinBase ljHeaderSize; omega),
        hm5_lt _ (by unfold ljGlobalBase ljLadPtrBase ljHeaderSize; omega),
        hm4_lt _ (by unfold ljGlobalBase ljJumpRowBase ljHeaderSize; omega),
        hm3_lt _ (by unfold ljGlobalBase ljLeafDepthBase ljHeaderSize; omega)]
    dsimp only [m2]
    rw [writeRange_get (ljGlobalBase m base) _ m1
      (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
  · intro u
    rw [hpre _ (by unfold ljLeafDepthBase ljJumpTableBase ljHeaderSize; omega),
        hm6_lt _ (by unfold ljLeafDepthBase ljLadMinBase ljHeaderSize; omega),
        hm5_lt _ (by unfold ljLeafDepthBase ljLadPtrBase ljHeaderSize; omega),
        hm4_lt _ (by unfold ljLeafDepthBase ljJumpRowBase ljHeaderSize; omega)]
    dsimp only [m3]
    rw [writeRange_get (ljLeafDepthBase m base) _ m2
      (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
  · intro u
    rw [hpre _ (by unfold ljJumpRowBase ljJumpTableBase ljHeaderSize; omega),
        hm6_lt _ (by unfold ljJumpRowBase ljLadMinBase ljHeaderSize; omega),
        hm5_lt _ (by unfold ljJumpRowBase ljLadPtrBase ljHeaderSize; omega)]
    dsimp only [m4]
    rw [writeRange_get (ljJumpRowBase m base) _ m3
      (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
  · intro u
    rw [hpre _ (by unfold ljLadPtrBase ljJumpTableBase ljHeaderSize; omega),
        hm6_lt _ (by unfold ljLadPtrBase ljLadMinBase ljHeaderSize; omega)]
    dsimp only [m5]
    rw [writeRange_get (ljLadPtrBase m base) _ m4
      (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
  · intro u
    rw [hpre _ (by unfold ljLadMinBase ljJumpTableBase ljHeaderSize; omega)]
    dsimp only [m6]
    rw [writeRange_get (ljLadMinBase m base) _ m5
      (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
  · intro i j
    have hdisj : ∀ i₁ i₂ : Fin (numLeaves T), i₁ ≠ i₂ →
        ljJumpRowAddr m base i₁.val + jumpStride m ≤ ljJumpRowAddr m base i₂.val ∨
        ljJumpRowAddr m base i₂.val + jumpStride m ≤ ljJumpRowAddr m base i₁.val := by
      intro i₁ i₂ hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · left; unfold ljJumpRowAddr
        have h1 : (i₁.val + 1) * jumpStride m ≤ i₂.val * jumpStride m :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega
      · right; unfold ljJumpRowAddr
        have h1 : (i₂.val + 1) * jumpStride m ≤ i₁.val * jumpStride m :=
          Nat.mul_le_mul_right _ (by omega)
        rw [Nat.add_mul, one_mul] at h1; omega
    obtain ⟨m', hm'⟩ := foldWrites_exists_mem (List.finRange (numLeaves T))
      (fun r mem => writeRange (ljJumpRowAddr m base r.val) (leafJumpRow T r) mem)
      (fun r => ljJumpRowAddr m base r.val) (fun r => ljJumpRowAddr m base r.val + jumpStride m)
      (List.nodup_finRange _)
      (fun r _ mem _ hx => writeRange_outside _ _ mem (by
        simp only [leafJumpRow, List.length_map, List.length_range]; exact hx))
      (fun r₁ _ r₂ _ hne => hdisj r₁ r₂ hne) m6 (List.mem_finRange i)
    have hlt_lad : ljJumpRowAddr m base i.val + j.val < ljLadRegionBase T base := by
      have h1 : (i.val + 1) * jumpStride m ≤ numLeaves T * jumpStride m :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.add_mul, one_mul] at h1
      unfold ljJumpRowAddr ljLadRegionBase; omega
    rw [hm8_out _ hlt_lad]
    dsimp only [m7]
    rw [hm' _ (by omega) (by omega),
      writeRange_get _ _ m' (by
        simp only [leafJumpRow, List.length_map, List.length_range]; exact j.isLt)]
    simp [leafJumpRow]
  · intro p k
    have hdisj : ∀ q₁ q₂ : Fin (numLongPaths T), q₁ ≠ q₂ →
        ljLadBase T base q₁ + ladLen T (longTopOf T q₁) ≤ ljLadBase T base q₂ ∨
        ljLadBase T base q₂ + ladLen T (longTopOf T q₂) ≤ ljLadBase T base q₁ := by
      intro q₁ q₂ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; unfold ljLadBase
        have := prefix_sum_mono (fun r : Fin (numLongPaths T) => ladLen T (longTopOf T r)) hlt
        omega
      · right; unfold ljLadBase
        have := prefix_sum_mono (fun r : Fin (numLongPaths T) => ladLen T (longTopOf T r)) hgt
        omega
    obtain ⟨m', hm'⟩ := foldWrites_exists_mem (List.finRange (numLongPaths T))
      (fun q mem => writeRange (ljLadBase T base q) (ladderWords T toGlobal q) mem)
      (ljLadBase T base) (fun q => ljLadBase T base q + ladLen T (longTopOf T q))
      (List.nodup_finRange _)
      (fun q _ mem _ hx => writeRange_outside _ _ mem (by rw [ladderWords_length]; exact hx))
      (fun q₁ _ q₂ _ hne => hdisj q₁ q₂ hne) m7 (List.mem_finRange p)
    dsimp only [m8]
    rw [hm' _ (by omega) (by omega),
        writeRange_get _ _ m' (by rw [ladderWords_length]; exact k.isLt)]

theorem ljWriteMem_fits {w : ℕ} (T : RootedTree m) (toGlobal : Fin m → ℕ) {base : ℕ}
    {bg : ℕ → ℕ} (hbg : ∀ a, Fits w (bg a))
    (hg_fit : ∀ u : Fin m, Fits w (toGlobal u))
    (harena : Fits w (base + ljSpan T)) :
    ∀ a, Fits w (ljWriteMem T toGlobal base bg a) := by
  have hm_fit : Fits w m := harena.of_le (by unfold ljSpan ljHeaderSize; omega)
  have hhdr_fit : ∀ v ∈ ljHeaderWords m base, Fits w v := by
    intro v hv
    simp only [ljHeaderWords, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact harena.of_le (by unfold ljDepthBase ljSpan ljHeaderSize; omega)
    · exact harena.of_le (by unfold ljGlobalBase ljSpan ljHeaderSize; omega)
    · exact harena.of_le (by unfold ljLeafDepthBase ljSpan ljHeaderSize; omega)
    · exact harena.of_le (by unfold ljJumpRowBase ljSpan ljHeaderSize; omega)
    · exact harena.of_le (by unfold ljLadPtrBase ljSpan ljHeaderSize; omega)
    · exact harena.of_le (by unfold ljLadMinBase ljSpan ljHeaderSize; omega)
    · exact fits_zero w
    · exact fits_zero w
  unfold ljWriteMem
  have hm0 := writeRange_fits base (ljHeaderWords m base) bg hbg hhdr_fit
  have hm1 := writeRange_fits (ljDepthBase base) ((List.finRange m).map T.depth) _ hm0 (by
    intro v hv; rw [List.mem_map] at hv; obtain ⟨u, _, rfl⟩ := hv
    exact hm_fit.of_le (Nat.le_of_lt (T.depth_lt u)))
  have hm2 := writeRange_fits (ljGlobalBase m base) ((List.finRange m).map toGlobal) _ hm1 (by
    intro v hv; rw [List.mem_map] at hv; obtain ⟨u, _, rfl⟩ := hv; exact hg_fit u)
  have hm3 := writeRange_fits (ljLeafDepthBase m base)
    ((List.finRange m).map fun u => T.depth (longBot T u)) _ hm2 (by
    intro v hv; rw [List.mem_map] at hv; obtain ⟨u, _, rfl⟩ := hv
    exact hm_fit.of_le (Nat.le_of_lt (T.depth_lt _)))
  have hm4 := writeRange_fits (ljJumpRowBase m base)
    ((List.finRange m).map fun u => ljJumpRowAddr m base (leafIdOf T u)) _ hm3 (by
    intro v hv; rw [List.mem_map] at hv; obtain ⟨u, _, rfl⟩ := hv
    have hmul : leafIdOf T u * jumpStride m ≤ numLeaves T * jumpStride m :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt (leafIdOf_lt T u))
    exact harena.of_le (by unfold ljJumpRowAddr ljJumpTableBase ljSpan ljHeaderSize; omega))
  have hm5 := writeRange_fits (ljLadPtrBase m base)
    ((List.finRange m).map fun u =>
      ljLadBase T base ⟨longPathIdOf T u, longPathIdOf_lt T u⟩) _ hm4 (by
    intro v hv; rw [List.mem_map] at hv; obtain ⟨u, _, rfl⟩ := hv
    have hsum := prefix_sum_le_total (fun q : Fin (numLongPaths T) => ladLen T (longTopOf T q))
      ⟨longPathIdOf T u, longPathIdOf_lt T u⟩
    exact harena.of_le (by
      unfold ljLadBase ljLadRegionBase ljJumpTableBase ljSpan ljHeaderSize; omega))
  have hm6 := writeRange_fits (ljLadMinBase m base)
    ((List.finRange m).map fun u => ladMinDepth T (longTop T u)) _ hm5 (by
    intro v hv; rw [List.mem_map] at hv; obtain ⟨u, _, rfl⟩ := hv
    have := T.depth_lt (longTop T u)
    exact hm_fit.of_le (by unfold ladMinDepth; omega))
  have hm7 := foldWrites_fits (List.finRange (numLeaves T))
    (fun i mem => writeRange (ljJumpRowAddr m base i.val) (leafJumpRow T i) mem)
    (fun i _ mem hmem => writeRange_fits _ _ mem hmem (by
      intro v hv; unfold leafJumpRow at hv; rw [List.mem_map] at hv
      obtain ⟨j, _, rfl⟩ := hv; exact hm_fit.of_le (Nat.le_of_lt (T.ancestor _ _).isLt))) _ hm6
  exact foldWrites_fits (List.finRange (numLongPaths T))
    (fun p mem => writeRange (ljLadBase T base p) (ladderWords T toGlobal p) mem)
    (fun p _ mem hmem => writeRange_fits _ _ mem hmem (by
      intro v hv; unfold ladderWords at hv; rw [List.mem_map] at hv
      obtain ⟨k, _, rfl⟩ := hv; exact hg_fit _)) _ hm7

end LongPath

end Papers.arxiv_2606_31030.LevelAncestor
