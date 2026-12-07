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

public import Papers.arxiv_2606_31030.TreeDecomp
public import Papers.arxiv_2606_31030.DistPredProg
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Heavy-Path Weighted Ancestor Data Structure and Flat Word-RAM Layout

This module implements the heavy-path weighted ancestor building block (`HeavyPathWA.Structure`)
used at Levels 1 and 2 of Section 5 (`thm:weighted`) of Navarro & Olivares (arXiv:2606.31030).

Given an `m`-node rooted tree `T : RootedTree m` with `L` leaves (`= L` heavy paths) and weakly
increasing `w`-bit weights `wt : Fin m → ℕ`, `HeavyPathWA.Structure` stores:
* per-node arrays (`wt`, `toGlobal`, `pathId`, `finger`),
* per-heavy-path `DistPred.Structure` over deduplicated path weights (`O(m)` total words),
* per-heavy-path ancestor-top `FusionTree` + `FKS` dictionary (`O(L · (log m + 1))` total words).

When `T` is pruned at threshold `s`, `L ≤ n / (s + 1)`, yielding `O(n)` total space.

## Main definitions

* `Papers.arxiv_2606_31030.HeavyPathWA.dedupLast`: keeps the deepest entry per distinct weight.
* `Papers.arxiv_2606_31030.HeavyPathWA.Structure`: heavy-path weighted ancestor structure.
* `Papers.arxiv_2606_31030.HeavyPathWA.Structure.Rep`: flat word-RAM memory predicate.
* `Papers.arxiv_2606_31030.HeavyPathWA.Structure.writeMem`: flat RAM serializer.

## Main results

* `Papers.arxiv_2606_31030.HeavyPathWA.Structure.span_le`:
  `S.span ≤ 440 * m + numPaths * (180 * (Nat.log 2 m + 1) + 40) + 20`.
* `Papers.arxiv_2606_31030.HeavyPathWA.exists_structure`: unconditional existence.
* `Papers.arxiv_2606_31030.HeavyPathWA.Structure.rep_writeMem`: serializer correctness.
-/

public section

namespace Papers.arxiv_2606_31030.HeavyPathWA

open Cslib.WordRAM Cslib.DataStructure.FusionTree Cslib.DataStructure.FusionTree.WordRAM
open Papers.arxiv_2606_31030.RootedTree
open Papers.arxiv_2606_31030.FKS
open Papers.arxiv_2606_31030.DistPred
open Finset

/-! ## Generic last-element deduplication by weight -/

/-- Keeps the last (deepest) element of each consecutive equal-`f` run in `xs`. -/
def dedupLast {α : Type*} (f : α → ℕ) : List α → List α
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    if f x = f y then dedupLast f (y :: rest) else x :: dedupLast f (y :: rest)

theorem dedupLast_length_le {α : Type*} (f : α → ℕ) (xs : List α) :
    (dedupLast f xs).length ≤ xs.length := by
  induction xs with
  | nil => simp [dedupLast]
  | cons x rest ih =>
    cases rest with
    | nil => simp [dedupLast]
    | cons y rest' =>
      unfold dedupLast
      split_ifs <;> simp only [List.length_cons] at ih ⊢ <;> omega

theorem dedupLast_subset {α : Type*} (f : α → ℕ) (xs : List α) :
    ∀ z ∈ dedupLast f xs, z ∈ xs := by
  induction xs with
  | nil => intro _ h; simp [dedupLast] at h
  | cons x rest ih =>
    cases rest with
    | nil => intro z hz; simpa [dedupLast] using hz
    | cons y rest' =>
      intro z hz
      unfold dedupLast at hz
      split_ifs at hz with heq
      · exact List.mem_cons_of_mem x (ih z hz)
      · rcases List.mem_cons.mp hz with rfl | hmem
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (ih z hmem)

theorem dedupLast_map_pairwise_lt {α : Type*} (f : α → ℕ) {xs : List α}
    (hmono : xs.Pairwise (fun a b => f a ≤ f b)) :
    ((dedupLast f xs).map f).Pairwise (· < ·) := by
  induction xs with
  | nil => simp [dedupLast]
  | cons x rest ih =>
    cases rest with
    | nil => simp [dedupLast]
    | cons y rest' =>
      have htail := (List.pairwise_cons.mp hmono).2
      have hhead := (List.pairwise_cons.mp hmono).1
      unfold dedupLast
      split_ifs with heq
      · exact ih htail
      · rw [List.map_cons, List.pairwise_cons]
        refine ⟨?_, ih htail⟩
        intro k hk
        rw [List.mem_map] at hk
        obtain ⟨z, hz, rfl⟩ := hk
        have hzmem := dedupLast_subset f (y :: rest') z hz
        have hxy : f x ≤ f y := hhead y List.mem_cons_self
        have hyz : f y ≤ f z := by
          rcases List.mem_cons.mp hzmem with rfl | hzr
          · exact le_refl _
          · exact (List.pairwise_cons.mp htail).1 z hzr
        omega

theorem mem_dedupLast_map {α : Type*} (f : α → ℕ) {xs : List α} {x : α} (hx : x ∈ xs) :
    f x ∈ (dedupLast f xs).map f := by
  induction xs generalizing x with
  | nil => nomatch hx
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [List.mem_singleton] at hx; subst hx
      simp [dedupLast]
    | cons b rest' =>
      unfold dedupLast
      split_ifs with heq
      · rcases List.mem_cons.mp hx with rfl | hmem
        · rw [heq]; exact ih List.mem_cons_self
        · exact ih hmem
      · rcases List.mem_cons.mp hx with rfl | hmem
        · simp
        · exact List.mem_cons_of_mem _ (ih hmem)

/-- Every element `z ∈ dedupLast f xs` is the last element of `xs` with `f · ≤ f z` with respect
to any order relation `R` witnessed by `xs.Pairwise R`. -/
theorem dedupLast_is_last {α : Type*} (f : α → ℕ) {R : α → α → Prop} {xs : List α}
    (hmono : xs.Pairwise (fun a b => f a ≤ f b)) (hR : xs.Pairwise R)
    {z : α} (hz : z ∈ dedupLast f xs) {a : α} (ha : a ∈ xs) (hle : f a ≤ f z) :
    a = z ∨ R a z := by
  induction xs with
  | nil => nomatch ha
  | cons x rest ih =>
    cases rest with
    | nil =>
      simp only [dedupLast, List.mem_singleton] at hz ha
      subst hz; subst ha; exact Or.inl rfl
    | cons y rest' =>
      have hmono_h := (List.pairwise_cons.mp hmono).1
      have hmono_t := (List.pairwise_cons.mp hmono).2
      have hR_h := (List.pairwise_cons.mp hR).1
      have hR_t := (List.pairwise_cons.mp hR).2
      unfold dedupLast at hz
      split_ifs at hz with heq
      · rcases List.mem_cons.mp ha with rfl | hat
        · exact Or.inr (hR_h z (dedupLast_subset f (y :: rest') z hz))
        · exact ih hmono_t hR_t hz hat
      · rcases List.mem_cons.mp hz with rfl | hzt
        · rcases List.mem_cons.mp ha with rfl | hat
          · exact Or.inl rfl
          · have hxy : f z ≤ f y := hmono_h y List.mem_cons_self
            have hya : f y ≤ f a := by
              rcases List.mem_cons.mp hat with rfl | har
              · exact le_refl _
              · exact (List.pairwise_cons.mp hmono_t).1 a har
            omega
        · rcases List.mem_cons.mp ha with rfl | hat
          · exact Or.inr (hR_h z (dedupLast_subset f (y :: rest') z hzt))
          · exact ih hmono_t hR_t hzt hat

/-! ## Heavy-path lists, deduplicated path keys, and strict ancestor chains -/

section TreeSetup

variable {m : ℕ} (T : RootedTree m) (wt : Fin m → ℕ)

/-- Canonical ordered list of all heavy-path top vertices of `T`. -/
def pathTops : List (Fin m) := (List.finRange m).filter (fun u => T.isPathTop u)

/-- Number of heavy paths of `T` (equals the number of leaves of `T`). -/
def numPaths : ℕ := (pathTops T).length

theorem pathTops_nodup : (pathTops T).Nodup := (List.nodup_finRange m).filter _

theorem mem_pathTops_iff (u : Fin m) : u ∈ pathTops T ↔ T.isPathTop u = true := by
  simp [pathTops]

theorem numPaths_eq_card_leaves :
    numPaths T = (Finset.univ.filter (fun u : Fin m => T.isLeaf u = true)).card := by
  unfold numPaths
  rw [← List.toFinset_card_of_nodup (pathTops_nodup T), ← T.card_pathTops_eq_card_leaves]
  congr 1; ext u; simp [mem_pathTops_iff]

theorem numPaths_le : numPaths T ≤ m := by
  unfold numPaths pathTops
  exact le_trans (List.length_filter_le _ _) (by simp)

/-- The `p`-th heavy-path top vertex. -/
def pathTopOf (p : Fin (numPaths T)) : Fin m := (pathTops T)[p.val]'p.isLt

theorem isPathTop_pathTopOf (p : Fin (numPaths T)) : T.isPathTop (pathTopOf T p) = true :=
  (mem_pathTops_iff T _).mp (List.getElem_mem p.isLt)

/-- Heavy-path index of the path containing `u`. -/
def pathIdOf (u : Fin m) : ℕ := (pathTops T).idxOf (T.pathTop u)

theorem pathIdOf_lt (u : Fin m) : pathIdOf T u < numPaths T :=
  List.idxOf_lt_length_iff.mpr ((mem_pathTops_iff T _).mpr (T.isPathTop_pathTop u))

theorem pathIdOf_eq_of_pathTop_eq {a b : Fin m} (h : T.pathTop a = T.pathTop b) :
    pathIdOf T a = pathIdOf T b := by
  unfold pathIdOf; rw [h]

theorem pathTopOf_pathIdOf (u : Fin m) :
    pathTopOf T ⟨pathIdOf T u, pathIdOf_lt T u⟩ = T.pathTop u :=
  List.getElem_idxOf (pathIdOf_lt T u)

theorem pathIdOf_pathTopOf (p : Fin (numPaths T)) : pathIdOf T (pathTopOf T p) = p.val := by
  unfold pathIdOf
  rw [T.pathTop_of_isPathTop (isPathTop_pathTopOf T p)]
  unfold pathTopOf
  have hlt : (pathTops T).idxOf (pathTops T)[p.val] < (pathTops T).length :=
    List.idxOf_lt_length_iff.mpr (List.getElem_mem p.isLt)
  have heq : (pathTops T)[(pathTops T).idxOf (pathTops T)[p.val]] = (pathTops T)[p.val] :=
    List.getElem_idxOf hlt
  exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp (pathTops_nodup T))
    (a₁ := ⟨_, hlt⟩) (a₂ := p) heq)

/-- Deduplicated nodes along heavy path `p` (deepest node per distinct weight). -/
def dedupPathNodes (p : Fin (numPaths T)) : List (Fin m) :=
  dedupLast wt (T.pathNodes (pathTopOf T p))

/-- Strictly increasing deduplicated weights along heavy path `p`. -/
def dedupPathWeights (p : Fin (numPaths T)) : List ℕ :=
  (dedupPathNodes T wt p).map wt

theorem pathNodes_pairwise_depth (top : Fin m) :
    (T.pathNodes top).Pairwise (fun a b => T.depth a < T.depth b) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have h1 := (T.pathNodes_getElem top i hi).2.1
  have h2 := (T.pathNodes_getElem top j hj).2.1
  omega

theorem pathNodes_pairwise_wt (hw : T.WeaklyIncreasing wt) (top : Fin m) :
    (T.pathNodes top).Pairwise (fun a b => wt a ≤ wt b) := by
  rw [List.pairwise_iff_getElem]
  intro i j hi hj hij
  have h1 := T.pathNodes_getElem top i hi
  have h2 := T.pathNodes_getElem top j hj
  have hanc : T.IsAncestor (T.pathNodes top)[i] (T.pathNodes top)[j] :=
    (T.isAncestor_iff_depth_le_of_ancestors h1.2.2.2 h2.2.2.2).mpr (by omega)
  exact hw.ancestor_le hanc

theorem dedupPathWeights_pairwise_lt (hw : T.WeaklyIncreasing wt) (p : Fin (numPaths T)) :
    (dedupPathWeights T wt p).Pairwise (· < ·) :=
  dedupLast_map_pairwise_lt wt (pathNodes_pairwise_wt T wt hw (pathTopOf T p))

theorem dedupPathWeights_length_le (p : Fin (numPaths T)) :
    (dedupPathWeights T wt p).length ≤ (T.pathNodes (pathTopOf T p)).length := by
  simp only [dedupPathWeights, List.length_map]
  exact dedupLast_length_le wt _

theorem mem_dedupPathWeights_exists {p : Fin (numPaths T)} {k : ℕ}
    (hk : k ∈ dedupPathWeights T wt p) : ∃ v : Fin m, wt v = k := by
  unfold dedupPathWeights at hk; rw [List.mem_map] at hk
  obtain ⟨v, _, rfl⟩ := hk; exact ⟨v, rfl⟩

theorem pathTop_wt_mem_dedupPathWeights (v : Fin m) :
    wt (T.pathTop v) ∈ dedupPathWeights T wt ⟨pathIdOf T v, pathIdOf_lt T v⟩ := by
  set p : Fin (numPaths T) := ⟨pathIdOf T v, pathIdOf_lt T v⟩
  have h0 : 0 < (T.pathNodes (pathTopOf T p)).length := by rw [T.pathNodes_length]; omega
  have hpt0 : (T.pathNodes (pathTopOf T p))[0] = pathTopOf T p := by
    have hspec := T.pathNodes_getElem (pathTopOf T p) 0 h0
    have h2 := hspec.2.2.1.2; have hd := hspec.2.1
    rw [hd, Nat.add_zero, Nat.sub_self, ancestor_zero] at h2; exact h2
  have hm0 : T.pathTop v ∈ T.pathNodes (pathTopOf T p) := by
    have h1 := List.getElem_mem h0
    rw [hpt0] at h1; rwa [← pathTopOf_pathIdOf T v]
  exact mem_dedupLast_map wt hm0

theorem sum_dedupPathWeights_length_le :
    ∑ p : Fin (numPaths T), (dedupPathWeights T wt p).length ≤ m := by
  calc ∑ p : Fin (numPaths T), (dedupPathWeights T wt p).length
      ≤ ∑ p : Fin (numPaths T), (T.pathNodes (pathTopOf T p)).length :=
        Finset.sum_le_sum fun p _ => dedupPathWeights_length_le T wt p
    _ = ∑ top ∈ Finset.univ.filter (fun u : Fin m => T.isPathTop u = true),
          (T.pathNodes top).length := by
        refine Finset.sum_bij (fun p _ => pathTopOf T p) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro p _; simp [isPathTop_pathTopOf]
        · intro p₁ _ p₂ _ heq
          have h1 := congrArg (pathIdOf T) heq
          rw [pathIdOf_pathTopOf, pathIdOf_pathTopOf] at h1
          exact Fin.ext h1
        · intro top htop
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at htop
          refine ⟨⟨pathIdOf T top, pathIdOf_lt T top⟩, Finset.mem_univ _, ?_⟩
          rw [pathTopOf_pathIdOf, T.pathTop_of_isPathTop htop]
    _ = m := T.sum_pathNodes_length

/-- Finger index of `u` inside `dedupPathWeights` of `u`'s heavy path. -/
def fingerOf (u : Fin m) : ℕ :=
  (dedupPathWeights T wt ⟨pathIdOf T u, pathIdOf_lt T u⟩).idxOf (wt u)

theorem fingerOf_lt (u : Fin m) :
    fingerOf T wt u < (dedupPathWeights T wt ⟨pathIdOf T u, pathIdOf_lt T u⟩).length := by
  refine List.idxOf_lt_length_iff.mpr ?_
  obtain ⟨hi, heq⟩ := T.mem_pathNodes_at u
  have h1 := List.getElem_mem hi
  rw [heq] at h1
  have hmem : u ∈ T.pathNodes (pathTopOf T ⟨pathIdOf T u, pathIdOf_lt T u⟩) := by
    rw [pathTopOf_pathIdOf]; exact h1
  exact mem_dedupLast_map wt hmem

theorem dedupPathWeights_fingerOf (u : Fin m) :
    (dedupPathWeights T wt ⟨pathIdOf T u, pathIdOf_lt T u⟩)[fingerOf T wt u]'(fingerOf_lt T wt u) =
      wt u :=
  List.getElem_idxOf (fingerOf_lt T wt u)

/-- Strict ancestor `(pathTop, exitNode)` chain above heavy path `p` (empty if
`pathTopOf p = root`). Every vertex on heavy path `p` shares this exact strict ancestor chain. -/
def strictAncChain (p : Fin (numPaths T)) : List (Fin m × Fin m) :=
  let top := pathTopOf T p
  if top = T.root then [] else T.ancestorChain (T.parent top)

/-- Deduplicated strict ancestor chain for heavy path `p`, keeping the deepest ancestor path per
distinct top-node weight `wt top'`. -/
def dedupStrictAnc (p : Fin (numPaths T)) : List (Fin m × Fin m) :=
  dedupLast (fun pr => wt pr.1) (strictAncChain T p)

/-- Strictly increasing ancestor-path top weights for heavy path `p`. -/
def strictAncTopWts (p : Fin (numPaths T)) : List ℕ :=
  (dedupStrictAnc T wt p).map (fun pr => wt pr.1)

/-- FKS dictionary entries mapping each distinct ancestor top weight `wt top'` to
`(pathIdOf top', exitNode.val)`. -/
def strictAncEntries (p : Fin (numPaths T)) : List Entry :=
  (dedupStrictAnc T wt p).map fun pr => ⟨wt pr.1, pathIdOf T pr.1, pr.2.val⟩

theorem strictAncChain_length_le (p : Fin (numPaths T)) :
    (strictAncChain T p).length ≤ Nat.log 2 m + 1 := by
  unfold strictAncChain
  dsimp only
  split_ifs
  · simp
  · exact T.length_ancestorChain_le _

theorem strictAncTopWts_length_le (p : Fin (numPaths T)) :
    (strictAncTopWts T wt p).length ≤ Nat.log 2 m + 1 := by
  unfold strictAncTopWts dedupStrictAnc
  rw [List.length_map]
  exact le_trans (dedupLast_length_le _ _) (strictAncChain_length_le T p)

theorem mem_strictAncTopWts_exists {p : Fin (numPaths T)} {k : ℕ}
    (hk : k ∈ strictAncTopWts T wt p) : ∃ v : Fin m, wt v = k := by
  unfold strictAncTopWts at hk; rw [List.mem_map] at hk
  obtain ⟨pr, _, rfl⟩ := hk; exact ⟨pr.1, rfl⟩

theorem strictAncChain_pairwise_wt (hw : T.WeaklyIncreasing wt) (p : Fin (numPaths T)) :
    (strictAncChain T p).Pairwise (fun a b => wt a.1 ≤ wt b.1) := by
  unfold strictAncChain
  dsimp only
  split_ifs with hr
  · simp
  · have hsp := T.ancestorChain_spec (T.parent (pathTopOf T p))
    refine hsp.2.2.imp_of_mem fun {a b} ha hb hdep => ?_
    have ha1 := (hsp.1 a ha).2.2.1
    have ha2 := (hsp.1 a ha).2.2.2
    have hb1 := (hsp.1 b hb).2.2.1
    have hb2 := (hsp.1 b hb).2.2.2
    have ha_anc : T.IsAncestor a.1 (T.parent (pathTopOf T p)) := T.isAncestor_trans ha1 ha2
    have hb_anc : T.IsAncestor b.1 (T.parent (pathTopOf T p)) := T.isAncestor_trans hb1 hb2
    have hab : T.IsAncestor a.1 b.1 :=
      (T.isAncestor_iff_depth_le_of_ancestors ha_anc hb_anc).mpr (by have := ha1.1; omega)
    exact hw.ancestor_le hab

theorem strictAncTopWts_pairwise_lt (hw : T.WeaklyIncreasing wt) (p : Fin (numPaths T)) :
    (strictAncTopWts T wt p).Pairwise (· < ·) :=
  dedupLast_map_pairwise_lt (fun pr : Fin m × Fin m => wt pr.1)
    (strictAncChain_pairwise_wt T wt hw p)

theorem strictAncEntries_nodup (hw : T.WeaklyIncreasing wt) (p : Fin (numPaths T)) :
    ((strictAncEntries T wt p).map Entry.key).Nodup := by
  have hmap : (strictAncEntries T wt p).map Entry.key = strictAncTopWts T wt p := by
    simp [strictAncEntries, strictAncTopWts, List.map_map]
  rw [hmap]
  exact (strictAncTopWts_pairwise_lt T wt hw p).imp (fun h => Nat.ne_of_lt h)

theorem strictAncEntries_length_le (p : Fin (numPaths T)) :
    (strictAncEntries T wt p).length ≤ Nat.log 2 m + 1 := by
  unfold strictAncEntries
  rw [List.length_map]
  have := strictAncTopWts_length_le T wt p
  unfold strictAncTopWts at this; rw [List.length_map] at this; exact this

/-! ## Pure mathematical correctness of the heavy-path search algorithm -/

/-- **Within-path predecessor correctness**: if `u` lies on heavy path `p`, `t < wt u`, and
`predIndex (dedupPathWeights p) t = some idx`, then `(dedupPathNodes p)[idx]` is the exact lowest
ancestor of `u` in `T` with weight `≤ t`. -/
theorem dedupPath_pred_isWeightedAncestor (hw : T.WeaklyIncreasing wt)
    {u : Fin m} {t : ℕ} (hlt : t < wt u)
    {idx : ℕ} (hpred : predIndex (dedupPathWeights T wt ⟨pathIdOf T u, pathIdOf_lt T u⟩) t =
      some idx) :
    ∃ hidx : idx < (dedupPathNodes T wt ⟨pathIdOf T u, pathIdOf_lt T u⟩).length,
      T.IsWeightedAncestor wt u t
        ((dedupPathNodes T wt ⟨pathIdOf T u, pathIdOf_lt T u⟩)[idx]'hidx) := by
  set p : Fin (numPaths T) := ⟨pathIdOf T u, pathIdOf_lt T u⟩
  have hptop : pathTopOf T p = T.pathTop u := pathTopOf_pathIdOf T u
  have hsort := dedupPathWeights_pairwise_lt T wt hw p
  obtain ⟨hi_w, hw_le, hw_max⟩ := predIndex_eq_some_iff.mp hpred
  have hidx : idx < (dedupPathNodes T wt p).length := by
    simpa [dedupPathWeights] using hi_w
  refine ⟨hidx, ?_⟩
  set a := (dedupPathNodes T wt p)[idx]'hidx
  have hwa : wt a = (dedupPathWeights T wt p)[idx]'hi_w := by simp [dedupPathWeights, a]
  have ha_mem_dedup : a ∈ dedupPathNodes T wt p := List.getElem_mem hidx
  have ha_mem_path : a ∈ T.pathNodes (T.pathTop u) := by
    rw [← hptop]; exact dedupLast_subset wt _ a ha_mem_dedup
  obtain ⟨ia, hia, rfl_a⟩ := List.getElem_of_mem ha_mem_path
  have ha_spec := T.pathNodes_getElem (T.pathTop u) ia hia
  rw [rfl_a] at ha_spec
  obtain ⟨hiu, rfl_u⟩ := T.mem_pathNodes_at u
  have hu_spec := T.pathNodes_getElem (T.pathTop u) (T.depth u - T.depth (T.pathTop u)) hiu
  rw [rfl_u] at hu_spec
  have ha_dep_lt : T.depth a < T.depth u := by
    by_contra hge
    have hua : T.IsAncestor u a :=
      (T.isAncestor_iff_depth_le_of_ancestors hu_spec.2.2.2 ha_spec.2.2.2).mpr (by omega)
    have := hw.ancestor_le hua
    omega
  have hau : T.IsAncestor a u :=
    (T.isAncestor_iff_depth_le_of_ancestors ha_spec.2.2.2 hu_spec.2.2.2).mpr (by omega)
  refine ⟨hau, by omega, fun b hbu hbt => ?_⟩
  by_cases hdb : T.depth (T.pathTop u) ≤ T.depth b
  · have htb : T.IsAncestor (T.pathTop u) b :=
      (T.isAncestor_iff_depth_le_of_ancestors (T.pathTop_isAncestor u) hbu).mpr hdb
    have hb_top : T.pathTop b = T.pathTop u := T.pathTop_eq_of_between htb hbu
    obtain ⟨hib, hbeq⟩ := T.mem_pathNodes_at b
    have hb_mem : b ∈ T.pathNodes (pathTopOf T p) := by
      have hm := List.getElem_mem hib; rw [hbeq] at hm; rw [hptop, ← hb_top]; exact hm
    have hbw_mem : wt b ∈ dedupPathWeights T wt p := mem_dedupLast_map wt hb_mem
    obtain ⟨jb, hjb, hjb_eq⟩ := List.getElem_of_mem hbw_mem
    have hjb_le : jb ≤ idx := hw_max jb hjb (by omega)
    have hwb_le_wa : wt b ≤ wt a := by
      rw [hwa, ← hjb_eq]
      by_cases heq : jb = idx
      · subst heq; exact le_refl _
      · exact le_of_lt ((List.pairwise_iff_getElem.mp hsort) jb idx hjb hi_w (by omega))
    have hlast := dedupLast_is_last wt (pathNodes_pairwise_wt T wt hw (pathTopOf T p))
      (pathNodes_pairwise_depth T (pathTopOf T p)) ha_mem_dedup hb_mem hwb_le_wa
    rcases hlast with rfl | hdep_lt
    · exact T.isAncestor_refl _
    · exact (T.isAncestor_iff_depth_le_of_ancestors hbu hau).mpr (by omega)
  · have htop_anc : T.IsAncestor (T.pathTop u) a := ha_spec.2.2.1
    have hb_top : T.IsAncestor b (T.pathTop u) :=
      (T.isAncestor_iff_depth_le_of_ancestors hbu (T.pathTop_isAncestor u)).mpr (by omega)
    exact T.isAncestor_trans hb_top htop_anc

/-- **Cross-path reduction (no strict ancestor)**: when `t < wt (pathTop u)` and every weight in
`strictAncTopWts` exceeds `t`, then `t < wt T.root` (no weighted ancestor exists). -/
theorem strictAnc_none_implies_lt_root
    {u : Fin m} {t : ℕ} (hlt_top : t < wt (T.pathTop u))
    (hnone : ∀ k ∈ strictAncTopWts T wt ⟨pathIdOf T u, pathIdOf_lt T u⟩, t < k) :
    t < wt T.root := by
  set p : Fin (numPaths T) := ⟨pathIdOf T u, pathIdOf_lt T u⟩
  have hptop : pathTopOf T p = T.pathTop u := pathTopOf_pathIdOf T u
  by_cases hr : T.pathTop u = T.root
  · rwa [← hr]
  · have hchain : strictAncChain T p = T.ancestorChain (T.parent (T.pathTop u)) := by
      unfold strictAncChain; rw [hptop, ite_eq_right hr]
    obtain ⟨q, hqm, hq1, _⟩ := (T.ancestorChain_spec (T.parent (T.pathTop u))).2.1 T.root
      (T.isAncestor_root _)
    have hq_top : q.1 = T.root := hq1.trans (T.pathTop_of_isPathTop T.isPathTop_root)
    have hmem : wt T.root ∈ strictAncTopWts T wt p := by
      rw [← hq_top]
      exact mem_dedupLast_map (fun pr : Fin m × Fin m => wt pr.1) (by rwa [hchain])
    exact hnone _ hmem

/-- **Cross-path reduction (ancestor path found)**: when `t < wt (pathTop u)` and `wPred` is the
maximum weight `≤ t` in `strictAncTopWts`, the matching entry `(ancPathId, exitNode)` in
`strictAncEntries` satisfies:
* `wt (pathTop exitNode) ≤ t`, `exitNode` is an ancestor of `u`, and
* every ancestor `b` of `u` with `wt b ≤ t` is an ancestor of `exitNode` (so the weighted ancestor
  of `u` equals the weighted ancestor of `exitNode`!). -/
theorem strictAnc_pred_spec (hw : T.WeaklyIncreasing wt)
    {u : Fin m} {t wPred : ℕ} (hlt_top : t < wt (T.pathTop u))
    (hmem : wPred ∈ strictAncTopWts T wt ⟨pathIdOf T u, pathIdOf_lt T u⟩)
    (hle : wPred ≤ t)
    (hmax : ∀ k ∈ strictAncTopWts T wt ⟨pathIdOf T u, pathIdOf_lt T u⟩, k ≤ t → k ≤ wPred) :
    ∃ pr ∈ dedupStrictAnc T wt ⟨pathIdOf T u, pathIdOf_lt T u⟩,
      listLookup (strictAncEntries T wt ⟨pathIdOf T u, pathIdOf_lt T u⟩) wPred =
        some (pathIdOf T pr.1, pr.2.val) ∧
      pr.1 = T.pathTop pr.2 ∧
      wt pr.1 ≤ t ∧
      T.IsAncestor pr.2 u ∧
      (∀ a, T.IsWeightedAncestor wt pr.2 t a ↔ T.IsWeightedAncestor wt u t a) := by
  set p : Fin (numPaths T) := ⟨pathIdOf T u, pathIdOf_lt T u⟩
  have hptop : pathTopOf T p = T.pathTop u := pathTopOf_pathIdOf T u
  have hnr : T.pathTop u ≠ T.root := by
    intro hr
    have hemp : strictAncTopWts T wt p = [] := by
      simp [strictAncTopWts, dedupStrictAnc, strictAncChain, hptop, hr, dedupLast]
    rw [hemp] at hmem; exact nomatch hmem
  have hchain : strictAncChain T p = T.ancestorChain (T.parent (T.pathTop u)) := by
    unfold strictAncChain; rw [hptop, ite_eq_right hnr]
  have hsp := T.ancestorChain_spec (T.parent (T.pathTop u))
  unfold strictAncTopWts at hmem
  rw [List.mem_map] at hmem
  obtain ⟨pr, hpr_dedup, hpr_wt⟩ := hmem
  have hpr_chain : pr ∈ T.ancestorChain (T.parent (T.pathTop u)) := by
    rw [← hchain]; exact dedupLast_subset _ _ pr hpr_dedup
  have hpr_sp := hsp.1 pr hpr_chain
  have hpr_anc_u : T.IsAncestor pr.2 u :=
    T.isAncestor_trans hpr_sp.2.2.2
      (T.isAncestor_trans (T.isAncestor_parent _) (T.pathTop_isAncestor u))
  have hlu : listLookup (strictAncEntries T wt p) wPred = some (pathIdOf T pr.1, pr.2.val) := by
    have hnodup := strictAncEntries_nodup T wt hw p
    have he_mem : (⟨wt pr.1, pathIdOf T pr.1, pr.2.val⟩ : Entry) ∈ strictAncEntries T wt p :=
      List.mem_map.mpr ⟨pr, hpr_dedup, rfl⟩
    rw [← hpr_wt]
    exact (listLookup_eq_some_iff hnodup).mpr he_mem
  refine ⟨pr, hpr_dedup, hlu, hpr_sp.2.1.symm, by omega, hpr_anc_u, fun a => ?_⟩
  have hbelow : ∀ b, T.IsAncestor b u → wt b ≤ t → T.IsAncestor b pr.2 := by
    intro b hbu hbt
    have hb_not_on_u : ¬ T.IsAncestor (T.pathTop u) b := by
      intro htb; have := hw.ancestor_le htb; omega
    have hb_lt_top : T.depth b < T.depth (T.pathTop u) := by
      by_contra hge
      exact hb_not_on_u
        ((T.isAncestor_iff_depth_le_of_ancestors (T.pathTop_isAncestor u) hbu).mpr (by omega))
    have hb_top : T.IsAncestor b (T.pathTop u) :=
      (T.isAncestor_iff_depth_le_of_ancestors hbu (T.pathTop_isAncestor u)).mpr (by omega)
    have hb_par : T.IsAncestor b (T.parent (T.pathTop u)) :=
      T.isAncestor_parent_of_strict hb_top (by intro heq; subst heq; omega)
    obtain ⟨q, hq_ch, hq1, hq2⟩ := hsp.2.1 b hb_par
    have hq_wt_le : wt q.1 ≤ t :=
      le_trans (hw.ancestor_le (hq1 ▸ T.pathTop_isAncestor b)) hbt
    have hq_mem_wts : wt q.1 ∈ strictAncTopWts T wt p :=
      mem_dedupLast_map (fun x : Fin m × Fin m => wt x.1) (by rwa [hchain])
    have hq_le_pr : wt q.1 ≤ wt pr.1 := by
      rw [hpr_wt]; exact hmax _ hq_mem_wts hq_wt_le
    have hlast := dedupLast_is_last (fun x : Fin m × Fin m => wt x.1)
      (strictAncChain_pairwise_wt T wt hw p) (by rw [hchain]; exact hsp.2.2)
      hpr_dedup (by rwa [hchain]) hq_le_pr
    rcases hlast with rfl | hdep_lt
    · exact hq2
    · have hb_dep_le : T.depth b ≤ T.depth pr.2 := by
        have h1 := hq2.1; have h2 := hpr_sp.2.2.1.1; omega
      exact (T.isAncestor_iff_depth_le_of_ancestors hbu hpr_anc_u).mpr hb_dep_le
  constructor
  · rintro ⟨hap, hwat, hmaxp⟩
    exact ⟨T.isAncestor_trans hap hpr_anc_u, hwat, fun b hbu hbt => hmaxp b (hbelow b hbu hbt) hbt⟩
  · rintro ⟨hau, hwat, hmaxu⟩
    exact ⟨hbelow a hau hwat, hwat, fun b hbp hbt =>
      hmaxu b (T.isAncestor_trans hbp hpr_anc_u) hbt⟩

end TreeSetup

/-! ## Heavy-path data structure, space bound, and flat Word-RAM layout -/

/-- FusionTree on the deduplicated strict ancestor top weights of heavy path `p`. -/
@[expose] def strictAncFusionTree (w : ℕ) {m : ℕ} (T : RootedTree m) (wt : Fin m → ℕ)
    (p : Fin (numPaths T)) : Tree :=
  Tree.build (branching w) (strictAncTopWts T wt p)

/-- Complete heavy-path weighted ancestor data structure on `(T, wt)` at word width `w`. -/
structure Structure (w : ℕ) {m : ℕ} (T : RootedTree m) (wt : Fin m → ℕ) (hw_pos : 0 < w) where
  /-- Distance-sensitive predecessor structure for each heavy path's deduplicated weights. -/
  pathDP : ∀ p : Fin (numPaths T), DistPred.Structure w (dedupPathWeights T wt p) hw_pos
  /-- Static FKS dictionary mapping each strict ancestor path top weight to `(pathId, exitNode)`. -/
  ancFKS : ∀ p : Fin (numPaths T), FKS.Table w (strictAncEntries T wt p)

/-- Existence of `HeavyPathWA.Structure` whenever `4 ≤ w`, `Nat.log 2 m + 1 ≤ w`,
`6 * m ≤ 2 ^ w`, and all weights fit in `w` bits. -/
theorem exists_structure {w m : ℕ} (hw : 4 ≤ w) (T : RootedTree m) (wt : Fin m → ℕ)
    (hmono : T.WeaklyIncreasing wt) (hfit : ∀ u : Fin m, Fits w (wt u))
    (hlogw : Nat.log 2 m + 1 ≤ w) (hsize : 6 * m ≤ 2 ^ w) :
    Nonempty (Structure w T wt (by omega)) := by
  have hdp_ex : ∀ p : Fin (numPaths T),
      ∃ S : DistPred.Structure w (dedupPathWeights T wt p) (by omega), True := by
    intro p
    have hlen_le : (dedupPathWeights T wt p).length ≤ m := by
      have h1 := sum_dedupPathWeights_length_le T wt
      have h2 := Finset.single_le_sum (f := fun q : Fin (numPaths T) =>
        (dedupPathWeights T wt q).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
      omega
    have hpf : ∀ k ∈ dedupPathWeights T wt p, Fits w k := by
      intro k hk
      unfold dedupPathWeights at hk
      rw [List.mem_map] at hk
      obtain ⟨v, _, rfl⟩ := hk
      exact hfit v
    obtain ⟨S⟩ := DistPred.exists_structure hw (dedupPathWeights_pairwise_lt T wt hmono p)
      hpf (by omega)
    exact ⟨S, trivial⟩
  have hfks_ex : ∀ p : Fin (numPaths T), ∃ F : FKS.Table w (strictAncEntries T wt p), True := by
    intro p
    have hlen_le : (strictAncEntries T wt p).length ≤ m := by
      have h1 := strictAncEntries_length_le T wt p
      by_cases hm0 : m = 0
      · subst hm0; exact Fin.elim0 T.root
      · have h2 : Nat.log 2 m + 1 ≤ m := by
          have : Nat.log 2 m < m := Nat.log_lt_self 2 (by omega)
          omega
        omega
    have hkf : ∀ e ∈ strictAncEntries T wt p, Fits w e.key := by
      intro e he
      unfold strictAncEntries at he
      rw [List.mem_map] at he
      obtain ⟨pr, _, rfl⟩ := he
      exact hfit pr.1
    obtain ⟨F⟩ := FKS.exists_table hw (strictAncEntries_nodup T wt hmono p) hkf (by omega)
    exact ⟨F, trivial⟩
  choose pathDP _ using hdp_ex
  choose ancFKS _ using hfks_ex
  exact ⟨⟨pathDP, ancFKS⟩⟩

/-! ### Flat RAM layout offsets and exact space bound -/

section Layout

variable {w m : ℕ} {T : RootedTree m} {wt : Fin m → ℕ} {hw_pos : 0 < w}
variable (S : Structure w T wt hw_pos)

/-- Header size (10 words: `nodeWtBase`, `nodeGlobalBase`, `nodePathIdBase`, `nodeFingerBase`,
`pathTopWtBase`, `pathDpPtrBase`, `pathNodesPtrBase`, `pathAncFtPtrBase`, `pathAncFksPtrBase`,
plus padding). -/
@[expose] def headerSize : ℕ := 10

/-- Base address of the per-node weight array. -/
@[expose] def Structure.nodeWtBase (_S : Structure w T wt hw_pos) (base : ℕ) : ℕ :=
  base + headerSize

/-- Base address of the per-node global-id array. -/
@[expose] def Structure.nodeGlobalBase (_S : Structure w T wt hw_pos) (base : ℕ) : ℕ :=
  base + headerSize + m

/-- Base address of the per-node heavy-path id array. -/
@[expose] def Structure.nodePathIdBase (_S : Structure w T wt hw_pos) (base : ℕ) : ℕ :=
  base + headerSize + 2 * m

/-- Base address of the per-node path-finger index array. -/
@[expose] def Structure.nodeFingerBase (_S : Structure w T wt hw_pos) (base : ℕ) : ℕ :=
  base + headerSize + 3 * m

/-- Base address of the per-path top-node weight array. -/
@[expose] def Structure.pathTopWtBase (_S : Structure w T wt hw_pos) (base : ℕ) : ℕ :=
  base + headerSize + 4 * m

/-- Base address of the per-path `DistPred` pointer array. -/
@[expose] def Structure.pathDpPtrBase (_S : Structure w T wt hw_pos) (base : ℕ) : ℕ :=
  base + headerSize + 4 * m + numPaths T

/-- Base address of the per-path deduplicated-nodes pointer array. -/
@[expose] def Structure.pathNodesPtrBase (_S : Structure w T wt hw_pos) (base : ℕ) : ℕ :=
  base + headerSize + 4 * m + 2 * numPaths T

/-- Base address of the per-path ancestor fusion-tree pointer array. -/
@[expose] def Structure.pathAncFtPtrBase (_S : Structure w T wt hw_pos) (base : ℕ) : ℕ :=
  base + headerSize + 4 * m + 3 * numPaths T

/-- Base address of the per-path ancestor FKS-table pointer array. -/
@[expose] def Structure.pathAncFksPtrBase (_S : Structure w T wt hw_pos) (base : ℕ) : ℕ :=
  base + headerSize + 4 * m + 4 * numPaths T

/-- Base address of the contiguous per-path `DistPred` region. -/
@[expose] def Structure.dpRegionBase (_S : Structure w T wt hw_pos) (base : ℕ) : ℕ :=
  base + headerSize + 4 * m + 5 * numPaths T

/-- Starting address of path `p`'s `DistPred` structure. -/
@[expose] def Structure.pathDpBase (base : ℕ) (p : Fin (numPaths T)) : ℕ :=
  S.dpRegionBase base + ∑ i ∈ Finset.univ.filter (· < p), (S.pathDP i).span

/-- Base address of the contiguous per-path deduplicated-nodes region. -/
@[expose] def Structure.nodesRegionBase (base : ℕ) : ℕ :=
  S.dpRegionBase base + ∑ i : Fin (numPaths T), (S.pathDP i).span

/-- Starting address of path `p`'s deduplicated-nodes array. -/
@[expose] def Structure.pathNodesBase (base : ℕ) (p : Fin (numPaths T)) : ℕ :=
  S.nodesRegionBase base +
    ∑ i ∈ Finset.univ.filter (· < p), (dedupPathNodes T wt i).length

/-- Base address of the contiguous per-path ancestor fusion-tree region. -/
@[expose] def Structure.ancFtRegionBase (base : ℕ) : ℕ :=
  S.nodesRegionBase base + ∑ i : Fin (numPaths T), (dedupPathNodes T wt i).length

/-- Starting address of path `p`'s ancestor fusion tree. -/
@[expose] def Structure.pathAncFtBase (base : ℕ) (p : Fin (numPaths T)) : ℕ :=
  S.ancFtRegionBase base +
    ∑ i ∈ Finset.univ.filter (· < p), WordRAM.span (strictAncFusionTree w T wt i)

/-- Base address of the contiguous per-path ancestor FKS-table region. -/
@[expose] def Structure.ancFksRegionBase (base : ℕ) : ℕ :=
  S.ancFtRegionBase base + ∑ i : Fin (numPaths T), WordRAM.span (strictAncFusionTree w T wt i)

/-- Starting address of path `p`'s ancestor FKS table. -/
@[expose] def Structure.pathAncFksBase (base : ℕ) (p : Fin (numPaths T)) : ℕ :=
  S.ancFksRegionBase base + ∑ i ∈ Finset.univ.filter (· < p), (S.ancFKS i).span

/-- Total word-RAM footprint of `HeavyPathWA.Structure`. -/
@[expose] def Structure.span : ℕ :=
  headerSize + 4 * m + 5 * numPaths T +
    (∑ i : Fin (numPaths T), (S.pathDP i).span) +
    (∑ i : Fin (numPaths T), (dedupPathNodes T wt i).length) +
    (∑ i : Fin (numPaths T), WordRAM.span (strictAncFusionTree w T wt i)) +
    (∑ i : Fin (numPaths T), (S.ancFKS i).span)

/-- Exact space bound: `O(m + numPaths · (log m + 1))` words. -/
theorem Structure.span_le :
    S.span ≤ 435 * m + numPaths T * (180 * (Nat.log 2 m + 1) + 75) + 10 := by
  unfold Structure.span headerSize
  have hnp_le : numPaths T ≤ m := numPaths_le T
  have hsum_len : ∑ i : Fin (numPaths T), (dedupPathNodes T wt i).length ≤ m := by
    have h1 := sum_dedupPathWeights_length_le T wt
    simpa only [dedupPathWeights, List.length_map] using h1
  have hsum_dp : ∑ i : Fin (numPaths T), (S.pathDP i).span ≤ 380 * m + 40 * numPaths T := by
    calc ∑ i : Fin (numPaths T), (S.pathDP i).span
        ≤ ∑ i : Fin (numPaths T), (380 * (dedupPathWeights T wt i).length + 40) :=
          Finset.sum_le_sum fun i _ => (S.pathDP i).span_le
      _ = 380 * (∑ i : Fin (numPaths T), (dedupPathWeights T wt i).length) + 40 * numPaths T := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, smul_eq_mul, Nat.mul_comm (numPaths T) 40]
      _ ≤ 380 * m + 40 * numPaths T := by
          have := sum_dedupPathWeights_length_le T wt; omega
  have hsum_ft : ∑ i : Fin (numPaths T), WordRAM.span (strictAncFusionTree w T wt i) ≤
      numPaths T * (126 * (Nat.log 2 m + 1) + 18) := by
    calc ∑ i : Fin (numPaths T), WordRAM.span (strictAncFusionTree w T wt i)
        ≤ ∑ _i : Fin (numPaths T), (126 * (Nat.log 2 m + 1) + 18) := by
          refine Finset.sum_le_sum fun i _ => ?_
          unfold strictAncFusionTree
          have h1 := WordRAM.span_build_le (two_le_branching w) (strictAncTopWts T wt i)
          have h2 := strictAncTopWts_length_le T wt i
          omega
      _ = numPaths T * (126 * (Nat.log 2 m + 1) + 18) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hsum_fks : ∑ i : Fin (numPaths T), (S.ancFKS i).span ≤
      numPaths T * (54 * (Nat.log 2 m + 1) + 10) := by
    calc ∑ i : Fin (numPaths T), (S.ancFKS i).span
        ≤ ∑ _i : Fin (numPaths T), (54 * (Nat.log 2 m + 1) + 10) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h1 := (S.ancFKS i).span_le
          have h2 := strictAncEntries_length_le T wt i
          omega
      _ = numPaths T * (54 * (Nat.log 2 m + 1) + 10) := by
          simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hcomb : numPaths T * (126 * (Nat.log 2 m + 1) + 18) +
      numPaths T * (54 * (Nat.log 2 m + 1) + 10) + 45 * numPaths T ≤
      numPaths T * (180 * (Nat.log 2 m + 1) + 75) := by
    have : numPaths T * (126 * (Nat.log 2 m + 1) + 18) +
        numPaths T * (54 * (Nat.log 2 m + 1) + 10) + 45 * numPaths T =
        numPaths T * (180 * (Nat.log 2 m + 1) + 73) := by ring
    have hle : numPaths T * (180 * (Nat.log 2 m + 1) + 73) ≤
        numPaths T * (180 * (Nat.log 2 m + 1) + 75) := Nat.mul_le_mul_left _ (by omega)
    omega
  omega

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

theorem Structure.pathDpBase_add_le (base : ℕ) (p : Fin (numPaths T)) :
    S.pathDpBase base p + (S.pathDP p).span ≤ base + S.span := by
  unfold Structure.pathDpBase Structure.dpRegionBase Structure.span
  have := prefix_sum_le_total (fun i : Fin (numPaths T) => (S.pathDP i).span) p
  omega

/-- All fixed per-node and per-path arrays fit inside `[base, base + S.span)`. -/
theorem Structure.array_bounds (base : ℕ) :
    10 ≤ S.span ∧
    S.nodeWtBase base + m ≤ base + S.span ∧
    S.nodeGlobalBase base + m ≤ base + S.span ∧
    S.nodePathIdBase base + m ≤ base + S.span ∧
    S.nodeFingerBase base + m ≤ base + S.span ∧
    S.pathTopWtBase base + numPaths T ≤ base + S.span ∧
    S.pathDpPtrBase base + numPaths T ≤ base + S.span ∧
    S.pathNodesPtrBase base + numPaths T ≤ base + S.span ∧
    S.pathAncFtPtrBase base + numPaths T ≤ base + S.span ∧
    S.pathAncFksPtrBase base + numPaths T ≤ base + S.span := by
  unfold Structure.span Structure.nodeWtBase Structure.nodeGlobalBase
    Structure.nodePathIdBase Structure.nodeFingerBase Structure.pathTopWtBase
    Structure.pathDpPtrBase Structure.pathNodesPtrBase Structure.pathAncFtPtrBase
    Structure.pathAncFksPtrBase headerSize
  omega

theorem Structure.pathNodesBase_add_le (base : ℕ) (p : Fin (numPaths T)) :
    S.pathNodesBase base p + (dedupPathNodes T wt p).length ≤ base + S.span := by
  unfold Structure.pathNodesBase Structure.nodesRegionBase Structure.dpRegionBase Structure.span
  have := prefix_sum_le_total (fun i : Fin (numPaths T) => (dedupPathNodes T wt i).length) p
  omega

theorem Structure.pathAncFtBase_add_le (base : ℕ) (p : Fin (numPaths T)) :
    S.pathAncFtBase base p + WordRAM.span (strictAncFusionTree w T wt p) ≤ base + S.span := by
  unfold Structure.pathAncFtBase Structure.ancFtRegionBase Structure.nodesRegionBase
    Structure.dpRegionBase Structure.span
  have := prefix_sum_le_total
    (fun i : Fin (numPaths T) => WordRAM.span (strictAncFusionTree w T wt i)) p
  omega

theorem Structure.pathAncFksBase_add_le (base : ℕ) (p : Fin (numPaths T)) :
    S.pathAncFksBase base p + (S.ancFKS p).span ≤ base + S.span := by
  unfold Structure.pathAncFksBase Structure.ancFksRegionBase Structure.ancFtRegionBase
    Structure.nodesRegionBase Structure.dpRegionBase Structure.span
  have := prefix_sum_le_total (fun i : Fin (numPaths T) => (S.ancFKS i).span) p
  omega

/-- Flat word-RAM memory representation predicate for `HeavyPathWA.Structure` at `base` with
node-id translation `toGlobal : Fin m → ℕ`. -/
structure Structure.Rep (toGlobal : Fin m → ℕ) (base : ℕ) (mem : ℕ → ℕ) : Prop where
  hdr0 : mem base = S.nodeWtBase base
  hdr1 : mem (base + 1) = S.nodeGlobalBase base
  hdr2 : mem (base + 2) = S.nodePathIdBase base
  hdr3 : mem (base + 3) = S.nodeFingerBase base
  hdr4 : mem (base + 4) = S.pathTopWtBase base
  hdr5 : mem (base + 5) = S.pathDpPtrBase base
  hdr6 : mem (base + 6) = S.pathNodesPtrBase base
  hdr7 : mem (base + 7) = S.pathAncFtPtrBase base
  hdr8 : mem (base + 8) = S.pathAncFksPtrBase base
  nodeWt_rep : ∀ u : Fin m, mem (S.nodeWtBase base + u.val) = wt u
  nodeGlobal_rep : ∀ u : Fin m, mem (S.nodeGlobalBase base + u.val) = toGlobal u
  nodePathId_rep : ∀ u : Fin m, mem (S.nodePathIdBase base + u.val) = pathIdOf T u
  nodeFinger_rep : ∀ u : Fin m, mem (S.nodeFingerBase base + u.val) = fingerOf T wt u
  pathTopWt_rep : ∀ p : Fin (numPaths T), mem (S.pathTopWtBase base + p.val) = wt (pathTopOf T p)
  pathDpPtr_rep : ∀ p : Fin (numPaths T), mem (S.pathDpPtrBase base + p.val) = S.pathDpBase base p
  pathNodesPtr_rep : ∀ p : Fin (numPaths T),
    mem (S.pathNodesPtrBase base + p.val) = S.pathNodesBase base p
  pathAncFtPtr_rep : ∀ p : Fin (numPaths T),
    mem (S.pathAncFtPtrBase base + p.val) = S.pathAncFtBase base p
  pathAncFksPtr_rep : ∀ p : Fin (numPaths T),
    mem (S.pathAncFksPtrBase base + p.val) = S.pathAncFksBase base p
  pathDp_rep : ∀ p : Fin (numPaths T), (S.pathDP p).Rep (S.pathDpBase base p) mem
  pathNodes_rep : ∀ (p : Fin (numPaths T)) (j : Fin (dedupPathNodes T wt p).length),
    mem (S.pathNodesBase base p + j.val) = toGlobal ((dedupPathNodes T wt p)[j.val]'j.isLt)
  pathAncFt_rep : ∀ p : Fin (numPaths T),
    WordRAM.Rep (parameterWords w) (strictAncFusionTree w T wt p) (S.pathAncFtBase base p) mem
  pathAncFks_rep : ∀ p : Fin (numPaths T), (S.ancFKS p).Rep (S.pathAncFksBase base p) mem

/-- Frame invariance of `HeavyPathWA.Structure.Rep`. -/
theorem Structure.Rep.congr {toGlobal : Fin m → ℕ} {base : ℕ} {mem₁ mem₂ : ℕ → ℕ}
    (h : S.Rep toGlobal base mem₁)
    (heq : ∀ a, base ≤ a → a < base + S.span → mem₂ a = mem₁ a) :
    S.Rep toGlobal base mem₂ := by
  have hhdr : ∀ k < 9, base ≤ base + k ∧ base + k < base + S.span := fun k hk => by
    unfold Structure.span headerSize; omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heq base (hhdr 0 (by omega)).1 (hhdr 0 (by omega)).2]; exact h.hdr0
  · rw [heq _ (hhdr 1 (by omega)).1 (hhdr 1 (by omega)).2]; exact h.hdr1
  · rw [heq _ (hhdr 2 (by omega)).1 (hhdr 2 (by omega)).2]; exact h.hdr2
  · rw [heq _ (hhdr 3 (by omega)).1 (hhdr 3 (by omega)).2]; exact h.hdr3
  · rw [heq _ (hhdr 4 (by omega)).1 (hhdr 4 (by omega)).2]; exact h.hdr4
  · rw [heq _ (hhdr 5 (by omega)).1 (hhdr 5 (by omega)).2]; exact h.hdr5
  · rw [heq _ (hhdr 6 (by omega)).1 (hhdr 6 (by omega)).2]; exact h.hdr6
  · rw [heq _ (hhdr 7 (by omega)).1 (hhdr 7 (by omega)).2]; exact h.hdr7
  · rw [heq _ (hhdr 8 (by omega)).1 (hhdr 8 (by omega)).2]; exact h.hdr8
  · intro u
    rw [heq _ (by unfold Structure.nodeWtBase headerSize; omega)
      (by unfold Structure.nodeWtBase Structure.span headerSize; omega)]
    exact h.nodeWt_rep u
  · intro u
    rw [heq _ (by unfold Structure.nodeGlobalBase headerSize; omega)
      (by unfold Structure.nodeGlobalBase Structure.span headerSize; omega)]
    exact h.nodeGlobal_rep u
  · intro u
    rw [heq _ (by unfold Structure.nodePathIdBase headerSize; omega)
      (by unfold Structure.nodePathIdBase Structure.span headerSize; omega)]
    exact h.nodePathId_rep u
  · intro u
    rw [heq _ (by unfold Structure.nodeFingerBase headerSize; omega)
      (by unfold Structure.nodeFingerBase Structure.span headerSize; omega)]
    exact h.nodeFinger_rep u
  · intro p
    rw [heq _ (by unfold Structure.pathTopWtBase headerSize; omega)
      (by unfold Structure.pathTopWtBase Structure.span headerSize; omega)]
    exact h.pathTopWt_rep p
  · intro p
    rw [heq _ (by unfold Structure.pathDpPtrBase headerSize; omega)
      (by unfold Structure.pathDpPtrBase Structure.span headerSize; omega)]
    exact h.pathDpPtr_rep p
  · intro p
    rw [heq _ (by unfold Structure.pathNodesPtrBase headerSize; omega)
      (by unfold Structure.pathNodesPtrBase Structure.span headerSize; omega)]
    exact h.pathNodesPtr_rep p
  · intro p
    rw [heq _ (by unfold Structure.pathAncFtPtrBase headerSize; omega)
      (by unfold Structure.pathAncFtPtrBase Structure.span headerSize; omega)]
    exact h.pathAncFtPtr_rep p
  · intro p
    rw [heq _ (by unfold Structure.pathAncFksPtrBase headerSize; omega)
      (by unfold Structure.pathAncFksPtrBase Structure.span headerSize; omega)]
    exact h.pathAncFksPtr_rep p
  · intro p
    have hle := S.pathDpBase_add_le base p
    exact (h.pathDp_rep p).congr fun a ha1 ha2 =>
      heq a (by unfold Structure.pathDpBase Structure.dpRegionBase headerSize at ha1; omega)
        (by omega)
  · intro p j
    have hle := S.pathNodesBase_add_le base p
    rw [heq _ (by
      unfold Structure.pathNodesBase Structure.nodesRegionBase Structure.dpRegionBase headerSize
      omega) (by omega)]
    exact h.pathNodes_rep p j
  · intro p
    have hle := S.pathAncFtBase_add_le base p
    refine Block.HoldsList.frame (h.pathAncFt_rep p) fun a ha1 ha2 => ?_
    rw [encode_length] at ha2
    exact heq a (by
      unfold Structure.pathAncFtBase Structure.ancFtRegionBase Structure.nodesRegionBase
        Structure.dpRegionBase headerSize at ha1
      omega) (by omega)
  · intro p
    have hle := S.pathAncFksBase_add_le base p
    exact (h.pathAncFks_rep p).congr fun a ha1 ha2 =>
      heq a (by
        unfold Structure.pathAncFksBase Structure.ancFksRegionBase Structure.ancFtRegionBase
          Structure.nodesRegionBase Structure.dpRegionBase headerSize at ha1
        omega) (by omega)

private def Structure.headerWords (base : ℕ) : List ℕ :=
  [ S.nodeWtBase base, S.nodeGlobalBase base, S.nodePathIdBase base, S.nodeFingerBase base,
    S.pathTopWtBase base, S.pathDpPtrBase base, S.pathNodesPtrBase base,
    S.pathAncFtPtrBase base, S.pathAncFksPtrBase base, 0 ]

/-- Flat RAM serializer writing `HeavyPathWA.Structure` into `[base, base + S.span)`. -/
noncomputable def Structure.writeMem (toGlobal : Fin m → ℕ) (base : ℕ) (bg : ℕ → ℕ) : ℕ → ℕ :=
  let m0 := writeRange base (S.headerWords base) bg
  let m1 := writeRange (S.nodeWtBase base) ((List.finRange m).map wt) m0
  let m2 := writeRange (S.nodeGlobalBase base) ((List.finRange m).map toGlobal) m1
  let m3 := writeRange (S.nodePathIdBase base) ((List.finRange m).map (pathIdOf T)) m2
  let m4 := writeRange (S.nodeFingerBase base) ((List.finRange m).map (fingerOf T wt)) m3
  let m5 := writeRange (S.pathTopWtBase base)
    ((List.finRange (numPaths T)).map fun p => wt (pathTopOf T p)) m4
  let m6 := writeRange (S.pathDpPtrBase base)
    ((List.finRange (numPaths T)).map fun p => S.pathDpBase base p) m5
  let m7 := writeRange (S.pathNodesPtrBase base)
    ((List.finRange (numPaths T)).map fun p => S.pathNodesBase base p) m6
  let m8 := writeRange (S.pathAncFtPtrBase base)
    ((List.finRange (numPaths T)).map fun p => S.pathAncFtBase base p) m7
  let m9 := writeRange (S.pathAncFksPtrBase base)
    ((List.finRange (numPaths T)).map fun p => S.pathAncFksBase base p) m8
  let m10 := foldWrites (List.finRange (numPaths T))
    (fun p mem => (S.pathDP p).writeMem (S.pathDpBase base p) mem) m9
  let m11 := foldWrites (List.finRange (numPaths T))
    (fun p mem => writeRange (S.pathNodesBase base p)
      ((dedupPathNodes T wt p).map toGlobal) mem) m10
  let m12 := foldWrites (List.finRange (numPaths T))
    (fun p mem => writeRange (S.pathAncFtBase base p)
      (encode (parameterWords w) (S.pathAncFtBase base p) (strictAncFusionTree w T wt p)) mem) m11
  foldWrites (List.finRange (numPaths T))
    (fun p mem => (S.ancFKS p).writeMem (S.pathAncFksBase base p) mem) m12

theorem Structure.writeMem_outside (toGlobal : Fin m → ℕ) (base : ℕ) (bg : ℕ → ℕ) {a : ℕ}
    (ha : a < base ∨ base + S.span ≤ a) :
    S.writeMem toGlobal base bg a = bg a := by
  unfold Structure.writeMem
  rw [foldWrites_outside (List.finRange (numPaths T)) _ (S.pathAncFksBase base)
    (fun p => S.pathAncFksBase base p + (S.ancFKS p).span)
    (fun p _ mem x hx => (S.ancFKS p).writeMem_outside _ mem hx) _ (fun p _ => by
      have h1 := S.pathAncFksBase_add_le base p
      have h2 : base ≤ S.pathAncFksBase base p := by
        unfold Structure.pathAncFksBase Structure.ancFksRegionBase Structure.ancFtRegionBase
          Structure.nodesRegionBase Structure.dpRegionBase headerSize; omega
      omega)]
  rw [foldWrites_outside (List.finRange (numPaths T)) _ (S.pathAncFtBase base)
    (fun p => S.pathAncFtBase base p + WordRAM.span (strictAncFusionTree w T wt p))
    (fun p _ mem x hx => writeRange_outside _ _ mem (by rw [encode_length]; exact hx))
    _ (fun p _ => by
      have h1 := S.pathAncFtBase_add_le base p
      have h2 : base ≤ S.pathAncFtBase base p := by
        unfold Structure.pathAncFtBase Structure.ancFtRegionBase Structure.nodesRegionBase
          Structure.dpRegionBase headerSize; omega
      omega)]
  rw [foldWrites_outside (List.finRange (numPaths T)) _ (S.pathNodesBase base)
    (fun p => S.pathNodesBase base p + (dedupPathNodes T wt p).length)
    (fun p _ mem x hx => writeRange_outside _ _ mem (by simpa [List.length_map] using hx))
    _ (fun p _ => by
      have h1 := S.pathNodesBase_add_le base p
      have h2 : base ≤ S.pathNodesBase base p := by
        unfold Structure.pathNodesBase Structure.nodesRegionBase Structure.dpRegionBase
          headerSize; omega
      omega)]
  rw [foldWrites_outside (List.finRange (numPaths T)) _ (S.pathDpBase base)
    (fun p => S.pathDpBase base p + (S.pathDP p).span)
    (fun p _ mem x hx => (S.pathDP p).writeMem_outside _ mem hx) _ (fun p _ => by
      have h1 := S.pathDpBase_add_le base p
      have h2 : base ≤ S.pathDpBase base p := by
        unfold Structure.pathDpBase Structure.dpRegionBase headerSize; omega
      omega)]
  rw [writeRange_outside (S.pathAncFksPtrBase base) _ _ (by
    simp only [List.length_map, List.length_finRange]
    unfold Structure.pathAncFksPtrBase Structure.span headerSize at *; omega)]
  rw [writeRange_outside (S.pathAncFtPtrBase base) _ _ (by
    simp only [List.length_map, List.length_finRange]
    unfold Structure.pathAncFtPtrBase Structure.span headerSize at *; omega)]
  rw [writeRange_outside (S.pathNodesPtrBase base) _ _ (by
    simp only [List.length_map, List.length_finRange]
    unfold Structure.pathNodesPtrBase Structure.span headerSize at *; omega)]
  rw [writeRange_outside (S.pathDpPtrBase base) _ _ (by
    simp only [List.length_map, List.length_finRange]
    unfold Structure.pathDpPtrBase Structure.span headerSize at *; omega)]
  rw [writeRange_outside (S.pathTopWtBase base) _ _ (by
    simp only [List.length_map, List.length_finRange]
    unfold Structure.pathTopWtBase Structure.span headerSize at *; omega)]
  rw [writeRange_outside (S.nodeFingerBase base) _ _ (by
    simp only [List.length_map, List.length_finRange]
    unfold Structure.nodeFingerBase Structure.span headerSize at *; omega)]
  rw [writeRange_outside (S.nodePathIdBase base) _ _ (by
    simp only [List.length_map, List.length_finRange]
    unfold Structure.nodePathIdBase Structure.span headerSize at *; omega)]
  rw [writeRange_outside (S.nodeGlobalBase base) _ _ (by
    simp only [List.length_map, List.length_finRange]
    unfold Structure.nodeGlobalBase Structure.span headerSize at *; omega)]
  rw [writeRange_outside (S.nodeWtBase base) _ _ (by
    simp only [List.length_map, List.length_finRange]
    unfold Structure.nodeWtBase Structure.span headerSize at *; omega)]
  rw [writeRange_outside base _ _ (by
    simp only [Structure.headerWords, List.length_cons, List.length_nil]
    unfold Structure.span headerSize at *; omega)]

theorem Structure.rep_writeMem (toGlobal : Fin m → ℕ) (base : ℕ) (bg : ℕ → ℕ) :
    S.Rep toGlobal base (S.writeMem toGlobal base bg) := by
  unfold Structure.writeMem
  set m0 := writeRange base (S.headerWords base) bg
  set m1 := writeRange (S.nodeWtBase base) ((List.finRange m).map wt) m0
  set m2 := writeRange (S.nodeGlobalBase base) ((List.finRange m).map toGlobal) m1
  set m3 := writeRange (S.nodePathIdBase base) ((List.finRange m).map (pathIdOf T)) m2
  set m4 := writeRange (S.nodeFingerBase base) ((List.finRange m).map (fingerOf T wt)) m3
  set m5 := writeRange (S.pathTopWtBase base)
    ((List.finRange (numPaths T)).map fun p => wt (pathTopOf T p)) m4
  set m6 := writeRange (S.pathDpPtrBase base)
    ((List.finRange (numPaths T)).map fun p => S.pathDpBase base p) m5
  set m7 := writeRange (S.pathNodesPtrBase base)
    ((List.finRange (numPaths T)).map fun p => S.pathNodesBase base p) m6
  set m8 := writeRange (S.pathAncFtPtrBase base)
    ((List.finRange (numPaths T)).map fun p => S.pathAncFtBase base p) m7
  set m9 := writeRange (S.pathAncFksPtrBase base)
    ((List.finRange (numPaths T)).map fun p => S.pathAncFksBase base p) m8
  set m10 := foldWrites (List.finRange (numPaths T))
    (fun p mem => (S.pathDP p).writeMem (S.pathDpBase base p) mem) m9
  set m11 := foldWrites (List.finRange (numPaths T))
    (fun p mem => writeRange (S.pathNodesBase base p)
      ((dedupPathNodes T wt p).map toGlobal) mem) m10
  set m12 := foldWrites (List.finRange (numPaths T))
    (fun p mem => writeRange (S.pathAncFtBase base p)
      (encode (parameterWords w) (S.pathAncFtBase base p) (strictAncFusionTree w T wt p)) mem) m11
  set m13 := foldWrites (List.finRange (numPaths T))
    (fun p mem => (S.ancFKS p).writeMem (S.pathAncFksBase base p) mem) m12
  have hm13_out : ∀ a, a < S.ancFksRegionBase base → m13 a = m12 a := fun a ha =>
    foldWrites_outside (List.finRange (numPaths T)) _ (S.pathAncFksBase base)
      (fun p => S.pathAncFksBase base p + (S.ancFKS p).span)
      (fun p _ mem x hx => (S.ancFKS p).writeMem_outside _ mem hx) m12
      (fun p _ => Or.inl (by unfold Structure.pathAncFksBase; omega))
  have hm12_out : ∀ a, a < S.ancFtRegionBase base → m12 a = m11 a := fun a ha =>
    foldWrites_outside (List.finRange (numPaths T)) _ (S.pathAncFtBase base)
      (fun p => S.pathAncFtBase base p + WordRAM.span (strictAncFusionTree w T wt p))
      (fun p _ mem x hx => writeRange_outside _ _ mem (by rw [encode_length]; exact hx))
      m11 (fun p _ => Or.inl (by unfold Structure.pathAncFtBase; omega))
  have hm11_out : ∀ a, a < S.nodesRegionBase base → m11 a = m10 a := fun a ha =>
    foldWrites_outside (List.finRange (numPaths T)) _ (S.pathNodesBase base)
      (fun p => S.pathNodesBase base p + (dedupPathNodes T wt p).length)
      (fun p _ mem x hx => writeRange_outside _ _ mem (by simpa [List.length_map] using hx))
      m10 (fun p _ => Or.inl (by unfold Structure.pathNodesBase; omega))
  have hm10_out : ∀ a, a < S.dpRegionBase base → m10 a = m9 a := fun a ha =>
    foldWrites_outside (List.finRange (numPaths T)) _ (S.pathDpBase base)
      (fun p => S.pathDpBase base p + (S.pathDP p).span)
      (fun p _ mem x hx => (S.pathDP p).writeMem_outside _ mem hx)
      m9 (fun p _ => Or.inl (by unfold Structure.pathDpBase; omega))
  have hpre : ∀ a, a < S.dpRegionBase base → m13 a = m9 a := fun a ha => by
    rw [hm13_out a (by
          unfold Structure.ancFksRegionBase Structure.ancFtRegionBase Structure.nodesRegionBase
          omega),
        hm12_out a (by unfold Structure.ancFtRegionBase Structure.nodesRegionBase; omega),
        hm11_out a (by unfold Structure.nodesRegionBase; omega),
        hm10_out a ha]
  have hm9_lt : ∀ a, a < S.pathAncFksPtrBase base → m9 a = m8 a := fun a ha =>
    writeRange_outside _ _ _ (Or.inl ha)
  have hm8_lt : ∀ a, a < S.pathAncFtPtrBase base → m8 a = m7 a := fun a ha =>
    writeRange_outside _ _ _ (Or.inl ha)
  have hm7_lt : ∀ a, a < S.pathNodesPtrBase base → m7 a = m6 a := fun a ha =>
    writeRange_outside _ _ _ (Or.inl ha)
  have hm6_lt : ∀ a, a < S.pathDpPtrBase base → m6 a = m5 a := fun a ha =>
    writeRange_outside _ _ _ (Or.inl ha)
  have hm5_lt : ∀ a, a < S.pathTopWtBase base → m5 a = m4 a := fun a ha =>
    writeRange_outside _ _ _ (Or.inl ha)
  have hm4_lt : ∀ a, a < S.nodeFingerBase base → m4 a = m3 a := fun a ha =>
    writeRange_outside _ _ _ (Or.inl ha)
  have hm3_lt : ∀ a, a < S.nodePathIdBase base → m3 a = m2 a := fun a ha =>
    writeRange_outside _ _ _ (Or.inl ha)
  have hm2_lt : ∀ a, a < S.nodeGlobalBase base → m2 a = m1 a := fun a ha =>
    writeRange_outside _ _ _ (Or.inl ha)
  have hm1_lt : ∀ a, a < S.nodeWtBase base → m1 a = m0 a := fun a ha =>
    writeRange_outside _ _ _ (Or.inl ha)
  have hhdr : ∀ k (hk : k < 10), m13 (base + k) = (S.headerWords base)[k]'(by
      simp [Structure.headerWords]; omega) := by
    intro k hk
    rw [hpre _ (by unfold Structure.dpRegionBase headerSize; omega),
        hm9_lt _ (by unfold Structure.pathAncFksPtrBase headerSize; omega),
        hm8_lt _ (by unfold Structure.pathAncFtPtrBase headerSize; omega),
        hm7_lt _ (by unfold Structure.pathNodesPtrBase headerSize; omega),
        hm6_lt _ (by unfold Structure.pathDpPtrBase headerSize; omega),
        hm5_lt _ (by unfold Structure.pathTopWtBase headerSize; omega),
        hm4_lt _ (by unfold Structure.nodeFingerBase headerSize; omega),
        hm3_lt _ (by unfold Structure.nodePathIdBase headerSize; omega),
        hm2_lt _ (by unfold Structure.nodeGlobalBase headerSize; omega),
        hm1_lt _ (by unfold Structure.nodeWtBase headerSize; omega)]
    exact writeRange_get base (S.headerWords base) bg (by simp [Structure.headerWords]; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [Structure.headerWords] using hhdr 0 (by omega)
  · simpa [Structure.headerWords] using hhdr 1 (by omega)
  · simpa [Structure.headerWords] using hhdr 2 (by omega)
  · simpa [Structure.headerWords] using hhdr 3 (by omega)
  · simpa [Structure.headerWords] using hhdr 4 (by omega)
  · simpa [Structure.headerWords] using hhdr 5 (by omega)
  · simpa [Structure.headerWords] using hhdr 6 (by omega)
  · simpa [Structure.headerWords] using hhdr 7 (by omega)
  · simpa [Structure.headerWords] using hhdr 8 (by omega)
  · intro u
    rw [hpre _ (by unfold Structure.nodeWtBase Structure.dpRegionBase headerSize; omega),
        hm9_lt _ (by unfold Structure.nodeWtBase Structure.pathAncFksPtrBase headerSize; omega),
        hm8_lt _ (by unfold Structure.nodeWtBase Structure.pathAncFtPtrBase headerSize; omega),
        hm7_lt _ (by unfold Structure.nodeWtBase Structure.pathNodesPtrBase headerSize; omega),
        hm6_lt _ (by unfold Structure.nodeWtBase Structure.pathDpPtrBase headerSize; omega),
        hm5_lt _ (by unfold Structure.nodeWtBase Structure.pathTopWtBase headerSize; omega),
        hm4_lt _ (by unfold Structure.nodeWtBase Structure.nodeFingerBase headerSize; omega),
        hm3_lt _ (by unfold Structure.nodeWtBase Structure.nodePathIdBase headerSize; omega),
        hm2_lt _ (by unfold Structure.nodeWtBase Structure.nodeGlobalBase headerSize; omega)]
    dsimp only [m1]
    rw [writeRange_get (S.nodeWtBase base) ((List.finRange m).map wt) m0
      (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
  · intro u
    rw [hpre _ (by unfold Structure.nodeGlobalBase Structure.dpRegionBase headerSize; omega),
        hm9_lt _ (by unfold Structure.nodeGlobalBase Structure.pathAncFksPtrBase headerSize; omega),
        hm8_lt _ (by unfold Structure.nodeGlobalBase Structure.pathAncFtPtrBase headerSize; omega),
        hm7_lt _ (by unfold Structure.nodeGlobalBase Structure.pathNodesPtrBase headerSize; omega),
        hm6_lt _ (by unfold Structure.nodeGlobalBase Structure.pathDpPtrBase headerSize; omega),
        hm5_lt _ (by unfold Structure.nodeGlobalBase Structure.pathTopWtBase headerSize; omega),
        hm4_lt _ (by unfold Structure.nodeGlobalBase Structure.nodeFingerBase headerSize; omega),
        hm3_lt _ (by unfold Structure.nodeGlobalBase Structure.nodePathIdBase headerSize; omega)]
    dsimp only [m2]
    rw [writeRange_get (S.nodeGlobalBase base) ((List.finRange m).map toGlobal) m1
      (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
  · intro u
    rw [hpre _ (by unfold Structure.nodePathIdBase Structure.dpRegionBase headerSize; omega),
        hm9_lt _ (by unfold Structure.nodePathIdBase Structure.pathAncFksPtrBase headerSize; omega),
        hm8_lt _ (by unfold Structure.nodePathIdBase Structure.pathAncFtPtrBase headerSize; omega),
        hm7_lt _ (by unfold Structure.nodePathIdBase Structure.pathNodesPtrBase headerSize; omega),
        hm6_lt _ (by unfold Structure.nodePathIdBase Structure.pathDpPtrBase headerSize; omega),
        hm5_lt _ (by unfold Structure.nodePathIdBase Structure.pathTopWtBase headerSize; omega),
        hm4_lt _ (by unfold Structure.nodePathIdBase Structure.nodeFingerBase headerSize; omega)]
    dsimp only [m3]
    rw [writeRange_get (S.nodePathIdBase base) ((List.finRange m).map (pathIdOf T)) m2
      (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
  · intro u
    rw [hpre _ (by unfold Structure.nodeFingerBase Structure.dpRegionBase headerSize; omega),
        hm9_lt _ (by unfold Structure.nodeFingerBase Structure.pathAncFksPtrBase headerSize; omega),
        hm8_lt _ (by unfold Structure.nodeFingerBase Structure.pathAncFtPtrBase headerSize; omega),
        hm7_lt _ (by unfold Structure.nodeFingerBase Structure.pathNodesPtrBase headerSize; omega),
        hm6_lt _ (by unfold Structure.nodeFingerBase Structure.pathDpPtrBase headerSize; omega),
        hm5_lt _ (by unfold Structure.nodeFingerBase Structure.pathTopWtBase headerSize; omega)]
    dsimp only [m4]
    rw [writeRange_get (S.nodeFingerBase base) ((List.finRange m).map (fingerOf T wt)) m3
      (by simp only [List.length_map, List.length_finRange]; exact u.isLt)]; simp
  · intro p
    rw [hpre _ (by unfold Structure.pathTopWtBase Structure.dpRegionBase headerSize; omega),
        hm9_lt _ (by unfold Structure.pathTopWtBase Structure.pathAncFksPtrBase headerSize; omega),
        hm8_lt _ (by unfold Structure.pathTopWtBase Structure.pathAncFtPtrBase headerSize; omega),
        hm7_lt _ (by unfold Structure.pathTopWtBase Structure.pathNodesPtrBase headerSize; omega),
        hm6_lt _ (by unfold Structure.pathTopWtBase Structure.pathDpPtrBase headerSize; omega)]
    dsimp only [m5]
    rw [writeRange_get (S.pathTopWtBase base)
      ((List.finRange (numPaths T)).map fun q => wt (pathTopOf T q)) m4
      (by simp only [List.length_map, List.length_finRange]; exact p.isLt)]; simp
  · intro p
    rw [hpre _ (by unfold Structure.pathDpPtrBase Structure.dpRegionBase headerSize; omega),
        hm9_lt _ (by unfold Structure.pathDpPtrBase Structure.pathAncFksPtrBase headerSize; omega),
        hm8_lt _ (by unfold Structure.pathDpPtrBase Structure.pathAncFtPtrBase headerSize; omega),
        hm7_lt _ (by unfold Structure.pathDpPtrBase Structure.pathNodesPtrBase headerSize; omega)]
    dsimp only [m6]
    rw [writeRange_get (S.pathDpPtrBase base)
      ((List.finRange (numPaths T)).map fun q => S.pathDpBase base q) m5
      (by simp only [List.length_map, List.length_finRange]; exact p.isLt)]; simp
  · intro p
    rw [hpre _ (by unfold Structure.pathNodesPtrBase Structure.dpRegionBase headerSize; omega),
        hm9_lt _
          (by unfold Structure.pathNodesPtrBase Structure.pathAncFksPtrBase headerSize; omega),
        hm8_lt _
          (by unfold Structure.pathNodesPtrBase Structure.pathAncFtPtrBase headerSize; omega)]
    dsimp only [m7]
    rw [writeRange_get (S.pathNodesPtrBase base)
      ((List.finRange (numPaths T)).map fun q => S.pathNodesBase base q) m6
      (by simp only [List.length_map, List.length_finRange]; exact p.isLt)]; simp
  · intro p
    rw [hpre _ (by unfold Structure.pathAncFtPtrBase Structure.dpRegionBase headerSize; omega),
        hm9_lt _
          (by unfold Structure.pathAncFtPtrBase Structure.pathAncFksPtrBase headerSize; omega)]
    dsimp only [m8]
    rw [writeRange_get (S.pathAncFtPtrBase base)
      ((List.finRange (numPaths T)).map fun q => S.pathAncFtBase base q) m7
      (by simp only [List.length_map, List.length_finRange]; exact p.isLt)]; simp
  · intro p
    rw [hpre _ (by unfold Structure.pathAncFksPtrBase Structure.dpRegionBase headerSize; omega)]
    dsimp only [m9]
    rw [writeRange_get (S.pathAncFksPtrBase base)
      ((List.finRange (numPaths T)).map fun q => S.pathAncFksBase base q) m8
      (by simp only [List.length_map, List.length_finRange]; exact p.isLt)]; simp
  · intro p
    have hdisj : ∀ q₁ q₂ : Fin (numPaths T), q₁ ≠ q₂ →
        S.pathDpBase base q₁ + (S.pathDP q₁).span ≤ S.pathDpBase base q₂ ∨
        S.pathDpBase base q₂ + (S.pathDP q₂).span ≤ S.pathDpBase base q₁ := by
      intro q₁ q₂ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; unfold Structure.pathDpBase
        have := prefix_sum_mono (fun i : Fin (numPaths T) => (S.pathDP i).span) hlt; omega
      · right; unfold Structure.pathDpBase
        have := prefix_sum_mono (fun i : Fin (numPaths T) => (S.pathDP i).span) hgt; omega
    obtain ⟨m', hm'⟩ := foldWrites_exists_mem (List.finRange (numPaths T))
      (fun q mem => (S.pathDP q).writeMem (S.pathDpBase base q) mem)
      (S.pathDpBase base) (fun q => S.pathDpBase base q + (S.pathDP q).span)
      (List.nodup_finRange (numPaths T))
      (fun q _ mem a ha => (S.pathDP q).writeMem_outside _ mem ha)
      (fun q₁ _ q₂ _ hne => hdisj q₁ q₂ hne) m9 (List.mem_finRange p)
    have hle_nr : S.pathDpBase base p + (S.pathDP p).span ≤ S.nodesRegionBase base := by
      unfold Structure.pathDpBase Structure.nodesRegionBase
      have := prefix_sum_le_total (fun i : Fin (numPaths T) => (S.pathDP i).span) p; omega
    refine ((S.pathDP p).rep_writeMem (S.pathDpBase base p) m').congr fun a ha1 ha2 => ?_
    rw [hm13_out a (by unfold Structure.ancFksRegionBase Structure.ancFtRegionBase; omega),
        hm12_out a (by unfold Structure.ancFtRegionBase; omega),
        hm11_out a (by omega)]
    exact hm' a ha1 ha2
  · intro p j
    have hdisj : ∀ q₁ q₂ : Fin (numPaths T), q₁ ≠ q₂ →
        S.pathNodesBase base q₁ + (dedupPathNodes T wt q₁).length ≤ S.pathNodesBase base q₂ ∨
        S.pathNodesBase base q₂ + (dedupPathNodes T wt q₂).length ≤ S.pathNodesBase base q₁ := by
      intro q₁ q₂ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; unfold Structure.pathNodesBase
        have := prefix_sum_mono (fun i : Fin (numPaths T) => (dedupPathNodes T wt i).length) hlt
        omega
      · right; unfold Structure.pathNodesBase
        have := prefix_sum_mono (fun i : Fin (numPaths T) => (dedupPathNodes T wt i).length) hgt
        omega
    obtain ⟨m', hm'⟩ := foldWrites_exists_mem (List.finRange (numPaths T))
      (fun q mem => writeRange (S.pathNodesBase base q) ((dedupPathNodes T wt q).map toGlobal) mem)
      (S.pathNodesBase base) (fun q => S.pathNodesBase base q + (dedupPathNodes T wt q).length)
      (List.nodup_finRange (numPaths T))
      (fun q _ mem a ha => writeRange_outside _ _ mem (by simpa [List.length_map] using ha))
      (fun q₁ _ q₂ _ hne => hdisj q₁ q₂ hne) m10 (List.mem_finRange p)
    have hle_ft : S.pathNodesBase base p + (dedupPathNodes T wt p).length ≤
        S.ancFtRegionBase base := by
      unfold Structure.pathNodesBase Structure.ancFtRegionBase
      have := prefix_sum_le_total (fun i : Fin (numPaths T) => (dedupPathNodes T wt i).length) p
      omega
    rw [hm13_out _ (by unfold Structure.ancFksRegionBase; omega),
        hm12_out _ (by omega)]
    dsimp only [m11]
    rw [hm' _ (by omega) (by omega)]
    rw [writeRange_get (S.pathNodesBase base p) ((dedupPathNodes T wt p).map toGlobal) m'
      (by simp only [List.length_map]; exact j.isLt)]; simp
  · intro p
    have hdisj : ∀ q₁ q₂ : Fin (numPaths T), q₁ ≠ q₂ →
        S.pathAncFtBase base q₁ + WordRAM.span (strictAncFusionTree w T wt q₁) ≤
          S.pathAncFtBase base q₂ ∨
        S.pathAncFtBase base q₂ + WordRAM.span (strictAncFusionTree w T wt q₂) ≤
          S.pathAncFtBase base q₁ := by
      intro q₁ q₂ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; unfold Structure.pathAncFtBase
        have := prefix_sum_mono
          (fun i : Fin (numPaths T) => WordRAM.span (strictAncFusionTree w T wt i)) hlt
        omega
      · right; unfold Structure.pathAncFtBase
        have := prefix_sum_mono
          (fun i : Fin (numPaths T) => WordRAM.span (strictAncFusionTree w T wt i)) hgt
        omega
    obtain ⟨m', hm'⟩ := foldWrites_exists_mem (List.finRange (numPaths T))
      (fun q mem => writeRange (S.pathAncFtBase base q)
        (encode (parameterWords w) (S.pathAncFtBase base q) (strictAncFusionTree w T wt q)) mem)
      (S.pathAncFtBase base)
      (fun q => S.pathAncFtBase base q + WordRAM.span (strictAncFusionTree w T wt q))
      (List.nodup_finRange (numPaths T))
      (fun q _ mem a ha => writeRange_outside _ _ mem (by rw [encode_length]; exact ha))
      (fun q₁ _ q₂ _ hne => hdisj q₁ q₂ hne) m11 (List.mem_finRange p)
    have hle_fks : S.pathAncFtBase base p + WordRAM.span (strictAncFusionTree w T wt p) ≤
        S.ancFksRegionBase base := by
      unfold Structure.pathAncFtBase Structure.ancFksRegionBase
      have := prefix_sum_le_total
        (fun i : Fin (numPaths T) => WordRAM.span (strictAncFusionTree w T wt i)) p
      omega
    refine Block.HoldsList.frame (writeRange_holdsList (S.pathAncFtBase base p) _ m')
      fun a ha1 ha2 => ?_
    rw [encode_length] at ha2
    rw [hm13_out a (by omega)]
    exact hm' a ha1 ha2
  · intro p
    have hdisj : ∀ q₁ q₂ : Fin (numPaths T), q₁ ≠ q₂ →
        S.pathAncFksBase base q₁ + (S.ancFKS q₁).span ≤ S.pathAncFksBase base q₂ ∨
        S.pathAncFksBase base q₂ + (S.ancFKS q₂).span ≤ S.pathAncFksBase base q₁ := by
      intro q₁ q₂ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · left; unfold Structure.pathAncFksBase
        have := prefix_sum_mono (fun i : Fin (numPaths T) => (S.ancFKS i).span) hlt; omega
      · right; unfold Structure.pathAncFksBase
        have := prefix_sum_mono (fun i : Fin (numPaths T) => (S.ancFKS i).span) hgt; omega
    obtain ⟨m', hm'⟩ := foldWrites_exists_mem (List.finRange (numPaths T))
      (fun q mem => (S.ancFKS q).writeMem (S.pathAncFksBase base q) mem)
      (S.pathAncFksBase base) (fun q => S.pathAncFksBase base q + (S.ancFKS q).span)
      (List.nodup_finRange (numPaths T))
      (fun q _ mem a ha => (S.ancFKS q).writeMem_outside _ mem ha)
      (fun q₁ _ q₂ _ hne => hdisj q₁ q₂ hne) m12 (List.mem_finRange p)
    exact ((S.ancFKS p).rep_writeMem (S.pathAncFksBase base p) m').congr fun a ha1 ha2 =>
      hm' a ha1 ha2

theorem Structure.writeMem_fits (hw : 4 ≤ w)
    {toGlobal : Fin m → ℕ} {base : ℕ} {bg : ℕ → ℕ}
    (hbg : ∀ a, Fits w (bg a))
    (hwt_fit : ∀ u : Fin m, Fits w (wt u))
    (hg_fit : ∀ u : Fin m, Fits w (toGlobal u))
    (harena : Fits w (base + S.span)) :
    ∀ a, Fits w (S.writeMem toGlobal base bg a) := by
  have hhdr_fit : ∀ v ∈ S.headerWords base, Fits w v := by
    intro v hv
    simp only [Structure.headerWords, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact harena.of_le (by unfold Structure.nodeWtBase Structure.span headerSize; omega)
    · exact harena.of_le (by unfold Structure.nodeGlobalBase Structure.span headerSize; omega)
    · exact harena.of_le (by unfold Structure.nodePathIdBase Structure.span headerSize; omega)
    · exact harena.of_le (by unfold Structure.nodeFingerBase Structure.span headerSize; omega)
    · exact harena.of_le (by unfold Structure.pathTopWtBase Structure.span headerSize; omega)
    · exact harena.of_le (by unfold Structure.pathDpPtrBase Structure.span headerSize; omega)
    · exact harena.of_le (by unfold Structure.pathNodesPtrBase Structure.span headerSize; omega)
    · exact harena.of_le (by unfold Structure.pathAncFtPtrBase Structure.span headerSize; omega)
    · exact harena.of_le (by unfold Structure.pathAncFksPtrBase Structure.span headerSize; omega)
    · exact fits_zero w
  have hm_fit : Fits w m := harena.of_le (by unfold Structure.span headerSize; omega)
  have hnp_fit : Fits w (numPaths T) := hm_fit.of_le (numPaths_le T)
  unfold Structure.writeMem
  have hm0 := writeRange_fits base (S.headerWords base) bg hbg hhdr_fit
  have hm1 := writeRange_fits (S.nodeWtBase base) ((List.finRange m).map wt) _ hm0 (by
    intro v hv; simp only [List.mem_map, List.mem_finRange, true_and] at hv
    obtain ⟨u, rfl⟩ := hv; exact hwt_fit u)
  have hm2 := writeRange_fits (S.nodeGlobalBase base) ((List.finRange m).map toGlobal) _ hm1 (by
    intro v hv; simp only [List.mem_map, List.mem_finRange, true_and] at hv
    obtain ⟨u, rfl⟩ := hv; exact hg_fit u)
  have hm3 := writeRange_fits (S.nodePathIdBase base) ((List.finRange m).map (pathIdOf T)) _ hm2 (by
    intro v hv; simp only [List.mem_map, List.mem_finRange, true_and] at hv
    obtain ⟨u, rfl⟩ := hv; exact hnp_fit.of_le (Nat.le_of_lt (pathIdOf_lt T u)))
  have hm4 := writeRange_fits (S.nodeFingerBase base) ((List.finRange m).map (fingerOf T wt))
    _ hm3 (by
      intro v hv; simp only [List.mem_map, List.mem_finRange, true_and] at hv
      obtain ⟨u, rfl⟩ := hv
      have hlt := fingerOf_lt T wt u
      have hle := Finset.single_le_sum (f := fun q : Fin (numPaths T) =>
        (dedupPathWeights T wt q).length) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ ⟨pathIdOf T u, pathIdOf_lt T u⟩)
      have hsum := sum_dedupPathWeights_length_le T wt
      exact hm_fit.of_le (by omega))
  have hm5 := writeRange_fits (S.pathTopWtBase base)
    ((List.finRange (numPaths T)).map fun p => wt (pathTopOf T p)) _ hm4 (by
      intro v hv; simp only [List.mem_map, List.mem_finRange, true_and] at hv
      obtain ⟨p, rfl⟩ := hv; exact hwt_fit (pathTopOf T p))
  have hm6 := writeRange_fits (S.pathDpPtrBase base)
    ((List.finRange (numPaths T)).map fun p => S.pathDpBase base p) _ hm5 (by
      intro v hv; simp only [List.mem_map, List.mem_finRange, true_and] at hv
      obtain ⟨p, rfl⟩ := hv; exact harena.of_le (by have := S.pathDpBase_add_le base p; omega))
  have hm7 := writeRange_fits (S.pathNodesPtrBase base)
    ((List.finRange (numPaths T)).map fun p => S.pathNodesBase base p) _ hm6 (by
      intro v hv; simp only [List.mem_map, List.mem_finRange, true_and] at hv
      obtain ⟨p, rfl⟩ := hv; exact harena.of_le (by have := S.pathNodesBase_add_le base p; omega))
  have hm8 := writeRange_fits (S.pathAncFtPtrBase base)
    ((List.finRange (numPaths T)).map fun p => S.pathAncFtBase base p) _ hm7 (by
      intro v hv; simp only [List.mem_map, List.mem_finRange, true_and] at hv
      obtain ⟨p, rfl⟩ := hv; exact harena.of_le (by have := S.pathAncFtBase_add_le base p; omega))
  have hm9 := writeRange_fits (S.pathAncFksPtrBase base)
    ((List.finRange (numPaths T)).map fun p => S.pathAncFksBase base p) _ hm8 (by
      intro v hv; simp only [List.mem_map, List.mem_finRange, true_and] at hv
      obtain ⟨p, rfl⟩ := hv; exact harena.of_le (by have := S.pathAncFksBase_add_le base p; omega))
  have hm10 := foldWrites_fits (List.finRange (numPaths T))
    (fun p mem => (S.pathDP p).writeMem (S.pathDpBase base p) mem)
    (fun p _ mem hmem => by
      have hpf : ∀ k ∈ dedupPathWeights T wt p, Fits w k := by
        intro k hk; unfold dedupPathWeights at hk; rw [List.mem_map] at hk
        obtain ⟨v, _, rfl⟩ := hk; exact hwt_fit v
      have hplen : Fits w (dedupPathWeights T wt p).length := by
        have h1 := sum_dedupPathWeights_length_le T wt
        have h2 := Finset.single_le_sum (f := fun q : Fin (numPaths T) =>
          (dedupPathWeights T wt q).length) (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
        exact hm_fit.of_le (by omega)
      exact (S.pathDP p).writeMem_fits hw hpf hplen hmem
        (harena.of_le (S.pathDpBase_add_le base p)))
    _ hm9
  have hm11 := foldWrites_fits (List.finRange (numPaths T))
    (fun p mem => writeRange (S.pathNodesBase base p) ((dedupPathNodes T wt p).map toGlobal) mem)
    (fun p _ mem hmem => writeRange_fits (S.pathNodesBase base p)
      ((dedupPathNodes T wt p).map toGlobal) mem hmem (by
        intro v hv; rw [List.mem_map] at hv; obtain ⟨u, _, rfl⟩ := hv; exact hg_fit u))
    _ hm10
  have hm12 := foldWrites_fits (List.finRange (numPaths T))
    (fun p mem => writeRange (S.pathAncFtBase base p)
      (encode (parameterWords w) (S.pathAncFtBase base p) (strictAncFusionTree w T wt p)) mem)
    (fun p _ mem hmem => by
      have hkf : ∀ k ∈ strictAncTopWts T wt p, Fits w k := by
        intro k hk; unfold strictAncTopWts at hk; rw [List.mem_map] at hk
        obtain ⟨pr, _, rfl⟩ := hk; exact hwt_fit pr.1
      have ha : ArenaFits w (S.pathAncFtBase base p) (strictAncFusionTree w T wt p) :=
        harena.of_le (S.pathAncFtBase_add_le base p)
      exact writeRange_fits _ _ mem hmem (encode_build_fits hkf ha))
    _ hm11
  exact foldWrites_fits (List.finRange (numPaths T))
    (fun p mem => (S.ancFKS p).writeMem (S.pathAncFksBase base p) mem)
    (fun p _ mem hmem => (S.ancFKS p).writeMem_fits hw hmem (by
      intro e he; unfold strictAncEntries at he; rw [List.mem_map] at he
      obtain ⟨pr, _, rfl⟩ := he
      exact ⟨hwt_fit pr.1, hnp_fit.of_le (Nat.le_of_lt (pathIdOf_lt T pr.1)),
        hm_fit.of_le (Nat.le_of_lt pr.2.isLt)⟩)
      (harena.of_le (S.pathAncFksBase_add_le base p)))
    _ hm12

end Layout

end Papers.arxiv_2606_31030.HeavyPathWA
