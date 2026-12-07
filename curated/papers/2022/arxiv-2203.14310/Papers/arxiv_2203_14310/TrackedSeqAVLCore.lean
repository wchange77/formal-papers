module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Gawrychowski, Karol Pokorski,
   "Sublinear Dynamic Interval Scheduling (on one or multiple machines)", arXiv:2203.14310,
   https://arxiv.org/abs/2203.14310. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2203_14310.SeqAVL
public import Papers.arxiv_2203_14310.AVLMap
public import Papers.arxiv_2203_14310.OneMachineActive
import Mathlib.Tactic.Linarith

/-!
# Core Parent-Tracked Sequence AVL Operations (`TrackedSeqAVLCore`)

This module implements the structural parent-tracking operations (`setRootParentM`, `mkNodeM`,
`singletonM`, `rotateRightM`, `rotateLeftM`, `balanceM`, `joinM`, `concatM`, `splitAtRootM`)
layering `AVLMap ℕ TrackedNode` parent/left-subtree metadata on top of `SeqAVL (ℕ × τ)`.
Every operation projects identically onto its `SeqAVL` counterpart while maintaining exact
parent pointers in `O(log n * log cap)` visits.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

universe u

/-! ### `SeqAVL` Index Lookup (`getAtWithCost`) -/

section GetAt

variable {τ : Type u}

/-- Retrieve the `k`-th element (`t.toList[k]?`) of a `SeqAVL` in `≤ t.cachedHeight + 1` visits. -/
@[expose] def SeqAVL.getAtWithCost (k : ℕ) : SeqAVL τ → Option τ × ℕ
  | .nil => (none, 1)
  | .node a _ _ _ _ l r =>
    if k < l.size then
      let res := SeqAVL.getAtWithCost k l
      (res.1, res.2 + 1)
    else if k = l.size then
      (some a, 1)
    else
      let res := SeqAVL.getAtWithCost (k - l.size - 1) r
      (res.1, res.2 + 1)

/-- Correctness and `O(height)` visit bound for `SeqAVL.getAtWithCost`. -/
theorem SeqAVL.getAtWithCost_spec {δ : τ → ℤ} {t : SeqAVL τ} (hv : SeqAVL.Valid δ t) (k : ℕ) :
    (SeqAVL.getAtWithCost k t).1 = t.toList[k]? ∧
    (SeqAVL.getAtWithCost k t).2 ≤ t.cachedHeight + 1 := by
  induction t generalizing k with
  | nil => simp [SeqAVL.getAtWithCost]
  | node a h s sd mp l r ihl ihr =>
    obtain ⟨⟨hh, hcl, hcr⟩, ⟨_, _, hbl, hbr⟩, ⟨_, _, _, hal, har⟩⟩ := hv
    have hvl : SeqAVL.Valid δ l := ⟨hcl, hbl, hal⟩
    have hvr : SeqAVL.Valid δ r := ⟨hcr, hbr, har⟩
    have hllen : l.size = l.toList.length := hal.size_eq_length
    simp only [← SeqAVL.cachedHeight_eq_toUnitAVL] at hh
    simp only [SeqAVL.getAtWithCost, SeqAVL.cachedHeight_node, SeqAVL.toList_node]
    split_ifs with hlt heq
    · obtain ⟨h1, h2⟩ := ihl hvl k
      refine ⟨?_, by omega⟩
      rw [h1, List.getElem?_append_left (by omega)]
    · refine ⟨?_, by omega⟩
      rw [List.getElem?_append_right (by omega)]
      have hsub : k - l.toList.length = 0 := by omega
      rw [hsub]; rfl
    · obtain ⟨h1, h2⟩ := ihr hvr (k - l.size - 1)
      refine ⟨?_, by omega⟩
      rw [List.getElem?_append_right (by omega)]
      have hsub : k - l.toList.length = (k - l.size - 1) + 1 := by omega
      rw [hsub]; exact h1

end GetAt

/-! ### Parent-Pointer Metadata Invariant -/

/-- Metadata stored in `AVLMap ℕ TrackedNode` for each node ID in a tracked `SeqAVL (ℕ × τ)`. -/
@[ext]
structure TrackedNode where
  /-- Parent node ID and side (`false` = left child, `true` = right child), or `none` at root. -/
  parent : Option (ℕ × Bool)
  /-- Cached size of this node's left subtree. -/
  leftSize : ℕ
  /-- Cached weight sum of this node's left subtree. -/
  leftSum : ℤ
  /-- Weight `δ v` of this node's payload. -/
  delta : ℤ
  deriving DecidableEq

/-- Helper: logarithmic height bound on any valid `AVLMap κ ν`. -/
theorem avlMap_cachedHeight_le_two_mul_log {κ ν : Type} [LinearOrder κ]
    {m : AVLMap κ ν} (hm : AVLMap.Valid m) :
    m.cachedHeight ≤ 2 * Nat.log 2 ((AVLMap.keys m).card + 1) := by
  rw [AVLMap.cachedHeight_eq_toAVLTree]
  exact avl_cachedHeight_le_two_mul_log hm

section TrackedOps

variable {τ : Type}

/-- Weight function lifted to ID-tagged entries `(id, v)`. -/
@[expose] def liftWeight (δ : τ → ℤ) (p : ℕ × τ) : ℤ := δ p.2

/-- Evaluate `liftWeight` on an `(id, tok)` pair. -/
theorem liftWeight_apply (δ : τ → ℤ) (p : ℕ × τ) : liftWeight δ p = δ p.2 := rfl

/-- Exact metadata match for a subtree `t` whose root has parent `p?`. -/
@[expose] def TreeMatchesMeta (δ : τ → ℤ) (p? : Option (ℕ × Bool)) :
    SeqAVL (ℕ × τ) → AVLMap ℕ TrackedNode → Prop
  | .nil, _ => True
  | .node (id, v) _ _ _ _ l r, m =>
    (AVLMap.findWithCost id m).1 = some ⟨p?, l.size, l.sumDelta, δ v⟩ ∧
    TreeMatchesMeta δ (some (id, false)) l m ∧
    TreeMatchesMeta δ (some (id, true)) r m

/-- Relaxed metadata match for an intermediate subtree `t` (root's `parent` field is arbitrary). -/
@[expose] def SubtreeMatchesMeta (δ : τ → ℤ) : SeqAVL (ℕ × τ) → AVLMap ℕ TrackedNode → Prop
  | .nil, _ => True
  | .node (id, v) _ _ _ _ l r, m =>
    (∃ p?, (AVLMap.findWithCost id m).1 = some ⟨p?, l.size, l.sumDelta, δ v⟩) ∧
    TreeMatchesMeta δ (some (id, false)) l m ∧
    TreeMatchesMeta δ (some (id, true)) r m

theorem SubtreeMatchesMeta.nil (δ : τ → ℤ) (m : AVLMap ℕ TrackedNode) :
    SubtreeMatchesMeta δ .nil m := trivial

theorem TreeMatchesMeta.toSubtree {δ : τ → ℤ} {p? : Option (ℕ × Bool)}
    {t : SeqAVL (ℕ × τ)} {m : AVLMap ℕ TrackedNode} (h : TreeMatchesMeta δ p? t m) :
    SubtreeMatchesMeta δ t m := by
  cases t with
  | nil => trivial
  | node a _ _ _ _ l r => exact ⟨⟨p?, h.1⟩, h.2.1, h.2.2⟩

/-- Every ID present in `t.toList` belongs to `AVLMap.keys m` when `TreeMatchesMeta` holds. -/
theorem TreeMatchesMeta.mem_keys {δ : τ → ℤ} {p? : Option (ℕ × Bool)}
    {t : SeqAVL (ℕ × τ)} {m : AVLMap ℕ TrackedNode} (hm : AVLMap.Valid m)
    (h : TreeMatchesMeta δ p? t m) {id : ℕ} (hid : id ∈ t.toList.map Prod.fst) :
    id ∈ AVLMap.keys m := by
  induction t generalizing p? with
  | nil => simp at hid
  | node a _ _ _ _ l r ihl ihr =>
    rcases a with ⟨rid, rv⟩
    obtain ⟨hfind, hl, hr⟩ := h
    simp only [SeqAVL.toList_node, List.map_append, List.map_cons, List.mem_append,
      List.mem_cons] at hid
    rcases hid with h1 | rfl | h2
    · exact ihl hl h1
    · by_contra hnot
      have hnone := (AVLMap.findWithCost_spec id hm).1.mpr hnot
      rw [hnone] at hfind; cases hfind
    · exact ihr hr h2

theorem SubtreeMatchesMeta.mem_keys {δ : τ → ℤ} {t : SeqAVL (ℕ × τ)}
    {m : AVLMap ℕ TrackedNode} (hm : AVLMap.Valid m)
    (h : SubtreeMatchesMeta δ t m) {id : ℕ} (hid : id ∈ t.toList.map Prod.fst) :
    id ∈ AVLMap.keys m := by
  cases t with
  | nil => simp at hid
  | node a nh ns nsd nmp l r =>
    rcases a with ⟨rid, rv⟩
    obtain ⟨⟨p?, hfind⟩, hl, hr⟩ := h
    have ht : TreeMatchesMeta δ p? (.node (rid, rv) nh ns nsd nmp l r) m := ⟨hfind, hl, hr⟩
    exact ht.mem_keys hm hid

/-- Framing lemma: if `m'` agrees with `m` on all IDs of `t`, `TreeMatchesMeta` is preserved. -/
theorem TreeMatchesMeta.congr {δ : τ → ℤ} {p? : Option (ℕ × Bool)}
    {t : SeqAVL (ℕ × τ)} {m m' : AVLMap ℕ TrackedNode}
    (h : TreeMatchesMeta δ p? t m)
    (hag : ∀ id ∈ t.toList.map Prod.fst,
      (AVLMap.findWithCost id m').1 = (AVLMap.findWithCost id m).1) :
    TreeMatchesMeta δ p? t m' := by
  induction t generalizing p? with
  | nil => trivial
  | node a _ _ _ _ l r ihl ihr =>
    rcases a with ⟨rid, rv⟩
    obtain ⟨hfind, hl, hr⟩ := h
    refine ⟨?_, ?_, ?_⟩
    · rw [hag rid (by simp)]; exact hfind
    · exact ihl hl (fun id hid => hag id (by simp [hid]))
    · exact ihr hr (fun id hid => hag id (by simp [hid]))

theorem SubtreeMatchesMeta.congr {δ : τ → ℤ} {t : SeqAVL (ℕ × τ)}
    {m m' : AVLMap ℕ TrackedNode}
    (h : SubtreeMatchesMeta δ t m)
    (hag : ∀ id ∈ t.toList.map Prod.fst,
      (AVLMap.findWithCost id m').1 = (AVLMap.findWithCost id m).1) :
    SubtreeMatchesMeta δ t m' := by
  cases t with
  | nil => trivial
  | node a _ _ _ _ l r =>
    rcases a with ⟨rid, rv⟩
    obtain ⟨⟨p?, hfind⟩, hl, hr⟩ := h
    exact ⟨⟨p?, by rw [hag rid (by simp)]; exact hfind⟩,
      hl.congr (fun id hid => hag id (by simp [hid])),
      hr.congr (fun id hid => hag id (by simp [hid]))⟩

/-- Helper: split `Nodup` of `((xs ++ ys).map Prod.fst)`. -/
theorem nodup_append_ids {xs ys : List (ℕ × τ)}
    (hnd : ((xs ++ ys).map Prod.fst).Nodup) :
    (xs.map Prod.fst).Nodup ∧
    (ys.map Prod.fst).Nodup ∧
    (∀ id, id ∈ xs.map Prod.fst → id ∉ ys.map Prod.fst) := by
  rw [List.map_append, List.nodup_append] at hnd
  exact ⟨hnd.1, hnd.2.1, fun id h1 h2 => hnd.2.2 id h1 id h2 rfl⟩

/-- Helper: `l` and `r` have disjoint ID sets and neither contains `rid` when `Nodup` holds. -/
theorem nodup_node_ids {rid : ℕ} {rv : τ} {h s : ℕ} {sd mp : ℤ} {l r : SeqAVL (ℕ × τ)}
    (hnd : ((SeqAVL.node (rid, rv) h s sd mp l r).toList.map Prod.fst).Nodup) :
    (l.toList.map Prod.fst).Nodup ∧
    (r.toList.map Prod.fst).Nodup ∧
    rid ∉ l.toList.map Prod.fst ∧
    rid ∉ r.toList.map Prod.fst ∧
    (∀ id, id ∈ l.toList.map Prod.fst → id ∉ r.toList.map Prod.fst) := by
  obtain ⟨hndl, hnd_cr, hdisj⟩ := nodup_append_ids hnd
  rw [List.map_cons, List.nodup_cons] at hnd_cr
  refine ⟨hndl, hnd_cr.2, ?_, hnd_cr.1, ?_⟩
  · intro hl; exact hdisj rid hl (by simp)
  · intro id hl hr; exact hdisj id hl (by simp [hr])

/-! ### `setRootParentM`, `mkNodeM`, and `singletonM` -/

/-- Update the root's parent pointer of `t` in `m` (`≤ 1` `AVLMap.insertWithCost`). -/
@[expose] def setRootParentM (δ : τ → ℤ) (p? : Option (ℕ × Bool)) :
    SeqAVL (ℕ × τ) → AVLMap ℕ TrackedNode → AVLMap ℕ TrackedNode × ℕ
  | .nil, m => (m, 0)
  | .node (id, v) _ _ _ _ l _, m =>
    AVLMap.insertWithCost id ⟨p?, l.size, l.sumDelta, δ v⟩ m

theorem setRootParentM_spec {δ : τ → ℤ} {t : SeqAVL (ℕ × τ)} {m : AVLMap ℕ TrackedNode}
    (hm : AVLMap.Valid m) (ht : SubtreeMatchesMeta δ t m)
    (hnd : (t.toList.map Prod.fst).Nodup) (p? : Option (ℕ × Bool)) :
    let res := setRootParentM δ p? t m
    AVLMap.Valid res.1 ∧
    AVLMap.keys res.1 = AVLMap.keys m ∧
    TreeMatchesMeta δ p? t res.1 ∧
    (∀ k, k ∉ t.toList.map Prod.fst →
      (AVLMap.findWithCost k res.1).1 = (AVLMap.findWithCost k m).1) ∧
    res.2 ≤ m.cachedHeight + 1 := by
  cases t with
  | nil =>
    exact ⟨hm, rfl, trivial, fun _ _ => rfl, Nat.zero_le _⟩
  | node a h s sd mp l r =>
    rcases a with ⟨rid, rv⟩
    obtain ⟨_, _, hrnotl, hrnotr, _⟩ := nodup_node_ids hnd
    have hrmem : rid ∈ AVLMap.keys m := ht.mem_keys hm (by simp)
    obtain ⟨hv', hkeys', hfind_self, hfind_oth, hc⟩ :=
      AVLMap.insertWithCost_spec rid ⟨p?, l.size, l.sumDelta, δ rv⟩ hm
    dsimp only [setRootParentM]
    refine ⟨hv', ?_, ?_, ?_, hc⟩
    · rw [hkeys', Finset.insert_eq_of_mem hrmem]
    · refine ⟨hfind_self, ?_, ?_⟩
      · exact ht.2.1.congr (fun id hid => hfind_oth id (fun heq => hrnotl (heq ▸ hid)))
      · exact ht.2.2.congr (fun id hid => hfind_oth id (fun heq => hrnotr (heq ▸ hid)))
    · intro k hk
      exact hfind_oth k (fun heq => hk (by simp [heq]))

/-- Smart tracked node constructor projecting directly to `SeqAVL.mkNode`: updates only the root
and the roots of `l` and `r` in `m` (at most 3 `AVLMap.insertWithCost` calls). -/
@[expose] def mkNodeM (δ : τ → ℤ) (a : ℕ × τ) (l r : SeqAVL (ℕ × τ))
    (m : AVLMap ℕ TrackedNode) : SeqAVL (ℕ × τ) × AVLMap ℕ TrackedNode × ℕ :=
  let m1 := AVLMap.insertWithCost a.1 ⟨none, l.size, l.sumDelta, δ a.2⟩ m
  let m2 := setRootParentM δ (some (a.1, false)) l m1.1
  let m3 := setRootParentM δ (some (a.1, true)) r m2.1
  (SeqAVL.mkNode (liftWeight δ) a l r, m3.1, m1.2 + m2.2 + m3.2)

private theorem mkNodeM_spec {δ : τ → ℤ} {a : ℕ × τ} {l r : SeqAVL (ℕ × τ)}
    {m : AVLMap ℕ TrackedNode} (hm : AVLMap.Valid m)
    (hl : SubtreeMatchesMeta δ l m) (hr : SubtreeMatchesMeta δ r m)
    (ha_key : a.1 ∈ AVLMap.keys m)
    (hnd : ((SeqAVL.mkNode (liftWeight δ) a l r).toList.map Prod.fst).Nodup)
    {cap : ℕ} (hcap : (AVLMap.keys m).card ≤ cap) :
    let res := mkNodeM δ a l r m
    res.1 = SeqAVL.mkNode (liftWeight δ) a l r ∧
    AVLMap.Valid res.2.1 ∧
    AVLMap.keys res.2.1 = AVLMap.keys m ∧
    TreeMatchesMeta δ none res.1 res.2.1 ∧
    (∀ k, k ∉ res.1.toList.map Prod.fst →
      (AVLMap.findWithCost k res.2.1).1 = (AVLMap.findWithCost k m).1) ∧
    res.2.2 ≤ 3 * (2 * Nat.log 2 (cap + 1) + 1) := by
  rcases a with ⟨rid, rv⟩
  obtain ⟨hndl, hndr, hrnotl, hrnotr, hdisj⟩ := nodup_node_ids hnd
  obtain ⟨hv1, hk1, hf1_self, hf1_oth, hc1⟩ :=
    AVLMap.insertWithCost_spec rid ⟨none, l.size, l.sumDelta, δ rv⟩ hm
  have hk1_eq : AVLMap.keys (AVLMap.insertWithCost rid ⟨none, l.size, l.sumDelta, δ rv⟩ m).1 =
      AVLMap.keys m := by rw [hk1, Finset.insert_eq_of_mem ha_key]
  have hl1 : SubtreeMatchesMeta δ l
      (AVLMap.insertWithCost rid ⟨none, l.size, l.sumDelta, δ rv⟩ m).1 :=
    hl.congr (fun id hid => hf1_oth id (fun heq => hrnotl (heq ▸ hid)))
  have hr1 : SubtreeMatchesMeta δ r
      (AVLMap.insertWithCost rid ⟨none, l.size, l.sumDelta, δ rv⟩ m).1 :=
    hr.congr (fun id hid => hf1_oth id (fun heq => hrnotr (heq ▸ hid)))
  obtain ⟨hv2, hk2, htl2, hf2_oth, hc2⟩ :=
    setRootParentM_spec hv1 hl1 hndl (some (rid, false))
  have hk2_eq : AVLMap.keys (setRootParentM δ (some (rid, false)) l
      (AVLMap.insertWithCost rid ⟨none, l.size, l.sumDelta, δ rv⟩ m).1).1 = AVLMap.keys m :=
    hk2.trans hk1_eq
  have hr2 : SubtreeMatchesMeta δ r (setRootParentM δ (some (rid, false)) l
      (AVLMap.insertWithCost rid ⟨none, l.size, l.sumDelta, δ rv⟩ m).1).1 :=
    hr1.congr (fun id hid => hf2_oth id (fun h => hdisj id h hid))
  obtain ⟨hv3, hk3, htr3, hf3_oth, hc3⟩ :=
    setRootParentM_spec hv2 hr2 hndr (some (rid, true))
  have hk3_eq : AVLMap.keys (setRootParentM δ (some (rid, true)) r
      (setRootParentM δ (some (rid, false)) l
        (AVLMap.insertWithCost rid ⟨none, l.size, l.sumDelta, δ rv⟩ m).1).1).1 = AVLMap.keys m :=
    hk3.trans hk2_eq
  have hh0 : m.cachedHeight ≤ 2 * Nat.log 2 (cap + 1) :=
    (avlMap_cachedHeight_le_two_mul_log hm).trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  have hh1 : (AVLMap.insertWithCost rid ⟨none, l.size, l.sumDelta, δ rv⟩ m).1.cachedHeight ≤
      2 * Nat.log 2 (cap + 1) := by
    have := avlMap_cachedHeight_le_two_mul_log hv1
    rw [hk1_eq] at this
    exact this.trans (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  have hh2 : (setRootParentM δ (some (rid, false)) l
      (AVLMap.insertWithCost rid ⟨none, l.size, l.sumDelta, δ rv⟩ m).1).1.cachedHeight ≤
      2 * Nat.log 2 (cap + 1) := by
    have := avlMap_cachedHeight_le_two_mul_log hv2
    rw [hk2_eq] at this
    exact this.trans (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  dsimp only [mkNodeM]
  refine ⟨rfl, hv3, hk3_eq, ?_, ?_, by omega⟩
  · refine ⟨?_, ?_, htr3⟩
    · rw [hf3_oth rid hrnotr, hf2_oth rid hrnotl, hf1_self]
    · exact htl2.congr (fun id hid => hf3_oth id (hdisj id hid))
  · intro k hk
    rw [SeqAVL.toList_mkNode, List.map_append, List.map_cons, List.mem_append,
      List.mem_cons, not_or, not_or] at hk
    rw [hf3_oth k hk.2.2, hf2_oth k hk.1, hf1_oth k hk.2.1]

/-- Allocate a brand-new singleton tracked node `(id, v)` (adding `id` to `m.keys`). -/
@[expose] def singletonM (δ : τ → ℤ) (id : ℕ) (v : τ) (m : AVLMap ℕ TrackedNode) :
    SeqAVL (ℕ × τ) × AVLMap ℕ TrackedNode × ℕ :=
  let ins := AVLMap.insertWithCost id ⟨none, 0, 0, δ v⟩ m
  (SeqAVL.mkNode (liftWeight δ) (id, v) .nil .nil, ins.1, ins.2)

theorem singletonM_spec (δ : τ → ℤ) (id : ℕ) (v : τ) {m : AVLMap ℕ TrackedNode}
    (hm : AVLMap.Valid m) :
    let res := singletonM δ id v m
    SeqAVL.Valid (liftWeight δ) res.1 ∧
    res.1.toList = [(id, v)] ∧
    AVLMap.Valid res.2.1 ∧
    AVLMap.keys res.2.1 = insert id (AVLMap.keys m) ∧
    TreeMatchesMeta δ none res.1 res.2.1 ∧
    (∀ k, k ≠ id → (AVLMap.findWithCost k res.2.1).1 = (AVLMap.findWithCost k m).1) ∧
    res.2.2 ≤ m.cachedHeight + 1 := by
  obtain ⟨hv', hk', hf_self, hf_oth, hc⟩ :=
    AVLMap.insertWithCost_spec id ⟨none, 0, 0, δ v⟩ hm
  refine ⟨⟨⟨rfl, trivial, trivial⟩, ⟨by simp, by simp, trivial, trivial⟩,
      ⟨rfl, rfl, rfl, trivial, trivial⟩⟩,
    rfl, hv', hk', ⟨hf_self, trivial, trivial⟩, hf_oth, hc⟩

/-! ### Tracked Rotations and Rebalancing -/

/-- Tracked right rotation projecting directly to `SeqAVL.rotateRight`. -/
@[expose] def rotateRightM (δ : τ → ℤ) (a : ℕ × τ) :
    SeqAVL (ℕ × τ) → SeqAVL (ℕ × τ) → AVLMap ℕ TrackedNode →
      SeqAVL (ℕ × τ) × AVLMap ℕ TrackedNode × ℕ
  | .node la _ _ _ _ ll lr, r, m =>
    let r1 := mkNodeM δ a lr r m
    let r2 := mkNodeM δ la ll r1.1 r1.2.1
    (r2.1, r2.2.1, r1.2.2 + r2.2.2)
  | .nil, r, m => mkNodeM δ a .nil r m

/-- Tracked left rotation projecting directly to `SeqAVL.rotateLeft`. -/
@[expose] def rotateLeftM (δ : τ → ℤ) (a : ℕ × τ) (l : SeqAVL (ℕ × τ)) :
    SeqAVL (ℕ × τ) → AVLMap ℕ TrackedNode → SeqAVL (ℕ × τ) × AVLMap ℕ TrackedNode × ℕ
  | .node ra _ _ _ _ rl rr, m =>
    let r1 := mkNodeM δ a l rl m
    let r2 := mkNodeM δ ra r1.1 rr r1.2.1
    (r2.1, r2.2.1, r1.2.2 + r2.2.2)
  | .nil, m => mkNodeM δ a l .nil m

private abbrev TrackedOpSpec (δ : τ → ℤ) (ids : List ℕ) (m : AVLMap ℕ TrackedNode)
    (t : SeqAVL (ℕ × τ)) (m' : AVLMap ℕ TrackedNode) (cost bound : ℕ) : Prop :=
  AVLMap.Valid m' ∧
  AVLMap.keys m' = AVLMap.keys m ∧
  TreeMatchesMeta δ none t m' ∧
  (∀ k, k ∉ ids → (AVLMap.findWithCost k m').1 = (AVLMap.findWithCost k m).1) ∧
  cost ≤ bound

private theorem rotateRightM_spec {δ : τ → ℤ} {a : ℕ × τ} {l r : SeqAVL (ℕ × τ)}
    {m : AVLMap ℕ TrackedNode} (hm : AVLMap.Valid m)
    (hl : SubtreeMatchesMeta δ l m) (hr : SubtreeMatchesMeta δ r m)
    (ha_key : a.1 ∈ AVLMap.keys m)
    (hnd : ((l.toList ++ a :: r.toList).map Prod.fst).Nodup)
    {cap : ℕ} (hcap : (AVLMap.keys m).card ≤ cap) :
    let res := rotateRightM δ a l r m
    res.1 = SeqAVL.rotateRight (liftWeight δ) a l r ∧
    TrackedOpSpec δ ((l.toList ++ a :: r.toList).map Prod.fst) m res.1 res.2.1 res.2.2
      (6 * (2 * Nat.log 2 (cap + 1) + 1)) := by
  cases l with
  | nil =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      mkNodeM_spec hm (SubtreeMatchesMeta.nil δ m) hr ha_key hnd hcap
    dsimp only [rotateRightM]
    exact ⟨h1, h2, h3, h4, h5, by omega⟩
  | node la lh ls lsd lmp ll lr =>
    have hnd_eq : (ll.toList ++ la :: (lr.toList ++ a :: r.toList)).map Prod.fst =
        ((SeqAVL.node la lh ls lsd lmp ll lr).toList ++ a :: r.toList).map Prod.fst := by
      simp [List.append_assoc]
    have hnd_all : ((ll.toList ++ la :: (lr.toList ++ a :: r.toList)).map Prod.fst).Nodup :=
      hnd_eq ▸ hnd
    obtain ⟨_, hnd_tail, hdisj_outer⟩ := nodup_append_ids hnd_all
    rw [List.map_cons, List.nodup_cons] at hnd_tail
    have hnd_r1 : ((SeqAVL.mkNode (liftWeight δ) a lr r).toList.map Prod.fst).Nodup := hnd_tail.2
    have hdisj_ll : ∀ id, id ∈ ll.toList.map Prod.fst →
        id ∉ (lr.toList ++ a :: r.toList).map Prod.fst := fun id h1 h2 =>
      hdisj_outer id h1 (List.mem_cons_of_mem _ h2)
    have hla_key : la.1 ∈ AVLMap.keys m := hl.mem_keys hm (by simp)
    obtain ⟨heq1, hv1, hk1, htm1, hf1, hc1⟩ :=
      mkNodeM_spec hm hl.2.2.toSubtree hr ha_key hnd_r1 hcap
    have hll1 : SubtreeMatchesMeta δ ll (mkNodeM δ a lr r m).2.1 :=
      hl.2.1.toSubtree.congr (fun id hid => hf1 id (by rw [heq1]; exact hdisj_ll id hid))
    have hnd_r2 : ((SeqAVL.mkNode (liftWeight δ) la ll (mkNodeM δ a lr r m).1).toList.map
        Prod.fst).Nodup := by
      simpa [heq1, SeqAVL.toList_mkNode] using hnd_all
    obtain ⟨heq2, hv2, hk2, htm2, hf2, hc2⟩ :=
      mkNodeM_spec hv1 hll1 htm1.toSubtree (hk1 ▸ hla_key) hnd_r2 (hk1 ▸ hcap)
    dsimp only [rotateRightM]
    rw [SeqAVL.rotateRight_node]
    refine ⟨by rw [heq2, heq1], hv2, hk2.trans hk1, htm2, ?_, by omega⟩
    intro k hk
    have hk1' : k ∉ (mkNodeM δ a lr r m).1.toList.map Prod.fst := by
      rw [heq1, SeqAVL.toList_mkNode]
      intro h; apply hk; rw [← hnd_eq, List.map_append, List.map_cons, List.mem_append]
      exact Or.inr (List.mem_cons_of_mem _ h)
    have hk2' : k ∉ (mkNodeM δ la ll (mkNodeM δ a lr r m).1 (mkNodeM δ a lr r m).2.1).1.toList.map
        Prod.fst := by
      rw [heq2, SeqAVL.toList_mkNode, heq1, SeqAVL.toList_mkNode]
      rwa [← hnd_eq] at hk
    exact (hf2 k hk2').trans (hf1 k hk1')

private theorem rotateLeftM_spec {δ : τ → ℤ} {a : ℕ × τ} {l r : SeqAVL (ℕ × τ)}
    {m : AVLMap ℕ TrackedNode} (hm : AVLMap.Valid m)
    (hl : SubtreeMatchesMeta δ l m) (hr : SubtreeMatchesMeta δ r m)
    (ha_key : a.1 ∈ AVLMap.keys m)
    (hnd : ((l.toList ++ a :: r.toList).map Prod.fst).Nodup)
    {cap : ℕ} (hcap : (AVLMap.keys m).card ≤ cap) :
    let res := rotateLeftM δ a l r m
    res.1 = SeqAVL.rotateLeft (liftWeight δ) a l r ∧
    TrackedOpSpec δ ((l.toList ++ a :: r.toList).map Prod.fst) m res.1 res.2.1 res.2.2
      (6 * (2 * Nat.log 2 (cap + 1) + 1)) := by
  cases r with
  | nil =>
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ :=
      mkNodeM_spec hm hl (SubtreeMatchesMeta.nil δ m) ha_key hnd hcap
    dsimp only [rotateLeftM]
    exact ⟨h1, h2, h3, h4, h5, by omega⟩
  | node ra rh rs rsd rmp rl rr =>
    have hnd_eq : ((l.toList ++ a :: rl.toList) ++ ra :: rr.toList).map Prod.fst =
        (l.toList ++ a :: (SeqAVL.node ra rh rs rsd rmp rl rr).toList).map Prod.fst := by
      simp [List.append_assoc]
    have hnd_all : (((l.toList ++ a :: rl.toList) ++ ra :: rr.toList).map Prod.fst).Nodup :=
      hnd_eq ▸ hnd
    obtain ⟨hnd_r1, _, hdisj_outer⟩ := nodup_append_ids hnd_all
    have hdisj_rr : ∀ id, id ∈ rr.toList.map Prod.fst →
        id ∉ (l.toList ++ a :: rl.toList).map Prod.fst := fun id h1 h2 =>
      hdisj_outer id h2 (List.mem_cons_of_mem _ h1)
    have hra_key : ra.1 ∈ AVLMap.keys m := hr.mem_keys hm (by simp)
    obtain ⟨heq1, hv1, hk1, htm1, hf1, hc1⟩ :=
      mkNodeM_spec hm hl hr.2.1.toSubtree ha_key hnd_r1 hcap
    have hrr1 : SubtreeMatchesMeta δ rr (mkNodeM δ a l rl m).2.1 :=
      hr.2.2.toSubtree.congr (fun id hid => hf1 id (by rw [heq1]; exact hdisj_rr id hid))
    have hnd_r2 : ((SeqAVL.mkNode (liftWeight δ) ra (mkNodeM δ a l rl m).1 rr).toList.map
        Prod.fst).Nodup := by
      simpa [heq1, SeqAVL.toList_mkNode] using hnd_all
    obtain ⟨heq2, hv2, hk2, htm2, hf2, hc2⟩ :=
      mkNodeM_spec hv1 htm1.toSubtree hrr1 (hk1 ▸ hra_key) hnd_r2 (hk1 ▸ hcap)
    dsimp only [rotateLeftM]
    rw [SeqAVL.rotateLeft_node]
    refine ⟨by rw [heq2, heq1], hv2, hk2.trans hk1, htm2, ?_, by omega⟩
    intro k hk
    have hk1' : k ∉ (mkNodeM δ a l rl m).1.toList.map Prod.fst := by
      rw [heq1, SeqAVL.toList_mkNode]
      intro h; apply hk; rw [← hnd_eq, List.map_append, List.mem_append]
      exact Or.inl h
    have hk2' : k ∉ (mkNodeM δ ra (mkNodeM δ a l rl m).1 rr (mkNodeM δ a l rl m).2.1).1.toList.map
        Prod.fst := by
      rw [heq2, SeqAVL.toList_mkNode, heq1, SeqAVL.toList_mkNode]
      rwa [← hnd_eq] at hk
    exact (hf2 k hk2').trans (hf1 k hk1')

/-- Tracked AVL rebalancing projecting directly to `SeqAVL.balance`. -/
@[expose] def balanceM (δ : τ → ℤ) (a : ℕ × τ) (l r : SeqAVL (ℕ × τ))
    (m : AVLMap ℕ TrackedNode) : SeqAVL (ℕ × τ) × AVLMap ℕ TrackedNode × ℕ :=
  if r.cachedHeight + 1 < l.cachedHeight then
    match l with
    | .nil => mkNodeM δ a l r m
    | .node la _ _ _ _ ll lr =>
      if lr.cachedHeight ≤ ll.cachedHeight then
        rotateRightM δ a l r m
      else
        let l1 := rotateLeftM δ la ll lr m
        let r2 := rotateRightM δ a l1.1 r l1.2.1
        (r2.1, r2.2.1, l1.2.2 + r2.2.2)
  else if l.cachedHeight + 1 < r.cachedHeight then
    match r with
    | .nil => mkNodeM δ a l r m
    | .node ra _ _ _ _ rl rr =>
      if rl.cachedHeight ≤ rr.cachedHeight then
        rotateLeftM δ a l r m
      else
        let r1 := rotateRightM δ ra rl rr m
        let r2 := rotateLeftM δ a l r1.1 r1.2.1
        (r2.1, r2.2.1, r1.2.2 + r2.2.2)
  else
    mkNodeM δ a l r m

private theorem balanceM_spec {δ : τ → ℤ} {a : ℕ × τ} {l r : SeqAVL (ℕ × τ)}
    {m : AVLMap ℕ TrackedNode} (hm : AVLMap.Valid m)
    (hl : SubtreeMatchesMeta δ l m) (hr : SubtreeMatchesMeta δ r m)
    (ha_key : a.1 ∈ AVLMap.keys m)
    (hnd : ((l.toList ++ a :: r.toList).map Prod.fst).Nodup)
    {cap : ℕ} (hcap : (AVLMap.keys m).card ≤ cap) :
    let res := balanceM δ a l r m
    res.1 = SeqAVL.balance (liftWeight δ) a l r ∧
    TrackedOpSpec δ ((l.toList ++ a :: r.toList).map Prod.fst) m res.1 res.2.1 res.2.2
      (12 * (2 * Nat.log 2 (cap + 1) + 1)) := by
  unfold balanceM
  split_ifs with h1 h2
  · rw [SeqAVL.balance_of_left_heavy _ _ h1]
    cases l with
    | nil =>
      dsimp only
      obtain ⟨e, v, k, t, f, c⟩ :=
        mkNodeM_spec hm (SubtreeMatchesMeta.nil δ m) hr ha_key hnd hcap
      exact ⟨e, v, k, t, f, by omega⟩
    | node la lh ls lsd lmp ll lr =>
      dsimp only
      split_ifs with h3
      · obtain ⟨e, v, k, t, f, c⟩ := rotateRightM_spec hm hl hr ha_key hnd hcap
        exact ⟨e, v, k, t, f, by omega⟩
      · obtain ⟨hnd_l, _, hdisj_lr⟩ := nodup_append_ids hnd
        have hla_key : la.1 ∈ AVLMap.keys m := hl.mem_keys hm (by simp)
        obtain ⟨heq1, hv1, hk1, htm1, hf1, hc1⟩ :=
          rotateLeftM_spec hm hl.2.1.toSubtree hl.2.2.toSubtree hla_key hnd_l hcap
        have htl1 : (rotateLeftM δ la ll lr m).1.toList = ll.toList ++ la :: lr.toList := by
          rw [heq1, SeqAVL.toList_rotateLeft]
        have hr1 : SubtreeMatchesMeta δ r (rotateLeftM δ la ll lr m).2.1 :=
          hr.congr (fun id hid => hf1 id (fun h => hdisj_lr id h (List.mem_cons_of_mem _ hid)))
        have hnd2 : (((rotateLeftM δ la ll lr m).1.toList ++ a :: r.toList).map Prod.fst).Nodup :=
          by simpa [htl1] using hnd
        obtain ⟨heq2, hv2, hk2, htm2, hf2, hc2⟩ :=
          rotateRightM_spec hv1 htm1.toSubtree hr1 (hk1 ▸ ha_key) hnd2 (hk1 ▸ hcap)
        dsimp only
        refine ⟨by rw [heq2, heq1], hv2, hk2.trans hk1, htm2, ?_, by omega⟩
        intro k hk
        have hk2' : k ∉ ((rotateLeftM δ la ll lr m).1.toList ++ a :: r.toList).map Prod.fst := by
          simpa [htl1] using hk
        have hk1' : k ∉ (ll.toList ++ la :: lr.toList).map Prod.fst := fun h =>
          hk (by rw [List.map_append, List.mem_append]; exact Or.inl h)
        exact (hf2 k hk2').trans (hf1 k hk1')
  · rw [SeqAVL.balance_of_right_heavy _ _ h1 h2]
    cases r with
    | nil =>
      dsimp only
      obtain ⟨e, v, k, t, f, c⟩ :=
        mkNodeM_spec hm hl (SubtreeMatchesMeta.nil δ m) ha_key hnd hcap
      exact ⟨e, v, k, t, f, by omega⟩
    | node ra rh rs rsd rmp rl rr =>
      dsimp only
      split_ifs with h3
      · obtain ⟨e, v, k, t, f, c⟩ := rotateLeftM_spec hm hl hr ha_key hnd hcap
        exact ⟨e, v, k, t, f, by omega⟩
      · obtain ⟨_, hnd_ar, hdisj_lr⟩ := nodup_append_ids hnd
        rw [List.map_cons, List.nodup_cons] at hnd_ar
        have hnd_r : ((rl.toList ++ ra :: rr.toList).map Prod.fst).Nodup := hnd_ar.2
        have hra_key : ra.1 ∈ AVLMap.keys m := hr.mem_keys hm (by simp)
        obtain ⟨heq1, hv1, hk1, htm1, hf1, hc1⟩ :=
          rotateRightM_spec hm hr.2.1.toSubtree hr.2.2.toSubtree hra_key hnd_r hcap
        have htl1 : (rotateRightM δ ra rl rr m).1.toList = rl.toList ++ ra :: rr.toList := by
          rw [heq1, SeqAVL.toList_rotateRight]
        have hl1 : SubtreeMatchesMeta δ l (rotateRightM δ ra rl rr m).2.1 :=
          hl.congr (fun id hid => hf1 id (fun h => hdisj_lr id hid (List.mem_cons_of_mem _ h)))
        have hnd2 : ((l.toList ++ a :: (rotateRightM δ ra rl rr m).1.toList).map Prod.fst).Nodup :=
          by simpa [htl1] using hnd
        obtain ⟨heq2, hv2, hk2, htm2, hf2, hc2⟩ :=
          rotateLeftM_spec hv1 hl1 htm1.toSubtree (hk1 ▸ ha_key) hnd2 (hk1 ▸ hcap)
        dsimp only
        refine ⟨by rw [heq2, heq1], hv2, hk2.trans hk1, htm2, ?_, by omega⟩
        intro k hk
        have hk2' : k ∉ (l.toList ++ a :: (rotateRightM δ ra rl rr m).1.toList).map Prod.fst := by
          simpa [htl1] using hk
        have hk1' : k ∉ (rl.toList ++ ra :: rr.toList).map Prod.fst := fun h =>
          hk (by
            rw [List.map_append, List.map_cons, List.mem_append]
            exact Or.inr (List.mem_cons_of_mem _ h))
        exact (hf2 k hk2').trans (hf1 k hk1')
  · rw [SeqAVL.balance_of_balanced _ _ h1 h2]
    obtain ⟨e, v, k, t, f, c⟩ := mkNodeM_spec hm hl hr ha_key hnd hcap
    exact ⟨e, v, k, t, f, by omega⟩

/-! ### Tracked Join, Concat, and Split -/

/-- Tracked right-spine join projecting directly to `SeqAVL.joinRight`. -/
@[expose] def joinRightM (δ : τ → ℤ) :
    SeqAVL (ℕ × τ) → (ℕ × τ) → SeqAVL (ℕ × τ) → AVLMap ℕ TrackedNode →
      SeqAVL (ℕ × τ) × AVLMap ℕ TrackedNode × ℕ
  | .nil, a, r, m => mkNodeM δ a .nil r m
  | .node la _ _ _ _ ll lr, a, r, m =>
    if lr.cachedHeight ≤ r.cachedHeight + 1 then
      let r1 := mkNodeM δ a lr r m
      let r2 := balanceM δ la ll r1.1 r1.2.1
      (r2.1, r2.2.1, r1.2.2 + r2.2.2)
    else
      let r1 := joinRightM δ lr a r m
      let r2 := balanceM δ la ll r1.1 r1.2.1
      (r2.1, r2.2.1, r1.2.2 + r2.2.2)

/-- Tracked left-spine join projecting directly to `SeqAVL.joinLeft`. -/
@[expose] def joinLeftM (δ : τ → ℤ) (l : SeqAVL (ℕ × τ)) (a : ℕ × τ) :
    SeqAVL (ℕ × τ) → AVLMap ℕ TrackedNode → SeqAVL (ℕ × τ) × AVLMap ℕ TrackedNode × ℕ
  | .nil, m => mkNodeM δ a l .nil m
  | .node ra _ _ _ _ rl rr, m =>
    if rl.cachedHeight ≤ l.cachedHeight + 1 then
      let r1 := mkNodeM δ a l rl m
      let r2 := balanceM δ ra r1.1 rr r1.2.1
      (r2.1, r2.2.1, r1.2.2 + r2.2.2)
    else
      let r1 := joinLeftM δ l a rl m
      let r2 := balanceM δ ra r1.1 rr r1.2.1
      (r2.1, r2.2.1, r1.2.2 + r2.2.2)

/-- Tracked join projecting directly to `SeqAVL.joinWithCost`. -/
@[expose] def joinM (δ : τ → ℤ) (l : SeqAVL (ℕ × τ)) (a : ℕ × τ) (r : SeqAVL (ℕ × τ))
    (m : AVLMap ℕ TrackedNode) : SeqAVL (ℕ × τ) × AVLMap ℕ TrackedNode × ℕ :=
  if r.cachedHeight + 1 < l.cachedHeight then
    joinRightM δ l a r m
  else if l.cachedHeight + 1 < r.cachedHeight then
    joinLeftM δ l a r m
  else
    mkNodeM δ a l r m

private theorem joinRightM_spec {δ : τ → ℤ} {l r : SeqAVL (ℕ × τ)} (a : ℕ × τ)
    {m : AVLMap ℕ TrackedNode} (hm : AVLMap.Valid m)
    (hlv : SeqAVL.Valid (liftWeight δ) l) (hrv : SeqAVL.Valid (liftWeight δ) r)
    (hl : SubtreeMatchesMeta δ l m) (hr : SubtreeMatchesMeta δ r m)
    (ha_key : a.1 ∈ AVLMap.keys m)
    (hnd : ((l.toList ++ a :: r.toList).map Prod.fst).Nodup)
    (hgt : r.cachedHeight + 1 < l.cachedHeight)
    {cap : ℕ} (hcap : (AVLMap.keys m).card ≤ cap) :
    let res := joinRightM δ l a r m
    res.1 = (SeqAVL.joinRight (liftWeight δ) l a r).1 ∧
    TrackedOpSpec δ ((l.toList ++ a :: r.toList).map Prod.fst) m res.1 res.2.1 res.2.2
      (15 * (2 * Nat.log 2 (cap + 1) + 1) * (SeqAVL.joinRight (liftWeight δ) l a r).2) := by
  induction l generalizing m with
  | nil => simp at hgt
  | node la lh ls lsd lmp ll lr _ ihr =>
    obtain ⟨⟨hlh, hcll, hclr⟩, ⟨hll_lr, hlr_ll, hbll, hblr⟩, ⟨_, _, _, hall, halr⟩⟩ := hlv
    have hvlr : SeqAVL.Valid (liftWeight δ) lr := ⟨hclr, hblr, halr⟩
    simp only [← SeqAVL.cachedHeight_eq_toUnitAVL] at hlh hll_lr hlr_ll
    simp only [SeqAVL.cachedHeight_node] at hgt
    have hnd_eq : (ll.toList ++ la :: (lr.toList ++ a :: r.toList)).map Prod.fst =
        ((SeqAVL.node la lh ls lsd lmp ll lr).toList ++ a :: r.toList).map Prod.fst := by
      simp [List.append_assoc]
    have hnd_all : ((ll.toList ++ la :: (lr.toList ++ a :: r.toList)).map Prod.fst).Nodup :=
      hnd_eq ▸ hnd
    obtain ⟨_, hnd_tail, hdisj_outer⟩ := nodup_append_ids hnd_all
    rw [List.map_cons, List.nodup_cons] at hnd_tail
    have hnd_sub : ((lr.toList ++ a :: r.toList).map Prod.fst).Nodup := hnd_tail.2
    have hdisj_ll : ∀ id, id ∈ ll.toList.map Prod.fst →
        id ∉ (lr.toList ++ a :: r.toList).map Prod.fst := fun id h1 h2 =>
      hdisj_outer id h1 (List.mem_cons_of_mem _ h2)
    have hla_key : la.1 ∈ AVLMap.keys m := hl.mem_keys hm (by simp)
    simp only [joinRightM, SeqAVL.joinRight_node]
    split_ifs with hstop
    · dsimp only
      obtain ⟨heq1, hv1, hk1, htm1, hf1, hc1⟩ :=
        mkNodeM_spec hm hl.2.2.toSubtree hr ha_key hnd_sub hcap
      have hll1 : SubtreeMatchesMeta δ ll (mkNodeM δ a lr r m).2.1 :=
        hl.2.1.toSubtree.congr (fun id hid => hf1 id (by rw [heq1]; exact hdisj_ll id hid))
      have hnd2 : ((ll.toList ++ la :: (mkNodeM δ a lr r m).1.toList).map Prod.fst).Nodup := by
        simpa [heq1, SeqAVL.toList_mkNode] using hnd_all
      obtain ⟨heq2, hv2, hk2, htm2, hf2, hc2⟩ :=
        balanceM_spec hv1 hll1 htm1.toSubtree (hk1 ▸ hla_key) hnd2 (hk1 ▸ hcap)
      refine ⟨by rw [heq2, heq1], hv2, hk2.trans hk1, htm2, ?_, by omega⟩
      intro k hk
      have hk1' : k ∉ (mkNodeM δ a lr r m).1.toList.map Prod.fst := by
        rw [heq1, SeqAVL.toList_mkNode]
        intro h; apply hk; rw [← hnd_eq, List.map_append, List.map_cons, List.mem_append]
        exact Or.inr (List.mem_cons_of_mem _ h)
      have hk2' : k ∉ (ll.toList ++ la :: (mkNodeM δ a lr r m).1.toList).map Prod.fst := by
        rw [heq1, SeqAVL.toList_mkNode]; rwa [← hnd_eq] at hk
      exact (hf2 k hk2').trans (hf1 k hk1')
    · dsimp only
      have hgt_lr : r.cachedHeight + 1 < lr.cachedHeight := by omega
      obtain ⟨heq1, hv1, hk1, htm1, hf1, hc1⟩ :=
        ihr hm hvlr hl.2.2.toSubtree hr ha_key hnd_sub hgt_lr hcap
      have htl1 : (joinRightM δ lr a r m).1.toList = lr.toList ++ a :: r.toList := by
        rw [heq1]
        have := SeqAVL.joinWithCost_spec (δ := liftWeight δ) a hvlr hrv
        have hj : (SeqAVL.joinWithCost (liftWeight δ) lr a r).1 =
            (SeqAVL.joinRight (liftWeight δ) lr a r).1 := by
          rw [SeqAVL.joinWithCost_of_left_heavy _ _ hgt_lr]
        rw [← hj]; exact this.2.1
      have hll1 : SubtreeMatchesMeta δ ll (joinRightM δ lr a r m).2.1 :=
        hl.2.1.toSubtree.congr (fun id hid => hf1 id (hdisj_ll id hid))
      have hnd2 : ((ll.toList ++ la :: (joinRightM δ lr a r m).1.toList).map Prod.fst).Nodup := by
        simpa [htl1] using hnd_all
      obtain ⟨heq2, hv2, hk2, htm2, hf2, hc2⟩ :=
        balanceM_spec hv1 hll1 htm1.toSubtree (hk1 ▸ hla_key) hnd2 (hk1 ▸ hcap)
      refine ⟨by rw [heq2, heq1], hv2, hk2.trans hk1, htm2, ?_, ?_⟩
      · intro k hk
        have hk1' : k ∉ (lr.toList ++ a :: r.toList).map Prod.fst := fun h => by
          apply hk; rw [← hnd_eq, List.map_append, List.map_cons, List.mem_append]
          exact Or.inr (List.mem_cons_of_mem _ h)
        have hk2' : k ∉ (ll.toList ++ la :: (joinRightM δ lr a r m).1.toList).map Prod.fst := by
          rw [htl1]; rwa [← hnd_eq] at hk
        exact (hf2 k hk2').trans (hf1 k hk1')
      · nlinarith only [hc1, hc2]

private theorem joinLeftM_spec {δ : τ → ℤ} {l r : SeqAVL (ℕ × τ)} (a : ℕ × τ)
    {m : AVLMap ℕ TrackedNode} (hm : AVLMap.Valid m)
    (hlv : SeqAVL.Valid (liftWeight δ) l) (hrv : SeqAVL.Valid (liftWeight δ) r)
    (hl : SubtreeMatchesMeta δ l m) (hr : SubtreeMatchesMeta δ r m)
    (ha_key : a.1 ∈ AVLMap.keys m)
    (hnd : ((l.toList ++ a :: r.toList).map Prod.fst).Nodup)
    (hgt : l.cachedHeight + 1 < r.cachedHeight)
    {cap : ℕ} (hcap : (AVLMap.keys m).card ≤ cap) :
    let res := joinLeftM δ l a r m
    res.1 = (SeqAVL.joinLeft (liftWeight δ) l a r).1 ∧
    TrackedOpSpec δ ((l.toList ++ a :: r.toList).map Prod.fst) m res.1 res.2.1 res.2.2
      (15 * (2 * Nat.log 2 (cap + 1) + 1) * (SeqAVL.joinLeft (liftWeight δ) l a r).2) := by
  induction r generalizing m with
  | nil => simp at hgt
  | node ra rh rs rsd rmp rl rr ihrl _ =>
    obtain ⟨⟨hrh, hcrl, hcrr⟩, ⟨hrl_rr, hrr_rl, hbrl, hbrr⟩, ⟨_, _, _, harl, harr⟩⟩ := hrv
    have hvrl : SeqAVL.Valid (liftWeight δ) rl := ⟨hcrl, hbrl, harl⟩
    simp only [← SeqAVL.cachedHeight_eq_toUnitAVL] at hrh hrl_rr hrr_rl
    simp only [SeqAVL.cachedHeight_node] at hgt
    have hnd_eq : ((l.toList ++ a :: rl.toList) ++ ra :: rr.toList).map Prod.fst =
        (l.toList ++ a :: (SeqAVL.node ra rh rs rsd rmp rl rr).toList).map Prod.fst := by
      simp [List.append_assoc]
    have hnd_all : (((l.toList ++ a :: rl.toList) ++ ra :: rr.toList).map Prod.fst).Nodup :=
      hnd_eq ▸ hnd
    obtain ⟨hnd_sub, _, hdisj_outer⟩ := nodup_append_ids hnd_all
    have hdisj_rr : ∀ id, id ∈ rr.toList.map Prod.fst →
        id ∉ (l.toList ++ a :: rl.toList).map Prod.fst := fun id h1 h2 =>
      hdisj_outer id h2 (List.mem_cons_of_mem _ h1)
    have hra_key : ra.1 ∈ AVLMap.keys m := hr.mem_keys hm (by simp)
    simp only [joinLeftM, SeqAVL.joinLeft_node]
    split_ifs with hstop
    · dsimp only
      obtain ⟨heq1, hv1, hk1, htm1, hf1, hc1⟩ :=
        mkNodeM_spec hm hl hr.2.1.toSubtree ha_key hnd_sub hcap
      have hrr1 : SubtreeMatchesMeta δ rr (mkNodeM δ a l rl m).2.1 :=
        hr.2.2.toSubtree.congr (fun id hid => hf1 id (by rw [heq1]; exact hdisj_rr id hid))
      have hnd2 : (((mkNodeM δ a l rl m).1.toList ++ ra :: rr.toList).map Prod.fst).Nodup := by
        simpa [heq1, SeqAVL.toList_mkNode] using hnd_all
      obtain ⟨heq2, hv2, hk2, htm2, hf2, hc2⟩ :=
        balanceM_spec hv1 htm1.toSubtree hrr1 (hk1 ▸ hra_key) hnd2 (hk1 ▸ hcap)
      refine ⟨by rw [heq2, heq1], hv2, hk2.trans hk1, htm2, ?_, by omega⟩
      intro k hk
      have hk1' : k ∉ (mkNodeM δ a l rl m).1.toList.map Prod.fst := by
        rw [heq1, SeqAVL.toList_mkNode]
        intro h; apply hk; rw [← hnd_eq, List.map_append, List.mem_append]; exact Or.inl h
      have hk2' : k ∉ ((mkNodeM δ a l rl m).1.toList ++ ra :: rr.toList).map Prod.fst := by
        rw [heq1, SeqAVL.toList_mkNode]; rwa [← hnd_eq] at hk
      exact (hf2 k hk2').trans (hf1 k hk1')
    · dsimp only
      have hgt_rl : l.cachedHeight + 1 < rl.cachedHeight := by omega
      obtain ⟨heq1, hv1, hk1, htm1, hf1, hc1⟩ :=
        ihrl hm hvrl hl hr.2.1.toSubtree ha_key hnd_sub hgt_rl hcap
      have htl1 : (joinLeftM δ l a rl m).1.toList = l.toList ++ a :: rl.toList := by
        rw [heq1]
        have := SeqAVL.joinWithCost_spec (δ := liftWeight δ) a hlv hvrl
        have hnot1 : ¬ rl.cachedHeight + 1 < l.cachedHeight := by omega
        have hj : (SeqAVL.joinWithCost (liftWeight δ) l a rl).1 =
            (SeqAVL.joinLeft (liftWeight δ) l a rl).1 := by
          rw [SeqAVL.joinWithCost_of_right_heavy _ _ hnot1 hgt_rl]
        rw [← hj]; exact this.2.1
      have hrr1 : SubtreeMatchesMeta δ rr (joinLeftM δ l a rl m).2.1 :=
        hr.2.2.toSubtree.congr (fun id hid => hf1 id (hdisj_rr id hid))
      have hnd2 : (((joinLeftM δ l a rl m).1.toList ++ ra :: rr.toList).map Prod.fst).Nodup := by
        simpa [htl1] using hnd_all
      obtain ⟨heq2, hv2, hk2, htm2, hf2, hc2⟩ :=
        balanceM_spec hv1 htm1.toSubtree hrr1 (hk1 ▸ hra_key) hnd2 (hk1 ▸ hcap)
      refine ⟨by rw [heq2, heq1], hv2, hk2.trans hk1, htm2, ?_, ?_⟩
      · intro k hk
        have hk1' : k ∉ (l.toList ++ a :: rl.toList).map Prod.fst := fun h => by
          apply hk; rw [← hnd_eq, List.map_append, List.mem_append]; exact Or.inl h
        have hk2' : k ∉ ((joinLeftM δ l a rl m).1.toList ++ ra :: rr.toList).map Prod.fst := by
          rw [htl1]; rwa [← hnd_eq] at hk
        exact (hf2 k hk2').trans (hf1 k hk1')
      · nlinarith only [hc1, hc2]

/-- Specification of `joinM`: exact projection onto `SeqAVL.joinWithCost` + metadata invariant. -/
theorem joinM_spec {δ : τ → ℤ} {l r : SeqAVL (ℕ × τ)} (a : ℕ × τ)
    {m : AVLMap ℕ TrackedNode} (hm : AVLMap.Valid m)
    (hlv : SeqAVL.Valid (liftWeight δ) l) (hrv : SeqAVL.Valid (liftWeight δ) r)
    (hl : SubtreeMatchesMeta δ l m) (hr : SubtreeMatchesMeta δ r m)
    (ha_key : a.1 ∈ AVLMap.keys m)
    (hnd : ((l.toList ++ a :: r.toList).map Prod.fst).Nodup)
    {cap : ℕ} (hcap : (AVLMap.keys m).card ≤ cap) :
    let res := joinM δ l a r m
    res.1 = (SeqAVL.joinWithCost (liftWeight δ) l a r).1 ∧
    AVLMap.Valid res.2.1 ∧
    AVLMap.keys res.2.1 = AVLMap.keys m ∧
    TreeMatchesMeta δ none res.1 res.2.1 ∧
    (∀ k, k ∉ (l.toList ++ a :: r.toList).map Prod.fst →
      (AVLMap.findWithCost k res.2.1).1 = (AVLMap.findWithCost k m).1) ∧
    res.2.2 ≤ 15 * (2 * Nat.log 2 (cap + 1) + 1) *
      (SeqAVL.joinWithCost (liftWeight δ) l a r).2 := by
  unfold joinM
  split_ifs with h1 h2
  · rw [SeqAVL.joinWithCost_of_left_heavy _ _ h1]
    exact joinRightM_spec a hm hlv hrv hl hr ha_key hnd h1 hcap
  · rw [SeqAVL.joinWithCost_of_right_heavy _ _ h1 h2]
    exact joinLeftM_spec a hm hlv hrv hl hr ha_key hnd h2 hcap
  · rw [SeqAVL.joinWithCost_of_balanced _ _ h1 h2]
    obtain ⟨e, v, k, t, f, c⟩ := mkNodeM_spec hm hl hr ha_key hnd hcap
    refine ⟨e, v, k, t, f, by omega⟩

/-- Tracked leftmost-entry detachment projecting directly to `SeqAVL.splitMinWithCost`. -/
@[expose] def splitMinM (δ : τ → ℤ) (a : ℕ × τ) :
    SeqAVL (ℕ × τ) → SeqAVL (ℕ × τ) → AVLMap ℕ TrackedNode →
      (ℕ × τ) × SeqAVL (ℕ × τ) × AVLMap ℕ TrackedNode × ℕ
  | .nil, r, m => (a, r, m, 0)
  | .node b _ _ _ _ ll lr, r, m =>
    let sm := splitMinM δ b ll lr m
    let bal := balanceM δ a sm.2.1 r sm.2.2.1
    (sm.1, bal.1, bal.2.1, sm.2.2.2 + bal.2.2)

private theorem splitMinM_spec {δ : τ → ℤ} {a : ℕ × τ} {h s : ℕ} {sd mp : ℤ}
    {l r : SeqAVL (ℕ × τ)} {m : AVLMap ℕ TrackedNode} (hm : AVLMap.Valid m)
    (hv : SeqAVL.Valid (liftWeight δ) (.node a h s sd mp l r))
    (ht : SubtreeMatchesMeta δ (.node a h s sd mp l r) m)
    (hnd : ((SeqAVL.node a h s sd mp l r).toList.map Prod.fst).Nodup)
    {cap : ℕ} (hcap : (AVLMap.keys m).card ≤ cap) :
    let res := splitMinM δ a l r m
    res.1 = (SeqAVL.splitMinWithCost (liftWeight δ) a l r).1 ∧
    res.2.1 = (SeqAVL.splitMinWithCost (liftWeight δ) a l r).2.1 ∧
    AVLMap.Valid res.2.2.1 ∧
    AVLMap.keys res.2.2.1 = AVLMap.keys m ∧
    SubtreeMatchesMeta δ res.2.1 res.2.2.1 ∧
    res.1.1 ∈ AVLMap.keys res.2.2.1 ∧
    (∀ k, k ∉ (SeqAVL.node a h s sd mp l r).toList.map Prod.fst →
      (AVLMap.findWithCost k res.2.2.1).1 = (AVLMap.findWithCost k m).1) ∧
    res.2.2.2 ≤ 15 * (2 * Nat.log 2 (cap + 1) + 1) *
      (SeqAVL.splitMinWithCost (liftWeight δ) a l r).2.2 := by
  induction l generalizing a h s sd mp r m with
  | nil =>
    have ha_key : a.1 ∈ AVLMap.keys m := ht.mem_keys hm (by simp)
    exact ⟨rfl, rfl, hm, rfl, ht.2.2.toSubtree, ha_key, fun _ _ => rfl, Nat.zero_le _⟩
  | node b bh bs bsd bmp ll lr ihl _ =>
    obtain ⟨⟨_, hcl, _⟩, ⟨_, _, hbl, _⟩, ⟨_, _, _, hal, _⟩⟩ := hv
    have hvl : SeqAVL.Valid (liftWeight δ) (.node b bh bs bsd bmp ll lr) := ⟨hcl, hbl, hal⟩
    obtain ⟨hndl, _, _, _, hdisj⟩ := nodup_node_ids hnd
    have ha_key : a.1 ∈ AVLMap.keys m := ht.mem_keys hm (by simp)
    obtain ⟨heq1, heq2, hv1, hk1, hsub1, hmin_k, hf1, hc1⟩ :=
      ihl hm hvl ht.2.1.toSubtree hndl hcap
    have hsm_spec := SeqAVL.splitMinWithCost_spec hvl
    have htl1 : (splitMinM δ b ll lr m).1 :: (splitMinM δ b ll lr m).2.1.toList =
        (SeqAVL.node b bh bs bsd bmp ll lr).toList := by
      rw [heq1, heq2]; exact hsm_spec.2.1
    have hr1 : SubtreeMatchesMeta δ r (splitMinM δ b ll lr m).2.2.1 :=
      ht.2.2.toSubtree.congr (fun id hid => hf1 id (fun h => hdisj id h hid))
    have hnd2 : (((splitMinM δ b ll lr m).2.1.toList ++ a :: r.toList).map Prod.fst).Nodup := by
      have hsub_nd : (((splitMinM δ b ll lr m).1 :: (splitMinM δ b ll lr m).2.1.toList ++
          a :: r.toList).map Prod.fst).Nodup := by
        simpa [htl1, SeqAVL.toList_node] using hnd
      exact (List.nodup_cons.mp hsub_nd).2
    obtain ⟨heq_b, hv2, hk2, htm2, hf2, hc2⟩ :=
      balanceM_spec hv1 hsub1 hr1 (hk1 ▸ ha_key) hnd2 (hk1 ▸ hcap)
    simp only [splitMinM, SeqAVL.splitMinWithCost_node]
    refine ⟨heq1, by rw [heq_b, heq2], hv2, hk2.trans hk1, htm2.toSubtree,
      hk2.symm ▸ hmin_k, ?_, ?_⟩
    · intro k hk
      have hk1' : k ∉ (SeqAVL.node b bh bs bsd bmp ll lr).toList.map Prod.fst := fun h =>
        hk (by rw [SeqAVL.toList_node, List.map_append, List.mem_append]; exact Or.inl h)
      have hk2' : k ∉ ((splitMinM δ b ll lr m).2.1.toList ++ a :: r.toList).map Prod.fst := by
        intro h; apply hk
        rw [SeqAVL.toList_node, ← htl1, List.cons_append, List.map_cons]
        exact List.mem_cons_of_mem _ h
      exact (hf2 k hk2').trans (hf1 k hk1')
    · nlinarith only [hc1, hc2]

/-- Tracked concatenation projecting directly to `SeqAVL.concatWithCost` (root parent cleared). -/
@[expose] def concatM (δ : τ → ℤ) (l r : SeqAVL (ℕ × τ)) (m : AVLMap ℕ TrackedNode) :
    SeqAVL (ℕ × τ) × AVLMap ℕ TrackedNode × ℕ :=
  match r with
  | .nil =>
    let sr := setRootParentM δ none l m
    (l, sr.1, sr.2)
  | .node b _ _ _ _ rl rr =>
    let sm := splitMinM δ b rl rr m
    let j := joinM δ l sm.1 sm.2.1 sm.2.2.1
    (j.1, j.2.1, sm.2.2.2 + j.2.2)

/-- Specification of `concatM`: exact projection onto `SeqAVL.concatWithCost` + metadata. -/
theorem concatM_spec {δ : τ → ℤ} {l r : SeqAVL (ℕ × τ)} {m : AVLMap ℕ TrackedNode}
    (hm : AVLMap.Valid m)
    (hlv : SeqAVL.Valid (liftWeight δ) l) (hrv : SeqAVL.Valid (liftWeight δ) r)
    (hl : SubtreeMatchesMeta δ l m) (hr : SubtreeMatchesMeta δ r m)
    (hnd : ((l.toList ++ r.toList).map Prod.fst).Nodup)
    {cap : ℕ} (hcap : (AVLMap.keys m).card ≤ cap) :
    let res := concatM δ l r m
    res.1 = (SeqAVL.concatWithCost (liftWeight δ) l r).1 ∧
    AVLMap.Valid res.2.1 ∧
    AVLMap.keys res.2.1 = AVLMap.keys m ∧
    TreeMatchesMeta δ none res.1 res.2.1 ∧
    (∀ k, k ∉ (l.toList ++ r.toList).map Prod.fst →
      (AVLMap.findWithCost k res.2.1).1 = (AVLMap.findWithCost k m).1) ∧
    res.2.2 ≤ 15 * (2 * Nat.log 2 (cap + 1) + 1) *
      (SeqAVL.concatWithCost (liftWeight δ) l r).2 := by
  cases r with
  | nil =>
    have hndl : (l.toList.map Prod.fst).Nodup := by simpa using hnd
    obtain ⟨hv1, hk1, htm1, hf1, hc1⟩ := setRootParentM_spec hm hl hndl none
    have hh0 : m.cachedHeight ≤ 2 * Nat.log 2 (cap + 1) :=
      (avlMap_cachedHeight_le_two_mul_log hm).trans
        (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
    refine ⟨rfl, hv1, hk1, htm1, fun k hk => hf1 k (by simpa using hk), ?_⟩
    simp only [concatM, SeqAVL.concatWithCost_nil_right]; omega
  | node b bh bs bsd bmp rl rr =>
    obtain ⟨_, hnd_r, hdisj_lr⟩ := nodup_append_ids hnd
    obtain ⟨heq1, heq2, hv1, hk1, hsub1, hmin_k, hf1, hc1⟩ :=
      splitMinM_spec hm hrv hr hnd_r hcap
    have hsm_spec := SeqAVL.splitMinWithCost_spec hrv
    have hsm_v : SeqAVL.Valid (liftWeight δ) (splitMinM δ b rl rr m).2.1 :=
      heq2 ▸ hsm_spec.1
    have hsm_tl : (splitMinM δ b rl rr m).1 :: (splitMinM δ b rl rr m).2.1.toList =
        (SeqAVL.node b bh bs bsd bmp rl rr).toList := by
      rw [heq1, heq2]; exact hsm_spec.2.1
    have hl1 : SubtreeMatchesMeta δ l (splitMinM δ b rl rr m).2.2.1 :=
      hl.congr (fun id hid => hf1 id (hdisj_lr id hid))
    have hnd2 : ((l.toList ++ (splitMinM δ b rl rr m).1 ::
        (splitMinM δ b rl rr m).2.1.toList).map Prod.fst).Nodup := by
      simpa [hsm_tl] using hnd
    obtain ⟨heq_j, hv2, hk2, htm2, hf2, hc2⟩ :=
      joinM_spec (splitMinM δ b rl rr m).1 hv1 hlv hsm_v hl1 hsub1 hmin_k hnd2 (hk1 ▸ hcap)
    simp only [concatM, SeqAVL.concatWithCost_node_right]
    refine ⟨by rw [heq_j, heq1, heq2], hv2, hk2.trans hk1, htm2, ?_, ?_⟩
    · intro k hk
      have hk1' : k ∉ (SeqAVL.node b bh bs bsd bmp rl rr).toList.map Prod.fst := fun h =>
        hk (by rw [List.map_append, List.mem_append]; exact Or.inr h)
      have hk2' : k ∉ (l.toList ++ (splitMinM δ b rl rr m).1 ::
          (splitMinM δ b rl rr m).2.1.toList).map Prod.fst := by
        simpa [hsm_tl] using hk
      exact (hf2 k hk2').trans (hf1 k hk1')
    · conv_rhs at hc2 => rw [heq1, heq2]
      nlinarith only [hc1, hc2]

/-- Tracked sequence split projecting directly to `SeqAVL.splitAtWithCost`. -/
@[expose] def splitAtM (δ : τ → ℤ) (k : ℕ) :
    SeqAVL (ℕ × τ) → AVLMap ℕ TrackedNode →
      SeqAVL (ℕ × τ) × SeqAVL (ℕ × τ) × AVLMap ℕ TrackedNode × ℕ
  | .nil, m => (.nil, .nil, m, 0)
  | .node a _ _ _ _ l r, m =>
    if k < l.size then
      let sp := splitAtM δ k l m
      let j := joinM δ sp.2.1 a r sp.2.2.1
      (sp.1, j.1, j.2.1, sp.2.2.2 + j.2.2)
    else if k = l.size then
      let j := joinM δ .nil a r m
      (l, j.1, j.2.1, j.2.2)
    else
      let sp := splitAtM δ (k - l.size - 1) r m
      let j := joinM δ l a sp.1 sp.2.2.1
      (j.1, sp.2.1, j.2.1, sp.2.2.2 + j.2.2)

private theorem splitAtM_spec {δ : τ → ℤ} {t : SeqAVL (ℕ × τ)} {m : AVLMap ℕ TrackedNode}
    (hm : AVLMap.Valid m) (hv : SeqAVL.Valid (liftWeight δ) t)
    (ht : SubtreeMatchesMeta δ t m) (hnd : (t.toList.map Prod.fst).Nodup) (k : ℕ)
    {cap : ℕ} (hcap : (AVLMap.keys m).card ≤ cap) :
    let res := splitAtM δ k t m
    res.1 = (SeqAVL.splitAtWithCost (liftWeight δ) k t).1 ∧
    res.2.1 = (SeqAVL.splitAtWithCost (liftWeight δ) k t).2.1 ∧
    AVLMap.Valid res.2.2.1 ∧
    AVLMap.keys res.2.2.1 = AVLMap.keys m ∧
    SubtreeMatchesMeta δ res.1 res.2.2.1 ∧
    SubtreeMatchesMeta δ res.2.1 res.2.2.1 ∧
    (∀ id, id ∉ t.toList.map Prod.fst →
      (AVLMap.findWithCost id res.2.2.1).1 = (AVLMap.findWithCost id m).1) ∧
    res.2.2.2 ≤ 15 * (2 * Nat.log 2 (cap + 1) + 1) *
      (SeqAVL.splitAtWithCost (liftWeight δ) k t).2.2 := by
  induction t generalizing k m with
  | nil =>
    exact ⟨rfl, rfl, hm, rfl, trivial, trivial, fun _ _ => rfl, Nat.zero_le _⟩
  | node a h s sd mp l r ihl ihr =>
    obtain ⟨⟨_, hcl, hcr⟩, ⟨_, _, hbl, hbr⟩, ⟨_, _, _, hal, har⟩⟩ := hv
    have hvl : SeqAVL.Valid (liftWeight δ) l := ⟨hcl, hbl, hal⟩
    have hvr : SeqAVL.Valid (liftWeight δ) r := ⟨hcr, hbr, har⟩
    obtain ⟨hndl, hndr, hanotl, hanotr, hdisj⟩ := nodup_node_ids hnd
    have ha_key : a.1 ∈ AVLMap.keys m := ht.mem_keys hm (by simp)
    simp only [splitAtM, SeqAVL.splitAtWithCost_node]
    split_ifs with hlt heq
    · dsimp only
      obtain ⟨heq1, heq2, hv1, hk1, hsub1, hsub2, hf1, hc1⟩ :=
        ihl hm hvl ht.2.1.toSubtree hndl k hcap
      have hsp_spec := SeqAVL.splitAtWithCost_spec hvl k
      have hsp1_tl : (splitAtM δ k l m).1.toList = l.toList.take k := heq1 ▸ hsp_spec.2.2.1
      have hsp2_tl : (splitAtM δ k l m).2.1.toList = l.toList.drop k := heq2 ▸ hsp_spec.2.2.2.1
      have hsp2_v : SeqAVL.Valid (liftWeight δ) (splitAtM δ k l m).2.1 := heq2 ▸ hsp_spec.2.1
      have htl_l_split : l.toList.take k ++ l.toList.drop k = l.toList := List.take_append_drop k _
      have hr1 : SubtreeMatchesMeta δ r (splitAtM δ k l m).2.2.1 :=
        ht.2.2.toSubtree.congr (fun id hid => hf1 id (fun hl => hdisj id hl hid))
      have hnd_all : (((l.toList.take k) ++ (l.toList.drop k ++ a :: r.toList)).map
          Prod.fst).Nodup := by
        rwa [← List.append_assoc, htl_l_split]
      obtain ⟨_, hnd_sp2, hdisj_sp⟩ := nodup_append_ids hnd_all
      have hnd_j : (((splitAtM δ k l m).2.1.toList ++ a :: r.toList).map Prod.fst).Nodup := by
        simpa [hsp2_tl] using hnd_sp2
      obtain ⟨heqj, hv2, hk2, htm2, hf2, hcj⟩ :=
        joinM_spec a hv1 hsp2_v hvr hsub2 hr1 (hk1 ▸ ha_key) hnd_j (hk1 ▸ hcap)
      have hsub1' : SubtreeMatchesMeta δ (splitAtM δ k l m).1
          (joinM δ (splitAtM δ k l m).2.1 a r (splitAtM δ k l m).2.2.1).2.1 :=
        hsub1.congr (fun id hid => hf2 id (fun h => by
          rw [hsp1_tl] at hid; rw [hsp2_tl] at h
          exact hdisj_sp id hid h))
      refine ⟨heq1, by rw [heqj, heq2], hv2, hk2.trans hk1, hsub1', htm2.toSubtree, ?_, ?_⟩
      · intro id hid
        have hid1 : id ∉ l.toList.map Prod.fst := fun h =>
          hid (by rw [SeqAVL.toList_node, List.map_append, List.mem_append]; exact Or.inl h)
        have hid2 : id ∉ ((splitAtM δ k l m).2.1.toList ++ a :: r.toList).map Prod.fst := by
          rw [hsp2_tl]; intro h; apply hid
          rw [SeqAVL.toList_node, ← htl_l_split, List.append_assoc, List.map_append,
            List.mem_append]
          exact Or.inr h
        exact (hf2 id hid2).trans (hf1 id hid1)
      · conv_rhs at hcj => rw [heq2]
        nlinarith only [hc1, hcj]
    · dsimp only
      have hnd_j : ((SeqAVL.nil.toList ++ a :: r.toList).map Prod.fst).Nodup :=
        List.nodup_cons.mpr ⟨hanotr, hndr⟩
      obtain ⟨heqj, hv2, hk2, htm2, hf2, hcj⟩ :=
        joinM_spec a hm (SeqAVL.valid_nil _) hvr (SubtreeMatchesMeta.nil δ m) ht.2.2.toSubtree
          ha_key hnd_j hcap
      have hl' : SubtreeMatchesMeta δ l (joinM δ .nil a r m).2.1 :=
        ht.2.1.toSubtree.congr (fun id hid => hf2 id (by
          simp only [SeqAVL.toList_nil, List.nil_append, List.map_cons, List.mem_cons, not_or]
          exact ⟨fun h => hanotl (h ▸ hid), hdisj id hid⟩))
      refine ⟨rfl, heqj, hv2, hk2, hl', htm2.toSubtree, ?_, ?_⟩
      · intro id hid
        apply hf2 id
        intro h; apply hid
        rw [SeqAVL.toList_node, List.map_append, List.mem_append]
        exact Or.inr h
      · nlinarith only [hcj]
    · dsimp only
      obtain ⟨heq1, heq2, hv1, hk1, hsub1, hsub2, hf1, hc1⟩ :=
        ihr hm hvr ht.2.2.toSubtree hndr (k - l.size - 1) hcap
      have hsp_spec := SeqAVL.splitAtWithCost_spec hvr (k - l.size - 1)
      have hsp1_tl : (splitAtM δ (k - l.size - 1) r m).1.toList = r.toList.take (k - l.size - 1) :=
        heq1 ▸ hsp_spec.2.2.1
      have hsp2_tl : (splitAtM δ (k - l.size - 1) r m).2.1.toList =
          r.toList.drop (k - l.size - 1) := heq2 ▸ hsp_spec.2.2.2.1
      have hsp1_v : SeqAVL.Valid (liftWeight δ) (splitAtM δ (k - l.size - 1) r m).1 :=
        heq1 ▸ hsp_spec.1
      have htl_r_split : r.toList.take (k - l.size - 1) ++ r.toList.drop (k - l.size - 1) =
          r.toList := List.take_append_drop _ _
      have hl1 : SubtreeMatchesMeta δ l (splitAtM δ (k - l.size - 1) r m).2.2.1 :=
        ht.2.1.toSubtree.congr (fun id hid => hf1 id (hdisj id hid))
      have hnd_all : (((l.toList ++ a :: r.toList.take (k - l.size - 1)) ++
          r.toList.drop (k - l.size - 1)).map Prod.fst).Nodup := by
        simpa [List.append_assoc, htl_r_split, SeqAVL.toList_node] using hnd
      obtain ⟨hnd_sp1, _, hdisj_sp⟩ := nodup_append_ids hnd_all
      have hnd_j : ((l.toList ++ a :: (splitAtM δ (k - l.size - 1) r m).1.toList).map
          Prod.fst).Nodup := by
        simpa [hsp1_tl] using hnd_sp1
      obtain ⟨heqj, hv2, hk2, htm2, hf2, hcj⟩ :=
        joinM_spec a hv1 hvl hsp1_v hl1 hsub1 (hk1 ▸ ha_key) hnd_j (hk1 ▸ hcap)
      have hsub2' : SubtreeMatchesMeta δ (splitAtM δ (k - l.size - 1) r m).2.1
          (joinM δ l a (splitAtM δ (k - l.size - 1) r m).1
            (splitAtM δ (k - l.size - 1) r m).2.2.1).2.1 :=
        hsub2.congr (fun id hid => hf2 id (fun h => by
          rw [hsp2_tl] at hid; rw [hsp1_tl] at h
          exact hdisj_sp id h hid))
      refine ⟨by rw [heqj, heq1], heq2, hv2, hk2.trans hk1, htm2.toSubtree, hsub2', ?_, ?_⟩
      · intro id hid
        have hid1 : id ∉ r.toList.map Prod.fst := fun h =>
          hid (by
            rw [SeqAVL.toList_node, List.map_append, List.map_cons, List.mem_append]
            exact Or.inr (List.mem_cons_of_mem _ h))
        have hid2 : id ∉ (l.toList ++ a ::
            (splitAtM δ (k - l.size - 1) r m).1.toList).map Prod.fst := by
          rw [hsp1_tl]; intro h; apply hid
          rw [SeqAVL.toList_node, ← htl_r_split]
          have h_eq : ((l.toList ++ a :: r.toList.take (k - l.size - 1)) ++
              r.toList.drop (k - l.size - 1)) =
              l.toList ++ a :: (r.toList.take (k - l.size - 1) ++
                r.toList.drop (k - l.size - 1)) := by
            simp [List.append_assoc]
          rw [← h_eq, List.map_append, List.mem_append]
          exact Or.inl h
        exact (hf2 id hid2).trans (hf1 id hid1)
      · conv_rhs at hcj => rw [heq1]
        nlinarith only [hc1, hcj]

/-- Top-level tracked split returning two trees both having exact root parent `none`. -/
@[expose] def splitAtRootM (δ : τ → ℤ) (k : ℕ) (t : SeqAVL (ℕ × τ))
    (m : AVLMap ℕ TrackedNode) :
    SeqAVL (ℕ × τ) × SeqAVL (ℕ × τ) × AVLMap ℕ TrackedNode × ℕ :=
  let sp := splitAtM δ k t m
  let m1 := setRootParentM δ none sp.1 sp.2.2.1
  let m2 := setRootParentM δ none sp.2.1 m1.1
  (sp.1, sp.2.1, m2.1, sp.2.2.2 + m1.2 + m2.2)

/-- Full specification of `splitAtRootM`. -/
theorem splitAtRootM_spec {δ : τ → ℤ} {t : SeqAVL (ℕ × τ)} {m : AVLMap ℕ TrackedNode}
    (hm : AVLMap.Valid m) (hv : SeqAVL.Valid (liftWeight δ) t)
    (ht : TreeMatchesMeta δ none t m) (hnd : (t.toList.map Prod.fst).Nodup) (k : ℕ)
    {cap : ℕ} (hcap : (AVLMap.keys m).card ≤ cap) :
    let res := splitAtRootM δ k t m
    res.1 = (SeqAVL.splitAtWithCost (liftWeight δ) k t).1 ∧
    res.2.1 = (SeqAVL.splitAtWithCost (liftWeight δ) k t).2.1 ∧
    AVLMap.Valid res.2.2.1 ∧
    AVLMap.keys res.2.2.1 = AVLMap.keys m ∧
    TreeMatchesMeta δ none res.1 res.2.2.1 ∧
    TreeMatchesMeta δ none res.2.1 res.2.2.1 ∧
    (∀ id, id ∉ t.toList.map Prod.fst →
      (AVLMap.findWithCost id res.2.2.1).1 = (AVLMap.findWithCost id m).1) ∧
    res.2.2.2 ≤ 15 * (2 * Nat.log 2 (cap + 1) + 1) * (5 * t.cachedHeight + 2) := by
  obtain ⟨heq1, heq2, hv1, hk1, hsub1, hsub2, hf1, hc1⟩ :=
    splitAtM_spec hm hv ht.toSubtree hnd k hcap
  have hsp := SeqAVL.splitAtWithCost_spec hv k
  have htl1 : (splitAtM δ k t m).1.toList = t.toList.take k := heq1 ▸ hsp.2.2.1
  have htl2 : (splitAtM δ k t m).2.1.toList = t.toList.drop k := heq2 ▸ hsp.2.2.2.1
  obtain ⟨hnd_t1, hnd_t2, hdisj_t⟩ :=
    nodup_append_ids (xs := t.toList.take k) (ys := t.toList.drop k)
      (by rwa [List.take_append_drop])
  have hnd1 : ((splitAtM δ k t m).1.toList.map Prod.fst).Nodup := htl1 ▸ hnd_t1
  have hnd2 : ((splitAtM δ k t m).2.1.toList.map Prod.fst).Nodup := htl2 ▸ hnd_t2
  obtain ⟨hv2, hk2, htm1, hf2, hc2⟩ := setRootParentM_spec hv1 hsub1 hnd1 none
  have hsub2' : SubtreeMatchesMeta δ (splitAtM δ k t m).2.1
      (setRootParentM δ none (splitAtM δ k t m).1 (splitAtM δ k t m).2.2.1).1 :=
    hsub2.congr (fun id hid => hf2 id (fun h => hdisj_t id (htl1 ▸ h) (htl2 ▸ hid)))
  obtain ⟨hv3, hk3, htm2, hf3, hc3⟩ := setRootParentM_spec hv2 hsub2' hnd2 none
  have htm1' : TreeMatchesMeta δ none (splitAtM δ k t m).1
      (setRootParentM δ none (splitAtM δ k t m).2.1
        (setRootParentM δ none (splitAtM δ k t m).1 (splitAtM δ k t m).2.2.1).1).1 :=
    htm1.congr (fun id hid => hf3 id (fun h => hdisj_t id (htl1 ▸ hid) (htl2 ▸ h)))
  have hh1 : (splitAtM δ k t m).2.2.1.cachedHeight ≤ 2 * Nat.log 2 (cap + 1) := by
    have := avlMap_cachedHeight_le_two_mul_log hv1
    rw [hk1] at this
    exact this.trans (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  have hh2 : (setRootParentM δ none (splitAtM δ k t m).1 (splitAtM δ k t m).2.2.1).1.cachedHeight ≤
      2 * Nat.log 2 (cap + 1) := by
    have := avlMap_cachedHeight_le_two_mul_log hv2
    rw [hk2, hk1] at this
    exact this.trans (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  refine ⟨heq1, heq2, hv3, hk3.trans (hk2.trans hk1), htm1', htm2, ?_, ?_⟩
  · intro id hid
    have hid1 : id ∉ (splitAtM δ k t m).1.toList.map Prod.fst := fun h => by
      rw [htl1] at h; apply hid
      rw [← List.take_append_drop k t.toList, List.map_append, List.mem_append]; exact Or.inl h
    have hid2 : id ∉ (splitAtM δ k t m).2.1.toList.map Prod.fst := fun h => by
      rw [htl2] at h; apply hid
      rw [← List.take_append_drop k t.toList, List.map_append, List.mem_append]; exact Or.inr h
    exact (hf3 id hid2).trans ((hf2 id hid1).trans (hf1 id hid))
  · have hsp_c := hsp.2.2.2.2
    have hmul : 15 * (2 * Nat.log 2 (cap + 1) + 1) *
        (SeqAVL.splitAtWithCost (liftWeight δ) k t).2.2 ≤
        15 * (2 * Nat.log 2 (cap + 1) + 1) * (5 * t.cachedHeight + 1) :=
      Nat.mul_le_mul_left _ hsp_c
    simp only [splitAtRootM]
    nlinarith only [hc1, hc2, hc3, hh1, hh2, hmul]

end TrackedOps

end Papers.arxiv_2203_14310
