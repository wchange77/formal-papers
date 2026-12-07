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

public import Papers.arxiv_2203_14310.TrackedSeqAVLCore
import Mathlib.Tactic.Linarith

/-!
# High-Level Parent-Tracked Sequence AVL Tree (`TrackedSeqAVL`)

This module packages `TrackedSeqAVL τ` on top of `TrackedSeqAVLCore`, providing:
* `rankAndPrefWithCost`: `O(log n * log nextId)` parent-pointer walk returning exact sequence
  index and prefix weight sum strictly preceding any tracked node ID,
* `insertAtM`: `O(log n * log nextId)` insertion of a fresh tracked node at index `k`,
* `eraseRangeM`: `O(log n * log nextId)` contiguous slice deletion `[lo, hi)`, and
* `moveRangeM`: `O(log n * log nextId)` contiguous slice cut-and-paste `[lo, hi) ↦ dest`.
-/

public section

namespace Papers.arxiv_2203_14310

open Cslib.DataStructure

section HighLevel

variable {τ : Type}

/-- Parent-tracked sequence AVL tree bundling `tree : SeqAVL (ℕ × τ)` and
`nodeMeta : AVLMap ℕ TrackedNode`. -/
@[ext]
structure TrackedSeqAVL (τ : Type) where
  /-- Augmented sequence AVL tree of `(nodeId, payload)` entries. -/
  tree : SeqAVL (ℕ × τ)
  /-- Balanced map from node ID to parent pointer and left-subtree aggregates. -/
  nodeMeta : AVLMap ℕ TrackedNode
  /-- Next fresh node ID counter (strictly greater than all keys in `nodeMeta`). -/
  nextId : ℕ

/-- Empty `TrackedSeqAVL`. -/
@[expose] def TrackedSeqAVL.empty : TrackedSeqAVL τ := ⟨.nil, .nil, 0⟩

/-- `TrackedSeqAVL.empty` has empty underlying `SeqAVL`. -/
theorem TrackedSeqAVL.empty_tree : (TrackedSeqAVL.empty : TrackedSeqAVL τ).tree = .nil := rfl

/-- `TrackedSeqAVL.empty` has empty metadata map. -/
theorem TrackedSeqAVL.empty_nodeMeta :
    (TrackedSeqAVL.empty : TrackedSeqAVL τ).nodeMeta = .nil := rfl

/-- `TrackedSeqAVL.empty` has `nextId = 0`. -/
theorem TrackedSeqAVL.empty_nextId : (TrackedSeqAVL.empty : TrackedSeqAVL τ).nextId = 0 := rfl

/-- Full representation invariant for `TrackedSeqAVL`. -/
@[expose] def TrackedSeqAVL.Valid (δ : τ → ℤ) (ts : TrackedSeqAVL τ) : Prop :=
  SeqAVL.Valid (liftWeight δ) ts.tree ∧
  AVLMap.Valid ts.nodeMeta ∧
  TreeMatchesMeta δ none ts.tree ts.nodeMeta ∧
  (ts.tree.toList.map Prod.fst).Nodup ∧
  (∀ id ∈ AVLMap.keys ts.nodeMeta, id < ts.nextId)

theorem TrackedSeqAVL.valid_empty (δ : τ → ℤ) :
    (TrackedSeqAVL.empty : TrackedSeqAVL τ).Valid δ :=
  ⟨SeqAVL.valid_nil _, AVLMap.valid_nil, trivial, List.nodup_nil, fun _ h => by
    simp [TrackedSeqAVL.empty, AVLMap.keys_nil] at h⟩

/-- Helper: `(AVLMap.keys ts.nodeMeta).card ≤ ts.nextId` from `Valid`. -/
theorem TrackedSeqAVL.meta_card_le_nextId {δ : τ → ℤ} {ts : TrackedSeqAVL τ} (hv : ts.Valid δ) :
    (AVLMap.keys ts.nodeMeta).card ≤ ts.nextId := by
  have hsub : AVLMap.keys ts.nodeMeta ⊆ Finset.range ts.nextId := fun id hid =>
    Finset.mem_range.mpr (hv.2.2.2.2 id hid)
  exact (Finset.card_le_card hsub).trans (by simp)

/-- Helper: `ts.tree.size ≤ ts.nextId` from `Valid`. -/
theorem TrackedSeqAVL.size_le_nextId {δ : τ → ℤ} {ts : TrackedSeqAVL τ} (hv : ts.Valid δ) :
    ts.tree.size ≤ ts.nextId := by
  rw [hv.1.2.2.size_eq_length]
  have hlen : (ts.tree.toList.map Prod.fst).length = ts.tree.toList.length := List.length_map ..
  rw [← hlen, ← List.toFinset_card_of_nodup hv.2.2.2.1]
  have hsub : (ts.tree.toList.map Prod.fst).toFinset ⊆ AVLMap.keys ts.nodeMeta := fun id hid =>
    hv.2.2.1.mem_keys hv.2.1 (List.mem_toFinset.mp hid)
  exact (Finset.card_le_card hsub).trans (TrackedSeqAVL.meta_card_le_nextId hv)

/-! ### `O(log² n)` Parent-Pointer Walk (`rankAndPrefWithCost`) -/

/-- Walk upward from a node's parent pointer `p?` to the root, accumulating its 0-based sequence
index and prefix weight sum strictly before the node. -/
@[expose] def walkUpFromParent :
    ℕ → Option (ℕ × Bool) → ℕ → ℤ → AVLMap ℕ TrackedNode → (ℕ × ℤ) × ℕ
  | 0, _, accR, accS, _ => ((accR, accS), 0)
  | _, none, accR, accS, _ => ((accR, accS), 0)
  | fuel + 1, some (pid, isRight), accR, accS, m =>
    let f := AVLMap.findWithCost pid m
    match f.1 with
    | none => ((accR, accS), f.2)
    | some pnd =>
      let accR' := if isRight then pnd.leftSize + 1 + accR else accR
      let accS' := if isRight then pnd.leftSum + pnd.delta + accS else accS
      let r := walkUpFromParent fuel pnd.parent accR' accS' m
      (r.1, f.2 + r.2)

/-- Compute the 0-based index and prefix weight sum strictly preceding node `id` in `ts`, in
`O(log |ts| * log nextId)` visits. -/
@[expose] def TrackedSeqAVL.rankAndPrefWithCost (ts : TrackedSeqAVL τ) (id : ℕ) :
    Option (ℕ × ℤ) × ℕ :=
  let f := AVLMap.findWithCost id ts.nodeMeta
  match f.1 with
  | none => (none, f.2)
  | some nd =>
    let r := walkUpFromParent ts.tree.cachedHeight nd.parent nd.leftSize nd.leftSum ts.nodeMeta
    (some r.1, f.2 + r.2)

private theorem walkUpFromParent_subtree {δ : τ → ℤ} {t : SeqAVL (ℕ × τ)}
    {p? : Option (ℕ × Bool)} {m : AVLMap ℕ TrackedNode}
    (hm : AVLMap.Valid m) (hv : SeqAVL.Valid (liftWeight δ) t)
    (ht : TreeMatchesMeta δ p? t m) (hnd : (t.toList.map Prod.fst).Nodup)
    {id : ℕ} {v : τ} (hmem : (id, v) ∈ t.toList) :
    ∃ (idx : ℕ) (prefSum : ℤ) (d : ℕ) (nd : TrackedNode) (cost : ℕ),
      idx < t.size ∧
      t.toList[idx]? = some (id, v) ∧
      prefSum = ((t.toList.take idx).map (liftWeight δ)).sum ∧
      d < t.cachedHeight ∧
      (AVLMap.findWithCost id m).1 = some nd ∧
      cost ≤ d * (m.cachedHeight + 1) ∧
      ∀ extra : ℕ,
        let r := walkUpFromParent extra p? idx prefSum m
        walkUpFromParent (d + extra) nd.parent nd.leftSize nd.leftSum m = (r.1, cost + r.2) := by
  induction t generalizing p? with
  | nil => simp at hmem
  | node a h s sd mp l r ihl ihr =>
    rcases a with ⟨rid, rv⟩
    obtain ⟨⟨hh, hcl, hcr⟩, ⟨_, _, hbl, hbr⟩, ⟨hs, _, _, hal, har⟩⟩ := hv
    have hvl : SeqAVL.Valid (liftWeight δ) l := ⟨hcl, hbl, hal⟩
    have hvr : SeqAVL.Valid (liftWeight δ) r := ⟨hcr, hbr, har⟩
    have hllen : l.size = l.toList.length := hal.size_eq_length
    simp only [← SeqAVL.cachedHeight_eq_toUnitAVL] at hh
    obtain ⟨hfind_r, htl, htr⟩ := ht
    obtain ⟨hndl, hndr, _, _, _⟩ := nodup_node_ids hnd
    simp only [SeqAVL.toList_node, List.mem_append, List.mem_cons] at hmem
    rcases hmem with hl_mem | heq | hr_mem
    · obtain ⟨idx, pref, d, nd, cost, hlt, hget, hpref, hd, hfind, hcost, hwalk⟩ :=
        ihl hvl htl hndl hl_mem
      have hfr_cost := (AVLMap.findWithCost_spec rid hm).2.2
      refine ⟨idx, pref, d + 1, nd, cost + (AVLMap.findWithCost rid m).2,
        by simp only [SeqAVL.size_node]; omega, ?_, ?_,
        by simp only [SeqAVL.cachedHeight_node]; omega, hfind, ?_, ?_⟩
      · rw [SeqAVL.toList_node, List.getElem?_append_left (by omega)]; exact hget
      · rw [SeqAVL.toList_node, List.take_append_of_le_length (by omega)]; exact hpref
      · have : (d + 1) * (m.cachedHeight + 1) = d * (m.cachedHeight + 1) + (m.cachedHeight + 1) :=
          Nat.succ_mul d _
        omega
      · intro extra
        have hstep := hwalk (extra + 1)
        have hadd : d + 1 + extra = d + (extra + 1) := by omega
        rw [hadd, hstep]
        simp only [walkUpFromParent, hfind_r, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
        exact ⟨trivial, by omega⟩
    · cases heq
      refine ⟨l.size, l.sumDelta, 0, ⟨p?, l.size, l.sumDelta, δ v⟩, 0,
        by simp only [SeqAVL.size_node]; omega, ?_, ?_,
        by simp only [SeqAVL.cachedHeight_node]; omega, hfind_r,
        Nat.zero_le _, ?_⟩
      · rw [SeqAVL.toList_node, List.getElem?_append_right (by omega)]
        have : l.size - l.toList.length = 0 := by omega
        rw [this]; rfl
      · rw [SeqAVL.toList_node, hllen, List.take_left, hal.sumDelta_eq]
      · intro extra; simp only [zero_add]
    · obtain ⟨idx, pref, d, nd, cost, hlt, hget, hpref, hd, hfind, hcost, hwalk⟩ :=
        ihr hvr htr hndr hr_mem
      have hfr_cost := (AVLMap.findWithCost_spec rid hm).2.2
      refine ⟨l.size + 1 + idx, l.sumDelta + δ rv + pref, d + 1, nd,
        cost + (AVLMap.findWithCost rid m).2,
        by simp only [SeqAVL.size_node]; omega, ?_, ?_,
        by simp only [SeqAVL.cachedHeight_node]; omega, hfind, ?_, ?_⟩
      · rw [SeqAVL.toList_node, List.getElem?_append_right (by omega)]
        have hsub : l.size + 1 + idx - l.toList.length = idx + 1 := by omega
        rw [hsub]; exact hget
      · rw [SeqAVL.toList_node, List.take_append, List.take_of_length_le (by omega)]
        have hsub : l.size + 1 + idx - l.toList.length = idx + 1 := by omega
        rw [hsub, List.take_succ_cons, List.map_append, List.map_cons, List.sum_append,
          List.sum_cons, ← hal.sumDelta_eq, ← hpref]
        simp only [liftWeight_apply]; omega
      · have : (d + 1) * (m.cachedHeight + 1) = d * (m.cachedHeight + 1) + (m.cachedHeight + 1) :=
          Nat.succ_mul d _
        omega
      · intro extra
        have hstep := hwalk (extra + 1)
        have hadd : d + 1 + extra = d + (extra + 1) := by omega
        rw [hadd, hstep]
        simp only [walkUpFromParent, hfind_r, ↓reduceIte, Prod.mk.injEq]
        exact ⟨trivial, by omega⟩

/-- Exact specification and `O(log n * log nextId)` visit bound for
`TrackedSeqAVL.rankAndPrefWithCost`. -/
theorem TrackedSeqAVL.rankAndPrefWithCost_spec {δ : τ → ℤ} {ts : TrackedSeqAVL τ}
    (hv : ts.Valid δ) {id : ℕ} {v : τ} (hmem : (id, v) ∈ ts.tree.toList) :
    let res := ts.rankAndPrefWithCost id
    ∃ (idx : ℕ) (prefSum : ℤ),
      res.1 = some (idx, prefSum) ∧
      idx < ts.tree.size ∧
      ts.tree.toList[idx]? = some (id, v) ∧
      prefSum = ((ts.tree.toList.take idx).map (liftWeight δ)).sum ∧
      res.2 ≤ (2 * Nat.log 2 (ts.tree.size + 1) + 1) *
        (2 * Nat.log 2 (ts.nextId + 1) + 1) := by
  obtain ⟨idx, pref, d, nd, cost, hlt, hget, hpref, hd, hfind, hcost, hwalk⟩ :=
    walkUpFromParent_subtree hv.2.1 hv.1 hv.2.2.1 hv.2.2.2.1 hmem
  have hfc := (AVLMap.findWithCost_spec id hv.2.1).2.2
  have hstep := hwalk (ts.tree.cachedHeight - d)
  have hadd : d + (ts.tree.cachedHeight - d) = ts.tree.cachedHeight := by omega
  rw [hadd] at hstep
  have hnone : walkUpFromParent (ts.tree.cachedHeight - d) none idx pref ts.nodeMeta =
      ((idx, pref), 0) := by
    cases ts.tree.cachedHeight - d <;> rfl
  rw [hnone] at hstep
  have hth := hv.1.cachedHeight_le_two_mul_log
  have hmh : ts.nodeMeta.cachedHeight ≤ 2 * Nat.log 2 (ts.nextId + 1) :=
    (avlMap_cachedHeight_le_two_mul_log hv.2.1).trans
      (Nat.mul_le_mul_left 2
        (Nat.log_mono_right (Nat.add_le_add_right (TrackedSeqAVL.meta_card_le_nextId hv) 1)))
  refine ⟨idx, pref, ?_, hlt, hget, hpref, ?_⟩
  · simp only [TrackedSeqAVL.rankAndPrefWithCost, hfind, hstep]
  · simp only [TrackedSeqAVL.rankAndPrefWithCost, hfind, hstep, add_zero]
    have h1 : (d + 1) * (ts.nodeMeta.cachedHeight + 1) ≤
        (2 * Nat.log 2 (ts.tree.size + 1) + 1) * (2 * Nat.log 2 (ts.nextId + 1) + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith only [hfc, hcost, h1]

/-! ### High-Level Sequence Operations (`insertAtM`, `eraseRangeM`, `moveRangeM`) -/

/-- Insert a fresh entry `(ts.nextId, v)` at 0-based position `k`, returning
`((ts', newId), visits)`. -/
@[expose] def TrackedSeqAVL.insertAtM (δ : τ → ℤ) (k : ℕ) (v : τ) (ts : TrackedSeqAVL τ) :
    (TrackedSeqAVL τ × ℕ) × ℕ :=
  let id := ts.nextId
  let sp := splitAtRootM δ k ts.tree ts.nodeMeta
  let sg := singletonM δ id v sp.2.2.1
  let j := joinM δ sp.1 (id, v) sp.2.1 sg.2.1
  ((⟨j.1, j.2.1, id + 1⟩, id), sp.2.2.2 + sg.2.2 + j.2.2)

/-- Specification of `TrackedSeqAVL.insertAtM`. -/
theorem TrackedSeqAVL.insertAtM_spec {δ : τ → ℤ} {ts : TrackedSeqAVL τ} (hv : ts.Valid δ)
    (k : ℕ) (v : τ) :
    let res := ts.insertAtM δ k v
    res.1.1.Valid δ ∧
    res.1.2 = ts.nextId ∧
    res.1.1.nextId = ts.nextId + 1 ∧
    res.1.1.tree.toList = ts.tree.toList.take k ++ (res.1.2, v) :: ts.tree.toList.drop k ∧
    res.2 ≤ 400 * (Nat.log 2 (ts.tree.size + 1) + 1) * (Nat.log 2 (ts.nextId + 2) + 1) := by
  obtain ⟨htv, hmv, htm, hnd, hlt_id⟩ := hv
  have hcap := TrackedSeqAVL.meta_card_le_nextId ⟨htv, hmv, htm, hnd, hlt_id⟩
  obtain ⟨heq1, heq2, hv1, hk1, htm1, htm2, _, hc1⟩ :=
    splitAtRootM_spec hmv htv htm hnd k hcap
  have hsp := SeqAVL.splitAtWithCost_spec htv k
  have h1v : SeqAVL.Valid (liftWeight δ) (splitAtRootM δ k ts.tree ts.nodeMeta).1 := heq1 ▸ hsp.1
  have h2v : SeqAVL.Valid (liftWeight δ) (splitAtRootM δ k ts.tree ts.nodeMeta).2.1 :=
    heq2 ▸ hsp.2.1
  have h1tl : (splitAtRootM δ k ts.tree ts.nodeMeta).1.toList = ts.tree.toList.take k :=
    heq1 ▸ hsp.2.2.1
  have h2tl : (splitAtRootM δ k ts.tree ts.nodeMeta).2.1.toList = ts.tree.toList.drop k :=
    heq2 ▸ hsp.2.2.2.1
  obtain ⟨_, _, hv2, hk2, _, hf2, hc2⟩ := singletonM_spec δ ts.nextId v hv1
  have hnot_in_1 : ts.nextId ∉ (splitAtRootM δ k ts.tree ts.nodeMeta).1.toList.map Prod.fst :=
    fun h => Nat.lt_irrefl _ (hlt_id _ (hk1 ▸ htm1.mem_keys hv1 h))
  have hnot_in_2 : ts.nextId ∉ (splitAtRootM δ k ts.tree ts.nodeMeta).2.1.toList.map Prod.fst :=
    fun h => Nat.lt_irrefl _ (hlt_id _ (hk1 ▸ htm2.mem_keys hv1 h))
  have htm1' : TreeMatchesMeta δ none (splitAtRootM δ k ts.tree ts.nodeMeta).1
      (singletonM δ ts.nextId v (splitAtRootM δ k ts.tree ts.nodeMeta).2.2.1).2.1 :=
    htm1.congr (fun id hid => hf2 id (fun heq => hnot_in_1 (heq ▸ hid)))
  have htm2' : TreeMatchesMeta δ none (splitAtRootM δ k ts.tree ts.nodeMeta).2.1
      (singletonM δ ts.nextId v (splitAtRootM δ k ts.tree ts.nodeMeta).2.2.1).2.1 :=
    htm2.congr (fun id hid => hf2 id (fun heq => hnot_in_2 (heq ▸ hid)))
  have hnd_j : (((splitAtRootM δ k ts.tree ts.nodeMeta).1.toList ++
      (ts.nextId, v) :: (splitAtRootM δ k ts.tree ts.nodeMeta).2.1.toList).map Prod.fst).Nodup := by
    obtain ⟨hnd1, hnd2, hdisj⟩ :=
      nodup_append_ids (xs := ts.tree.toList.take k) (ys := ts.tree.toList.drop k)
        (by rwa [List.take_append_drop])
    rw [h1tl] at hnot_in_1 ⊢
    rw [h2tl] at hnot_in_2 ⊢
    rw [List.map_append, List.map_cons, List.nodup_append, List.nodup_cons]
    refine ⟨hnd1, ⟨hnot_in_2, hnd2⟩, fun a ha b hb heq => ?_⟩
    subst heq
    rcases List.mem_cons.mp hb with rfl | hb
    · exact hnot_in_1 ha
    · exact hdisj a ha hb
  have hcap2 : (AVLMap.keys (singletonM δ ts.nextId v
      (splitAtRootM δ k ts.tree ts.nodeMeta).2.2.1).2.1).card ≤ ts.nextId + 1 := by
    rw [hk2, hk1]; exact (Finset.card_insert_le _ _).trans (by omega)
  obtain ⟨heqj, hv3, hk3, htm3, _, hcj⟩ :=
    joinM_spec (ts.nextId, v) hv2 h1v h2v htm1'.toSubtree htm2'.toSubtree
      (by rw [hk2]; exact Finset.mem_insert_self _ _) hnd_j hcap2
  have hj_spec := SeqAVL.joinWithCost_spec (ts.nextId, v) h1v h2v
  have hj_v : SeqAVL.Valid (liftWeight δ) (joinM δ (splitAtRootM δ k ts.tree ts.nodeMeta).1
      (ts.nextId, v) (splitAtRootM δ k ts.tree ts.nodeMeta).2.1
      (singletonM δ ts.nextId v (splitAtRootM δ k ts.tree ts.nodeMeta).2.2.1).2.1).1 :=
    heqj ▸ hj_spec.1
  have hj_tl : (joinM δ (splitAtRootM δ k ts.tree ts.nodeMeta).1
      (ts.nextId, v) (splitAtRootM δ k ts.tree ts.nodeMeta).2.1
      (singletonM δ ts.nextId v (splitAtRootM δ k ts.tree ts.nodeMeta).2.2.1).2.1).1.toList =
      ts.tree.toList.take k ++ (ts.nextId, v) :: ts.tree.toList.drop k := by
    rw [heqj, hj_spec.2.1, h1tl, h2tl]
  have hlt_id' : ∀ id ∈ AVLMap.keys (joinM δ (splitAtRootM δ k ts.tree ts.nodeMeta).1
      (ts.nextId, v) (splitAtRootM δ k ts.tree ts.nodeMeta).2.1
      (singletonM δ ts.nextId v (splitAtRootM δ k ts.tree ts.nodeMeta).2.2.1).2.1).2.1,
      id < ts.nextId + 1 := by
    intro id hid
    rw [hk3, hk2, hk1, Finset.mem_insert] at hid
    rcases hid with rfl | hid
    · omega
    · exact Nat.lt_succ_of_lt (hlt_id id hid)
  dsimp only [TrackedSeqAVL.insertAtM]
  refine ⟨⟨hj_v, hv3, htm3, by rw [hj_tl, ← h1tl, ← h2tl]; exact hnd_j, hlt_id'⟩,
    rfl, rfl, hj_tl, ?_⟩
  have hth := htv.cachedHeight_le_two_mul_log
  have h1sz : (splitAtRootM δ k ts.tree ts.nodeMeta).1.size ≤ ts.tree.size := by
    rw [h1v.2.2.size_eq_length, h1tl, htv.2.2.size_eq_length, List.length_take]; omega
  have h2sz : (splitAtRootM δ k ts.tree ts.nodeMeta).2.1.size ≤ ts.tree.size := by
    rw [h2v.2.2.size_eq_length, h2tl, htv.2.2.size_eq_length, List.length_drop]; omega
  have h1h : (splitAtRootM δ k ts.tree ts.nodeMeta).1.cachedHeight ≤
      2 * Nat.log 2 (ts.tree.size + 1) :=
    h1v.cachedHeight_le_two_mul_log.trans (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  have h2h : (splitAtRootM δ k ts.tree ts.nodeMeta).2.1.cachedHeight ≤
      2 * Nat.log 2 (ts.tree.size + 1) :=
    h2v.cachedHeight_le_two_mul_log.trans (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  have hmh1 : (splitAtRootM δ k ts.tree ts.nodeMeta).2.2.1.cachedHeight ≤
      2 * Nat.log 2 (ts.nextId + 2) := by
    have := avlMap_cachedHeight_le_two_mul_log hv1
    rw [hk1] at this
    exact this.trans (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  have hlog_id : Nat.log 2 (ts.nextId + 1) ≤ Nat.log 2 (ts.nextId + 2) :=
    Nat.log_mono_right (by omega)
  have hlog_id2 : Nat.log 2 (ts.nextId + 1 + 1) = Nat.log 2 (ts.nextId + 2) := rfl
  have hj_c : (SeqAVL.joinWithCost (liftWeight δ) (splitAtRootM δ k ts.tree ts.nodeMeta).1
      (ts.nextId, v) (splitAtRootM δ k ts.tree ts.nodeMeta).2.1).2 ≤
      2 * Nat.log 2 (ts.tree.size + 1) + 1 := by
    have := hj_spec.2.2.2.2; omega
  have hm1 : 15 * (2 * Nat.log 2 (ts.nextId + 1) + 1) * (5 * ts.tree.cachedHeight + 2) ≤
      15 * (2 * Nat.log 2 (ts.nextId + 2) + 1) * (10 * Nat.log 2 (ts.tree.size + 1) + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hm2 : 15 * (2 * Nat.log 2 (ts.nextId + 1 + 1) + 1) *
      (SeqAVL.joinWithCost (liftWeight δ) (splitAtRootM δ k ts.tree ts.nodeMeta).1
        (ts.nextId, v) (splitAtRootM δ k ts.tree ts.nodeMeta).2.1).2 ≤
      15 * (2 * Nat.log 2 (ts.nextId + 2) + 1) * (2 * Nat.log 2 (ts.tree.size + 1) + 1) :=
    Nat.mul_le_mul (by rw [hlog_id2]) hj_c
  nlinarith only [hc1, hc2, hcj, hmh1, hm1, hm2]

/-- Delete the contiguous slice `[lo, hi)` (for `lo ≤ hi`) from `ts`, preserving `nextId` and
all remaining node IDs. -/
@[expose] def TrackedSeqAVL.eraseRangeM (δ : τ → ℤ) (lo hi : ℕ) (ts : TrackedSeqAVL τ) :
    TrackedSeqAVL τ × ℕ :=
  let s1 := splitAtRootM δ hi ts.tree ts.nodeMeta
  let s2 := splitAtRootM δ lo s1.1 s1.2.2.1
  let c := concatM δ s2.1 s1.2.1 s2.2.2.1
  (⟨c.1, c.2.1, ts.nextId⟩, s1.2.2.2 + s2.2.2.2 + c.2.2)

/-- Specification of `TrackedSeqAVL.eraseRangeM`. -/
theorem TrackedSeqAVL.eraseRangeM_spec {δ : τ → ℤ} {ts : TrackedSeqAVL τ} (hv : ts.Valid δ)
    (lo hi : ℕ) :
    let res := ts.eraseRangeM δ lo hi
    res.1.Valid δ ∧
    res.1.nextId = ts.nextId ∧
    res.1.tree.toList = (ts.tree.toList.take hi).take lo ++ ts.tree.toList.drop hi ∧
    res.2 ≤ 800 * (Nat.log 2 (ts.tree.size + 1) + 1) * (Nat.log 2 (ts.nextId + 2) + 1) := by
  obtain ⟨htv, hmv, htm, hnd, hlt_id⟩ := hv
  have hcap := TrackedSeqAVL.meta_card_le_nextId ⟨htv, hmv, htm, hnd, hlt_id⟩
  obtain ⟨heq1l, heq1r, hv1, hk1, htm1l, htm1r, _, hc1⟩ :=
    splitAtRootM_spec hmv htv htm hnd hi hcap
  have hsp1 := SeqAVL.splitAtWithCost_spec htv hi
  have h1lv : SeqAVL.Valid (liftWeight δ) (splitAtRootM δ hi ts.tree ts.nodeMeta).1 :=
    heq1l ▸ hsp1.1
  have h1rv : SeqAVL.Valid (liftWeight δ) (splitAtRootM δ hi ts.tree ts.nodeMeta).2.1 :=
    heq1r ▸ hsp1.2.1
  have h1ltl : (splitAtRootM δ hi ts.tree ts.nodeMeta).1.toList = ts.tree.toList.take hi :=
    heq1l ▸ hsp1.2.2.1
  have h1rtl : (splitAtRootM δ hi ts.tree ts.nodeMeta).2.1.toList = ts.tree.toList.drop hi :=
    heq1r ▸ hsp1.2.2.2.1
  obtain ⟨hnd_s1l, hnd_s1r, hdisj_s1⟩ :=
    nodup_append_ids (xs := ts.tree.toList.take hi) (ys := ts.tree.toList.drop hi)
      (by rwa [List.take_append_drop])
  have hnd1l : ((splitAtRootM δ hi ts.tree ts.nodeMeta).1.toList.map Prod.fst).Nodup :=
    h1ltl ▸ hnd_s1l
  obtain ⟨heq2l, heq2r, hv2, hk2, htm2l, _, hf2, hc2⟩ :=
    splitAtRootM_spec hv1 h1lv htm1l hnd1l lo (hk1 ▸ hcap)
  have hsp2 := SeqAVL.splitAtWithCost_spec h1lv lo
  have h2lv : SeqAVL.Valid (liftWeight δ)
      (splitAtRootM δ lo (splitAtRootM δ hi ts.tree ts.nodeMeta).1
        (splitAtRootM δ hi ts.tree ts.nodeMeta).2.2.1).1 := heq2l ▸ hsp2.1
  have h2ltl : (splitAtRootM δ lo (splitAtRootM δ hi ts.tree ts.nodeMeta).1
      (splitAtRootM δ hi ts.tree ts.nodeMeta).2.2.1).1.toList =
      (ts.tree.toList.take hi).take lo := by
    rw [heq2l, hsp2.2.2.1, h1ltl]
  have htm1r' : TreeMatchesMeta δ none (splitAtRootM δ hi ts.tree ts.nodeMeta).2.1
      (splitAtRootM δ lo (splitAtRootM δ hi ts.tree ts.nodeMeta).1
        (splitAtRootM δ hi ts.tree ts.nodeMeta).2.2.1).2.2.1 :=
    htm1r.congr (fun id hid => hf2 id (fun h => hdisj_s1 id (h1ltl ▸ h) (h1rtl ▸ hid)))
  obtain ⟨hnd_s2l, _, _⟩ := nodup_append_ids
    (xs := (ts.tree.toList.take hi).take lo) (ys := (ts.tree.toList.take hi).drop lo)
    (by rwa [List.take_append_drop])
  have hnd_cat : (((splitAtRootM δ lo (splitAtRootM δ hi ts.tree ts.nodeMeta).1
      (splitAtRootM δ hi ts.tree ts.nodeMeta).2.2.1).1.toList ++
      (splitAtRootM δ hi ts.tree ts.nodeMeta).2.1.toList).map Prod.fst).Nodup := by
    rw [h2ltl, h1rtl, List.map_append, List.nodup_append]
    refine ⟨hnd_s2l, hnd_s1r, fun a ha b hb heq => ?_⟩
    subst heq
    have ha' : a ∈ (ts.tree.toList.take hi).map Prod.fst := by
      rw [← List.take_append_drop lo (ts.tree.toList.take hi), List.map_append, List.mem_append]
      exact Or.inl ha
    exact hdisj_s1 a ha' hb
  obtain ⟨heqc, hv3, hk3, htm3, _, hcc⟩ :=
    concatM_spec hv2 h2lv h1rv htm2l.toSubtree htm1r'.toSubtree hnd_cat (hk2 ▸ hk1 ▸ hcap)
  have hcat := SeqAVL.concatWithCost_spec h2lv h1rv
  have hctl : (concatM δ (splitAtRootM δ lo (splitAtRootM δ hi ts.tree ts.nodeMeta).1
      (splitAtRootM δ hi ts.tree ts.nodeMeta).2.2.1).1
      (splitAtRootM δ hi ts.tree ts.nodeMeta).2.1
      (splitAtRootM δ lo (splitAtRootM δ hi ts.tree ts.nodeMeta).1
        (splitAtRootM δ hi ts.tree ts.nodeMeta).2.2.1).2.2.1).1.toList =
      (ts.tree.toList.take hi).take lo ++ ts.tree.toList.drop hi := by
    rw [heqc, hcat.2.1, h2ltl, h1rtl]
  have hth := htv.cachedHeight_le_two_mul_log
  have h1lh : (splitAtRootM δ hi ts.tree ts.nodeMeta).1.cachedHeight ≤
      2 * Nat.log 2 (ts.tree.size + 1) := by
    have hsz : (splitAtRootM δ hi ts.tree ts.nodeMeta).1.size ≤ ts.tree.size := by
      rw [h1lv.2.2.size_eq_length, h1ltl, htv.2.2.size_eq_length, List.length_take]; omega
    exact h1lv.cachedHeight_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  have h1rh : (splitAtRootM δ hi ts.tree ts.nodeMeta).2.1.cachedHeight ≤
      2 * Nat.log 2 (ts.tree.size + 1) := by
    have hsz : (splitAtRootM δ hi ts.tree ts.nodeMeta).2.1.size ≤ ts.tree.size := by
      rw [h1rv.2.2.size_eq_length, h1rtl, htv.2.2.size_eq_length, List.length_drop]; omega
    exact h1rv.cachedHeight_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  have h2lh : (splitAtRootM δ lo (splitAtRootM δ hi ts.tree ts.nodeMeta).1
      (splitAtRootM δ hi ts.tree ts.nodeMeta).2.2.1).1.cachedHeight ≤
      2 * Nat.log 2 (ts.tree.size + 1) := by
    have hsz : (splitAtRootM δ lo (splitAtRootM δ hi ts.tree ts.nodeMeta).1
        (splitAtRootM δ hi ts.tree ts.nodeMeta).2.2.1).1.size ≤ ts.tree.size := by
      rw [h2lv.2.2.size_eq_length, h2ltl, htv.2.2.size_eq_length, List.length_take,
        List.length_take]; omega
    exact h2lv.cachedHeight_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (by omega)))
  have hlog_id : Nat.log 2 (ts.nextId + 1) ≤ Nat.log 2 (ts.nextId + 2) :=
    Nat.log_mono_right (by omega)
  dsimp only [TrackedSeqAVL.eraseRangeM]
  refine ⟨⟨heqc ▸ hcat.1, hv3, htm3, by rw [hctl, ← h2ltl, ← h1rtl]; exact hnd_cat,
    fun id hid => hlt_id id (hk1 ▸ hk2 ▸ hk3 ▸ hid)⟩, rfl, hctl, ?_⟩
  have hcat_c : (SeqAVL.concatWithCost (liftWeight δ)
      (splitAtRootM δ lo (splitAtRootM δ hi ts.tree ts.nodeMeta).1
        (splitAtRootM δ hi ts.tree ts.nodeMeta).2.2.1).1
      (splitAtRootM δ hi ts.tree ts.nodeMeta).2.1).2 ≤ 4 * Nat.log 2 (ts.tree.size + 1) + 2 := by
    have := hcat.2.2.2; omega
  have hm1 : 15 * (2 * Nat.log 2 (ts.nextId + 1) + 1) * (5 * ts.tree.cachedHeight + 2) ≤
      15 * (2 * Nat.log 2 (ts.nextId + 2) + 1) * (10 * Nat.log 2 (ts.tree.size + 1) + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hm2 : 15 * (2 * Nat.log 2 (ts.nextId + 1) + 1) *
      (5 * (splitAtRootM δ hi ts.tree ts.nodeMeta).1.cachedHeight + 2) ≤
      15 * (2 * Nat.log 2 (ts.nextId + 2) + 1) * (10 * Nat.log 2 (ts.tree.size + 1) + 2) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hm3 : 15 * (2 * Nat.log 2 (ts.nextId + 1) + 1) *
      (SeqAVL.concatWithCost (liftWeight δ)
        (splitAtRootM δ lo (splitAtRootM δ hi ts.tree ts.nodeMeta).1
          (splitAtRootM δ hi ts.tree ts.nodeMeta).2.2.1).1
        (splitAtRootM δ hi ts.tree ts.nodeMeta).2.1).2 ≤
      15 * (2 * Nat.log 2 (ts.nextId + 2) + 1) * (4 * Nat.log 2 (ts.tree.size + 1) + 2) :=
    Nat.mul_le_mul (by omega) hcat_c
  nlinarith only [hc1, hc2, hcc, hm1, hm2, hm3]

/-- Cut the contiguous slice `[lo, hi)` out of `ts` and reinsert it at 0-based index `dest` of the
remaining sequence, preserving all node IDs and parent pointers in `O(log n * log nextId)`. -/
@[expose] def TrackedSeqAVL.moveRangeM (δ : τ → ℤ) (lo hi dest : ℕ) (ts : TrackedSeqAVL τ) :
    TrackedSeqAVL τ × ℕ :=
  let s1 := splitAtRootM δ hi ts.tree ts.nodeMeta
  let s2 := splitAtRootM δ lo s1.1 s1.2.2.1
  let rem := concatM δ s2.1 s1.2.1 s2.2.2.1
  let s3 := splitAtRootM δ dest rem.1 rem.2.1
  let m1 := concatM δ s3.1 s2.2.1 s3.2.2.1
  let m2 := concatM δ m1.1 s3.2.1 m1.2.1
  (⟨m2.1, m2.2.1, ts.nextId⟩,
    s1.2.2.2 + s2.2.2.2 + rem.2.2 + s3.2.2.2 + m1.2.2 + m2.2.2)

/-- Full specification of `TrackedSeqAVL.moveRangeM`: exact sequence cut-and-paste, preserved
`Valid` and `nextId`, and `O(log n * log nextId)` visit cost. -/
theorem TrackedSeqAVL.moveRangeM_spec {δ : τ → ℤ} {ts : TrackedSeqAVL τ} (hv : ts.Valid δ)
    (lo hi dest : ℕ) :
    let res := ts.moveRangeM δ lo hi dest
    let pref := (ts.tree.toList.take hi).take lo
    let mid := (ts.tree.toList.take hi).drop lo
    let suff := ts.tree.toList.drop hi
    let remList := pref ++ suff
    res.1.Valid δ ∧
    res.1.nextId = ts.nextId ∧
    res.1.tree.toList = remList.take dest ++ mid ++ remList.drop dest ∧
    res.2 ≤ 1500 * (Nat.log 2 (ts.tree.size + 1) + 1) * (Nat.log 2 (ts.nextId + 2) + 1) := by
  obtain ⟨htv, hmv, htm, hnd, hlt_id⟩ := hv
  have hcap := TrackedSeqAVL.meta_card_le_nextId ⟨htv, hmv, htm, hnd, hlt_id⟩
  set s1 := splitAtRootM δ hi ts.tree ts.nodeMeta
  set s2 := splitAtRootM δ lo s1.1 s1.2.2.1
  set rem := concatM δ s2.1 s1.2.1 s2.2.2.1
  set s3 := splitAtRootM δ dest rem.1 rem.2.1
  set m1 := concatM δ s3.1 s2.2.1 s3.2.2.1
  set m2 := concatM δ m1.1 s3.2.1 m1.2.1
  obtain ⟨heq1l, heq1r, hv1, hk1, htm1l, htm1r, _, hc1⟩ :=
    splitAtRootM_spec hmv htv htm hnd hi hcap
  have hsp1 := SeqAVL.splitAtWithCost_spec htv hi
  have h1lv : SeqAVL.Valid (liftWeight δ) s1.1 := heq1l ▸ hsp1.1
  have h1rv : SeqAVL.Valid (liftWeight δ) s1.2.1 := heq1r ▸ hsp1.2.1
  have h1ltl : s1.1.toList = ts.tree.toList.take hi := heq1l ▸ hsp1.2.2.1
  have h1rtl : s1.2.1.toList = ts.tree.toList.drop hi := heq1r ▸ hsp1.2.2.2.1
  obtain ⟨hnd_s1l, hnd_s1r, hdisj_s1⟩ :=
    nodup_append_ids (xs := ts.tree.toList.take hi) (ys := ts.tree.toList.drop hi)
      (by rwa [List.take_append_drop])
  obtain ⟨heq2l, heq2r, hv2, hk2, htm2l, htm2r, hf2, hc2⟩ :=
    splitAtRootM_spec hv1 h1lv htm1l (h1ltl ▸ hnd_s1l) lo (hk1 ▸ hcap)
  have hsp2 := SeqAVL.splitAtWithCost_spec h1lv lo
  have h2lv : SeqAVL.Valid (liftWeight δ) s2.1 := heq2l ▸ hsp2.1
  have h2rv : SeqAVL.Valid (liftWeight δ) s2.2.1 := heq2r ▸ hsp2.2.1
  have h2ltl : s2.1.toList = (ts.tree.toList.take hi).take lo := by rw [heq2l, hsp2.2.2.1, h1ltl]
  have h2rtl : s2.2.1.toList = (ts.tree.toList.take hi).drop lo := by
    rw [heq2r, hsp2.2.2.2.1, h1ltl]
  obtain ⟨hnd_s2l, hnd_s2r, hdisj_s2⟩ := nodup_append_ids
    (xs := (ts.tree.toList.take hi).take lo) (ys := (ts.tree.toList.take hi).drop lo)
    (by rwa [List.take_append_drop])
  have hdisj_pref_mid : ∀ id, id ∈ s2.1.toList.map Prod.fst →
      id ∉ s2.2.1.toList.map Prod.fst := fun id h1 h2 =>
    hdisj_s2 id (h2ltl ▸ h1) (h2rtl ▸ h2)
  have hdisj_take_suff : ∀ id, id ∈ (ts.tree.toList.take hi).map Prod.fst →
      id ∉ s1.2.1.toList.map Prod.fst := fun id h1 h2 =>
    hdisj_s1 id h1 (h1rtl ▸ h2)
  have htm1r_2 : TreeMatchesMeta δ none s1.2.1 s2.2.2.1 :=
    htm1r.congr (fun id hid => hf2 id (fun h => hdisj_take_suff id (h1ltl ▸ h) hid))
  have hnd_rem : ((s2.1.toList ++ s1.2.1.toList).map Prod.fst).Nodup := by
    rw [h2ltl, h1rtl, List.map_append, List.nodup_append]
    refine ⟨hnd_s2l, hnd_s1r, fun a ha b hb heq => ?_⟩
    subst heq
    have ha' : a ∈ (ts.tree.toList.take hi).map Prod.fst := by
      rw [← List.take_append_drop lo (ts.tree.toList.take hi), List.map_append, List.mem_append]
      exact Or.inl ha
    exact hdisj_s1 a ha' hb
  obtain ⟨heqr, hv3, hk3, htmr, hf3, hcr⟩ :=
    concatM_spec hv2 h2lv h1rv htm2l.toSubtree htm1r_2.toSubtree hnd_rem (hk2 ▸ hk1 ▸ hcap)
  have hrem_spec := SeqAVL.concatWithCost_spec h2lv h1rv
  have hremv : SeqAVL.Valid (liftWeight δ) rem.1 := heqr ▸ hrem_spec.1
  have hremtl : rem.1.toList = (ts.tree.toList.take hi).take lo ++ ts.tree.toList.drop hi := by
    rw [heqr, hrem_spec.2.1, h2ltl, h1rtl]
  have hdisj_mid_rem : ∀ id, id ∈ s2.2.1.toList.map Prod.fst →
      id ∉ rem.1.toList.map Prod.fst := by
    intro id hmid hrem_m
    rw [hremtl, List.map_append, List.mem_append] at hrem_m
    rcases hrem_m with hp | hs
    · exact hdisj_pref_mid id (h2ltl ▸ hp) hmid
    · have htake : id ∈ (ts.tree.toList.take hi).map Prod.fst := by
        rw [← List.take_append_drop lo (ts.tree.toList.take hi), List.map_append, List.mem_append]
        exact Or.inr (h2rtl ▸ hmid)
      exact hdisj_take_suff id htake (h1rtl ▸ hs)
  have htm2r_3 : TreeMatchesMeta δ none s2.2.1 rem.2.1 :=
    htm2r.congr (fun id hid => hf3 id (fun h => by
      apply hdisj_mid_rem id hid
      rw [hremtl, ← h2ltl, ← h1rtl]; exact h))
  have hnd_rem_tree : (rem.1.toList.map Prod.fst).Nodup := by
    rw [hremtl, ← h2ltl, ← h1rtl]; exact hnd_rem
  obtain ⟨heq3l, heq3r, hv4, hk4, htm3l, htm3r, hf4, hc3⟩ :=
    splitAtRootM_spec hv3 hremv htmr hnd_rem_tree dest (hk3 ▸ hk2 ▸ hk1 ▸ hcap)
  have hsp3 := SeqAVL.splitAtWithCost_spec hremv dest
  have h3lv : SeqAVL.Valid (liftWeight δ) s3.1 := heq3l ▸ hsp3.1
  have h3rv : SeqAVL.Valid (liftWeight δ) s3.2.1 := heq3r ▸ hsp3.2.1
  have h3ltl : s3.1.toList = rem.1.toList.take dest := heq3l ▸ hsp3.2.2.1
  have h3rtl : s3.2.1.toList = rem.1.toList.drop dest := heq3r ▸ hsp3.2.2.2.1
  obtain ⟨hnd_s3l, hnd_s3r, hdisj_s3⟩ := nodup_append_ids
    (xs := rem.1.toList.take dest) (ys := rem.1.toList.drop dest)
    (by rwa [List.take_append_drop])
  have htm2r_4 : TreeMatchesMeta δ none s2.2.1 s3.2.2.1 :=
    htm2r_3.congr (fun id hid => hf4 id (hdisj_mid_rem id hid))
  have hnd_m1 : ((s3.1.toList ++ s2.2.1.toList).map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    refine ⟨h3ltl ▸ hnd_s3l, h2rtl ▸ hnd_s2r, fun a ha b hb heq => ?_⟩
    subst heq
    have hrem_a : a ∈ rem.1.toList.map Prod.fst := by
      rw [← List.take_append_drop dest rem.1.toList, List.map_append, List.mem_append]
      exact Or.inl (h3ltl ▸ ha)
    exact hdisj_mid_rem a hb hrem_a
  obtain ⟨heqm1, hv5, hk5, htmm1, hf5, hcm1⟩ :=
    concatM_spec hv4 h3lv h2rv htm3l.toSubtree htm2r_4.toSubtree hnd_m1
      (hk4 ▸ hk3 ▸ hk2 ▸ hk1 ▸ hcap)
  have hm1_spec := SeqAVL.concatWithCost_spec h3lv h2rv
  have hm1v : SeqAVL.Valid (liftWeight δ) m1.1 := heqm1 ▸ hm1_spec.1
  have hm1tl : m1.1.toList = rem.1.toList.take dest ++ s2.2.1.toList := by
    rw [heqm1, hm1_spec.2.1, h3ltl]
  have hdisj_m1_s3r : ∀ id, id ∈ m1.1.toList.map Prod.fst →
      id ∉ s3.2.1.toList.map Prod.fst := by
    intro id hm1_m hs3r
    rw [hm1tl, List.map_append, List.mem_append] at hm1_m
    rcases hm1_m with h3l | hmid
    · exact hdisj_s3 id h3l (h3rtl ▸ hs3r)
    · have hrem_id : id ∈ rem.1.toList.map Prod.fst := by
        rw [← List.take_append_drop dest rem.1.toList, List.map_append, List.mem_append]
        exact Or.inr (h3rtl ▸ hs3r)
      exact hdisj_mid_rem id hmid hrem_id
  have htm3r_5 : TreeMatchesMeta δ none s3.2.1 m1.2.1 :=
    htm3r.congr (fun id hid => hf5 id (fun h => hdisj_m1_s3r id (by
      rw [hm1tl, ← h3ltl]; exact h) hid))
  have hnd_m2 : ((m1.1.toList ++ s3.2.1.toList).map Prod.fst).Nodup := by
    rw [List.map_append, List.nodup_append]
    exact ⟨by rw [hm1tl, ← h3ltl]; exact hnd_m1, h3rtl ▸ hnd_s3r,
      fun a ha b hb heq => hdisj_m1_s3r a ha (heq ▸ hb)⟩
  obtain ⟨heqm2, hv6, hk6, htmm2, _, hcm2⟩ :=
    concatM_spec hv5 hm1v h3rv htmm1.toSubtree htm3r_5.toSubtree hnd_m2
      (hk5 ▸ hk4 ▸ hk3 ▸ hk2 ▸ hk1 ▸ hcap)
  have hm2_spec := SeqAVL.concatWithCost_spec hm1v h3rv
  have hm2tl : m2.1.toList = rem.1.toList.take dest ++ s2.2.1.toList ++ rem.1.toList.drop dest := by
    rw [heqm2, hm2_spec.2.1, hm1tl, h3rtl]
  have hlog_sub : ∀ {u : SeqAVL (ℕ × τ)}, SeqAVL.Valid (liftWeight δ) u →
      u.size ≤ ts.tree.size → u.cachedHeight ≤ 2 * Nat.log 2 (ts.tree.size + 1) := fun hu hsz =>
    hu.cachedHeight_le_two_mul_log.trans
      (Nat.mul_le_mul_left 2 (Nat.log_mono_right (Nat.add_le_add_right hsz 1)))
  have hts : ts.tree.size = ts.tree.toList.length := htv.2.2.size_eq_length
  have h1lh := hlog_sub h1lv (by rw [h1lv.2.2.size_eq_length, h1ltl, hts, List.length_take]; omega)
  have h1rh := hlog_sub h1rv (by rw [h1rv.2.2.size_eq_length, h1rtl, hts, List.length_drop]; omega)
  have h2lh := hlog_sub h2lv (by
    rw [h2lv.2.2.size_eq_length, h2ltl, hts, List.length_take, List.length_take]; omega)
  have h2rh := hlog_sub h2rv (by
    rw [h2rv.2.2.size_eq_length, h2rtl, hts, List.length_drop, List.length_take]; omega)
  have hremh := hlog_sub hremv (by
    rw [hremv.2.2.size_eq_length, hremtl, List.length_append, hts, List.length_take,
      List.length_take, List.length_drop]; omega)
  have h3lh := hlog_sub h3lv (by
    rw [h3lv.2.2.size_eq_length, h3ltl, List.length_take, ← hremv.2.2.size_eq_length]
    have : rem.1.size ≤ ts.tree.size := by
      rw [hremv.2.2.size_eq_length, hremtl, List.length_append, hts, List.length_take,
        List.length_take, List.length_drop]; omega
    omega)
  have h3rh := hlog_sub h3rv (by
    rw [h3rv.2.2.size_eq_length, h3rtl, List.length_drop, ← hremv.2.2.size_eq_length]
    have : rem.1.size ≤ ts.tree.size := by
      rw [hremv.2.2.size_eq_length, hremtl, List.length_append, hts, List.length_take,
        List.length_take, List.length_drop]; omega
    omega)
  have hm1h := hlog_sub hm1v (by
    rw [hm1v.2.2.size_eq_length, hm1tl, List.length_append, List.length_take, hremtl, h2rtl,
      List.length_append, hts, List.length_take, List.length_take, List.length_drop,
      List.length_drop, List.length_take]; omega)
  have hth := hlog_sub htv le_rfl
  have hlog_id : Nat.log 2 (ts.nextId + 1) ≤ Nat.log 2 (ts.nextId + 2) :=
    Nat.log_mono_right (by omega)
  dsimp only [TrackedSeqAVL.moveRangeM]
  refine ⟨⟨heqm2 ▸ hm2_spec.1, hv6, htmm2, by
      rw [hm2tl, ← hm1tl, ← h3rtl]; exact hnd_m2,
      fun id hid => hlt_id id (hk1 ▸ hk2 ▸ hk3 ▸ hk4 ▸ hk5 ▸ hk6 ▸ hid)⟩,
    rfl, by simpa [hremtl, h2rtl] using hm2tl, ?_⟩
  have hb_rem : (SeqAVL.concatWithCost (liftWeight δ) s2.1 s1.2.1).2 ≤
      4 * Nat.log 2 (ts.tree.size + 1) + 2 := by have := hrem_spec.2.2.2; omega
  have hb_m1 : (SeqAVL.concatWithCost (liftWeight δ) s3.1 s2.2.1).2 ≤
      4 * Nat.log 2 (ts.tree.size + 1) + 2 := by have := hm1_spec.2.2.2; omega
  have hb_m2 : (SeqAVL.concatWithCost (liftWeight δ) m1.1 s3.2.1).2 ≤
      4 * Nat.log 2 (ts.tree.size + 1) + 2 := by have := hm2_spec.2.2.2; omega
  have hB : 15 * (2 * Nat.log 2 (ts.nextId + 1) + 1) ≤
      30 * (Nat.log 2 (ts.nextId + 2) + 1) := by omega
  have hsum : (5 * ts.tree.cachedHeight + 2) + (5 * s1.1.cachedHeight + 2) +
      (SeqAVL.concatWithCost (liftWeight δ) s2.1 s1.2.1).2 +
      (5 * rem.1.cachedHeight + 2) +
      (SeqAVL.concatWithCost (liftWeight δ) s3.1 s2.2.1).2 +
      (SeqAVL.concatWithCost (liftWeight δ) m1.1 s3.2.1).2 ≤
      42 * (Nat.log 2 (ts.tree.size + 1) + 1) := by omega
  have htot := Nat.mul_le_mul hB hsum
  nlinarith only [hc1, hc2, hcr, hc3, hcm1, hcm2, htot]

end HighLevel

end Papers.arxiv_2203_14310
