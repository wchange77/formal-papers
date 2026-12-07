module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominik Köppl, Gregory Kucherov, "Smallest
   suffixient set maintenance in near-real-time", arXiv:2604.27548,
   https://arxiv.org/abs/2604.27548. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27548.LeftToRightMaint
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.TakeDrop
import Mathlib.Tactic.Linarith

/-!
# Dynamic Tree Updates (`insertLeaf`, `splitEdge`) and Abstract Suffix-Tree Representation

This module equips `RTree V` with the two dynamic tree updates used in Weiner's algorithm and
Cole–Hariharan's dynamic LCA structure (`main.tex` Section 3.2): inserting a new leaf under an
existing node (`RTree.insertLeaf`) and subdividing an edge with a new internal node
(`RTree.splitEdge`). Each update transforms the two-visit Euler tour list by exactly two element
insertions (`insertAt`), preserves `RTree.Nodup`, and maintains the abstract suffix-tree
representation invariant `IsSuffixTreeRTree w t` across every round of Weiner's algorithm.

## Main definitions

* `Papers.arxiv_2604_27548.insertAt`: list insertion at index `i`.
* `Papers.arxiv_2604_27548.RTree.insertLeaf`: attach a new leaf as the first child of `parent`.
* `Papers.arxiv_2604_27548.RTree.splitEdge`: subdivide the edge to `child` with a new internal
  node `mid`.
* `Papers.arxiv_2604_27548.IsSuffixTreeRTree`: child-order-independent representation invariant
  linking a rooted tree `t : RTree (List α)` to `ST(w)`.

## Main results

* `RTree.insertLeaf_eulerTour`, `RTree.splitEdge_eulerTour`: each tree update modifies `eulerTour`
  by exactly two `insertAt` calls.
* `RTree.insertLeaf_spec`, `RTree.splitEdge_spec`: exact `nodes`, `Nodup`, and `IsAncestor`
  preservation laws.
* `IsSuffixTreeRTree.lowestWLinkAncestor_eq_euler`, `IsSuffixTreeRTree.softWLink_eq_eulerSucc`,
  `IsSuffixTreeRTree.opB_eq_euler_lca`: Lemma 2, soft W-link recovery, and Operation (B) on any
  `t` satisfying `IsSuffixTreeRTree`.
* `IsSuffixTreeRTree.weiner_hard`, `IsSuffixTreeRTree.weiner_soft`,
  `IsSuffixTreeRTree.weiner_not_mem`: preservation of `IsSuffixTreeRTree` across one Weiner step.
-/

public section

namespace Papers.arxiv_2604_27548

universe u v

/-- Insert an element `e` at index `i` of a list `l`. -/
def insertAt {γ : Type u} (l : List γ) (i : ℕ) (e : γ) : List γ :=
  l.take i ++ e :: l.drop i

theorem insertAt_eq {γ : Type u} (l : List γ) (i : ℕ) (e : γ) :
    insertAt l i e = l.take i ++ e :: l.drop i := by
  rfl

theorem insertAt_append_left_eq {γ : Type u} (pre suf : List γ) (e : γ) :
    insertAt (pre ++ suf) pre.length e = pre ++ e :: suf := by
  simp [insertAt]

namespace RTree

variable {V : Type u} [DecidableEq V]

/-- Attach a new leaf labeled `leaf` as the first child of the node labeled `parent`. -/
def insertLeaf (parent leaf : V) : RTree V → RTree V
  | .node r cs =>
    if r = parent then .node r (.node leaf [] :: cs)
    else .node r (cs.map (insertLeaf parent leaf))

/-- Subdivide the incoming edge of `child` by inserting a new internal node labeled `mid` directly
above `child` (making `child` the sole child of `mid`). -/
def splitEdge (child mid : V) : RTree V → RTree V
  | .node r cs =>
    if r = child then .node mid [.node r cs]
    else .node r (cs.map (splitEdge child mid))

theorem insertLeaf_root {t : RTree V} {parent leaf : V} :
    (t.insertLeaf parent leaf).root = t.root := by
  cases t with
  | node r cs =>
    simp only [insertLeaf]
    split <;> simp [root_node]

theorem splitEdge_root_of_ne {t : RTree V} {child mid : V} (hne : t.root ≠ child) :
    (t.splitEdge child mid).root = t.root := by
  cases t with
  | node r cs =>
    rw [root_node] at hne
    simp only [splitEdge, hne, ↓reduceIte, root_node]

private theorem insertLeaf_eq_self_of_not_mem {t : RTree V} {parent leaf : V}
    (hnot : parent ∉ t.nodes) : t.insertLeaf parent leaf = t := by
  match t with
  | .node r cs =>
    rw [nodes_node, List.mem_cons, List.mem_flatMap, not_or] at hnot
    have hne : r ≠ parent := fun h => hnot.1 h.symm
    simp only [insertLeaf, hne, ↓reduceIte, node.injEq, true_and]
    rw [List.map_congr_left (g := id) (fun c hc => by
      have : sizeOf c < sizeOf (RTree.node r cs) := by
        have := List.sizeOf_lt_of_mem hc
        simp only [node.sizeOf_spec]; omega
      exact insertLeaf_eq_self_of_not_mem (fun hm => hnot.2 ⟨c, hc, hm⟩)), List.map_id]
termination_by sizeOf t

private theorem splitEdge_eq_self_of_not_mem {t : RTree V} {child mid : V}
    (hnot : child ∉ t.nodes) : t.splitEdge child mid = t := by
  match t with
  | .node r cs =>
    rw [nodes_node, List.mem_cons, List.mem_flatMap, not_or] at hnot
    have hne : r ≠ child := fun h => hnot.1 h.symm
    simp only [splitEdge, hne, ↓reduceIte, node.injEq, true_and]
    rw [List.map_congr_left (g := id) (fun c hc => by
      have : sizeOf c < sizeOf (RTree.node r cs) := by
        have := List.sizeOf_lt_of_mem hc
        simp only [node.sizeOf_spec]; omega
      exact splitEdge_eq_self_of_not_mem (fun hm => hnot.2 ⟨c, hc, hm⟩)), List.map_id]
termination_by sizeOf t

/-- Helper: decomposing `t.insertLeaf` when `parent ∈ t.nodes` and `t.Nodup`. -/
private theorem insertLeaf_eulerTour_split {t : RTree V} {parent : V} (leaf : V)
    (ht : t.Nodup) (hpar : parent ∈ t.nodes) :
    ∃ pre mid suf : List (V × Bool),
      t.eulerTour = pre ++ (parent, false) :: mid ++ suf ∧
      (t.insertLeaf parent leaf).eulerTour =
        pre ++ (parent, false) :: (leaf, false) :: (leaf, true) :: mid ++ suf := by
  match t with
  | .node r cs =>
    have hnd := nodup_iff.mp ht
    rw [nodes_node, List.nodup_cons] at hnd
    rw [nodes_node, List.mem_cons, List.mem_flatMap] at hpar
    by_cases heq : r = parent
    · subst heq
      refine ⟨[], cs.flatMap eulerTour, [(r, true)], ?_, ?_⟩
      · simp [eulerTour_node]
      · simp [insertLeaf, eulerTour_node]
    · have hmem : ∃ c ∈ cs, parent ∈ c.nodes := hpar.resolve_left (fun h => heq h.symm)
      obtain ⟨c, hc, hpar_c⟩ := hmem
      have hc_nd : c.Nodup := nodup_iff.mpr ((List.nodup_flatMap.mp hnd.2).1 c hc)
      have : sizeOf c < sizeOf (RTree.node r cs) := by
        have := List.sizeOf_lt_of_mem hc
        simp only [node.sizeOf_spec]; omega
      obtain ⟨pre, mid, suf, hsplit_c, hsplit_c'⟩ := insertLeaf_eulerTour_split leaf hc_nd hpar_c
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hc
      have hpw : (l₁ ++ c :: l₂).Pairwise (fun a b => List.Disjoint a.nodes b.nodes) :=
        (List.nodup_flatMap.mp hnd.2).2
      have hdisj_l₁ : ∀ a ∈ l₁, parent ∉ a.nodes := by
        intro a ha hm
        have h1 := (List.pairwise_append.mp hpw).2.2 a ha c List.mem_cons_self
        exact h1 hm hpar_c
      have hdisj_l₂ : ∀ a ∈ l₂, parent ∉ a.nodes := by
        intro a ha hm
        have h1 := (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 a ha
        exact h1 hpar_c hm
      have hmap₁ : l₁.map (insertLeaf parent leaf) = l₁ := by
        conv_rhs => rw [← List.map_id l₁]
        exact List.map_congr_left fun a ha =>
          insertLeaf_eq_self_of_not_mem (leaf := leaf) (hdisj_l₁ a ha)
      have hmap₂ : l₂.map (insertLeaf parent leaf) = l₂ := by
        conv_rhs => rw [← List.map_id l₂]
        exact List.map_congr_left fun a ha =>
          insertLeaf_eq_self_of_not_mem (leaf := leaf) (hdisj_l₂ a ha)
      refine ⟨(r, false) :: l₁.flatMap eulerTour ++ pre, mid,
        suf ++ l₂.flatMap eulerTour ++ [(r, true)], ?_, ?_⟩
      · simp only [eulerTour_node, List.flatMap_append, List.flatMap_cons, hsplit_c]
        simp only [List.cons_append, List.append_assoc]
      · simp only [insertLeaf, heq, ↓reduceIte, eulerTour_node, List.map_append, List.map_cons,
          hmap₁, hmap₂, List.flatMap_append, List.flatMap_cons, hsplit_c']
        simp only [List.cons_append, List.append_assoc]
termination_by sizeOf t

/-- **Euler tour update for `insertLeaf`**: attaching `leaf` under `parent` modifies `t.eulerTour`
by exactly two `insertAt` calls at `entryIdx t parent + 1`. -/
theorem insertLeaf_eulerTour {t : RTree V} {parent leaf : V} (ht : t.Nodup)
    (hpar : parent ∈ t.nodes) :
    (t.insertLeaf parent leaf).eulerTour =
      insertAt (insertAt t.eulerTour (entryIdx t parent + 1) (leaf, true))
        (entryIdx t parent + 1) (leaf, false) := by
  obtain ⟨pre, mid, suf, h1, h2⟩ := insertLeaf_eulerTour_split leaf ht hpar
  have hnd : t.eulerTour.Nodup := eulerTour_nodup ht
  have hentry : entryIdx t parent = pre.length := by
    have hlt : pre.length < t.eulerTour.length := by rw [h1]; simp
    have hget : t.eulerTour[pre.length]'hlt = (parent, false) := by
      have h1' : t.eulerTour = pre ++ ((parent, false) :: (mid ++ suf)) := by
        simpa [List.append_assoc] using h1
      simp [h1']
    have hget2 := getElem_entryIdx ht hpar
    exact (List.Nodup.getElem_inj_iff hnd).mp (hget2.trans hget.symm)
  have hlen : (pre ++ [(parent, false)]).length = entryIdx t parent + 1 := by simp [hentry]
  have h1' : t.eulerTour = (pre ++ [(parent, false)]) ++ (mid ++ suf) := by
    simp [h1, List.append_assoc]
  rw [h2, ← hlen, h1', insertAt_append_left_eq, insertAt_append_left_eq]
  simp [List.append_assoc]

/-- Helper: decomposing `t.splitEdge` when `child ∈ t.nodes` and `t.Nodup`. -/
private theorem splitEdge_eulerTour_split {t : RTree V} {child : V} (mid : V)
    (ht : t.Nodup) (hch : child ∈ t.nodes) :
    ∃ (sub : RTree V) (pre suf : List (V × Bool)),
      IsSubtree t sub ∧ sub.root = child ∧
      t.eulerTour = pre ++ sub.eulerTour ++ suf ∧
      (t.splitEdge child mid).eulerTour =
        pre ++ (mid, false) :: sub.eulerTour ++ [(mid, true)] ++ suf := by
  match t with
  | .node r cs =>
    have hnd := nodup_iff.mp ht
    rw [nodes_node, List.nodup_cons] at hnd
    rw [nodes_node, List.mem_cons, List.mem_flatMap] at hch
    by_cases heq : r = child
    · subst heq
      refine ⟨.node r cs, [], [], .refl _, root_node r cs, by simp, ?_⟩
      simp [splitEdge, eulerTour_node]
    · have hmem : ∃ c ∈ cs, child ∈ c.nodes := hch.resolve_left (fun h => heq h.symm)
      obtain ⟨c, hc, hch_c⟩ := hmem
      have hc_nd : c.Nodup := nodup_iff.mpr ((List.nodup_flatMap.mp hnd.2).1 c hc)
      have : sizeOf c < sizeOf (RTree.node r cs) := by
        have := List.sizeOf_lt_of_mem hc
        simp only [node.sizeOf_spec]; omega
      obtain ⟨sub, pre, suf, hsub_c, hroot, hsplit_c, hsplit_c'⟩ :=
        splitEdge_eulerTour_split mid hc_nd hch_c
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hc
      have hpw : (l₁ ++ c :: l₂).Pairwise (fun a b => List.Disjoint a.nodes b.nodes) :=
        (List.nodup_flatMap.mp hnd.2).2
      have hdisj_l₁ : ∀ a ∈ l₁, child ∉ a.nodes := fun a ha hm =>
        (List.pairwise_append.mp hpw).2.2 a ha c List.mem_cons_self hm hch_c
      have hdisj_l₂ : ∀ a ∈ l₂, child ∉ a.nodes := fun a ha hm =>
        (List.pairwise_cons.mp (List.pairwise_append.mp hpw).2.1).1 a ha hch_c hm
      have hmap₁ : l₁.map (splitEdge child mid) = l₁ := by
        conv_rhs => rw [← List.map_id l₁]
        exact List.map_congr_left fun a ha =>
          splitEdge_eq_self_of_not_mem (mid := mid) (hdisj_l₁ a ha)
      have hmap₂ : l₂.map (splitEdge child mid) = l₂ := by
        conv_rhs => rw [← List.map_id l₂]
        exact List.map_congr_left fun a ha =>
          splitEdge_eq_self_of_not_mem (mid := mid) (hdisj_l₂ a ha)
      refine ⟨sub, (r, false) :: l₁.flatMap eulerTour ++ pre,
        suf ++ l₂.flatMap eulerTour ++ [(r, true)], .child (by simp) hsub_c, hroot, ?_, ?_⟩
      · simp only [eulerTour_node, List.flatMap_append, List.flatMap_cons, hsplit_c]
        simp only [List.cons_append, List.append_assoc]
      · simp only [splitEdge, heq, ↓reduceIte, eulerTour_node, List.map_append, List.map_cons,
          hmap₁, hmap₂, List.flatMap_append, List.flatMap_cons, hsplit_c']
        simp only [List.cons_append, List.append_assoc]
termination_by sizeOf t

/-- **Euler tour update for `splitEdge`**: inserting `mid` directly above `child` modifies
`t.eulerTour` by exactly two `insertAt` calls, at `entryIdx t child` and `exitIdx t child + 2`. -/
theorem splitEdge_eulerTour {t : RTree V} {child mid : V} (ht : t.Nodup) (hch : child ∈ t.nodes) :
    (t.splitEdge child mid).eulerTour =
      insertAt (insertAt t.eulerTour (entryIdx t child) (mid, false))
        (exitIdx t child + 2) (mid, true) := by
  obtain ⟨sub, pre, suf, hsub, hroot, h1, h2⟩ := splitEdge_eulerTour_split mid ht hch
  have hnd : t.eulerTour.Nodup := eulerTour_nodup ht
  have hsub_len : 2 ≤ sub.eulerTour.length := by
    cases sub with
    | node r cs => simp [eulerTour_node]
  have hentry : entryIdx t child = pre.length := by
    have hlt : pre.length < t.eulerTour.length := by rw [h1]; simp; omega
    have hsub_head : sub.eulerTour[0]'(by omega) = (child, false) := by
      cases sub with
      | node r cs => rw [root_node] at hroot; subst hroot; simp [eulerTour_node]
    have hget : t.eulerTour[pre.length]'hlt = (child, false) := by
      have h1' : t.eulerTour = pre ++ (sub.eulerTour ++ suf) := by
        simpa [List.append_assoc] using h1
      have h3 : (pre ++ (sub.eulerTour ++ suf))[pre.length]'(by rw [← h1']; exact hlt) =
          (sub.eulerTour ++ suf)[0]'(by simp; omega) := by
        rw [List.getElem_append_right le_rfl]; simp
      have h4 : (sub.eulerTour ++ suf)[0]'(by simp; omega) = sub.eulerTour[0]'(by omega) :=
        List.getElem_append_left (by omega)
      have h5 : t.eulerTour[pre.length]'hlt =
          (pre ++ (sub.eulerTour ++ suf))[pre.length]'(by rw [← h1']; exact hlt) := by
        congr 1
      exact (h5.trans (h3.trans h4)).trans hsub_head
    have hget2 := getElem_entryIdx ht hch
    exact (List.Nodup.getElem_inj_iff hnd).mp (hget2.trans hget.symm)
  have hexit : exitIdx t child = pre.length + sub.eulerTour.length - 1 := by
    have hlt : pre.length + sub.eulerTour.length - 1 < t.eulerTour.length := by
      rw [h1]; simp; omega
    have hsub_last : sub.eulerTour[sub.eulerTour.length - 1]'(by omega) = (child, true) := by
      cases sub with
      | node r cs =>
        rw [root_node] at hroot; subst hroot
        simp only [eulerTour_node]
        rw [List.getElem_append_right (by simp)]
        simp
    have hget : t.eulerTour[pre.length + sub.eulerTour.length - 1]'hlt = (child, true) := by
      have h1' : t.eulerTour = pre ++ (sub.eulerTour ++ suf) := by
        simpa [List.append_assoc] using h1
      have h3 : (pre ++ (sub.eulerTour ++ suf))[pre.length + sub.eulerTour.length - 1]'(by
          rw [← h1']; exact hlt) =
          (sub.eulerTour ++ suf)[sub.eulerTour.length - 1]'(by simp; omega) := by
        rw [List.getElem_append_right (by omega)]
        congr 1; omega
      have h4 : (sub.eulerTour ++ suf)[sub.eulerTour.length - 1]'(by simp; omega) =
          sub.eulerTour[sub.eulerTour.length - 1]'(by omega) :=
        List.getElem_append_left (by omega)
      have h5 : t.eulerTour[pre.length + sub.eulerTour.length - 1]'hlt =
          (pre ++ (sub.eulerTour ++ suf))[pre.length + sub.eulerTour.length - 1]'(by
            rw [← h1']; exact hlt) := by
        congr 1
      exact (h5.trans (h3.trans h4)).trans hsub_last
    have hget2 := getElem_exitIdx ht hch
    exact (List.Nodup.getElem_inj_iff hnd).mp (hget2.trans hget.symm)
  have h1' : t.eulerTour = pre ++ (sub.eulerTour ++ suf) := by simpa [List.append_assoc] using h1
  rw [h2, hentry, h1', insertAt_append_left_eq]
  have hmid_eq : pre ++ (mid, false) :: (sub.eulerTour ++ suf) =
      (pre ++ (mid, false) :: sub.eulerTour) ++ suf := by
    simp [List.append_assoc]
  have hlen_mid : (pre ++ (mid, false) :: sub.eulerTour).length = exitIdx t child + 2 := by
    simp only [List.length_append, List.length_cons, hexit]; omega
  rw [hmid_eq, ← hlen_mid, insertAt_append_left_eq]
  simp [List.append_assoc]

omit [DecidableEq V] in
private theorem nodup_of_eulerTour_nodup (s : RTree V) (hs : s.eulerTour.Nodup) : s.Nodup := by
  match s with
  | .node r cs =>
    rw [nodup_iff, nodes_node, List.nodup_cons, List.nodup_flatMap]
    simp only [eulerTour_node, List.cons_append, List.nodup_cons, List.nodup_append] at hs
    refine ⟨?_, ?_, ?_⟩
    · intro hm
      obtain ⟨c, hc, hrc⟩ := List.mem_flatMap.mp hm
      exact hs.1 (List.mem_append_left _ (List.mem_flatMap.mpr
        ⟨c, hc, (mem_eulerTour_iff c r false).mpr hrc⟩))
    · intro c hc
      have : sizeOf c < sizeOf (RTree.node r cs) := by
        have := List.sizeOf_lt_of_mem hc
        simp only [node.sizeOf_spec]; omega
      exact nodup_iff.mp (nodup_of_eulerTour_nodup c ((List.nodup_flatMap.mp hs.2.1).1 c hc))
    · refine (List.nodup_flatMap.mp hs.2.1).2.imp fun {c₁ c₂} hdisj => ?_
      intro x hx₁ hx₂
      exact hdisj ((mem_eulerTour_iff c₁ x false).mpr hx₁)
        ((mem_eulerTour_iff c₂ x false).mpr hx₂)
termination_by sizeOf s

/-- Exact node, `Nodup`, and ancestry specification of `insertLeaf`. -/
theorem insertLeaf_spec {t : RTree V} {parent leaf : V} (ht : t.Nodup) (hpar : parent ∈ t.nodes)
    (hfresh : leaf ∉ t.nodes) :
    (t.insertLeaf parent leaf).Nodup ∧
    (∀ u, u ∈ (t.insertLeaf parent leaf).nodes ↔ u ∈ t.nodes ∨ u = leaf) ∧
    (∀ u v, (t.insertLeaf parent leaf).IsAncestor u v ↔
      t.IsAncestor u v ∨ (u = leaf ∧ v = leaf) ∨ (v = leaf ∧ t.IsAncestor u parent)) := by
  have het_nodup : (t.insertLeaf parent leaf).eulerTour.Nodup := by
    obtain ⟨pre, mid, suf, h1, h2⟩ := insertLeaf_eulerTour_split leaf ht hpar
    have hnd := eulerTour_nodup ht
    rw [h1] at hnd
    have hnot_f : (leaf, false) ∉ pre ++ (parent, false) :: mid ++ suf := by
      rw [← h1, mem_eulerTour_iff]; exact hfresh
    have hnot_t : (leaf, true) ∉ pre ++ (parent, false) :: mid ++ suf := by
      rw [← h1, mem_eulerTour_iff]; exact hfresh
    rw [h2]
    have hnd' : (pre ++ (parent, false) :: (mid ++ suf)).Nodup := by
      simpa [List.append_assoc] using hnd
    have hnd'' :
        ((leaf, false) :: (leaf, true) :: (pre ++ (parent, false) :: (mid ++ suf))).Nodup := by
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, ?_, hnd'⟩
      · intro hm
        rcases List.mem_cons.mp hm with h | h
        · cases h
        · exact hnot_f (by simpa [List.append_assoc] using h)
      · simpa [List.append_assoc] using hnot_t
    have hperm :
        (pre ++ (parent, false) :: (leaf, false) :: (leaf, true) :: mid ++ suf).Perm
        ((leaf, false) :: (leaf, true) :: (pre ++ (parent, false) :: (mid ++ suf))) := by
      have hA : pre ++ (parent, false) :: (leaf, false) :: (leaf, true) :: mid ++ suf =
          (pre ++ [(parent, false)]) ++ ((leaf, false) :: (leaf, true) :: (mid ++ suf)) := by
        simp [List.append_assoc]
      have hB : (leaf, false) :: (leaf, true) :: (pre ++ (parent, false) :: (mid ++ suf)) =
          ((leaf, false) :: (leaf, true) :: (pre ++ [(parent, false)])) ++ (mid ++ suf) := by
        simp [List.append_assoc]
      rw [hA, hB]
      have h1' : (pre ++ [(parent, false)]) ++ (leaf, false) :: (leaf, true) :: (mid ++ suf) =
          (pre ++ [(parent, false)]) ++ ([(leaf, false), (leaf, true)] ++ (mid ++ suf)) := rfl
      have h2' : (leaf, false) :: (leaf, true) :: (pre ++ [(parent, false)]) ++ (mid ++ suf) =
          ([(leaf, false), (leaf, true)] ++ (pre ++ [(parent, false)])) ++ (mid ++ suf) := by
        simp [List.append_assoc]
      rw [h1', h2', ← List.append_assoc]
      exact (List.perm_append_comm).append_right (mid ++ suf)
    exact hperm.nodup_iff.mpr hnd''
  have hnodes : ∀ u, u ∈ (t.insertLeaf parent leaf).nodes ↔ u ∈ t.nodes ∨ u = leaf := by
    intro u
    rw [← mem_eulerTour_iff _ u false, ← mem_eulerTour_iff t u false]
    obtain ⟨pre, mid, suf, h1, h2⟩ := insertLeaf_eulerTour_split leaf ht hpar
    rw [h1, h2]
    simp only [List.mem_append, List.mem_cons, Prod.mk.injEq, and_true, Bool.false_eq_true,
      and_false, false_or]
    tauto
  have hnd_tree : (t.insertLeaf parent leaf).Nodup := nodup_of_eulerTour_nodup _ het_nodup
  refine ⟨hnd_tree, hnodes, fun u v => ?_⟩
  by_cases hu : u ∈ (t.insertLeaf parent leaf).nodes
  · by_cases hv : v ∈ (t.insertLeaf parent leaf).nodes
    · rw [isAncestor_iff_euler_interval hnd_tree hu hv]
      obtain ⟨pre, mid, suf, h1, h2⟩ := insertLeaf_eulerTour_split leaf ht hpar
      have hentry_p : entryIdx t parent = pre.length := by
        have hlt : pre.length < t.eulerTour.length := by rw [h1]; simp
        have hget : t.eulerTour[pre.length]'hlt = (parent, false) := by
          have h1' : t.eulerTour = pre ++ ((parent, false) :: (mid ++ suf)) := by
            simpa [List.append_assoc] using h1
          simp [h1']
        exact (List.Nodup.getElem_inj_iff (eulerTour_nodup ht)).mp
          ((getElem_entryIdx ht hpar).trans hget.symm)
      let shift : ℕ → ℕ := fun i => if i ≤ pre.length then i else i + 2
      have hget_shift : ∀ i (hi : i < t.eulerTour.length),
          ∃ hi' : shift i < (t.insertLeaf parent leaf).eulerTour.length,
            (t.insertLeaf parent leaf).eulerTour[shift i]'hi' = t.eulerTour[i]'hi := by
        intro i hi
        have h1' : t.eulerTour = (pre ++ [(parent, false)]) ++ (mid ++ suf) := by
          simp [h1, List.append_assoc]
        have h2' : (t.insertLeaf parent leaf).eulerTour =
            (pre ++ [(parent, false)]) ++ ((leaf, false) :: (leaf, true) :: (mid ++ suf)) := by
          simp [h2, List.append_assoc]
        have hlen1 : t.eulerTour.length = pre.length + 1 + mid.length + suf.length := by
          rw [h1']; simp; omega
        have hlen2 : (t.insertLeaf parent leaf).eulerTour.length =
            pre.length + 1 + mid.length + suf.length + 2 := by
          rw [h2']; simp; omega
        by_cases hle : i ≤ pre.length
        · have hi' : shift i < (t.insertLeaf parent leaf).eulerTour.length := by
            dsimp only [shift]; simp only [hle, ↓reduceIte]; omega
          refine ⟨hi', ?_⟩
          have hsh : shift i = i := by dsimp only [shift]; simp [hle]
          have hA : (t.insertLeaf parent leaf).eulerTour[shift i]'hi' =
              (pre ++ [(parent, false)])[i]'(by simp; omega) := by
            have h0 : ((pre ++ [(parent, false)]) ++
                ((leaf, false) :: (leaf, true) :: (mid ++ suf)))[i]'(by
                rw [← h2', ← hsh]; exact hi') = (pre ++ [(parent, false)])[i]'(by simp; omega) :=
              List.getElem_append_left (by simp; omega)
            simpa [h2', hsh] using h0
          have hB : t.eulerTour[i]'hi = (pre ++ [(parent, false)])[i]'(by simp; omega) := by
            have h0 : ((pre ++ [(parent, false)]) ++ (mid ++ suf))[i]'(by rw [← h1']; exact hi) =
                (pre ++ [(parent, false)])[i]'(by simp; omega) :=
              List.getElem_append_left (by simp; omega)
            simpa [h1'] using h0
          exact hA.trans hB.symm
        · have hi' : shift i < (t.insertLeaf parent leaf).eulerTour.length := by
            dsimp only [shift]; simp only [hle, ↓reduceIte]; omega
          refine ⟨hi', ?_⟩
          have hsh : shift i = i + 2 := by dsimp only [shift]; simp [hle]
          have hA : (t.insertLeaf parent leaf).eulerTour[shift i]'hi' =
              (mid ++ suf)[i - (pre.length + 1)]'(by simp; omega) := by
            have h0 : ((pre ++ [(parent, false)]) ++
                ((leaf, false) :: (leaf, true) :: (mid ++ suf)))[i + 2]'(by
                rw [← h2', ← hsh]; exact hi') =
                ((leaf, false) :: (leaf, true) :: (mid ++ suf))[i + 2 - (pre.length + 1)]'(by
                  simp; omega) := by
              rw [List.getElem_append_right (by simp; omega)]; simp
            have h0' : ((leaf, false) :: (leaf, true) :: (mid ++ suf))[i + 2 - (pre.length + 1)]'(by
                simp; omega) = (mid ++ suf)[i - (pre.length + 1)]'(by simp; omega) := by
              have heq : i + 2 - (pre.length + 1) = (i - (pre.length + 1)) + 2 := by omega
              simp [heq]
            have h0'' : (t.insertLeaf parent leaf).eulerTour[shift i]'hi' =
                ((pre ++ [(parent, false)]) ++
                  ((leaf, false) :: (leaf, true) :: (mid ++ suf)))[i + 2]'(by
                  rw [← h2', ← hsh]; exact hi') := by
              congr 1
            exact (h0''.trans h0).trans h0'
          have hB : t.eulerTour[i]'hi = (mid ++ suf)[i - (pre.length + 1)]'(by simp; omega) := by
            have h0 : ((pre ++ [(parent, false)]) ++ (mid ++ suf))[i]'(by rw [← h1']; exact hi) =
                (mid ++ suf)[i - (pre.length + 1)]'(by simp; omega) := by
              rw [List.getElem_append_right (by simp; omega)]; simp
            simpa [h1'] using h0
          exact hA.trans hB.symm
      have hentry_old : ∀ x, x ∈ t.nodes →
          entryIdx (t.insertLeaf parent leaf) x = shift (entryIdx t x) := by
        intro x hx
        have hlt := (entryIdx_lt_exitIdx ht hx).1.trans (entryIdx_lt_exitIdx ht hx).2
        obtain ⟨hi', hget⟩ := hget_shift (entryIdx t x) hlt
        rw [getElem_entryIdx ht hx] at hget
        exact (List.Nodup.getElem_inj_iff (eulerTour_nodup hnd_tree)).mp
          ((getElem_entryIdx hnd_tree ((hnodes x).mpr (Or.inl hx))).trans hget.symm)
      have hexit_old : ∀ x, x ∈ t.nodes →
          exitIdx (t.insertLeaf parent leaf) x = shift (exitIdx t x) := by
        intro x hx
        have hlt := (entryIdx_lt_exitIdx ht hx).2
        obtain ⟨hi', hget⟩ := hget_shift (exitIdx t x) hlt
        rw [getElem_exitIdx ht hx] at hget
        exact (List.Nodup.getElem_inj_iff (eulerTour_nodup hnd_tree)).mp
          ((getElem_exitIdx hnd_tree ((hnodes x).mpr (Or.inl hx))).trans hget.symm)
      have hentry_leaf : entryIdx (t.insertLeaf parent leaf) leaf = pre.length + 1 := by
        have hlt : pre.length + 1 < (t.insertLeaf parent leaf).eulerTour.length := by rw [h2]; simp
        have hget : (t.insertLeaf parent leaf).eulerTour[pre.length + 1]'hlt = (leaf, false) := by
          have h2' : (t.insertLeaf parent leaf).eulerTour =
              (pre ++ [(parent, false)]) ++ ((leaf, false) :: (leaf, true) :: (mid ++ suf)) := by
            simp [h2, List.append_assoc]
          have h0 : ((pre ++ [(parent, false)]) ++
              ((leaf, false) :: (leaf, true) :: (mid ++ suf)))[pre.length + 1]'(by
              rw [← h2']; exact hlt) = (leaf, false) := by
            rw [List.getElem_append_right (by simp)]; simp
          simp [h2']
        exact (List.Nodup.getElem_inj_iff (eulerTour_nodup hnd_tree)).mp
          ((getElem_entryIdx hnd_tree ((hnodes leaf).mpr (Or.inr rfl))).trans hget.symm)
      have hexit_leaf : exitIdx (t.insertLeaf parent leaf) leaf = pre.length + 2 := by
        have hlt : pre.length + 2 < (t.insertLeaf parent leaf).eulerTour.length := by rw [h2]; simp
        have hget : (t.insertLeaf parent leaf).eulerTour[pre.length + 2]'hlt = (leaf, true) := by
          have h2' : (t.insertLeaf parent leaf).eulerTour =
              (pre ++ [(parent, false)]) ++ ((leaf, false) :: (leaf, true) :: (mid ++ suf)) := by
            simp [h2, List.append_assoc]
          simp [h2']
        exact (List.Nodup.getElem_inj_iff (eulerTour_nodup hnd_tree)).mp
          ((getElem_exitIdx hnd_tree ((hnodes leaf).mpr (Or.inr rfl))).trans hget.symm)
      rcases (hnodes u).mp hu with hu_old | hu_eq
      · rcases (hnodes v).mp hv with hv_old | hv_eq
        · have hv_ne : v ≠ leaf := fun h => hfresh (h ▸ hv_old)
          rw [hentry_old u hu_old, hexit_old u hu_old, hentry_old v hv_old, hexit_old v hv_old,
            isAncestor_iff_euler_interval ht hu_old hv_old]
          have hsh_le : ∀ a b, shift a ≤ shift b ↔ a ≤ b := by
            intro a b; dsimp only [shift]; split_ifs <;> omega
          simp only [hsh_le, hv_ne, and_false, false_and, or_false]
        · have hu_ne : u ≠ leaf := fun h => hfresh (h ▸ hu_old)
          have hnot_old : ¬ t.IsAncestor u leaf := fun h => hfresh h.mem_right
          subst hv_eq
          rw [hentry_old u hu_old, hexit_old u hu_old, hentry_leaf, hexit_leaf,
            isAncestor_iff_euler_interval ht hu_old hpar, hentry_p]
          have hp_lt := (entryIdx_lt_exitIdx ht hpar).1
          simp only [hnot_old, hu_ne, false_and, false_or, true_and]
          dsimp only [shift]
          have hu_lt := (entryIdx_lt_exitIdx ht hu_old).1
          constructor
          · rintro ⟨h1', h2'⟩
            have hle1 : entryIdx t u ≤ pre.length := by split_ifs at h1' <;> omega
            have hge2 : pre.length < exitIdx t u := by split_ifs at h2' <;> omega
            have hanc := (isAncestor_getElem_eulerTour_iff ht hu_old
              (i := pre.length) (by
                rw [← hentry_p]; exact hp_lt.trans (entryIdx_lt_exitIdx ht hpar).2)).mpr
              ⟨hle1, by omega⟩
            have hget_p : (t.eulerTour[pre.length]'(by
                rw [← hentry_p]; exact hp_lt.trans (entryIdx_lt_exitIdx ht hpar).2)).1 =
                parent := by
              simpa [hentry_p] using congrArg Prod.fst (getElem_entryIdx ht hpar)
            rw [hget_p] at hanc
            simpa [hentry_p] using (isAncestor_iff_euler_interval ht hu_old hpar).mp hanc
          · rintro ⟨h1', h2'⟩
            have h2'' : ¬ exitIdx t u ≤ pre.length := by omega
            simp only [h1', h2'', ↓reduceIte]
            omega
      · rcases (hnodes v).mp hv with hv_old | hv_eq
        · have hv_ne : v ≠ leaf := fun h => hfresh (h ▸ hv_old)
          have hnot_old : ¬ t.IsAncestor leaf v := fun h => hfresh h.mem_left
          subst hu_eq
          rw [hentry_leaf, hexit_leaf, hentry_old v hv_old, hexit_old v hv_old]
          simp only [hnot_old, hv_ne, and_false, false_and, or_false, iff_false]
          dsimp only [shift]
          have hv_lt := (entryIdx_lt_exitIdx ht hv_old).1
          split_ifs <;> omega
        · subst hu_eq; subst hv_eq
          rw [hentry_leaf, hexit_leaf]
          simp
    · have hnot_new : ¬ (t.insertLeaf parent leaf).IsAncestor u v := fun h => hv h.mem_right
      have hnot_old : ¬ t.IsAncestor u v := fun h => hv ((hnodes v).mpr (Or.inl h.mem_right))
      have hv_ne : v ≠ leaf := fun h => hv ((hnodes v).mpr (Or.inr h))
      simp [hnot_new, hnot_old, hv_ne]
  · have hnot_new : ¬ (t.insertLeaf parent leaf).IsAncestor u v := fun h => hu h.mem_left
    have hnot_old : ¬ t.IsAncestor u v := fun h => hu ((hnodes u).mpr (Or.inl h.mem_left))
    have hu_ne : u ≠ leaf := fun h => hu ((hnodes u).mpr (Or.inr h))
    have hnot_p : ¬ t.IsAncestor u parent := fun h => hu ((hnodes u).mpr (Or.inl h.mem_left))
    simp [hnot_new, hnot_old, hu_ne, hnot_p]

/-- Exact node, `Nodup`, and ancestry specification of `splitEdge`. -/
theorem splitEdge_spec {t : RTree V} {child mid : V} (ht : t.Nodup) (hch : child ∈ t.nodes)
    (hfresh : mid ∉ t.nodes) :
    (t.splitEdge child mid).Nodup ∧
    (∀ u, u ∈ (t.splitEdge child mid).nodes ↔ u ∈ t.nodes ∨ u = mid) ∧
    (∀ u v, (t.splitEdge child mid).IsAncestor u v ↔
      t.IsAncestor u v ∨
      (u = mid ∧ v = mid) ∨
      (u = mid ∧ t.IsAncestor child v) ∨
      (v = mid ∧ t.IsAncestor u child ∧ u ≠ child)) := by
  obtain ⟨sub, pre, suf, hsub, hroot, h1, h2⟩ := splitEdge_eulerTour_split mid ht hch
  have hnd_et : (t.splitEdge child mid).eulerTour.Nodup := by
    have hnd := eulerTour_nodup ht
    rw [h1] at hnd
    have hnot_f : (mid, false) ∉ pre ++ sub.eulerTour ++ suf := by
      rw [← h1, mem_eulerTour_iff]; exact hfresh
    have hnot_t : (mid, true) ∉ pre ++ sub.eulerTour ++ suf := by
      rw [← h1, mem_eulerTour_iff]; exact hfresh
    rw [h2]
    have hnd'' : ((mid, false) :: (mid, true) :: (pre ++ sub.eulerTour ++ suf)).Nodup := by
      rw [List.nodup_cons, List.nodup_cons]
      refine ⟨?_, hnot_t, hnd⟩
      intro hm
      rcases List.mem_cons.mp hm with h | h
      · cases h
      · exact hnot_f h
    have hperm :
        (pre ++ (mid, false) :: sub.eulerTour ++ [(mid, true)] ++ suf).Perm
        ((mid, false) :: (mid, true) :: (pre ++ sub.eulerTour ++ suf)) := by
      have hA : pre ++ (mid, false) :: sub.eulerTour ++ [(mid, true)] ++ suf =
          pre ++ ([(mid, false)] ++ sub.eulerTour ++ [(mid, true)]) ++ suf := by
        simp [List.append_assoc]
      have hB : (mid, false) :: (mid, true) :: (pre ++ sub.eulerTour ++ suf) =
          [(mid, false), (mid, true)] ++ (pre ++ sub.eulerTour ++ suf) := rfl
      rw [hA, hB]
      have h1' : ([(mid, false)] ++ sub.eulerTour ++ [(mid, true)]).Perm
          ([(mid, false), (mid, true)] ++ sub.eulerTour) := by
        rw [List.append_assoc]
        have : (sub.eulerTour ++ [(mid, true)]).Perm ([(mid, true)] ++ sub.eulerTour) :=
          List.perm_append_comm
        have hstep := this.append_left [(mid, false)]
        exact hstep
      have h2' : (pre ++ ([(mid, false)] ++ sub.eulerTour ++ [(mid, true)]) ++ suf).Perm
          (pre ++ ([(mid, false), (mid, true)] ++ sub.eulerTour) ++ suf) :=
        (h1'.append_left pre).append_right suf
      have h3' : (pre ++ ([(mid, false), (mid, true)] ++ sub.eulerTour) ++ suf).Perm
          ([(mid, false), (mid, true)] ++ (pre ++ sub.eulerTour ++ suf)) := by
        have hL : pre ++ ([(mid, false), (mid, true)] ++ sub.eulerTour) ++ suf =
            (pre ++ [(mid, false), (mid, true)]) ++ (sub.eulerTour ++ suf) := by
          simp [List.append_assoc]
        have hR : [(mid, false), (mid, true)] ++ (pre ++ sub.eulerTour ++ suf) =
            ([(mid, false), (mid, true)] ++ pre) ++ (sub.eulerTour ++ suf) := by
          simp [List.append_assoc]
        rw [hL, hR]
        exact List.perm_append_comm.append_right (sub.eulerTour ++ suf)
      exact h2'.trans h3'
    exact hperm.nodup_iff.mpr hnd''
  have hnodes : ∀ u, u ∈ (t.splitEdge child mid).nodes ↔ u ∈ t.nodes ∨ u = mid := by
    intro u
    rw [← mem_eulerTour_iff _ u false, ← mem_eulerTour_iff t u false, h1, h2]
    simp only [List.mem_append, List.mem_cons, Prod.mk.injEq, and_true,
      Bool.false_eq_true, and_false, false_or]
    tauto
  have hnd_tree : (t.splitEdge child mid).Nodup := nodup_of_eulerTour_nodup _ hnd_et
  refine ⟨hnd_tree, hnodes, fun u v => ?_⟩
  by_cases hu : u ∈ (t.splitEdge child mid).nodes
  · by_cases hv : v ∈ (t.splitEdge child mid).nodes
    · rw [isAncestor_iff_euler_interval hnd_tree hu hv]
      have hsub_len : 2 ≤ sub.eulerTour.length := by
        cases sub with
        | node r cs => simp [eulerTour_node]
      have hsub_spec := hsub.euler_interval_spec ht
      rw [hroot] at hsub_spec
      have hentry_c : entryIdx t child = pre.length := by
        have hlt : pre.length < t.eulerTour.length := by rw [h1]; simp; omega
        have hsub_head : sub.eulerTour[0]'(by omega) = (child, false) := by
          cases sub with
          | node r cs => rw [root_node] at hroot; subst hroot; simp [eulerTour_node]
        have hget : t.eulerTour[pre.length]'hlt = (child, false) := by
          have h1' : t.eulerTour = pre ++ (sub.eulerTour ++ suf) := by
            simpa [List.append_assoc] using h1
          have h3 : (pre ++ (sub.eulerTour ++ suf))[pre.length]'(by rw [← h1']; exact hlt) =
              (sub.eulerTour ++ suf)[0]'(by simp; omega) := by
            rw [List.getElem_append_right le_rfl]; simp
          have h4 : (sub.eulerTour ++ suf)[0]'(by simp; omega) = sub.eulerTour[0]'(by omega) :=
            List.getElem_append_left (by omega)
          have h5 : t.eulerTour[pre.length]'hlt =
              (pre ++ (sub.eulerTour ++ suf))[pre.length]'(by rw [← h1']; exact hlt) := by congr 1
          exact (h5.trans (h3.trans h4)).trans hsub_head
        exact (List.Nodup.getElem_inj_iff (eulerTour_nodup ht)).mp
          ((getElem_entryIdx ht hch).trans hget.symm)
      have hexit_c : exitIdx t child = pre.length + sub.eulerTour.length - 1 := by
        have hlt : pre.length + sub.eulerTour.length - 1 < t.eulerTour.length := by
          rw [h1]; simp; omega
        have hsub_last : sub.eulerTour[sub.eulerTour.length - 1]'(by omega) = (child, true) := by
          cases sub with
          | node r cs =>
            rw [root_node] at hroot; subst hroot
            simp only [eulerTour_node]; rw [List.getElem_append_right (by simp)]; simp
        have hget : t.eulerTour[pre.length + sub.eulerTour.length - 1]'hlt = (child, true) := by
          have h1' : t.eulerTour = pre ++ (sub.eulerTour ++ suf) := by
            simpa [List.append_assoc] using h1
          have h3 : (pre ++ (sub.eulerTour ++ suf))[pre.length + sub.eulerTour.length - 1]'(by
              rw [← h1']; exact hlt) =
              (sub.eulerTour ++ suf)[sub.eulerTour.length - 1]'(by simp; omega) := by
            rw [List.getElem_append_right (by omega)]
            congr 1; omega
          have h4 : (sub.eulerTour ++ suf)[sub.eulerTour.length - 1]'(by simp; omega) =
              sub.eulerTour[sub.eulerTour.length - 1]'(by omega) :=
            List.getElem_append_left (by omega)
          have h5 : t.eulerTour[pre.length + sub.eulerTour.length - 1]'hlt =
              (pre ++ (sub.eulerTour ++ suf))[pre.length + sub.eulerTour.length - 1]'(by
                rw [← h1']; exact hlt) := by congr 1
          exact (h5.trans (h3.trans h4)).trans hsub_last
        exact (List.Nodup.getElem_inj_iff (eulerTour_nodup ht)).mp
          ((getElem_exitIdx ht hch).trans hget.symm)
      let shift : ℕ → ℕ := fun i =>
        if i < pre.length then i
        else if i < pre.length + sub.eulerTour.length then i + 1
        else i + 2
      have hget_shift : ∀ i (hi : i < t.eulerTour.length),
          ∃ hi' : shift i < (t.splitEdge child mid).eulerTour.length,
            (t.splitEdge child mid).eulerTour[shift i]'hi' = t.eulerTour[i]'hi := by
        intro i hi
        have hlen1 : t.eulerTour.length = pre.length + sub.eulerTour.length + suf.length := by
          rw [h1]; simp; omega
        have hlen2 : (t.splitEdge child mid).eulerTour.length =
            pre.length + sub.eulerTour.length + suf.length + 2 := by
          rw [h2]; simp; omega
        by_cases hlt1 : i < pre.length
        · have hi' : shift i < (t.splitEdge child mid).eulerTour.length := by
            dsimp only [shift]; simp only [hlt1, ↓reduceIte]; omega
          refine ⟨hi', ?_⟩
          have hsh : shift i = i := by dsimp only [shift]; simp [hlt1]
          have h1' : t.eulerTour = pre ++ (sub.eulerTour ++ suf) := by
            simpa [List.append_assoc] using h1
          have h2' : (t.splitEdge child mid).eulerTour =
              pre ++ ((mid, false) :: sub.eulerTour ++ [(mid, true)] ++ suf) := by
            simpa [List.append_assoc] using h2
          have hA : (t.splitEdge child mid).eulerTour[shift i]'hi' = pre[i]'hlt1 := by
            have h0 : (pre ++ ((mid, false) :: sub.eulerTour ++ [(mid, true)] ++ suf))[i]'(by
                rw [← h2', ← hsh]; exact hi') = pre[i]'hlt1 := List.getElem_append_left hlt1
            simpa [h2', hsh] using h0
          have hB : t.eulerTour[i]'hi = pre[i]'hlt1 := by
            have h0 : (pre ++ (sub.eulerTour ++ suf))[i]'(by rw [← h1']; exact hi) = pre[i]'hlt1 :=
              List.getElem_append_left hlt1
            simpa [h1'] using h0
          exact hA.trans hB.symm
        · by_cases hlt2 : i < pre.length + sub.eulerTour.length
          · have hi' : shift i < (t.splitEdge child mid).eulerTour.length := by
              dsimp only [shift]; simp only [hlt1, hlt2, ↓reduceIte]; omega
            refine ⟨hi', ?_⟩
            have hsh : shift i = i + 1 := by dsimp only [shift]; simp [hlt1, hlt2]
            have h1' : t.eulerTour = pre ++ (sub.eulerTour ++ suf) := by
              simpa [List.append_assoc] using h1
            have h2' : (t.splitEdge child mid).eulerTour =
                (pre ++ [(mid, false)]) ++ (sub.eulerTour ++ ((mid, true) :: suf)) := by
              simp [h2, List.append_assoc]
            have hA : (t.splitEdge child mid).eulerTour[shift i]'hi' =
                sub.eulerTour[i - pre.length]'(by omega) := by
              have h0 : ((pre ++ [(mid, false)]) ++
                  (sub.eulerTour ++ ((mid, true) :: suf)))[i + 1]'(by
                  rw [← h2', ← hsh]; exact hi') =
                  (sub.eulerTour ++ ((mid, true) :: suf))[i - pre.length]'(by simp; omega) := by
                rw [List.getElem_append_right (by simp; omega)]
                congr 1; simp only [List.length_append, List.length_singleton]; omega
              have h0' : (sub.eulerTour ++ ((mid, true) :: suf))[i - pre.length]'(by simp; omega) =
                  sub.eulerTour[i - pre.length]'(by omega) :=
                List.getElem_append_left (by omega)
              have h5 : (t.splitEdge child mid).eulerTour[shift i]'hi' =
                  ((pre ++ [(mid, false)]) ++ (sub.eulerTour ++ ((mid, true) :: suf)))[i + 1]'(by
                    rw [← h2', ← hsh]; exact hi') := by congr 1
              exact (h5.trans h0).trans h0'
            have hB : t.eulerTour[i]'hi = sub.eulerTour[i - pre.length]'(by omega) := by
              have h0 : (pre ++ (sub.eulerTour ++ suf))[i]'(by rw [← h1']; exact hi) =
                  sub.eulerTour[i - pre.length]'(by omega) := by
                rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
              simpa [h1'] using h0
            exact hA.trans hB.symm
          · have hi' : shift i < (t.splitEdge child mid).eulerTour.length := by
              dsimp only [shift]; simp only [hlt1, hlt2, ↓reduceIte]; omega
            refine ⟨hi', ?_⟩
            have hsh : shift i = i + 2 := by dsimp only [shift]; simp [hlt1, hlt2]
            have h2' : (t.splitEdge child mid).eulerTour =
                (pre ++ (mid, false) :: sub.eulerTour ++ [(mid, true)]) ++ suf := h2
            have hA : (t.splitEdge child mid).eulerTour[shift i]'hi' =
                suf[i - (pre.length + sub.eulerTour.length)]'(by omega) := by
              have h0 : ((pre ++ (mid, false) :: sub.eulerTour ++ [(mid, true)]) ++ suf)[i + 2]'(by
                  rw [← h2', ← hsh]; exact hi') =
                  suf[i - (pre.length + sub.eulerTour.length)]'(by omega) := by
                rw [List.getElem_append_right (by simp; omega)]
                congr 1; simp; omega
              have h5 : (t.splitEdge child mid).eulerTour[shift i]'hi' =
                  ((pre ++ (mid, false) :: sub.eulerTour ++ [(mid, true)]) ++ suf)[i + 2]'(by
                    rw [← h2', ← hsh]; exact hi') := by congr 1
              exact h5.trans h0
            have hB : t.eulerTour[i]'hi =
                suf[i - (pre.length + sub.eulerTour.length)]'(by omega) := by
              have h0 : ((pre ++ sub.eulerTour) ++ suf)[i]'(by rw [← h1]; exact hi) =
                  suf[i - (pre.length + sub.eulerTour.length)]'(by omega) := by
                rw [List.getElem_append_right (by simp; omega)]
                congr 1; simp
              simpa [h1] using h0
            exact hA.trans hB.symm
      have hentry_old : ∀ x, x ∈ t.nodes →
          entryIdx (t.splitEdge child mid) x = shift (entryIdx t x) := by
        intro x hx
        have hlt := (entryIdx_lt_exitIdx ht hx).1.trans (entryIdx_lt_exitIdx ht hx).2
        obtain ⟨hi', hget⟩ := hget_shift (entryIdx t x) hlt
        rw [getElem_entryIdx ht hx] at hget
        exact (List.Nodup.getElem_inj_iff (eulerTour_nodup hnd_tree)).mp
          ((getElem_entryIdx hnd_tree ((hnodes x).mpr (Or.inl hx))).trans hget.symm)
      have hexit_old : ∀ x, x ∈ t.nodes →
          exitIdx (t.splitEdge child mid) x = shift (exitIdx t x) := by
        intro x hx
        have hlt := (entryIdx_lt_exitIdx ht hx).2
        obtain ⟨hi', hget⟩ := hget_shift (exitIdx t x) hlt
        rw [getElem_exitIdx ht hx] at hget
        exact (List.Nodup.getElem_inj_iff (eulerTour_nodup hnd_tree)).mp
          ((getElem_exitIdx hnd_tree ((hnodes x).mpr (Or.inl hx))).trans hget.symm)
      have hentry_mid : entryIdx (t.splitEdge child mid) mid = pre.length := by
        have hlt : pre.length < (t.splitEdge child mid).eulerTour.length := by rw [h2]; simp
        have hget : (t.splitEdge child mid).eulerTour[pre.length]'hlt = (mid, false) := by
          have h2' : (t.splitEdge child mid).eulerTour =
              pre ++ ((mid, false) :: (sub.eulerTour ++ (mid, true) :: suf)) := by
            simp [h2, List.append_assoc]
          simp [h2']
        exact (List.Nodup.getElem_inj_iff (eulerTour_nodup hnd_tree)).mp
          ((getElem_entryIdx hnd_tree ((hnodes mid).mpr (Or.inr rfl))).trans hget.symm)
      have hexit_mid :
          exitIdx (t.splitEdge child mid) mid = pre.length + sub.eulerTour.length + 1 := by
        have hlt : pre.length + sub.eulerTour.length + 1 <
            (t.splitEdge child mid).eulerTour.length := by rw [h2]; simp; omega
        have hget : (t.splitEdge child mid).eulerTour[pre.length + sub.eulerTour.length + 1]'hlt =
            (mid, true) := by
          have h2' : (t.splitEdge child mid).eulerTour =
              (pre ++ (mid, false) :: sub.eulerTour) ++ ((mid, true) :: suf) := by
            simp [h2, List.append_assoc]
          have h0 : ((pre ++ (mid, false) :: sub.eulerTour) ++ ((mid, true) :: suf))[pre.length +
              sub.eulerTour.length + 1]'(by rw [← h2']; exact hlt) =
              ((mid, true) :: suf)[0]'(by simp) := by
            rw [List.getElem_append_right (by simp; omega)]
            congr 1; simp; omega
          have h5 : (t.splitEdge child mid).eulerTour[pre.length + sub.eulerTour.length + 1]'hlt =
              ((pre ++ (mid, false) :: sub.eulerTour) ++ ((mid, true) :: suf))[pre.length +
                sub.eulerTour.length + 1]'(by rw [← h2']; exact hlt) := by congr 1
          exact (h5.trans h0).trans rfl
        exact (List.Nodup.getElem_inj_iff (eulerTour_nodup hnd_tree)).mp
          ((getElem_exitIdx hnd_tree ((hnodes mid).mpr (Or.inr rfl))).trans hget.symm)
      have hsh_le : ∀ a b, shift a ≤ shift b ↔ a ≤ b := by
        intro a b; dsimp only [shift]; split_ifs <;> omega
      rcases (hnodes u).mp hu with hu_old | hu_eq
      · rcases (hnodes v).mp hv with hv_old | hv_eq
        · have hu_ne : u ≠ mid := fun h => hfresh (h ▸ hu_old)
          have hv_ne : v ≠ mid := fun h => hfresh (h ▸ hv_old)
          rw [hentry_old u hu_old, hexit_old u hu_old, hentry_old v hv_old, hexit_old v hv_old,
            isAncestor_iff_euler_interval ht hu_old hv_old]
          simp only [hsh_le, hu_ne, hv_ne, false_and, or_false]
        · have hu_ne : u ≠ mid := fun h => hfresh (h ▸ hu_old)
          have hnot_old : ¬ t.IsAncestor u mid := fun h => hfresh h.mem_right
          subst hv_eq
          rw [hentry_old u hu_old, hexit_old u hu_old, hentry_mid, hexit_mid,
            isAncestor_iff_euler_interval ht hu_old hch, hentry_c, hexit_c]
          simp only [hnot_old, hu_ne, false_and, false_or, true_and]
          dsimp only [shift]
          constructor
          · rintro ⟨h1', h2'⟩
            have hlt1 : entryIdx t u < pre.length := by split_ifs at h1' <;> omega
            have hge2 : pre.length + sub.eulerTour.length ≤ exitIdx t u := by
              split_ifs at h2' <;> omega
            refine ⟨⟨by omega, by omega⟩, fun heq => ?_⟩
            subst heq; omega
          · rintro ⟨⟨h1', h2'⟩, hne_uc⟩
            have hlt1 : entryIdx t u < pre.length := by
              rcases Nat.lt_or_eq_of_le h1' with h | h
              · exact h
              · exfalso
                have hga := getElem_entryIdx ht hu_old
                have hgc := getElem_entryIdx ht hch
                have h3 : (u, false) = (child, false) := by
                  rw [← hga, ← hgc]; congr 1; omega
                exact hne_uc (Prod.mk.inj h3).1
            have hge2 : ¬ exitIdx t u < pre.length + sub.eulerTour.length := by
              intro hlt_e
              have heq_e : exitIdx t u = pre.length + sub.eulerTour.length - 1 := by omega
              have hga := getElem_exitIdx ht hu_old
              have hgc := getElem_exitIdx ht hch
              have h3 : (u, true) = (child, true) := by
                rw [← hga, ← hgc]; congr 1; omega
              exact hne_uc (Prod.mk.inj h3).1
            have hge2' : ¬ exitIdx t u < pre.length := by omega
            simp only [hlt1, hge2', hge2, ↓reduceIte]
            omega
      · rcases (hnodes v).mp hv with hv_old | hv_eq
        · have hv_ne : v ≠ mid := fun h => hfresh (h ▸ hv_old)
          have hnot_old : ¬ t.IsAncestor mid v := fun h => hfresh h.mem_left
          subst hu_eq
          rw [hentry_mid, hexit_mid, hentry_old v hv_old, hexit_old v hv_old,
            isAncestor_iff_euler_interval ht hch hv_old, hentry_c, hexit_c]
          simp only [hnot_old, hv_ne, and_false, false_and, false_or, or_false, true_and]
          dsimp only [shift]
          have hv_lt := (entryIdx_lt_exitIdx ht hv_old).1
          split_ifs <;> omega
        · subst hu_eq; subst hv_eq
          rw [hentry_mid, hexit_mid]
          simp
    · have hnot_new : ¬ (t.splitEdge child mid).IsAncestor u v := fun h => hv h.mem_right
      have hnot_old : ¬ t.IsAncestor u v := fun h => hv ((hnodes v).mpr (Or.inl h.mem_right))
      have hv_ne : v ≠ mid := fun h => hv ((hnodes v).mpr (Or.inr h))
      have hnot_cv : ¬ t.IsAncestor child v := fun h => hv ((hnodes v).mpr (Or.inl h.mem_right))
      simp [hnot_new, hnot_old, hv_ne, hnot_cv]
  · have hnot_new : ¬ (t.splitEdge child mid).IsAncestor u v := fun h => hu h.mem_left
    have hnot_old : ¬ t.IsAncestor u v := fun h => hu ((hnodes u).mpr (Or.inl h.mem_left))
    have hu_ne : u ≠ mid := fun h => hu ((hnodes u).mpr (Or.inr h))
    have hnot_uc : ¬ t.IsAncestor u child := fun h => hu ((hnodes u).mpr (Or.inl h.mem_left))
    simp [hnot_new, hnot_old, hu_ne, hnot_uc]

end RTree

/-! ## Child-order-independent suffix tree representation invariant `IsSuffixTreeRTree` -/

/-- A concrete rooted tree `t : RTree (List α)` faithfully represents the compacted suffix tree
`ST(w)` iff it is duplicate-free, rooted at `[]`, has node set `IsSTNode w`, and has ancestry
equal to prefix order on `IsSTNode w` (regardless of child ordering). -/
structure IsSuffixTreeRTree {α : Type u} (w : List α) (t : RTree (List α)) : Prop where
  /-- Distinct node labels. -/
  nodup : t.Nodup
  /-- Root labeled `[]`. -/
  root_eq : t.root = []
  /-- Node set equals `IsSTNode w`. -/
  mem_nodes_iff : ∀ u, u ∈ t.nodes ↔ IsSTNode w u
  /-- Ancestry equals prefix order on `IsSTNode w`. -/
  isAncestor_iff : ∀ u v, t.IsAncestor u v ↔ IsSTNode w u ∧ IsSTNode w v ∧ u <+: v

section SuffixTreeRep

variable {α : Type u} [DecidableEq α]

omit [DecidableEq α] in
private theorem prefix_eq_of_len {a b : List α} (h : a <+: b) (hl : a.length = b.length) :
    a = b := by
  obtain ⟨r, rfl⟩ := h
  rw [List.length_append] at hl
  have hr : r = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp [hr]

omit [DecidableEq α] in
private theorem prefix_antisymm' {a b : List α} (h1 : a <+: b) (h2 : b <+: a) : a = b :=
  prefix_eq_of_len h1 (le_antisymm h1.length_le h2.length_le)

/-- `RTree.suffixTreeRTree w` satisfies `IsSuffixTreeRTree w` for every sentinel-terminated `w`. -/
theorem isSuffixTreeRTree_suffixTreeRTree {w : List α} {sent : α}
    (hw : HasUniqueSentinel w sent) : IsSuffixTreeRTree w (RTree.suffixTreeRTree w) where
  nodup := RTree.suffixTreeRTree_nodup hw
  root_eq := by
    have h0 : [] ∈ (RTree.suffixTreeRTree w).nodes :=
      (RTree.mem_suffixTreeRTree_nodes_iff hw).mpr (isSTNode_nil w)
    have h1 := RTree.isAncestor_root h0
    have h2 := ((RTree.suffixTreeRTree_isAncestor_iff hw).mp h1).2.2
    exact List.prefix_nil.mp h2
  mem_nodes_iff _ := RTree.mem_suffixTreeRTree_nodes_iff hw
  isAncestor_iff _ _ := RTree.suffixTreeRTree_isAncestor_iff hw

/-- Lemma 2 on any tree `t` satisfying `IsSuffixTreeRTree w t`: hard-link Euler tour queries
recover the exact lowest `x`-link ancestor `a` of leaf `w`. -/
theorem IsSuffixTreeRTree.lowestWLinkAncestor_eq_euler {w a : List α} {t : RTree (List α)}
    {sent x : α} (hw : HasUniqueSentinel w sent) (ht : IsSuffixTreeRTree w t) :
    IsLowestWLinkAncestor w x a ↔
      let exp := fun u c => by classical exact decide (HasHardWLink w u c)
      RTree.lowestAncOpt t w (RTree.eulerPred t exp w x) (RTree.eulerSucc t exp w x) = some a := by
  classical
  let exp : List α → α → Bool := fun u c => decide (HasHardWLink w u c)
  have hcol_iff : ∀ u, RTree.IsColored t (fun v c => exp v c = true) u x ↔ HasWLink w u x := by
    intro u
    rw [RTree.isColored_iff]
    constructor
    · rintro ⟨d, hud, hd⟩
      obtain ⟨hu, _, hud_p⟩ := (ht.isAncestor_iff u d).mp hud
      exact lem_SREreversed_ii (of_decide_eq_true hd).hasWLink hu hud_p
    · intro hwx
      have hu := (hasWLink_iff.mp hwx).1
      by_cases hh : IsSTNode w (x :: u)
      · exact ⟨u, (ht.isAncestor_iff u u).mpr ⟨hu, hu, List.prefix_refl u⟩,
          decide_eq_true (hasHardWLink_iff.mpr ⟨hu, hh⟩)⟩
      · obtain ⟨v, hv, huv, _, hv_hard⟩ :=
          lem_SREreversed_iii hw (hasSoftWLink_iff.mpr ⟨hwx, hh⟩)
        exact ⟨v, (ht.isAncestor_iff u v).mpr ⟨hu, hv, huv⟩, decide_eq_true hv_hard⟩
  have hw_node : IsSTNode w w := isSTNode_of_suffix hw.ne_nil (List.suffix_refl w)
  have hw_mem : w ∈ t.nodes := (ht.mem_nodes_iff w).mpr hw_node
  have hnot_w : ¬ RTree.IsColored t (fun v c => exp v c = true) w x := by
    rw [hcol_iff]; intro hwx; exact ((lem_SREreversed_i hw hw_node).mp ⟨x, hwx⟩) rfl
  rw [← RTree.lem_KN ht.nodup exp hw_mem hnot_w, RTree.isLowestColoredAncestor_iff,
    isLowestWLinkAncestor_iff]
  simp only [ht.isAncestor_iff, hcol_iff, hw_node, true_and]
  constructor
  · rintro ⟨ha, haw, hax, hmax⟩
    exact ⟨⟨ha, haw⟩, hax, fun b ⟨hb, hbw⟩ hbx => ⟨hb, ha, hmax b hb hbw hbx⟩⟩
  · rintro ⟨⟨ha, haw⟩, hax, hmax⟩
    exact ⟨ha, haw, hax, fun b hb hbw hbx => (hmax b ⟨hb, hbw⟩ hbx).2.2⟩

/-- Soft W-link recovery via `eulerSuccAt` on any tree `t` satisfying `IsSuffixTreeRTree w t`. -/
theorem IsSuffixTreeRTree.softWLink_eq_eulerSucc {w u target : List α} {t : RTree (List α)}
    {x : α} (ht : IsSuffixTreeRTree w t)
    (hsoft : HasSoftWLink w u x) (htarg : IsWLinkTarget w u x target) :
    let exp := fun node c => by classical exact decide (HasHardWLink w node c)
    ∃ v : List α,
      RTree.eulerSuccAt t.eulerTour exp (RTree.entryIdx t u) x = some v ∧
      target = x :: v ∧ HasHardWLink w v x := by
  classical
  let exp : List α → α → Bool := fun node c => decide (HasHardWLink w node c)
  have hu_node : IsSTNode w u := (hasWLink_iff.mp (hasSoftWLink_iff.mp hsoft).1).1
  obtain ⟨v, htx, hv_node, huv, hune, hv_hard, _, hv_min⟩ :=
    soft_wLink_unique_closest_hard_descendant hsoft htarg
  have hu_mem : u ∈ t.nodes := (ht.mem_nodes_iff u).mpr hu_node
  have hv_mem : v ∈ t.nodes := (ht.mem_nodes_iff v).mpr hv_node
  have hu_lt := RTree.entryIdx_lt_exitIdx ht.nodup hu_mem
  have hv_lt := RTree.entryIdx_lt_exitIdx ht.nodup hv_mem
  have huv_anc : t.IsAncestor u v := (ht.isAncestor_iff u v).mpr ⟨hu_node, hv_node, huv⟩
  have huv_iv := (RTree.isAncestor_iff_euler_interval ht.nodup hu_mem hv_mem).mp huv_anc
  have hlt_uv : RTree.entryIdx t u < RTree.entryIdx t v := by
    rcases Nat.lt_or_eq_of_le huv_iv.1 with h | h
    · exact h
    · exfalso
      have h1 := RTree.getElem_entryIdx ht.nodup hu_mem
      have h2 := RTree.getElem_entryIdx ht.nodup hv_mem
      have h3 : (u, false) = (v, false) := by rw [← h1, ← h2]; congr 1
      exact hune (Prod.mk.inj h3).1
  refine ⟨v, ?_, htx, hv_hard⟩
  change RTree.eulerSuccAt t.eulerTour exp (RTree.entryIdx t u) x = some v
  rw [RTree.eulerSuccAt_eq_some_iff]
  have hget_v := RTree.getElem_entryIdx ht.nodup hv_mem
  refine ⟨RTree.entryIdx t v, by omega, hlt_uv, by simp [exp, hget_v, hv_hard], by simp [hget_v],
    fun j hj hju hjex => ?_⟩
  by_cases hj_in : j ≤ RTree.exitIdx t u
  · have hj_anc : t.IsAncestor u (t.eulerTour[j]'hj).1 :=
      (RTree.isAncestor_getElem_eulerTour_iff ht.nodup hu_mem hj).mpr ⟨by omega, hj_in⟩
    have hj_hard : HasHardWLink w (t.eulerTour[j]'hj).1 x := of_decide_eq_true hjex
    have hj_node : IsSTNode w (t.eulerTour[j]'hj).1 := (hasHardWLink_iff.mp hj_hard).1
    have hv_j : v <+: (t.eulerTour[j]'hj).1 :=
      hv_min _ ((ht.isAncestor_iff _ _).mp hj_anc).2.2 hj_hard
    have hv_j_anc : t.IsAncestor v (t.eulerTour[j]'hj).1 :=
      (ht.isAncestor_iff _ _).mpr ⟨hv_node, hj_node, hv_j⟩
    exact ((RTree.isAncestor_getElem_eulerTour_iff ht.nodup hv_mem hj).mp hv_j_anc).1
  · omega

/-- Operation (B) on any tree `t` satisfying `IsSuffixTreeRTree (revSent w sent) t`. -/
theorem IsSuffixTreeRTree.opB_eq_euler_lca {w ν μ : List α} {t : RTree (List α)} {sent : α}
    {D : Set (List α)} (hsent : sent ∉ w) (hw_ne : w ≠ [])
    (ht : IsSuffixTreeRTree (revSent w sent) t)
    (hpar : IsSTChild (revSent w sent) ν (revSent w sent))
    (hcov : IsExplicitColorCover w sent D) (hν_not2 : ¬ HasTwoSigmaWLinks w sent ν) :
    (∃ ch y, IsOpBTarget w sent ν μ ch y) ↔
      let exp : List α → Unit → Bool := fun u _ => by classical exact decide (u ∈ D)
      RTree.lowestAncOpt t ν (RTree.eulerPred t exp ν ()) (RTree.eulerSucc t exp ν ()) =
        some μ := by
  classical
  have hw := hasUniqueSentinel_revSent hsent
  let exp : List α → Unit → Bool := fun u _ => decide (u ∈ D)
  have hcol_iff : ∀ u, RTree.IsColored t (fun v c => exp v c = true) u () ↔
      IsSTNode (revSent w sent) u ∧ HasTwoSigmaWLinks w sent u := by
    intro u
    rw [RTree.isColored_iff]
    constructor
    · rintro ⟨d, hud, hd⟩
      have hdD : d ∈ D := of_decide_eq_true hd
      obtain ⟨hu_node, _, hud_p⟩ := (ht.isAncestor_iff u d).mp hud
      exact ⟨hu_node,
        hasTwoSigmaWLinks_of_ancestor ((isExplicitColorCover_iff.mp hcov).1 d hdD).2 hu_node hud_p⟩
    · rintro ⟨hu_node, hu2⟩
      obtain ⟨d, hdD, hud_p⟩ := (isExplicitColorCover_iff.mp hcov).2 u hu_node hu2
      have hd_node := ((isExplicitColorCover_iff.mp hcov).1 d hdD).1
      exact ⟨d, (ht.isAncestor_iff u d).mpr ⟨hu_node, hd_node, hud_p⟩, decide_eq_true hdD⟩
  have hν_node : IsSTNode (revSent w sent) ν := (isSTChild_iff.mp hpar).1
  have hν_r : ν <+: revSent w sent := (isSTChild_iff.mp hpar).2.2.1
  have hν_mem : ν ∈ t.nodes := (ht.mem_nodes_iff ν).mpr hν_node
  have hnot_ν : ¬ RTree.IsColored t (fun v c => exp v c = true) ν () := by
    rw [hcol_iff]; exact fun h => hν_not2 h.2
  rw [← RTree.lem_KN ht.nodup exp hν_mem hnot_ν, RTree.isLowestColoredAncestor_iff]
  simp only [ht.isAncestor_iff, hcol_iff, hν_node, true_and]
  constructor
  · rintro ⟨ch, y, htarget⟩
    obtain ⟨hμ_node, hμ2, hch, hch_ν, huniq⟩ := isOpBTarget_iff.mp htarget
    have hμ_ν : μ <+: ν := (isSTChild_iff.mp hch).2.2.1.trans hch_ν
    refine ⟨⟨hμ_node, hμ_ν⟩, ⟨hμ_node, hμ2⟩, fun b ⟨hb_node, hb_ν⟩ ⟨_, hb2⟩ =>
      ⟨hb_node, hμ_node, ?_⟩⟩
    rcases List.prefix_or_prefix_of_prefix hb_ν hμ_ν with h | h
    · exact h
    · by_cases hbe : b = μ
      · exact hbe ▸ List.prefix_refl μ
      · exfalso
        have hch_b : ch <+: b := by
          rcases List.prefix_or_prefix_of_prefix hch_ν hb_ν with h1 | h2
          · exact h1
          · rcases (isSTChild_iff.mp hch).2.2.2.2 b hb_node h h2 with rfl | rfl
            · exact absurd rfl hbe
            · exact List.prefix_refl _
        have hch2 := hasTwoSigmaWLinks_of_ancestor hb2 (isSTChild_iff.mp hch).2.1 hch_b
        obtain ⟨a, d, had, ha, hd⟩ := hasTwoSigmaWLinks_iff.mp hch2
        exact had (((hasUniqueSigmaWLink_iff.mp huniq).2 a ha).trans
          ((hasUniqueSigmaWLink_iff.mp huniq).2 d hd).symm)
  · rintro ⟨⟨hμ_node, hμ_ν⟩, ⟨_, hμ2⟩, hmax⟩
    have hμ_ne_ν : μ ≠ ν := fun heq => hν_not2 (heq ▸ hμ2)
    have hμ_r : μ <+: revSent w sent := hμ_ν.trans hν_r
    have hμ_ne_r : μ ≠ revSent w sent := fun heq => by
      have h1 := hμ_ν.length_le; have h2 := hν_r.length_le
      have hlt : ν.length < (revSent w sent).length := by
        rcases Nat.lt_or_eq_of_le h2 with h | h
        · exact h
        · exact absurd (prefix_eq_of_len hν_r h) (isSTChild_iff.mp hpar).2.2.2.1
      rw [heq] at h1; omega
    obtain ⟨ch, hch, hch_r, _⟩ :=
      exists_unique_child_prefix_of_proper_prefix hw hμ_node hμ_r hμ_ne_r
    have hch_node : IsSTNode (revSent w sent) ch := (isSTChild_iff.mp hch).2.1
    have hch_ne_r : ch ≠ revSent w sent := by
      intro hcheq
      rcases (isSTChild_iff.mp hch).2.2.2.2 ν hν_node hμ_ν (hcheq ▸ hν_r) with h | h
      · exact hμ_ne_ν h.symm
      · exact (isSTChild_iff.mp hpar).2.2.2.1 (h.trans hcheq)
    have hch_ν : ch <+: ν := prefix_of_stParent_of_proper_prefix hpar hch_node hch_r hch_ne_r
    obtain ⟨y, hy⟩ := exists_hasSigmaWLink_of_ne_revSent hsent hw_ne hch_node hch_ne_r
    have hch_not2 : ¬ HasTwoSigmaWLinks w sent ch := by
      intro hch2
      have hch_μ : ch <+: μ := (hmax ch ⟨hch_node, hch_ν⟩ ⟨hch_node, hch2⟩).2.2
      exact (isSTChild_iff.mp hch).2.2.2.1
        (prefix_antisymm' (isSTChild_iff.mp hch).2.2.1 hch_μ)
    have huniq : HasUniqueSigmaWLink w sent ch y :=
      hasUniqueSigmaWLink_iff.mpr ⟨hy, fun z hz => by
        by_contra hzy
        exact hch_not2 (hasTwoSigmaWLinks_iff.mpr ⟨z, y, hzy, hz, hy⟩)⟩
    exact ⟨ch, y, isOpBTarget_iff.mpr ⟨hμ_node, hμ2, hch, hch_ν, huniq⟩⟩

/-- **Weiner update preservation (hard `W_x(a)` case)**: attaching leaf `x :: w` under `x :: a`
preserves `IsSuffixTreeRTree`. -/
theorem IsSuffixTreeRTree.weiner_hard {w a : List α} {t : RTree (List α)} {sent x : α}
    (hw : HasUniqueSentinel w sent) (hx : x ≠ sent) (ht : IsSuffixTreeRTree w t)
    (ha : IsLowestWLinkAncestor w x a) (hhard : HasHardWLink w a x) :
    IsSuffixTreeRTree (x :: w) (t.insertLeaf (x :: a) (x :: w)) := by
  have hga_old : IsSTNode w (x :: a) := (hasHardWLink_iff.mp hhard).2
  have hga_mem : (x :: a) ∈ t.nodes := (ht.mem_nodes_iff (x :: a)).mpr hga_old
  have hfresh : (x :: w) ∉ t.nodes := by
    rw [ht.mem_nodes_iff]
    intro h; have := h.isInfix.length_le; simp at this
  have hspec := RTree.insertLeaf_spec ht.nodup hga_mem hfresh
  have hga_pref : (x :: a) <+: (x :: w) :=
    List.cons_prefix_cons.mpr ⟨rfl, (isLowestWLinkAncestor_iff.mp ha).2.1⟩
  refine ⟨hspec.1, by rw [RTree.insertLeaf_root, ht.root_eq], fun u => ?_, fun u v => ?_⟩
  · rw [hspec.2.1, ht.mem_nodes_iff, weiner_step_isSTNode_iff hw hx ha]
    constructor
    · rintro (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rintro (h | h | rfl)
      · exact Or.inl h
      · exact Or.inr h
      · exact Or.inl hga_old
  · rw [hspec.2.2, ht.isAncestor_iff, ht.isAncestor_iff, weiner_step_isSTNode_iff hw hx ha,
      weiner_step_isSTNode_iff hw hx ha]
    constructor
    · rintro (⟨hu, hv, huv⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hu, _, huga⟩)
      · exact ⟨Or.inl hu, Or.inl hv, huv⟩
      · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), List.prefix_refl _⟩
      · exact ⟨Or.inl hu, Or.inr (Or.inl rfl), huga.trans hga_pref⟩
    · rintro ⟨hu, hv, huv⟩
      rcases hu with hu_old | rfl | rfl
      · rcases hv with hv_old | rfl | rfl
        · exact Or.inl ⟨hu_old, hv_old, huv⟩
        · right; right
          refine ⟨rfl, hu_old, hga_old, ?_⟩
          cases u with
          | nil => exact List.nil_prefix
          | cons hd tl =>
            have hhd : hd = x := (List.cons_prefix_cons.mp huv).1
            subst hhd
            have htl_w : tl <+: w := (List.cons_prefix_cons.mp huv).2
            exact List.cons_prefix_cons.mpr ⟨rfl, (ha.longest_prefix hw).2 tl htl_w hu_old.isInfix⟩
        · exact Or.inl ⟨hu_old, hga_old, huv⟩
      · rcases hv with hv_old | rfl | rfl
        · exfalso; have h1 := huv.length_le; have h2 := hv_old.isInfix.length_le
          simp only [List.length_cons] at h1; omega
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exfalso; have h1 := huv.length_le; have h2 := hga_old.isInfix.length_le
          simp only [List.length_cons] at h1 h2; omega
      · rcases hv with hv_old | rfl | rfl
        · exact Or.inl ⟨hga_old, hv_old, huv⟩
        · exact Or.inr (Or.inr ⟨rfl, hga_old, hga_old, List.prefix_refl _⟩)
        · exact Or.inl ⟨hga_old, hga_old, huv⟩

/-- **Weiner update preservation (soft `W_x(a)` case)**: splitting the incoming edge of
`β = W_x(a)` at `γ = x :: a` and then attaching leaf `x :: w` under `γ` preserves
`IsSuffixTreeRTree`. -/
theorem IsSuffixTreeRTree.weiner_soft {w a β : List α} {t : RTree (List α)} {sent x : α}
    (hw : HasUniqueSentinel w sent) (hx : x ≠ sent) (ht : IsSuffixTreeRTree w t)
    (ha : IsLowestWLinkAncestor w x a) (hsoft : HasSoftWLink w a x)
    (hcd : IsClosestDescendant w (x :: a) β) :
    IsSuffixTreeRTree (x :: w) ((t.splitEdge β (x :: a)).insertLeaf (x :: a) (x :: w)) := by
  have hβ_old : IsSTNode w β := (isClosestDescendant_iff.mp hcd).1
  have hga_β : (x :: a) <+: β := (isClosestDescendant_iff.mp hcd).2.1
  have hga_not : ¬ IsSTNode w (x :: a) := (hasSoftWLink_iff.mp hsoft).2
  have hβ_mem : β ∈ t.nodes := (ht.mem_nodes_iff β).mpr hβ_old
  have hga_fresh : (x :: a) ∉ t.nodes := by rw [ht.mem_nodes_iff]; exact hga_not
  have hβ_ne_nil : β ≠ [] := fun h => by
    have := hga_β.length_le; simp [h] at this
  have hsp1 := RTree.splitEdge_spec ht.nodup hβ_mem hga_fresh
  have hga_mem1 : (x :: a) ∈ (t.splitEdge β (x :: a)).nodes := (hsp1.2.1 (x :: a)).mpr (Or.inr rfl)
  have hleaf_fresh1 : (x :: w) ∉ (t.splitEdge β (x :: a)).nodes := by
    rw [hsp1.2.1, ht.mem_nodes_iff]
    rintro (h | h)
    · have := h.isInfix.length_le; simp at this
    · have := congrArg List.length h
      have hlt := (ha.longest_prefix hw).1
      simp only [List.length_cons] at this; omega
  have hsp2 := RTree.insertLeaf_spec hsp1.1 hga_mem1 hleaf_fresh1
  have hga_pref : (x :: a) <+: (x :: w) :=
    List.cons_prefix_cons.mpr ⟨rfl, (isLowestWLinkAncestor_iff.mp ha).2.1⟩
  refine ⟨hsp2.1, ?_, fun u => ?_, fun u v => ?_⟩
  · rw [RTree.insertLeaf_root,
      RTree.splitEdge_root_of_ne (by rw [ht.root_eq]; exact hβ_ne_nil.symm), ht.root_eq]
  · rw [hsp2.2.1, hsp1.2.1, ht.mem_nodes_iff, weiner_step_isSTNode_iff hw hx ha]
    tauto
  · rw [hsp2.2.2, hsp1.2.2, hsp1.2.2]
    simp only [ht.isAncestor_iff, weiner_step_isSTNode_iff hw hx ha]
    constructor
    · rintro ((⟨hu, hv, huv⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _, hv, hβv⟩ | ⟨rfl, ⟨hu, _, huβ⟩, hne⟩) |
        ⟨rfl, rfl⟩ | ⟨rfl, ⟨hu, hga_bad, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _, hga_bad, _⟩ |
          ⟨_, ⟨hu, _, huβ⟩, hne⟩⟩)
      · exact ⟨Or.inl hu, Or.inl hv, huv⟩
      · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inr rfl), List.prefix_refl _⟩
      · exact ⟨Or.inr (Or.inr rfl), Or.inl hv, hga_β.trans hβv⟩
      · refine ⟨Or.inl hu, Or.inr (Or.inr rfl), ?_⟩
        rcases List.prefix_or_prefix_of_prefix huβ hga_β with h | h
        · exact h
        · exact absurd (prefix_antisymm' huβ ((isClosestDescendant_iff.mp hcd).2.2.1 u hu h)) hne
      · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl), List.prefix_refl _⟩
      · exact absurd hga_bad hga_not
      · exact ⟨Or.inr (Or.inr rfl), Or.inr (Or.inl rfl), hga_pref⟩
      · exact absurd hga_bad hga_not
      · refine ⟨Or.inl hu, Or.inr (Or.inl rfl), ?_⟩
        rcases List.prefix_or_prefix_of_prefix huβ hga_β with h | h
        · exact h.trans hga_pref
        · exact absurd (prefix_antisymm' huβ ((isClosestDescendant_iff.mp hcd).2.2.1 u hu h)) hne
    · rintro ⟨hu, hv, huv⟩
      rcases hu with hu_old | rfl | rfl
      · rcases hv with hv_old | rfl | rfl
        · exact Or.inl (Or.inl ⟨hu_old, hv_old, huv⟩)
        · right; right
          refine ⟨rfl, Or.inr (Or.inr (Or.inr ⟨trivial, ⟨hu_old, hβ_old, ?_⟩, ?_⟩))⟩
          · have huga : u <+: (x :: a) := by
              cases u with
              | nil => exact List.nil_prefix
              | cons hd tl =>
                have hhd : hd = x := (List.cons_prefix_cons.mp huv).1
                subst hhd
                exact List.cons_prefix_cons.mpr
                  ⟨rfl, (ha.longest_prefix hw).2 tl (List.cons_prefix_cons.mp huv).2 hu_old.isInfix⟩
            exact huga.trans hga_β
          · intro heq; subst heq
            cases hβ_eq : u with
            | nil => exact hβ_ne_nil hβ_eq
            | cons hd tl =>
              rw [hβ_eq] at huv hβ_old hga_β
              have hhd : hd = x := (List.cons_prefix_cons.mp huv).1
              rw [hhd] at huv hβ_old hga_β
              have hle :=
                (ha.longest_prefix hw).2 tl (List.cons_prefix_cons.mp huv).2 hβ_old.isInfix
              have hba : (x :: tl) <+: (x :: a) := List.cons_prefix_cons.mpr ⟨rfl, hle⟩
              exact hga_not (prefix_antisymm' hga_β hba ▸ hβ_old)
        · left; right; right; right
          refine ⟨rfl, ⟨hu_old, hβ_old, huv.trans hga_β⟩, fun heq => hga_not ?_⟩
          exact prefix_antisymm' hga_β (heq ▸ huv) ▸ hβ_old
      · rcases hv with hv_old | rfl | rfl
        · exfalso; have h1 := huv.length_le; have h2 := hv_old.isInfix.length_le
          simp only [List.length_cons] at h1; omega
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exfalso; have h1 := huv.length_le; have h2 := (ha.longest_prefix hw).1
          simp only [List.length_cons] at h1; omega
      · rcases hv with hv_old | rfl | rfl
        · exact Or.inl (Or.inr (Or.inr (Or.inl
            ⟨rfl, hβ_old, hv_old, (isClosestDescendant_iff.mp hcd).2.2.1 v hv_old huv⟩)))
        · exact Or.inr (Or.inr ⟨rfl, Or.inr (Or.inl ⟨rfl, trivial⟩)⟩)
        · exact Or.inl (Or.inr (Or.inl ⟨rfl, rfl⟩))

/-- **Weiner update preservation (`x ∉ w` case)**: attaching leaf `x :: w` directly under the root
`[]` preserves `IsSuffixTreeRTree`. -/
theorem IsSuffixTreeRTree.weiner_not_mem {w : List α} {t : RTree (List α)} {x : α}
    (hnot : x ∉ w) (ht : IsSuffixTreeRTree w t) :
    IsSuffixTreeRTree (x :: w) (t.insertLeaf [] (x :: w)) := by
  have hnil_mem : [] ∈ t.nodes := (ht.mem_nodes_iff []).mpr (isSTNode_nil w)
  have hfresh : (x :: w) ∉ t.nodes := by
    rw [ht.mem_nodes_iff]
    intro h; have := h.isInfix.length_le; simp at this
  have hspec := RTree.insertLeaf_spec ht.nodup hnil_mem hfresh
  refine ⟨hspec.1, by rw [RTree.insertLeaf_root, ht.root_eq], fun u => ?_, fun u v => ?_⟩
  · rw [hspec.2.1, ht.mem_nodes_iff, weiner_step_isSTNode_of_not_mem_iff hnot]
  · rw [hspec.2.2, ht.isAncestor_iff, ht.isAncestor_iff,
      weiner_step_isSTNode_of_not_mem_iff hnot, weiner_step_isSTNode_of_not_mem_iff hnot]
    constructor
    · rintro (⟨hu, hv, huv⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hu, _, hunil⟩)
      · exact ⟨Or.inl hu, Or.inl hv, huv⟩
      · exact ⟨Or.inr rfl, Or.inr rfl, List.prefix_refl _⟩
      · exact ⟨Or.inl hu, Or.inr rfl, (List.prefix_nil.mp hunil) ▸ List.nil_prefix⟩
    · rintro ⟨hu, hv, huv⟩
      rcases hu with hu_old | rfl
      · rcases hv with hv_old | rfl
        · exact Or.inl ⟨hu_old, hv_old, huv⟩
        · cases u with
          | nil => exact Or.inr (Or.inr ⟨rfl, isSTNode_nil w, isSTNode_nil w, List.prefix_refl []⟩)
          | cons hd tl =>
            exfalso
            have hhd : hd = x := (List.cons_prefix_cons.mp huv).1
            subst hhd
            exact hnot (hu_old.isInfix.subset List.mem_cons_self)
      · rcases hv with hv_old | rfl
        · exfalso; have h1 := huv.length_le; have h2 := hv_old.isInfix.length_le
          simp only [List.length_cons] at h1; omega
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)

end SuffixTreeRep

end Papers.arxiv_2604_27548
