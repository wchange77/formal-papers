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

public import Mathlib.Basic.ExistsUnique
import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Rooted Trees, Euler Tours, Fringe Colored Ancestor, and Lemma 2

This module formalizes the tree and Euler tour part of Section 3.2 of Köppl and Kucherov,
*Smallest suffixient set maintenance in near-real-time* (`arXiv:2604.27548`,
`main.tex` lines 249–336): concrete rooted trees `RTree V`,
two-visit Euler tour lists `L` (`entry` and `exit` visits), nesting/disjointness of Euler tour
intervals, lowest common ancestors `lca`, explicit vs. implicit fringe colorings, colored
predecessor and successor queries on `L`, and Lemma 2 (`lem:KN`, citing Kucherov–Nekrich 2017
Lemma 5). The instantiation on `ST(w)` lives in `SuffixTreeEuler.lean`.

## Main definitions

* `Papers.arxiv_2604_27548.RTree`: concrete finite rooted ordered tree with node labels in `V`.
* `Papers.arxiv_2604_27548.RTree.nodes`, `RTree.Nodup`, `RTree.IsSubtree`, `RTree.IsAncestor`,
  `RTree.IsLCA`, `RTree.eulerTour`, `RTree.entryIdx`, `RTree.exitIdx`: tree structure, ancestor
  relation, LCA, and Euler tour representation.
* `Papers.arxiv_2604_27548.RTree.IsColored`, `RTree.IsLowestColoredAncestor`: explicit/implicit
  fringe coloring and lowest colored ancestor.
* `Papers.arxiv_2604_27548.RTree.eulerPredAt`, `RTree.eulerSuccAt`, `RTree.eulerPred`,
  `RTree.eulerSucc`, `RTree.lowestAncOpt`: colored predecessor/successor queries on the Euler tour
  list and LCA recovery.

## Main results

* `RTree.isAncestor_iff_euler_interval`: Euler tour parenthesis/nesting characterization of
  ancestry.
* `RTree.exists_unique_isLCA`: existence and uniqueness of lowest common ancestors.
* `RTree.euler_pred_succ_unambiguous`: unambiguity of `pred`/`succ` when `λ` is not `x`-colored
  (`main.tex` line 327).
* `RTree.lem_KN` and `RTree.lem_KN_two_sided`: Lemma 2 (`lem:KN`, `main.tex` lines 322–325).
-/

public section

namespace Papers.arxiv_2604_27548

universe u v

/-! ## Concrete rooted trees and Euler tours -/

/-- A concrete finite rooted ordered tree with node labels in `V`. -/
inductive RTree (V : Type u) : Type u where
  /-- A node labeled `val` with ordered list of child subtrees `children`. -/
  | node (val : V) (children : List (RTree V)) : RTree V

namespace RTree

variable {V : Type u} {C : Type v}

/-- The root label of a rooted tree. -/
def root : RTree V → V
  | .node v _ => v

/-- The preorder list of all node labels in a rooted tree. -/
def nodes : RTree V → List V
  | .node v cs => v :: cs.flatMap nodes

/-- A rooted tree has distinct node labels if its preorder list is duplicate-free. -/
def Nodup (t : RTree V) : Prop :=
  t.nodes.Nodup

/-- Two-visit Euler tour of a rooted tree: `(v, false)` marks the first visit (entry) and
`(v, true)` marks the last visit (exit) of node `v`. -/
def eulerTour : RTree V → List (V × Bool)
  | .node v cs => (v, false) :: cs.flatMap eulerTour ++ [(v, true)]

/-- `sub` is a subtree of `t`. -/
inductive IsSubtree : RTree V → RTree V → Prop where
  /-- Every tree is a subtree of itself. -/
  | refl (t : RTree V) : IsSubtree t t
  /-- A subtree of a child of `t` is a subtree of `t`. -/
  | child {v : V} {cs : List (RTree V)} {c sub : RTree V} :
      c ∈ cs → IsSubtree c sub → IsSubtree (.node v cs) sub

/-- `u` is an ancestor of `v` in `t` if `v` appears in the subtree of `t` rooted at `u`. -/
def IsAncestor (t : RTree V) (u v : V) : Prop :=
  ∃ sub : RTree V, IsSubtree t sub ∧ sub.root = u ∧ v ∈ sub.nodes

theorem root_node (v : V) (cs : List (RTree V)) : (RTree.node v cs).root = v := by
  rfl

theorem nodes_node (v : V) (cs : List (RTree V)) :
    (RTree.node v cs).nodes = v :: cs.flatMap nodes := by
  simp [nodes]

theorem eulerTour_node (v : V) (cs : List (RTree V)) :
    (RTree.node v cs).eulerTour = (v, false) :: cs.flatMap eulerTour ++ [(v, true)] := by
  simp [eulerTour]

theorem nodup_iff {t : RTree V} : t.Nodup ↔ t.nodes.Nodup :=
  Iff.rfl

theorem isAncestor_iff {t : RTree V} {u v : V} :
    t.IsAncestor u v ↔ ∃ sub : RTree V, IsSubtree t sub ∧ sub.root = u ∧ v ∈ sub.nodes :=
  Iff.rfl

theorem root_mem_nodes (t : RTree V) : t.root ∈ t.nodes := by
  cases t with
  | node v cs => simp [root, nodes]

theorem IsSubtree.trans {t₁ t₂ t₃ : RTree V} (h₁ : IsSubtree t₁ t₂) (h₂ : IsSubtree t₂ t₃) :
    IsSubtree t₁ t₃ := by
  induction h₁ with
  | refl => exact h₂
  | child hc _ ih => exact .child hc (ih h₂)

theorem IsSubtree.nodes_subset {t sub : RTree V} (h : IsSubtree t sub) :
    ∀ x ∈ sub.nodes, x ∈ t.nodes := by
  induction h with
  | refl => exact fun _ hx => hx
  | child hc _ ih =>
    intro x hx
    simp only [nodes, List.mem_cons, List.mem_flatMap]
    exact Or.inr ⟨_, hc, ih x hx⟩

theorem IsSubtree.nodup {t sub : RTree V} (ht : t.Nodup) (h : IsSubtree t sub) : sub.Nodup := by
  induction h with
  | refl => exact ht
  | child hc _ ih =>
    apply ih
    simp only [nodup_iff, nodes, List.nodup_cons] at ht
    exact (List.nodup_flatMap.mp ht.2).1 _ hc

theorem exists_isSubtree_of_mem_nodes {t : RTree V} {u : V} (hu : u ∈ t.nodes) :
    ∃ sub : RTree V, IsSubtree t sub ∧ sub.root = u := by
  match t with
  | .node v cs =>
    simp only [nodes, List.mem_cons, List.mem_flatMap] at hu
    rcases hu with rfl | ⟨c, hc, huc⟩
    · exact ⟨.node u cs, .refl _, rfl⟩
    · have : sizeOf c < sizeOf (RTree.node v cs) := by
        have h1 := List.sizeOf_lt_of_mem hc
        simp only [node.sizeOf_spec]
        omega
      obtain ⟨sub, hsub, rfl⟩ := exists_isSubtree_of_mem_nodes huc
      exact ⟨sub, .child hc hsub, rfl⟩
termination_by sizeOf t

theorem IsSubtree.eq_of_root_eq {t sub₁ sub₂ : RTree V} (ht : t.Nodup)
    (h₁ : IsSubtree t sub₁) (h₂ : IsSubtree t sub₂) (hr : sub₁.root = sub₂.root) :
    sub₁ = sub₂ := by
  induction h₁ with
  | refl t =>
    cases h₂ with
    | refl => rfl
    | child hc hsub =>
      exfalso
      simp only [nodup_iff, nodes, List.nodup_cons] at ht
      have hmem : sub₂.root ∈ List.flatMap nodes _ :=
        List.mem_flatMap.mpr ⟨_, hc, hsub.nodes_subset _ (root_mem_nodes sub₂)⟩
      rw [← hr] at hmem
      exact ht.1 hmem
  | @child v cs c sub₁ hc hsub₁ ih =>
    cases h₂ with
    | refl =>
      exfalso
      simp only [nodup_iff, nodes, List.nodup_cons] at ht
      have hmem : sub₁.root ∈ cs.flatMap nodes :=
        List.mem_flatMap.mpr ⟨c, hc, hsub₁.nodes_subset _ (root_mem_nodes sub₁)⟩
      rw [hr] at hmem
      exact ht.1 hmem
    | @child _ _ c' _ hc' hsub₂ =>
      simp only [nodup_iff, nodes, List.nodup_cons] at ht
      have hflat : (cs.flatMap nodes).Nodup := ht.2
      have hcc' : c = c' := by
        by_contra hne
        obtain ⟨_, h2⟩ := List.nodup_flatMap.mp hflat
        have hm1 : sub₁.root ∈ c.nodes := hsub₁.nodes_subset _ (root_mem_nodes sub₁)
        have hm2 : sub₁.root ∈ c'.nodes := hr ▸ hsub₂.nodes_subset _ (root_mem_nodes sub₂)
        have hmem_pair : ∀ l : List (RTree V),
            l.Pairwise (fun a b => List.Disjoint a.nodes b.nodes) →
            c ∈ l → c' ∈ l → c ≠ c' → List.Disjoint c.nodes c'.nodes := by
          intro l hl
          induction hl with
          | nil => intro h; simp at h
          | @cons a as ha _ ihl =>
            intro hca hc'a hne'
            simp only [List.mem_cons] at hca hc'a
            rcases hca with rfl | hcas
            · rcases hc'a with rfl | hc'as
              · exact absurd rfl hne'
              · exact ha c' hc'as
            · rcases hc'a with rfl | hc'as
              · exact (ha c hcas).symm
              · exact ihl hcas hc'as hne'
        exact hmem_pair cs h2 hc hc' hne hm1 hm2
      subst hcc'
      exact ih ((List.nodup_flatMap.mp hflat).1 c hc) hsub₂ hr

theorem IsAncestor.mem_left {t : RTree V} {u v : V} (h : t.IsAncestor u v) : u ∈ t.nodes := by
  obtain ⟨sub, hsub, rfl, _⟩ := h
  exact hsub.nodes_subset _ (root_mem_nodes sub)

theorem IsAncestor.mem_right {t : RTree V} {u v : V} (h : t.IsAncestor u v) : v ∈ t.nodes := by
  obtain ⟨sub, hsub, _, hv⟩ := h
  exact hsub.nodes_subset _ hv

theorem isAncestor_refl {t : RTree V} {u : V} (hu : u ∈ t.nodes) : t.IsAncestor u u := by
  obtain ⟨sub, hsub, rfl⟩ := exists_isSubtree_of_mem_nodes hu
  exact ⟨sub, hsub, rfl, root_mem_nodes sub⟩

theorem isAncestor_root {t : RTree V} {v : V} (hv : v ∈ t.nodes) : t.IsAncestor t.root v :=
  ⟨t, .refl t, rfl, hv⟩

theorem IsAncestor.trans {t : RTree V} (ht : t.Nodup) {u v w : V}
    (h₁ : t.IsAncestor u v) (h₂ : t.IsAncestor v w) : t.IsAncestor u w := by
  obtain ⟨s₁, hs₁, rfl, hv₁⟩ := h₁
  obtain ⟨s₂, hs₂, hr₂, hw₂⟩ := h₂
  obtain ⟨s₃, hs₃, hr₃⟩ := exists_isSubtree_of_mem_nodes hv₁
  have heq : s₃ = s₂ := IsSubtree.eq_of_root_eq ht (hs₁.trans hs₃) hs₂ (hr₃.trans hr₂.symm)
  subst heq
  exact ⟨s₁, hs₁, rfl, hs₃.nodes_subset _ hw₂⟩

theorem IsAncestor.antisymm {t : RTree V} (ht : t.Nodup) {u v : V}
    (h₁ : t.IsAncestor u v) (h₂ : t.IsAncestor v u) : u = v := by
  obtain ⟨s₁, hs₁, rfl, hv₁⟩ := h₁
  obtain ⟨s₂, hs₂, hr₂, hu₂⟩ := h₂
  obtain ⟨s₃, hs₃, hr₃⟩ := exists_isSubtree_of_mem_nodes hv₁
  have heq1 : s₃ = s₂ := IsSubtree.eq_of_root_eq ht (hs₁.trans hs₃) hs₂ (hr₃.trans hr₂.symm)
  subst heq1
  cases hs₃ with
  | refl => exact hr₂
  | @child r cs c _ hc hsub =>
    exfalso
    have hnd := hs₁.nodup ht
    simp only [nodup_iff, nodes, List.nodup_cons] at hnd
    have hmem : r ∈ cs.flatMap nodes :=
      List.mem_flatMap.mpr ⟨c, hc, hsub.nodes_subset _ hu₂⟩
    exact hnd.1 hmem

/-! ## Euler tour properties -/

/-- Every visit `(v, b)` in `t.eulerTour` belongs to `t.nodes`, and conversely. -/
theorem mem_eulerTour_iff (t : RTree V) (v : V) (b : Bool) :
    (v, b) ∈ t.eulerTour ↔ v ∈ t.nodes := by
  match t with
  | .node r cs =>
    rw [eulerTour, nodes, List.mem_append, List.mem_cons, List.mem_singleton, List.mem_flatMap,
      List.mem_cons, List.mem_flatMap]
    simp only [Prod.mk.injEq]
    constructor
    · rintro ((⟨rfl, _⟩ | ⟨c, hc, hvc⟩) | ⟨rfl, _⟩)
      · exact Or.inl rfl
      · have : sizeOf c < sizeOf (RTree.node r cs) := by
          have := List.sizeOf_lt_of_mem hc
          simp only [node.sizeOf_spec]; omega
        exact Or.inr ⟨c, hc, (mem_eulerTour_iff c v b).mp hvc⟩
      · exact Or.inl rfl
    · rintro (rfl | ⟨c, hc, hvc⟩)
      · cases b
        · exact Or.inl (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inr ⟨rfl, rfl⟩
      · have : sizeOf c < sizeOf (RTree.node r cs) := by
          have := List.sizeOf_lt_of_mem hc
          simp only [node.sizeOf_spec]; omega
        exact Or.inl (Or.inr ⟨c, hc, (mem_eulerTour_iff c v b).mpr hvc⟩)
termination_by sizeOf t

/-- If `t` has distinct node labels, then `t.eulerTour` has distinct visit entries. -/
theorem eulerTour_nodup {t : RTree V} (ht : t.Nodup) : t.eulerTour.Nodup := by
  match t with
  | .node r cs =>
    simp only [nodup_iff, nodes, List.nodup_cons] at ht
    have hr_not : r ∉ cs.flatMap nodes := ht.1
    have hflat_nd : (cs.flatMap nodes).Nodup := ht.2
    obtain ⟨hc_nd, hc_pw⟩ := List.nodup_flatMap.mp hflat_nd
    have hflat_et : (cs.flatMap eulerTour).Nodup := by
      rw [List.nodup_flatMap]
      refine ⟨fun c hc => ?_, ?_⟩
      · have : sizeOf c < sizeOf (RTree.node r cs) := by
          have := List.sizeOf_lt_of_mem hc
          simp only [node.sizeOf_spec]; omega
        exact eulerTour_nodup (hc_nd c hc)
      · refine hc_pw.imp fun {c₁ c₂} hdisj => ?_
        intro ⟨v, b⟩ hv₁ hv₂
        exact hdisj ((mem_eulerTour_iff c₁ v b).mp hv₁) ((mem_eulerTour_iff c₂ v b).mp hv₂)
    have hnot_f : (r, false) ∉ cs.flatMap eulerTour := by
      intro hm
      obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hm
      exact hr_not (List.mem_flatMap.mpr ⟨c, hc, (mem_eulerTour_iff c r false).mp hvc⟩)
    have hnot_t : (r, true) ∉ cs.flatMap eulerTour := by
      intro hm
      obtain ⟨c, hc, hvc⟩ := List.mem_flatMap.mp hm
      exact hr_not (List.mem_flatMap.mpr ⟨c, hc, (mem_eulerTour_iff c r true).mp hvc⟩)
    simp only [eulerTour]
    rw [List.cons_append, List.nodup_cons, List.nodup_append]
    refine ⟨?_, hflat_et, List.nodup_singleton _, ?_⟩
    · simp [hnot_f]
    · intro x hx y hy heq
      rw [List.mem_singleton] at hy
      subst hy; subst heq
      exact hnot_t hx
termination_by sizeOf t

/-- Each subtree's Euler tour appears as a contiguous slice inside the parent tree's Euler tour. -/
theorem IsSubtree.exists_eulerTour_split {t sub : RTree V} (h : IsSubtree t sub) :
    ∃ pre suf : List (V × Bool), t.eulerTour = pre ++ sub.eulerTour ++ suf := by
  induction h with
  | refl t => exact ⟨[], [], by simp⟩
  | @child r cs c sub hc _ ih =>
    obtain ⟨pre, suf, hsplit⟩ := ih
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hc
    refine ⟨(r, false) :: l₁.flatMap eulerTour ++ pre,
      suf ++ l₂.flatMap eulerTour ++ [(r, true)], ?_⟩
    simp only [eulerTour, List.flatMap_append, List.flatMap_cons, hsplit]
    simp only [List.cons_append, List.append_assoc]

/-! ## Lowest common ancestor (`lca`) and fringe colorings (no `DecidableEq` needed) -/

/-- `a` is the lowest common ancestor of `u` and `v` in `t`. -/
def IsLCA (t : RTree V) (u v a : V) : Prop :=
  t.IsAncestor a u ∧ t.IsAncestor a v ∧
    ∀ w : V, t.IsAncestor w u → t.IsAncestor w v → t.IsAncestor w a

theorem isLCA_iff {t : RTree V} {u v a : V} :
    t.IsLCA u v a ↔
      t.IsAncestor a u ∧ t.IsAncestor a v ∧
        ∀ w : V, t.IsAncestor w u → t.IsAncestor w v → t.IsAncestor w a :=
  Iff.rfl

/-- Node `v` is `x`-colored (explicitly or implicitly) if some descendant `d` of `v` (possibly
`v` itself) is explicitly `x`-colored (`main.tex` line 291). -/
def IsColored (t : RTree V) (explicit : V → C → Prop) (v : V) (x : C) : Prop :=
  ∃ d : V, t.IsAncestor v d ∧ explicit d x

/-- Node `v` is implicitly `x`-colored if it is `x`-colored but not explicitly `x`-colored. -/
def IsImplicitlyColored (t : RTree V) (explicit : V → C → Prop) (v : V) (x : C) : Prop :=
  ¬ explicit v x ∧ IsColored t explicit v x

/-- `a` is the lowest `x`-colored ancestor of `lam` in `t`. -/
def IsLowestColoredAncestor (t : RTree V) (explicit : V → C → Prop) (lam : V) (x : C)
    (a : V) : Prop :=
  t.IsAncestor a lam ∧ IsColored t explicit a x ∧
    ∀ b : V, t.IsAncestor b lam → IsColored t explicit b x → t.IsAncestor b a

theorem isColored_iff {t : RTree V} {explicit : V → C → Prop} {v : V} {x : C} :
    IsColored t explicit v x ↔ ∃ d : V, t.IsAncestor v d ∧ explicit d x :=
  Iff.rfl

theorem isLowestColoredAncestor_iff {t : RTree V} {explicit : V → C → Prop} {lam : V} {x : C}
    {a : V} :
    IsLowestColoredAncestor t explicit lam x a ↔
      t.IsAncestor a lam ∧ IsColored t explicit a x ∧
        ∀ b : V, t.IsAncestor b lam → IsColored t explicit b x → t.IsAncestor b a :=
  Iff.rfl

/-- Fringe property of `IsColored` (`main.tex` line 292). -/
theorem IsColored.of_ancestor {t : RTree V} (ht : t.Nodup) {explicit : V → C → Prop} {u v : V}
    {x : C} (huv : t.IsAncestor u v) (hv : IsColored t explicit v x) :
    IsColored t explicit u x := by
  obtain ⟨d, hvd, hd⟩ := hv
  exact ⟨d, huv.trans ht hvd, hd⟩

/-- Colored predecessor on an Euler tour list `L` before index `pos`: returns the node label at
the largest index `i < pos` (`i < L.length`) whose node is explicitly `x`-colored. -/
def eulerPredAt (L : List (V × Bool)) (explicit : V → C → Bool) (pos : ℕ) (x : C) : Option V :=
  let idxs := (List.range (min pos L.length)).filter (fun i =>
    if h : i < L.length then explicit (L[i]'h).1 x else false)
  match idxs.getLast? with
  | none => none
  | some i => (L[i]?).map Prod.fst

/-- Colored successor on an Euler tour list `L` after index `pos`: returns the node label at
the smallest index `i > pos` (`i < L.length`) whose node is explicitly `x`-colored. -/
def eulerSuccAt (L : List (V × Bool)) (explicit : V → C → Bool) (pos : ℕ) (x : C) : Option V :=
  let idxs := (List.range L.length).filter (fun i =>
    decide (pos < i) && if h : i < L.length then explicit (L[i]'h).1 x else false)
  match idxs.head? with
  | none => none
  | some i => (L[i]?).map Prod.fst

private theorem mem_pred_idxs_iff (L : List (V × Bool)) (explicit : V → C → Bool) (pos : ℕ)
    (x : C) (i : ℕ) :
    i ∈ (List.range (min pos L.length)).filter (fun i =>
      if h : i < L.length then explicit (L[i]'h).1 x else false) ↔
    ∃ hi : i < L.length, i < pos ∧ explicit (L[i]'hi).1 x = true := by
  simp only [List.mem_filter, List.mem_range, lt_min_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    simp only [h2, ↓reduceDIte] at h3
    exact ⟨h2, h1, h3⟩
  · rintro ⟨hi, hpos, hex⟩
    simp only [hi, ↓reduceDIte, hpos, hex, and_self]

private theorem mem_succ_idxs_iff (L : List (V × Bool)) (explicit : V → C → Bool) (pos : ℕ)
    (x : C) (i : ℕ) :
    i ∈ (List.range L.length).filter (fun i =>
      decide (pos < i) && if h : i < L.length then explicit (L[i]'h).1 x else false) ↔
    ∃ hi : i < L.length, pos < i ∧ explicit (L[i]'hi).1 x = true := by
  simp only [List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hi, hpos, h3⟩
    simp only [hi, ↓reduceDIte] at h3
    exact ⟨hi, hpos, h3⟩
  · rintro ⟨hi, hpos, hex⟩
    simp only [hi, ↓reduceDIte, hpos, hex, and_self]

/-- Characterization of `eulerPredAt L explicit pos x = some u`: `u` is the node at the maximum
index `i < pos` with `explicit L[i].1 x = true`. -/
theorem eulerPredAt_eq_some_iff (L : List (V × Bool)) (explicit : V → C → Bool) (pos : ℕ) (x : C)
    (u : V) :
    eulerPredAt L explicit pos x = some u ↔
      ∃ (i : ℕ) (hi : i < L.length), i < pos ∧ explicit (L[i]'hi).1 x = true ∧
        (L[i]'hi).1 = u ∧
        ∀ (j : ℕ) (hj : j < L.length), j < pos → explicit (L[j]'hj).1 x = true → j ≤ i := by
  let idxs := (List.range (min pos L.length)).filter (fun i =>
    if h : i < L.length then explicit (L[i]'h).1 x else false)
  have hsorted : idxs.Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  change (match idxs.getLast? with | none => none | some i => (L[i]?).map Prod.fst) = some u ↔ _
  constructor
  · intro h
    cases hlast : idxs.getLast? with
    | none => rw [hlast] at h; cases h
    | some i =>
      rw [hlast] at h
      have hmem : i ∈ idxs := List.mem_of_getLast? hlast
      obtain ⟨hi, hipos, hiex⟩ := (mem_pred_idxs_iff L explicit pos x i).mp hmem
      have hget : (L[i]?).map Prod.fst = some (L[i]'hi).1 := by
        simp [List.getElem?_eq_getElem hi]
      dsimp only at h
      rw [hget] at h
      refine ⟨i, hi, hipos, hiex, Option.some.inj h, fun j hj hjpos hjex => ?_⟩
      have hjmem : j ∈ idxs := (mem_pred_idxs_iff L explicit pos x j).mpr ⟨hj, hjpos, hjex⟩
      have hne : idxs ≠ [] := List.ne_nil_of_mem hmem
      have hi_eq : idxs.getLast hne = i := by
        rw [List.getLast?_eq_some_getLast hne] at hlast
        exact Option.some.inj hlast
      by_cases hji : j = i
      · omega
      · have hsplit : idxs.dropLast ++ [i] = idxs := by
          rw [← hi_eq]; exact List.dropLast_append_getLast hne
        have hjdl : j ∈ idxs.dropLast := by
          have hjmem' : j ∈ idxs.dropLast ++ [i] := hsplit.symm ▸ hjmem
          rcases List.mem_append.mp hjmem' with h1 | h2
          · exact h1
          · exact absurd (List.mem_singleton.mp h2) hji
        have hpw : (idxs.dropLast ++ [i]).Pairwise (· < ·) := hsplit.symm ▸ hsorted
        exact le_of_lt ((List.pairwise_append.mp hpw).2.2 j hjdl i (List.mem_singleton_self i))
  · rintro ⟨i, hi, hipos, hiex, rfl, hmax⟩
    have himem : i ∈ idxs := (mem_pred_idxs_iff L explicit pos x i).mpr ⟨hi, hipos, hiex⟩
    have hne : idxs ≠ [] := List.ne_nil_of_mem himem
    have hlast_eq : idxs.getLast hne = i := by
      have hm := List.getLast_mem hne
      obtain ⟨hk, hkpos, hkex⟩ := (mem_pred_idxs_iff L explicit pos x _).mp hm
      have h1 : idxs.getLast hne ≤ i := hmax _ hk hkpos hkex
      have h2 : i ≤ idxs.getLast hne := by
        by_cases heq : i = idxs.getLast hne
        · omega
        · have hsplit := List.dropLast_append_getLast hne
          have hidl : i ∈ idxs.dropLast := by
            have himem' : i ∈ idxs.dropLast ++ [idxs.getLast hne] := hsplit.symm ▸ himem
            rcases List.mem_append.mp himem' with h1 | h2
            · exact h1
            · exact absurd (List.mem_singleton.mp h2) heq
          have hpw : (idxs.dropLast ++ [idxs.getLast hne]).Pairwise (· < ·) := hsplit.symm ▸ hsorted
          exact le_of_lt ((List.pairwise_append.mp hpw).2.2 i hidl _ (List.mem_singleton_self _))
      exact le_antisymm h1 h2
    rw [List.getLast?_eq_some_getLast hne, hlast_eq]
    simp [List.getElem?_eq_getElem hi]

/-- Characterization of `eulerPredAt L explicit pos x = none`. -/
theorem eulerPredAt_eq_none_iff (L : List (V × Bool)) (explicit : V → C → Bool) (pos : ℕ) (x : C) :
    eulerPredAt L explicit pos x = none ↔
      ∀ (i : ℕ) (hi : i < L.length), i < pos → explicit (L[i]'hi).1 x = false := by
  let idxs := (List.range (min pos L.length)).filter (fun i =>
    if h : i < L.length then explicit (L[i]'h).1 x else false)
  change (match idxs.getLast? with | none => none | some i => (L[i]?).map Prod.fst) = none ↔ _
  constructor
  · intro h i hi hipos
    cases hex : explicit (L[i]'hi).1 x
    · rfl
    · exfalso
      have hm : i ∈ idxs := (mem_pred_idxs_iff L explicit pos x i).mpr ⟨hi, hipos, hex⟩
      have hne : idxs ≠ [] := List.ne_nil_of_mem hm
      rw [List.getLast?_eq_some_getLast hne] at h
      have hlt : idxs.getLast hne < L.length :=
        ((mem_pred_idxs_iff L explicit pos x _).mp (List.getLast_mem hne)).1
      simp [List.getElem?_eq_getElem hlt] at h
  · intro hall
    have hempty : idxs = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i hi
      obtain ⟨hlt, hpos, hex⟩ := (mem_pred_idxs_iff L explicit pos x i).mp hi
      have := hall i hlt hpos
      simp [this] at hex
    simp [hempty]

/-- Characterization of `eulerSuccAt L explicit pos x = some u`: `u` is the node at the minimum
index `i > pos` with `explicit L[i].1 x = true`. -/
theorem eulerSuccAt_eq_some_iff (L : List (V × Bool)) (explicit : V → C → Bool) (pos : ℕ) (x : C)
    (u : V) :
    eulerSuccAt L explicit pos x = some u ↔
      ∃ (i : ℕ) (hi : i < L.length), pos < i ∧ explicit (L[i]'hi).1 x = true ∧
        (L[i]'hi).1 = u ∧
        ∀ (j : ℕ) (hj : j < L.length), pos < j → explicit (L[j]'hj).1 x = true → i ≤ j := by
  let idxs := (List.range L.length).filter (fun i =>
    decide (pos < i) && if h : i < L.length then explicit (L[i]'h).1 x else false)
  have hsorted : idxs.Pairwise (· < ·) :=
    List.Pairwise.filter _ List.pairwise_lt_range
  change (match idxs.head? with | none => none | some i => (L[i]?).map Prod.fst) = some u ↔ _
  constructor
  · intro h
    cases hhead : idxs.head? with
    | none => rw [hhead] at h; cases h
    | some i =>
      rw [hhead] at h
      have hmem : i ∈ idxs := List.mem_of_head? hhead
      obtain ⟨hi, hipos, hiex⟩ := (mem_succ_idxs_iff L explicit pos x i).mp hmem
      have hget : (L[i]?).map Prod.fst = some (L[i]'hi).1 := by
        simp [List.getElem?_eq_getElem hi]
      dsimp only at h
      rw [hget] at h
      refine ⟨i, hi, hipos, hiex, Option.some.inj h, fun j hj hjpos hjex => ?_⟩
      have hjmem : j ∈ idxs := (mem_succ_idxs_iff L explicit pos x j).mpr ⟨hj, hjpos, hjex⟩
      cases hidxs : idxs with
      | nil => rw [hidxs] at hhead; simp at hhead
      | cons a tl =>
        rw [hidxs] at hhead hjmem hsorted
        simp only [List.head?_cons, Option.some.injEq] at hhead
        subst hhead
        rcases List.mem_cons.mp hjmem with rfl | hjtl
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hsorted).1 j hjtl)
  · rintro ⟨i, hi, hipos, hiex, rfl, hmin⟩
    have himem : i ∈ idxs := (mem_succ_idxs_iff L explicit pos x i).mpr ⟨hi, hipos, hiex⟩
    cases hidxs : idxs with
    | nil => rw [hidxs] at himem; simp at himem
    | cons a tl =>
      rw [hidxs] at himem hsorted
      have hamem : a ∈ idxs := by rw [hidxs]; exact List.mem_cons_self
      obtain ⟨ha, hapos, haex⟩ := (mem_succ_idxs_iff L explicit pos x a).mp hamem
      have h1 : i ≤ a := hmin a ha hapos haex
      have h2 : a ≤ i := by
        rcases List.mem_cons.mp himem with rfl | hitl
        · exact le_rfl
        · exact le_of_lt ((List.pairwise_cons.mp hsorted).1 i hitl)
      have haeq : a = i := le_antisymm h2 h1
      subst haeq
      simp [List.getElem?_eq_getElem hi]

/-- Characterization of `eulerSuccAt L explicit pos x = none`. -/
theorem eulerSuccAt_eq_none_iff (L : List (V × Bool)) (explicit : V → C → Bool) (pos : ℕ) (x : C) :
    eulerSuccAt L explicit pos x = none ↔
      ∀ (i : ℕ) (hi : i < L.length), pos < i → explicit (L[i]'hi).1 x = false := by
  let idxs := (List.range L.length).filter (fun i =>
    decide (pos < i) && if h : i < L.length then explicit (L[i]'h).1 x else false)
  change (match idxs.head? with | none => none | some i => (L[i]?).map Prod.fst) = none ↔ _
  constructor
  · intro h i hi hipos
    cases hex : explicit (L[i]'hi).1 x
    · rfl
    · exfalso
      have hm : i ∈ idxs := (mem_succ_idxs_iff L explicit pos x i).mpr ⟨hi, hipos, hex⟩
      cases hidxs : idxs with
      | nil => rw [hidxs] at hm; simp at hm
      | cons a tl =>
        rw [hidxs] at h
        have ha : a ∈ idxs := by rw [hidxs]; exact List.mem_cons_self
        have hlt : a < L.length := ((mem_succ_idxs_iff L explicit pos x a).mp ha).1
        simp [List.getElem?_eq_getElem hlt] at h
  · intro hall
    have hempty : idxs = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro i hi
      obtain ⟨hlt, hpos, hex⟩ := (mem_succ_idxs_iff L explicit pos x i).mp hi
      have := hall i hlt hpos
      simp [this] at hex
    simp [hempty]

/-! ## Euler tour indices (`findIdx`-based, diamond-free) and Lemma 2 (`lem:KN`) -/

private theorem findIdx_eq_of_split {α : Type u} [DecidableEq α] {l pre mid suf : List α} {x : α}
    (hnd : l.Nodup) (hsplit : l = pre ++ mid ++ suf) (hx : x ∈ mid) :
    l.findIdx (fun y => decide (y = x)) = pre.length + mid.findIdx (fun y => decide (y = x)) := by
  have h1 : pre ++ mid ++ suf = pre ++ (mid ++ suf) := List.append_assoc pre mid suf
  rw [hsplit, h1] at hnd ⊢
  have hnot_pre : ∀ y ∈ pre, decide (y = x) = false := by
    intro y hy
    simp only [decide_eq_false_iff_not]
    intro heq
    subst heq
    exact (List.nodup_append.mp hnd).2.2 y hy y (List.mem_append_left suf hx) rfl
  have hex_mid : ∃ y ∈ mid, decide (y = x) = true := ⟨x, hx, decide_eq_true rfl⟩
  have hrec : ∀ a b : List α, (∀ y ∈ a, decide (y = x) = false) →
      (a ++ b).findIdx (fun y => decide (y = x)) =
        a.length + b.findIdx (fun y => decide (y = x)) := by
    intro a b ha
    induction a with
    | nil => simp
    | cons h tl ih =>
      simp only [List.cons_append, List.findIdx_cons, List.length_cons,
        ha h List.mem_cons_self, Bool.false_eq_true, ↓reduceIte]
      rw [ih (fun y hy => ha y (List.mem_cons_of_mem h hy))]
      omega
  have hrec2 : ∀ a b : List α, (∃ y ∈ a, decide (y = x) = true) →
      (a ++ b).findIdx (fun y => decide (y = x)) = a.findIdx (fun y => decide (y = x)) := by
    intro a b ha
    induction a with
    | nil => obtain ⟨_, h, _⟩ := ha; simp at h
    | cons h tl ih =>
      simp only [List.cons_append, List.findIdx_cons]
      cases hc : decide (h = x)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have htl : ∃ y ∈ tl, decide (y = x) = true := by
          obtain ⟨y, hy, hyx⟩ := ha
          rcases List.mem_cons.mp hy with rfl | hytl
          · simp [hc] at hyx
          · exact ⟨y, hytl, hyx⟩
        rw [ih htl]
      · simp
  rw [hrec pre (mid ++ suf) hnot_pre, hrec2 mid suf hex_mid]

private theorem findIdx_lt_length_of_mem {α : Type u} [DecidableEq α] {l : List α} {x : α}
    (hx : x ∈ l) : l.findIdx (fun y => decide (y = x)) < l.length :=
  List.findIdx_lt_length.mpr ⟨x, hx, decide_eq_true rfl⟩

private theorem getElem_findIdx_eq {α : Type u} [DecidableEq α] {l : List α} {x : α}
    (h : l.findIdx (fun y => decide (y = x)) < l.length) :
    l[l.findIdx (fun y => decide (y = x))]'h = x :=
  of_decide_eq_true (List.findIdx_getElem (w := h))

private theorem findIdx_getElem_of_nodup {α : Type u} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (i : ℕ) (hi : i < l.length) : l.findIdx (fun y => decide (y = l[i]'hi)) = i := by
  have hlt : l.findIdx (fun y => decide (y = l[i]'hi)) < l.length :=
    findIdx_lt_length_of_mem (List.getElem_mem hi)
  have heq : l[l.findIdx (fun y => decide (y = l[i]'hi))]'hlt = l[i]'hi := getElem_findIdx_eq hlt
  exact (List.Nodup.getElem_inj_iff hnd).mp heq

section Decidable

variable [DecidableEq V]

/-- Index of the first visit (entry) `(v, false)` of `v` in `t.eulerTour`. -/
def entryIdx (t : RTree V) (v : V) : ℕ :=
  t.eulerTour.findIdx (fun p => decide (p = (v, false)))

/-- Index of the last visit (exit) `(v, true)` of `v` in `t.eulerTour`. -/
def exitIdx (t : RTree V) (v : V) : ℕ :=
  t.eulerTour.findIdx (fun p => decide (p = (v, true)))

/-- For every subtree `sub` of a duplicate-free tree `t`, its Euler tour occupies the exact
contiguous index interval `[entryIdx t sub.root, exitIdx t sub.root]`. -/
theorem IsSubtree.euler_interval_spec {t sub : RTree V} (ht : t.Nodup) (hsub : IsSubtree t sub) :
    entryIdx t sub.root < exitIdx t sub.root ∧
    exitIdx t sub.root < t.eulerTour.length ∧
    (∀ x, x ∈ sub.nodes →
      entryIdx t sub.root ≤ entryIdx t x ∧ exitIdx t x ≤ exitIdx t sub.root) ∧
    (∀ i (hi : i < t.eulerTour.length),
      entryIdx t sub.root ≤ i → i ≤ exitIdx t sub.root → (t.eulerTour[i]'hi).1 ∈ sub.nodes) := by
  obtain ⟨pre, suf, hsplit⟩ := hsub.exists_eulerTour_split
  have hnd : t.eulerTour.Nodup := eulerTour_nodup ht
  have hentry_sub : sub.eulerTour.findIdx (fun p => decide (p = (sub.root, false))) = 0 := by
    cases sub with
    | node r cs =>
      rw [root, eulerTour, List.cons_append, List.findIdx_cons]
      simp
  have hexit_sub :
      sub.eulerTour.findIdx (fun p => decide (p = (sub.root, true))) =
        sub.eulerTour.length - 1 := by
    have hsub_nd := eulerTour_nodup (hsub.nodup ht)
    have hlt_last : sub.eulerTour.length - 1 < sub.eulerTour.length := by
      cases sub with
      | node r cs => simp [eulerTour]
    have hget_last : sub.eulerTour[sub.eulerTour.length - 1]'hlt_last = (sub.root, true) := by
      cases sub with
      | node r cs =>
        simp only [root, eulerTour]
        have hlen : ((r, false) :: cs.flatMap eulerTour ++ [(r, true)]).length - 1 =
            ((r, false) :: cs.flatMap eulerTour).length := by simp
        rw [List.getElem_append_right (by omega)]
        simp
    have h1 := findIdx_getElem_of_nodup hsub_nd (sub.eulerTour.length - 1) hlt_last
    simpa [hget_last] using h1
  have hentry_eq : entryIdx t sub.root = pre.length := by
    have h1 := findIdx_eq_of_split hnd hsplit
      ((mem_eulerTour_iff sub sub.root false).mpr (root_mem_nodes sub))
    simpa [entryIdx, hentry_sub] using h1
  have hexit_eq : exitIdx t sub.root = pre.length + (sub.eulerTour.length - 1) := by
    have h1 := findIdx_eq_of_split hnd hsplit
      ((mem_eulerTour_iff sub sub.root true).mpr (root_mem_nodes sub))
    simpa [exitIdx, hexit_sub] using h1
  have hsub_len : 2 ≤ sub.eulerTour.length := by
    cases sub with
    | node r cs => simp [eulerTour]
  have ht_len : t.eulerTour.length = pre.length + sub.eulerTour.length + suf.length := by
    rw [hsplit, List.length_append, List.length_append]
  refine ⟨by omega, by omega, ?_, ?_⟩
  · intro x hx
    have hxf : (x, false) ∈ sub.eulerTour := (mem_eulerTour_iff sub x false).mpr hx
    have hxt : (x, true) ∈ sub.eulerTour := (mem_eulerTour_iff sub x true).mpr hx
    have h1 : entryIdx t x =
        pre.length + sub.eulerTour.findIdx (fun p => decide (p = (x, false))) :=
      findIdx_eq_of_split hnd hsplit hxf
    have h2 : exitIdx t x =
        pre.length + sub.eulerTour.findIdx (fun p => decide (p = (x, true))) :=
      findIdx_eq_of_split hnd hsplit hxt
    have hlt : sub.eulerTour.findIdx (fun p => decide (p = (x, true))) < sub.eulerTour.length :=
      findIdx_lt_length_of_mem hxt
    omega
  · intro i hi hle₁ hle₂
    have hmem : t.eulerTour[i]'hi ∈ sub.eulerTour := by
      have hi' : i - pre.length < sub.eulerTour.length := by omega
      have hget : t.eulerTour[i]'hi = sub.eulerTour[i - pre.length]'hi' := by
        have h3 : (pre ++ sub.eulerTour ++ suf)[i]'(by rw [← hsplit]; exact hi) =
            sub.eulerTour[i - pre.length]'hi' := by
          rw [List.getElem_append_left (by rw [List.length_append]; omega)]
          rw [List.getElem_append_right (by omega)]
        simpa [hsplit] using h3
      rw [hget]
      exact List.getElem_mem hi'
    exact (mem_eulerTour_iff sub (t.eulerTour[i]'hi).1 (t.eulerTour[i]'hi).2).mp hmem

/-- For any node `u ∈ t.nodes`, `entryIdx t u < exitIdx t u < t.eulerTour.length`. -/
theorem entryIdx_lt_exitIdx {t : RTree V} (ht : t.Nodup) {u : V} (hu : u ∈ t.nodes) :
    entryIdx t u < exitIdx t u ∧ exitIdx t u < t.eulerTour.length := by
  obtain ⟨sub, hsub, rfl⟩ := exists_isSubtree_of_mem_nodes hu
  have h := hsub.euler_interval_spec ht
  exact ⟨h.1, h.2.1⟩

/-- The element at `entryIdx t u` is `(u, false)`. -/
theorem getElem_entryIdx {t : RTree V} (ht : t.Nodup) {u : V} (hu : u ∈ t.nodes) :
    t.eulerTour[entryIdx t u]'(by have := entryIdx_lt_exitIdx ht hu; omega) = (u, false) := by
  dsimp only [entryIdx]
  exact getElem_findIdx_eq (by
    have := entryIdx_lt_exitIdx ht hu
    dsimp only [entryIdx] at this
    omega)

/-- The element at `exitIdx t u` is `(u, true)`. -/
theorem getElem_exitIdx {t : RTree V} (ht : t.Nodup) {u : V} (hu : u ∈ t.nodes) :
    t.eulerTour[exitIdx t u]'(entryIdx_lt_exitIdx ht hu).2 = (u, true) := by
  dsimp only [exitIdx]
  exact getElem_findIdx_eq (entryIdx_lt_exitIdx ht hu).2

/-- **Euler tour interval characterization of ancestry**: for `u, v ∈ t.nodes`, `u` is an ancestor
of `v` iff `[entryIdx t v, exitIdx t v] ⊆ [entryIdx t u, exitIdx t u]`. -/
theorem isAncestor_iff_euler_interval {t : RTree V} (ht : t.Nodup) {u v : V}
    (hu : u ∈ t.nodes) (hv : v ∈ t.nodes) :
    t.IsAncestor u v ↔ entryIdx t u ≤ entryIdx t v ∧ exitIdx t v ≤ exitIdx t u := by
  obtain ⟨sub, hsub, rfl⟩ := exists_isSubtree_of_mem_nodes hu
  have hspec := hsub.euler_interval_spec ht
  constructor
  · intro hanc
    obtain ⟨sub', hsub', hr', hv'⟩ := hanc
    have heq : sub' = sub := IsSubtree.eq_of_root_eq ht hsub' hsub hr'
    subst heq
    exact hspec.2.2.1 v hv'
  · rintro ⟨hle1, hle2⟩
    have hv_lt := entryIdx_lt_exitIdx ht hv
    have hget := getElem_entryIdx ht hv
    have hmem : (t.eulerTour[entryIdx t v]'(by omega)).1 ∈ sub.nodes :=
      hspec.2.2.2 (entryIdx t v) (by omega) hle1 (by omega)
    rw [hget] at hmem
    exact ⟨sub, hsub, rfl, hmem⟩

/-- An index `i` lies in `[entryIdx t u, exitIdx t u]` iff the node visited at index `i` has `u`
as an ancestor. -/
theorem isAncestor_getElem_eulerTour_iff {t : RTree V} (ht : t.Nodup) {u : V} (hu : u ∈ t.nodes)
    {i : ℕ} (hi : i < t.eulerTour.length) :
    t.IsAncestor u (t.eulerTour[i]'hi).1 ↔ entryIdx t u ≤ i ∧ i ≤ exitIdx t u := by
  obtain ⟨sub, hsub, rfl⟩ := exists_isSubtree_of_mem_nodes hu
  have hspec := hsub.euler_interval_spec ht
  have hnd : t.eulerTour.Nodup := eulerTour_nodup ht
  constructor
  · intro hanc
    obtain ⟨sub', hsub', hr', hmem⟩ := hanc
    have heq : sub' = sub := IsSubtree.eq_of_root_eq ht hsub' hsub hr'
    subst heq
    have hv := hspec.2.2.1 _ hmem
    have hidx : i = t.eulerTour.findIdx (fun p => decide (p = t.eulerTour[i]'hi)) :=
      (findIdx_getElem_of_nodup hnd i hi).symm
    have hlt := (entryIdx_lt_exitIdx ht (hsub.nodes_subset _ hmem)).1
    cases hb : (t.eulerTour[i]'hi).2 with
    | false =>
      have hpair : t.eulerTour[i]'hi = ((t.eulerTour[i]'hi).1, false) := Prod.ext rfl hb
      have hieq : i = entryIdx t (t.eulerTour[i]'hi).1 := by
        rw [entryIdx, ← hpair]
        exact hidx
      omega
    | true =>
      have hpair : t.eulerTour[i]'hi = ((t.eulerTour[i]'hi).1, true) := Prod.ext rfl hb
      have hieq : i = exitIdx t (t.eulerTour[i]'hi).1 := by
        rw [exitIdx, ← hpair]
        exact hidx
      omega
  · rintro ⟨h1, h2⟩
    exact ⟨sub, hsub, rfl, hspec.2.2.2 i hi h1 h2⟩

/-- Any two Euler tour intervals in a tree are either nested or disjoint. -/
theorem euler_interval_nested_or_disjoint {t : RTree V} (ht : t.Nodup) {u v : V}
    (hu : u ∈ t.nodes) (hv : v ∈ t.nodes) :
    t.IsAncestor u v ∨ t.IsAncestor v u ∨
      exitIdx t u < entryIdx t v ∨ exitIdx t v < entryIdx t u := by
  have hu_lt := entryIdx_lt_exitIdx ht hu
  have hv_lt := entryIdx_lt_exitIdx ht hv
  have hget_v := getElem_entryIdx ht hv
  have hget_u := getElem_entryIdx ht hu
  by_cases h1 : entryIdx t u ≤ entryIdx t v
  · by_cases h2 : entryIdx t v ≤ exitIdx t u
    · left
      have hanc := (isAncestor_getElem_eulerTour_iff ht hu (i := entryIdx t v) (by omega)).mpr
        ⟨h1, h2⟩
      simpa [hget_v] using hanc
    · right; right; left; omega
  · by_cases h2 : entryIdx t u ≤ exitIdx t v
    · right; left
      have hanc := (isAncestor_getElem_eulerTour_iff ht hv (i := entryIdx t u) (by omega)).mpr
        ⟨by omega, h2⟩
      simpa [hget_u] using hanc
    · right; right; right; omega

/-- Among two ancestors of `lam`, `a` is an ancestor of `b` iff `entryIdx t a ≤ entryIdx t b`. -/
theorem isAncestor_iff_entryIdx_le_of_common_desc {t : RTree V} (ht : t.Nodup) {a b lam : V}
    (ha : t.IsAncestor a lam) (hb : t.IsAncestor b lam) :
    t.IsAncestor a b ↔ entryIdx t a ≤ entryIdx t b := by
  have hlam : lam ∈ t.nodes := ha.mem_right
  have ha_iv := (isAncestor_iff_euler_interval ht ha.mem_left hlam).mp ha
  have hb_iv := (isAncestor_iff_euler_interval ht hb.mem_left hlam).mp hb
  have hlam_lt := entryIdx_lt_exitIdx ht hlam
  have hcomp : t.IsAncestor a b ∨ t.IsAncestor b a := by
    rcases euler_interval_nested_or_disjoint ht ha.mem_left hb.mem_left with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · omega
    · omega
  constructor
  · intro hab
    exact ((isAncestor_iff_euler_interval ht ha.mem_left hb.mem_left).mp hab).1
  · intro hle
    rcases hcomp with hab | hba
    · exact hab
    · have hle' := ((isAncestor_iff_euler_interval ht hb.mem_left ha.mem_left).mp hba).1
      have heq_idx : entryIdx t a = entryIdx t b := le_antisymm hle hle'
      have hga := getElem_entryIdx ht ha.mem_left
      have hgb := getElem_entryIdx ht hb.mem_left
      have hab_eq : a = b := by
        have h1 : (a, false) = (b, false) := by
          rw [← hga, ← hgb]
          congr 1
        exact (Prod.mk.inj h1).1
      subst hab_eq
      exact isAncestor_refl ha.mem_left

/-- Colored predecessor `L.pred(lam, x)` on `t.eulerTour`. -/
def eulerPred (t : RTree V) (explicit : V → C → Bool) (lam : V) (x : C) : Option V :=
  eulerPredAt t.eulerTour explicit (entryIdx t lam) x

/-- Colored successor `L.succ(lam, x)` on `t.eulerTour`. -/
def eulerSucc (t : RTree V) (explicit : V → C → Bool) (lam : V) (x : C) : Option V :=
  eulerSuccAt t.eulerTour explicit (exitIdx t lam) x

theorem eulerPred_eq_eulerPredAt (t : RTree V) (explicit : V → C → Bool) (lam : V) (x : C) :
    eulerPred t explicit lam x = eulerPredAt t.eulerTour explicit (entryIdx t lam) x := by
  rfl

theorem eulerSucc_eq_eulerSuccAt (t : RTree V) (explicit : V → C → Bool) (lam : V) (x : C) :
    eulerSucc t explicit lam x = eulerSuccAt t.eulerTour explicit (exitIdx t lam) x := by
  rfl

/-- Unambiguity of `pred` and `succ` when `lam` is not `x`-colored (`main.tex` line 327):
measuring from the first visit (`entryIdx`) and the last visit (`exitIdx`) of `lam` give the
exact same predecessor and successor. -/
theorem euler_pred_succ_unambiguous {t : RTree V} (ht : t.Nodup) (explicit : V → C → Bool)
    {lam : V} {x : C} (hlam : lam ∈ t.nodes)
    (hnot : ¬ IsColored t (fun v c => explicit v c = true) lam x) :
    eulerPredAt t.eulerTour explicit (entryIdx t lam) x =
      eulerPredAt t.eulerTour explicit (exitIdx t lam) x ∧
    eulerSuccAt t.eulerTour explicit (entryIdx t lam) x =
      eulerSuccAt t.eulerTour explicit (exitIdx t lam) x := by
  have hlt := entryIdx_lt_exitIdx ht hlam
  have hno_mid : ∀ (i : ℕ) (hi : i < t.eulerTour.length),
      entryIdx t lam ≤ i → i ≤ exitIdx t lam → explicit (t.eulerTour[i]'hi).1 x = false := by
    intro i hi h1 h2
    cases hex : explicit (t.eulerTour[i]'hi).1 x
    · rfl
    · exfalso
      have hanc := (isAncestor_getElem_eulerTour_iff ht hlam hi).mpr ⟨h1, h2⟩
      exact hnot ⟨(t.eulerTour[i]'hi).1, hanc, hex⟩
  constructor
  · cases h1 : eulerPredAt t.eulerTour explicit (entryIdx t lam) x with
    | none =>
      symm
      rw [eulerPredAt_eq_none_iff]
      intro i hi hix
      by_cases hlt' : i < entryIdx t lam
      · exact (eulerPredAt_eq_none_iff ..).mp h1 i hi hlt'
      · exact hno_mid i hi (by omega) (by omega)
    | some u =>
      symm
      obtain ⟨i, hi, hipos, hiex, rfl, hmax⟩ := (eulerPredAt_eq_some_iff ..).mp h1
      rw [eulerPredAt_eq_some_iff]
      refine ⟨i, hi, by omega, hiex, rfl, fun j hj hjx hjex => ?_⟩
      by_cases hlt' : j < entryIdx t lam
      · exact hmax j hj hlt' hjex
      · exfalso
        have := hno_mid j hj (by omega) (by omega)
        simp [this] at hjex
  · cases h2 : eulerSuccAt t.eulerTour explicit (exitIdx t lam) x with
    | none =>
      rw [eulerSuccAt_eq_none_iff]
      intro i hi hie
      by_cases hgt : exitIdx t lam < i
      · exact (eulerSuccAt_eq_none_iff ..).mp h2 i hi hgt
      · exact hno_mid i hi (by omega) (by omega)
    | some u =>
      obtain ⟨i, hi, hipos, hiex, rfl, hmin⟩ := (eulerSuccAt_eq_some_iff ..).mp h2
      rw [eulerSuccAt_eq_some_iff]
      refine ⟨i, hi, by omega, hiex, rfl, fun j hj hje hjex => ?_⟩
      by_cases hgt : exitIdx t lam < j
      · exact hmin j hj hgt hjex
      · exfalso
        have := hno_mid j hj (by omega) (by omega)
        simp [this] at hjex

end Decidable

/-- Two ancestors of the same node `lam` are always comparable in the ancestor order. -/
theorem ancestors_comparable {t : RTree V} (ht : t.Nodup) {a b lam : V}
    (ha : t.IsAncestor a lam) (hb : t.IsAncestor b lam) :
    t.IsAncestor a b ∨ t.IsAncestor b a := by
  classical
  have hlam : lam ∈ t.nodes := ha.mem_right
  have ha_iv := (isAncestor_iff_euler_interval ht ha.mem_left hlam).mp ha
  have hb_iv := (isAncestor_iff_euler_interval ht hb.mem_left hlam).mp hb
  have hlam_lt := entryIdx_lt_exitIdx ht hlam
  rcases euler_interval_nested_or_disjoint ht ha.mem_left hb.mem_left with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · omega
  · omega

/-- Every pair of nodes `u, v ∈ t.nodes` in a duplicate-free tree has a unique lowest common
ancestor. -/
theorem exists_unique_isLCA {t : RTree V} (ht : t.Nodup) {u v : V}
    (hu : u ∈ t.nodes) (hv : v ∈ t.nodes) : ∃! a : V, t.IsLCA u v a := by
  classical
  let S : Finset V := t.nodes.toFinset.filter (fun w => t.IsAncestor w u ∧ t.IsAncestor w v)
  have hS_ne : S.Nonempty :=
    ⟨t.root, Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr (root_mem_nodes t), isAncestor_root hu, isAncestor_root hv⟩⟩
  obtain ⟨a, haS, hamax⟩ := Finset.exists_max_image S (entryIdx t) hS_ne
  have ha_anc : t.IsAncestor a u ∧ t.IsAncestor a v := (Finset.mem_filter.mp haS).2
  have hlca : t.IsLCA u v a := by
    refine ⟨ha_anc.1, ha_anc.2, fun w hwu hwv => ?_⟩
    have hwS : w ∈ S := Finset.mem_filter.mpr
      ⟨List.mem_toFinset.mpr hwu.mem_left, hwu, hwv⟩
    exact (isAncestor_iff_entryIdx_le_of_common_desc ht hwu ha_anc.1).mpr (hamax w hwS)
  exact ⟨a, hlca, fun a' ha' =>
    IsAncestor.antisymm ht (hlca.2.2 a' ha'.1 ha'.2.1) (ha'.2.2 a hlca.1 hlca.2.1)⟩

/-- Lowest common ancestor of `u` and `v` in `t` (returns `t.root` if either is not in `t`). -/
noncomputable def lca (t : RTree V) (u v : V) : V :=
  by
    classical
    exact if h : ∃ a, t.IsLCA u v a then Classical.choose h else t.root

/-- `t.lca u v` satisfies `t.IsLCA u v (t.lca u v)` for all `u, v ∈ t.nodes`. -/
theorem isLCA_lca {t : RTree V} (ht : t.Nodup) {u v : V} (hu : u ∈ t.nodes) (hv : v ∈ t.nodes) :
    t.IsLCA u v (t.lca u v) := by
  classical
  obtain ⟨a, ha, _⟩ := exists_unique_isLCA ht hu hv
  have hex : ∃ a, t.IsLCA u v a := ⟨a, ha⟩
  simp only [lca, hex, ↓reduceDIte]
  exact Classical.choose_spec hex

/-- `t.lca u v = a` iff `t.IsLCA u v a` (for `u, v ∈ t.nodes`). -/
theorem lca_eq_iff {t : RTree V} (ht : t.Nodup) {u v a : V}
    (hu : u ∈ t.nodes) (hv : v ∈ t.nodes) : t.lca u v = a ↔ t.IsLCA u v a := by
  have hlca := isLCA_lca ht hu hv
  constructor
  · rintro rfl; exact hlca
  · intro ha
    exact IsAncestor.antisymm ht (ha.2.2 _ hlca.1 hlca.2.1) (hlca.2.2 _ ha.1 ha.2.1)

section Lemma2

variable [DecidableEq V]

/-- The lowest (deepest) ancestor among the optional `lca(a_l, lam)` and `lca(lam, a_r)`. -/
noncomputable def lowestAncOpt (t : RTree V) (lam : V) (aL aR : Option V) : Option V :=
  match aL, aR with
  | none, none => none
  | some uL, none => some (t.lca uL lam)
  | none, some uR => some (t.lca lam uR)
  | some uL, some uR =>
    let l1 := t.lca uL lam
    let l2 := t.lca lam uR
    some (if entryIdx t l1 ≤ entryIdx t l2 then l2 else l1)

theorem lowestAncOpt_none_none (t : RTree V) (lam : V) :
    lowestAncOpt t lam none none = none := by
  rfl

theorem lowestAncOpt_some_none (t : RTree V) (lam uL : V) :
    lowestAncOpt t lam (some uL) none = some (t.lca uL lam) := by
  rfl

theorem lowestAncOpt_none_some (t : RTree V) (lam uR : V) :
    lowestAncOpt t lam none (some uR) = some (t.lca lam uR) := by
  rfl

theorem lowestAncOpt_some_some (t : RTree V) (lam uL uR : V) :
    lowestAncOpt t lam (some uL) (some uR) =
      some (if entryIdx t (t.lca uL lam) ≤ entryIdx t (t.lca lam uR)
        then t.lca lam uR else t.lca uL lam) := by
  rfl

/-- **Lemma 2** (`lem:KN`, Kucherov–Nekrich 2017 Lemma 5, `main.tex` lines 322–325):
For a node `lam` that is not `x`-colored, `lowestAncOpt t lam (eulerPred t explicit lam x)
(eulerSucc t explicit lam x) = some alpha` iff `alpha` is the lowest `x`-colored ancestor of
`lam`. -/
theorem lem_KN {t : RTree V} (ht : t.Nodup) (explicit : V → C → Bool) {lam alpha : V} {x : C}
    (hlam : lam ∈ t.nodes)
    (hnot : ¬ IsColored t (fun v c => explicit v c = true) lam x) :
    IsLowestColoredAncestor t (fun v c => explicit v c = true) lam x alpha ↔
      lowestAncOpt t lam
        (eulerPred t explicit lam x) (eulerSucc t explicit lam x) = some alpha := by
  have hlam_lt := entryIdx_lt_exitIdx ht hlam
  have hpred_anc : ∀ uL, eulerPred t explicit lam x = some uL →
      uL ∈ t.nodes ∧ explicit uL x = true ∧
      t.IsAncestor (t.lca uL lam) lam ∧
      IsColored t (fun v c => explicit v c = true) (t.lca uL lam) x := by
    intro uL hp
    obtain ⟨i, hi, _, hiex, rfl, _⟩ := (eulerPredAt_eq_some_iff ..).mp hp
    have huL : (t.eulerTour[i]'hi).1 ∈ t.nodes :=
      (mem_eulerTour_iff t _ _).mp (List.getElem_mem hi)
    have hlca := isLCA_lca ht huL hlam
    exact ⟨huL, hiex, hlca.2.1, ⟨_, hlca.1, hiex⟩⟩
  have hsucc_anc : ∀ uR, eulerSucc t explicit lam x = some uR →
      uR ∈ t.nodes ∧ explicit uR x = true ∧
      t.IsAncestor (t.lca lam uR) lam ∧
      IsColored t (fun v c => explicit v c = true) (t.lca lam uR) x := by
    intro uR hs
    obtain ⟨i, hi, _, hiex, rfl, _⟩ := (eulerSuccAt_eq_some_iff ..).mp hs
    have huR : (t.eulerTour[i]'hi).1 ∈ t.nodes :=
      (mem_eulerTour_iff t _ _).mp (List.getElem_mem hi)
    have hlca := isLCA_lca ht hlam huR
    exact ⟨huR, hiex, hlca.1, ⟨_, hlca.2.1, hiex⟩⟩
  have hcover : ∀ b, t.IsAncestor b lam →
      IsColored t (fun v c => explicit v c = true) b x →
      (∃ uL, eulerPred t explicit lam x = some uL ∧ t.IsAncestor b (t.lca uL lam)) ∨
      (∃ uR, eulerSucc t explicit lam x = some uR ∧ t.IsAncestor b (t.lca lam uR)) := by
    intro b hblam ⟨d, hbd, hdex⟩
    have hb_iv := (isAncestor_iff_euler_interval ht hblam.mem_left hlam).mp hblam
    have hd_lt := entryIdx_lt_exitIdx ht hbd.mem_right
    have hbd_iv := (isAncestor_iff_euler_interval ht hblam.mem_left hbd.mem_right).mp hbd
    have hnot_ld : ¬ t.IsAncestor lam d := fun hld => hnot ⟨d, hld, hdex⟩
    have hdl_or : entryIdx t d < entryIdx t lam ∨ exitIdx t lam < exitIdx t d := by
      rcases euler_interval_nested_or_disjoint ht hlam hbd.mem_right with h1 | h2 | h3 | h4
      · exact absurd h1 hnot_ld
      · have hiv := (isAncestor_iff_euler_interval ht hbd.mem_right hlam).mp h2
        have hneq : d ≠ lam := fun heq => hnot ⟨lam, isAncestor_refl hlam, heq ▸ hdex⟩
        have hlt_entry : entryIdx t d < entryIdx t lam := by
          rcases Nat.lt_or_eq_of_le hiv.1 with h | h
          · exact h
          · exfalso
            have h1 := getElem_entryIdx ht hbd.mem_right
            have h2 := getElem_entryIdx ht hlam
            have h3 : (d, false) = (lam, false) := by rw [← h1, ← h2]; congr 1
            exact hneq (Prod.mk.inj h3).1
        exact Or.inl hlt_entry
      · exact Or.inr (by omega)
      · exact Or.inl (by omega)
    rcases hdl_or with hd_left | hd_right
    · left
      have hge_d := getElem_entryIdx ht hbd.mem_right
      have hnot_none : eulerPred t explicit lam x ≠ none := by
        intro hnone
        have hfalse := (eulerPredAt_eq_none_iff ..).mp hnone (entryIdx t d) (by omega) hd_left
        simp [hge_d, hdex] at hfalse
      cases hp : eulerPred t explicit lam x with
      | none => exact absurd hp hnot_none
      | some uL =>
        obtain ⟨i, hi, hipos, hiex, rfl, hmax⟩ := (eulerPredAt_eq_some_iff ..).mp hp
        have hdi : entryIdx t d ≤ i :=
          hmax (entryIdx t d) (by omega) hd_left (by simp [hge_d, hdex])
        have hbuL : t.IsAncestor b (t.eulerTour[i]'hi).1 :=
          (isAncestor_getElem_eulerTour_iff ht hblam.mem_left hi).mpr ⟨by omega, by omega⟩
        have huL_mem : (t.eulerTour[i]'hi).1 ∈ t.nodes :=
          (mem_eulerTour_iff t _ _).mp (List.getElem_mem hi)
        exact ⟨_, rfl, (isLCA_lca ht huL_mem hlam).2.2 b hbuL hblam⟩
    · right
      have hge_d := getElem_exitIdx ht hbd.mem_right
      have hnot_none : eulerSucc t explicit lam x ≠ none := by
        intro hnone
        have hfalse := (eulerSuccAt_eq_none_iff ..).mp hnone (exitIdx t d) (by omega) hd_right
        simp [hge_d, hdex] at hfalse
      cases hs : eulerSucc t explicit lam x with
      | none => exact absurd hs hnot_none
      | some uR =>
        obtain ⟨i, hi, hipos, hiex, rfl, hmin⟩ := (eulerSuccAt_eq_some_iff ..).mp hs
        have hid : i ≤ exitIdx t d :=
          hmin (exitIdx t d) (by omega) hd_right (by simp [hge_d, hdex])
        have hbuR : t.IsAncestor b (t.eulerTour[i]'hi).1 :=
          (isAncestor_getElem_eulerTour_iff ht hblam.mem_left hi).mpr ⟨by omega, by omega⟩
        have huR_mem : (t.eulerTour[i]'hi).1 ∈ t.nodes :=
          (mem_eulerTour_iff t _ _).mp (List.getElem_mem hi)
        exact ⟨_, rfl, (isLCA_lca ht hlam huR_mem).2.2 b hblam hbuR⟩
  have hlowest_of_opt : ∀ a,
      lowestAncOpt t lam (eulerPred t explicit lam x) (eulerSucc t explicit lam x) = some a →
      IsLowestColoredAncestor t (fun v c => explicit v c = true) lam x a := by
    intro a hopt
    cases hp : eulerPred t explicit lam x with
    | none =>
      cases hs : eulerSucc t explicit lam x with
      | none => simp [lowestAncOpt, hp, hs] at hopt
      | some uR =>
        simp only [lowestAncOpt, hp, hs, Option.some.injEq] at hopt
        subst hopt
        obtain ⟨_, _, hanc, hcol⟩ := hsucc_anc uR hs
        refine ⟨hanc, hcol, fun b hblam hbcol => ?_⟩
        rcases hcover b hblam hbcol with ⟨_, hp', _⟩ | ⟨uR', hs', hbuR⟩
        · rw [hp] at hp'; cases hp'
        · rw [hs, Option.some.injEq] at hs'; subst hs'; exact hbuR
    | some uL =>
      cases hs : eulerSucc t explicit lam x with
      | none =>
        simp only [lowestAncOpt, hp, hs, Option.some.injEq] at hopt
        subst hopt
        obtain ⟨_, _, hanc, hcol⟩ := hpred_anc uL hp
        refine ⟨hanc, hcol, fun b hblam hbcol => ?_⟩
        rcases hcover b hblam hbcol with ⟨uL', hp', hbuL⟩ | ⟨_, hs', _⟩
        · rw [hp, Option.some.injEq] at hp'; subst hp'; exact hbuL
        · rw [hs] at hs'; cases hs'
      | some uR =>
        simp only [lowestAncOpt, hp, hs, Option.some.injEq] at hopt
        obtain ⟨_, _, hancL, hcolL⟩ := hpred_anc uL hp
        obtain ⟨_, _, hancR, hcolR⟩ := hsucc_anc uR hs
        by_cases hle : entryIdx t (t.lca uL lam) ≤ entryIdx t (t.lca lam uR)
        · simp only [hle, ↓reduceIte] at hopt
          subst hopt
          have hLR : t.IsAncestor (t.lca uL lam) (t.lca lam uR) :=
            (isAncestor_iff_entryIdx_le_of_common_desc ht hancL hancR).mpr hle
          refine ⟨hancR, hcolR, fun b hblam hbcol => ?_⟩
          rcases hcover b hblam hbcol with ⟨uL', hp', hbuL⟩ | ⟨uR', hs', hbuR⟩
          · rw [hp, Option.some.injEq] at hp'; subst hp'
            exact hbuL.trans ht hLR
          · rw [hs, Option.some.injEq] at hs'; subst hs'; exact hbuR
        · simp only [hle, ↓reduceIte] at hopt
          subst hopt
          have hRL : t.IsAncestor (t.lca lam uR) (t.lca uL lam) :=
            (isAncestor_iff_entryIdx_le_of_common_desc ht hancR hancL).mpr (by omega)
          refine ⟨hancL, hcolL, fun b hblam hbcol => ?_⟩
          rcases hcover b hblam hbcol with ⟨uL', hp', hbuL⟩ | ⟨uR', hs', hbuR⟩
          · rw [hp, Option.some.injEq] at hp'; subst hp'; exact hbuL
          · rw [hs, Option.some.injEq] at hs'; subst hs'
            exact hbuR.trans ht hRL
  constructor
  · intro hlow
    have hne : lowestAncOpt t lam (eulerPred t explicit lam x) (eulerSucc t explicit lam x) ≠
        none := by
      rcases hcover alpha hlow.1 hlow.2.1 with ⟨uL, hp, _⟩ | ⟨uR, hs, _⟩
      · cases hs : eulerSucc t explicit lam x <;> simp [lowestAncOpt, hp]
      · cases hp : eulerPred t explicit lam x <;> simp [lowestAncOpt, hs]
    cases hopt : lowestAncOpt t lam (eulerPred t explicit lam x) (eulerSucc t explicit lam x) with
    | none => exact absurd hopt hne
    | some a =>
      have ha := hlowest_of_opt a hopt
      have heq : a = alpha :=
        IsAncestor.antisymm ht (hlow.2.2 a ha.1 ha.2.1) (ha.2.2 alpha hlow.1 hlow.2.1)
      rw [heq]
  · exact hlowest_of_opt alpha

/-- Two-sided form of **Lemma 2** (`lem:KN`, `main.tex` lines 322–325): when both
`aL = L.pred(lam, x)` and `aR = L.succ(lam, x)` are defined, the lowest `x`-colored ancestor
`alpha` of `lam` is the lower (deeper) of `lca(aL, lam)` and `lca(lam, aR)`. -/
theorem lem_KN_two_sided {t : RTree V} (ht : t.Nodup) (explicit : V → C → Bool)
    {lam alpha aL aR : V} {x : C} (hlam : lam ∈ t.nodes)
    (hnot : ¬ IsColored t (fun v c => explicit v c = true) lam x)
    (hlow : IsLowestColoredAncestor t (fun v c => explicit v c = true) lam x alpha)
    (hL : eulerPred t explicit lam x = some aL)
    (hR : eulerSucc t explicit lam x = some aR) :
    (t.IsAncestor (t.lca aL lam) (t.lca lam aR) ∧ alpha = t.lca lam aR) ∨
    (t.IsAncestor (t.lca lam aR) (t.lca aL lam) ∧ alpha = t.lca aL lam) := by
  have hopt := (lem_KN ht explicit hlam hnot).mp hlow
  simp only [lowestAncOpt, hL, hR, Option.some.injEq] at hopt
  have huL : aL ∈ t.nodes := by
    obtain ⟨i, hi, _, _, rfl, _⟩ := (eulerPredAt_eq_some_iff ..).mp hL
    exact (mem_eulerTour_iff t _ _).mp (List.getElem_mem hi)
  have huR : aR ∈ t.nodes := by
    obtain ⟨i, hi, _, _, rfl, _⟩ := (eulerSuccAt_eq_some_iff ..).mp hR
    exact (mem_eulerTour_iff t _ _).mp (List.getElem_mem hi)
  have hancL := (isLCA_lca ht huL hlam).2.1
  have hancR := (isLCA_lca ht hlam huR).1
  by_cases hle : entryIdx t (t.lca aL lam) ≤ entryIdx t (t.lca lam aR)
  · left
    simp only [hle, ↓reduceIte] at hopt
    exact ⟨(isAncestor_iff_entryIdx_le_of_common_desc ht hancL hancR).mpr hle, hopt.symm⟩
  · right
    simp only [hle, ↓reduceIte] at hopt
    exact ⟨(isAncestor_iff_entryIdx_le_of_common_desc ht hancR hancL).mpr (by omega), hopt.symm⟩

end Lemma2

end RTree

end Papers.arxiv_2604_27548
