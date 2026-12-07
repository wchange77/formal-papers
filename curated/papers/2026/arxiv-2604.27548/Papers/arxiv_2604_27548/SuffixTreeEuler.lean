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

public import Papers.arxiv_2604_27548.SuffixTree
public import Papers.arxiv_2604_27548.EulerTour
import Mathlib.Data.List.Nodup

/-!
# Concrete Suffix Tree `RTree` and Euler Tour W-Link Queries

This module instantiates the concrete rooted tree and Euler tour machinery of `EulerTour.lean` on
the compacted suffix tree `ST(w)` from `SuffixTree.lean`, formalizing the end of Section 3.2 of
Köppl and Kucherov, *Smallest suffixient set maintenance in near-real-time* (`arXiv:2604.27548`,
`main.tex` lines 337–344).

## Main definitions

* `Papers.arxiv_2604_27548.RTree.suffixTreeRTree`: concrete `RTree (List α)` realization of the
  compacted suffix tree `ST(w)`.

## Main results

* `RTree.suffixTreeRTree_nodup`, `RTree.mem_suffixTreeRTree_nodes_iff`,
  `RTree.suffixTreeRTree_isAncestor_iff`: node labels and ancestry in `suffixTreeRTree w` coincide
  with `IsSTNode w` and prefix order.
* `RTree.suffixTree_isColored_hardWLink_iff`: hard W-link coloring induces exactly `HasWLink w` as
  its fringe coloring (`main.tex` lines 337–340).
* `RTree.suffixTree_lowestWLinkAncestor_eq_euler`: Lemma 2 applied to `ST(w)` recovers the lowest
  `x`-link ancestor `α` of the leaf `w` using only hard W-links.
* `RTree.suffixTree_softWLink_eq_eulerSucc`: Kucherov–Nekrich (2017) Theorem 1 (`main.tex` line
  341): a single `eulerSuccAt` query on hard `x`-links recovers the unique closest hard-`x`-link
  descendant `v` of a soft-`x`-link node `u`, yielding the soft W-link target `x :: v`.
-/

public section

namespace Papers.arxiv_2604_27548

namespace RTree

universe u

private theorem list_prefix_eq_of_length_eq {α : Type u} {a b : List α} (h : a <+: b)
    (hl : a.length = b.length) : a = b := by
  obtain ⟨r, rfl⟩ := h
  rw [List.length_append] at hl
  have hr : r = [] := List.eq_nil_of_length_eq_zero (by omega)
  simp [hr]

private theorem list_prefix_antisymm {α : Type u} {a b : List α} (h1 : a <+: b) (h2 : b <+: a) :
    a = b :=
  list_prefix_eq_of_length_eq h1 (le_antisymm h1.length_le h2.length_le)

section SuffixTreeBridge

variable {α : Type u} [DecidableEq α]

private noncomputable def buildSTAux (w : List α) : ℕ → List α → RTree (List α)
  | 0, u => .node u []
  | k + 1, u =>
    let cs := w.dedup.filterMap (fun c =>
      by
        classical
        exact if h : ∃ v, IsSTChild w u v ∧ (u ++ [c]) <+: v then
          some (buildSTAux w k (Classical.choose h))
        else none)
    .node u cs

/-- Concrete `RTree (List α)` realization of the compacted suffix tree `ST(w)`. -/
noncomputable def suffixTreeRTree (w : List α) : RTree (List α) :=
  buildSTAux w (w.length + 1) []

private theorem buildSTAux_spec {w : List α} {sent : α} (hw : HasUniqueSentinel w sent) :
    ∀ k u, IsSTNode w u → w.length - u.length < k →
      (buildSTAux w k u).root = u ∧
      (buildSTAux w k u).Nodup ∧
      (∀ v, v ∈ (buildSTAux w k u).nodes ↔ IsSTNode w v ∧ u <+: v) ∧
      (∀ x y, (buildSTAux w k u).IsAncestor x y ↔
        IsSTNode w x ∧ IsSTNode w y ∧ u <+: x ∧ x <+: y) := by
  intro k
  induction k with
  | zero => intro u _ hlt; omega
  | succ k ih =>
    intro u hu hlt
    have hchild_uniq : ∀ c v₁ v₂, IsSTChild w u v₁ → (u ++ [c]) <+: v₁ →
        IsSTChild w u v₂ → (u ++ [c]) <+: v₂ → v₁ = v₂ := by
      intro c v₁ v₂ hc₁ hp₁ hc₂ hp₂
      obtain ⟨_, hv₁, _, _, hmin₁⟩ := isSTChild_iff.mp hc₁
      obtain ⟨_, hv₂, _, _, hmin₂⟩ := isSTChild_iff.mp hc₂
      have hinf : (u ++ [c]) <:+: w := hp₁.isInfix.trans hv₁.isInfix
      obtain ⟨t, ht, _⟩ := exists_unique_isClosestDescendant hw hinf
      obtain ⟨ht_node, ht_pref, ht_min, _⟩ := isClosestDescendant_iff.mp ht
      have h1 : t = v₁ := by
        have htv := ht_min v₁ hv₁ hp₁
        rcases hmin₁ t ht_node ((List.prefix_append u [c]).trans ht_pref) htv with rfl | rfl
        · have := ht_pref.length_le
          simp only [List.length_append, List.length_singleton] at this
          omega
        · rfl
      have h2 : t = v₂ := by
        have htv := ht_min v₂ hv₂ hp₂
        rcases hmin₂ t ht_node ((List.prefix_append u [c]).trans ht_pref) htv with rfl | rfl
        · have := ht_pref.length_le
          simp only [List.length_append, List.length_singleton] at this
          omega
        · rfl
      exact h1.symm.trans h2
    classical
    let f : α → Option (RTree (List α)) := fun c =>
      if h : ∃ v, IsSTChild w u v ∧ (u ++ [c]) <+: v then
        some (buildSTAux w k (Classical.choose h))
      else none
    let cs := w.dedup.filterMap f
    have hbuild_eq : buildSTAux w (k + 1) u = .node u cs := rfl
    have hmem_cs : ∀ t', t' ∈ cs ↔ ∃ v, IsSTChild w u v ∧ t' = buildSTAux w k v := by
      intro t'
      simp only [cs, List.mem_filterMap, List.mem_dedup]
      constructor
      · rintro ⟨c, _, hsome⟩
        dsimp only [f] at hsome
        by_cases hex : ∃ v, IsSTChild w u v ∧ (u ++ [c]) <+: v
        · simp only [hex, ↓reduceDIte, Option.some.injEq] at hsome
          have hch := Classical.choose_spec hex
          exact ⟨Classical.choose hex, hch.1, hsome.symm⟩
        · simp only [hex, ↓reduceDIte] at hsome
          cases hsome
      · rintro ⟨v, hcv, rfl⟩
        obtain ⟨c, huc_v, _⟩ := hcv.exists_edge_char hw
        have hv_node := (isSTChild_iff.mp hcv).2.1
        have hcw : c ∈ w := (huc_v.isInfix.trans hv_node.isInfix).subset (by simp)
        have hex : ∃ v', IsSTChild w u v' ∧ (u ++ [c]) <+: v' := ⟨v, hcv, huc_v⟩
        refine ⟨c, hcw, ?_⟩
        dsimp only [f]
        simp only [hex, ↓reduceDIte]
        have hspec := Classical.choose_spec hex
        rw [hchild_uniq c _ v hspec.1 hspec.2 hcv huc_v]
    have hlen_lt_k : ∀ v, IsSTChild w u v → w.length - v.length < k := by
      intro v hcv
      obtain ⟨_, hv_node, huv, hne, _⟩ := isSTChild_iff.mp hcv
      have hlt_uv : u.length < v.length := by
        rcases Nat.lt_or_eq_of_le huv.length_le with h | h
        · exact h
        · exact absurd (list_prefix_eq_of_length_eq huv h) hne
      have hvw : v.length ≤ w.length := hv_node.isInfix.length_le
      omega
    have hnodes : ∀ v, v ∈ (buildSTAux w (k + 1) u).nodes ↔ IsSTNode w v ∧ u <+: v := by
      intro v
      rw [hbuild_eq, nodes_node]
      simp only [List.mem_cons, List.mem_flatMap]
      constructor
      · rintro (rfl | ⟨t', ht', hv⟩)
        · exact ⟨hu, List.prefix_refl v⟩
        · obtain ⟨ch, hch, rfl⟩ := (hmem_cs t').mp ht'
          obtain ⟨_, hch_node, huch, _, _⟩ := isSTChild_iff.mp hch
          obtain ⟨_, _, hch_nodes, _⟩ := ih ch hch_node (hlen_lt_k ch hch)
          obtain ⟨hv_node, hch_v⟩ := (hch_nodes v).mp hv
          exact ⟨hv_node, huch.trans hch_v⟩
      · rintro ⟨hv_node, huv⟩
        by_cases heq : v = u
        · exact Or.inl heq
        · right
          obtain ⟨r, hr⟩ := huv
          cases r with
          | nil => exact absurd (by simpa using hr.symm) heq
          | cons c r' =>
            have huc_v : (u ++ [c]) <+: v := ⟨r', by simpa [List.append_assoc] using hr⟩
            have huc_inf : (u ++ [c]) <:+: w := huc_v.isInfix.trans hv_node.isInfix
            obtain ⟨ch, hcd, _⟩ := exists_unique_isClosestDescendant hw huc_inf
            have hch_child : IsSTChild w u ch := hcd.isSTChild_of_append hu
            have hch_node := (isSTChild_iff.mp hch_child).2.1
            have hch_v : ch <+: v := (isClosestDescendant_iff.mp hcd).2.2.1 v hv_node huc_v
            obtain ⟨_, _, hch_nodes, _⟩ := ih ch hch_node (hlen_lt_k ch hch_child)
            exact ⟨buildSTAux w k ch, (hmem_cs _).mpr ⟨ch, hch_child, rfl⟩,
              (hch_nodes v).mpr ⟨hv_node, hch_v⟩⟩
    have hnd : (buildSTAux w (k + 1) u).Nodup := by
      rw [nodup_iff, hbuild_eq, nodes_node]
      rw [List.nodup_cons, List.nodup_flatMap]
      refine ⟨?_, ?_, ?_⟩
      · intro hm
        obtain ⟨t', ht', hu_mem⟩ := List.mem_flatMap.mp hm
        obtain ⟨ch, hch, rfl⟩ := (hmem_cs t').mp ht'
        obtain ⟨_, hch_node, huch, hne, _⟩ := isSTChild_iff.mp hch
        obtain ⟨_, _, hch_nodes, _⟩ := ih ch hch_node (hlen_lt_k ch hch)
        have hch_u : ch <+: u := ((hch_nodes u).mp hu_mem).2
        exact hne (list_prefix_antisymm huch hch_u)
      · intro t' ht'
        obtain ⟨ch, hch, rfl⟩ := (hmem_cs t').mp ht'
        exact nodup_iff.mp (ih ch (isSTChild_iff.mp hch).2.1 (hlen_lt_k ch hch)).2.1
      · have hnd_dedup : w.dedup.Nodup := List.nodup_dedup w
        have hpw_cs : ∀ l : List α, l.Nodup →
            (l.filterMap f).Pairwise (fun t₁ t₂ => List.Disjoint t₁.nodes t₂.nodes) := by
          intro l hl
          induction hl with
          | nil => simp
          | @cons c cs' hc_not _ ihl =>
            simp only [List.filterMap_cons]
            by_cases hex : ∃ v, IsSTChild w u v ∧ (u ++ [c]) <+: v
            · have hf_eq : f c = some (buildSTAux w k (Classical.choose hex)) := by
                dsimp only [f]
                simp only [hex, ↓reduceDIte]
              rw [hf_eq, List.pairwise_cons]
              refine ⟨?_, ihl⟩
              intro t₂ ht₂
              obtain ⟨c₂, hc₂_mem, hsome₂⟩ := List.mem_filterMap.mp ht₂
              dsimp only [f] at hsome₂
              by_cases hex₂ : ∃ v, IsSTChild w u v ∧ (u ++ [c₂]) <+: v
              · simp only [hex₂, ↓reduceDIte, Option.some.injEq] at hsome₂
                have hsp₁ := Classical.choose_spec hex
                have hsp₂ := Classical.choose_spec hex₂
                subst hsome₂
                have hc_ne : c ≠ c₂ := hc_not c₂ hc₂_mem
                intro z hz₁ hz₂
                have hz₁' := ((ih _ (isSTChild_iff.mp hsp₁.1).2.1
                  (hlen_lt_k _ hsp₁.1)).2.2.1 z).mp hz₁
                have hz₂' := ((ih _ (isSTChild_iff.mp hsp₂.1).2.1
                  (hlen_lt_k _ hsp₂.1)).2.2.1 z).mp hz₂
                have hp1 : (u ++ [c]) <+: z := hsp₁.2.trans hz₁'.2
                have hp2 : (u ++ [c₂]) <+: z := hsp₂.2.trans hz₂'.2
                obtain ⟨r₁, hr₁⟩ := hp1
                obtain ⟨r₂, hr₂⟩ := hp2
                have h12 : u ++ ([c] ++ r₁) = u ++ ([c₂] ++ r₂) := by
                  rw [← List.append_assoc, ← List.append_assoc, hr₁, hr₂]
                exact hc_ne (List.cons.inj (List.append_cancel_left h12)).1
              · simp only [hex₂, ↓reduceDIte] at hsome₂
                cases hsome₂
            · have hf_eq : f c = none := by
                dsimp only [f]
                simp only [hex, ↓reduceDIte]
              rw [hf_eq]
              exact ihl
        exact hpw_cs w.dedup hnd_dedup
    refine ⟨by rw [hbuild_eq, root_node], hnd, hnodes, ?_⟩
    intro x y
    constructor
    · intro hanc
      obtain ⟨sub, hsub, rfl, hy⟩ := isAncestor_iff.mp hanc
      rw [hbuild_eq] at hsub
      cases hsub with
      | refl =>
        have hy' : y ∈ (buildSTAux w (k + 1) u).nodes := by simpa [hbuild_eq] using hy
        obtain ⟨hy_node, huy⟩ := (hnodes y).mp hy'
        rw [root_node]
        exact ⟨hu, hy_node, List.prefix_refl u, huy⟩
      | child ht' hsub' =>
        obtain ⟨ch, hch, rfl⟩ := (hmem_cs _).mp ht'
        obtain ⟨_, hch_node, huch, _, _⟩ := isSTChild_iff.mp hch
        obtain ⟨_, _, _, hch_anc⟩ := ih ch hch_node (hlen_lt_k ch hch)
        obtain ⟨hx_node, hy_node, hch_x, hxy⟩ :=
          (hch_anc sub.root y).mp (isAncestor_iff.mpr ⟨sub, hsub', rfl, hy⟩)
        exact ⟨hx_node, hy_node, huch.trans hch_x, hxy⟩
    · rintro ⟨hx_node, hy_node, hux, hxy⟩
      by_cases heq : x = u
      · subst x
        exact isAncestor_iff.mpr
          ⟨buildSTAux w (k + 1) u, .refl _, by rw [hbuild_eq, root_node],
            (hnodes y).mpr ⟨hy_node, hxy⟩⟩
      · obtain ⟨r, hr⟩ := hux
        cases r with
        | nil => exact absurd (by simpa using hr.symm) heq
        | cons c r' =>
          have huc_x : (u ++ [c]) <+: x := ⟨r', by simpa [List.append_assoc] using hr⟩
          have huc_inf : (u ++ [c]) <:+: w := huc_x.isInfix.trans hx_node.isInfix
          obtain ⟨ch, hcd, _⟩ := exists_unique_isClosestDescendant hw huc_inf
          have hch_child : IsSTChild w u ch := hcd.isSTChild_of_append hu
          have hch_node := (isSTChild_iff.mp hch_child).2.1
          have hch_x : ch <+: x := (isClosestDescendant_iff.mp hcd).2.2.1 x hx_node huc_x
          obtain ⟨_, _, _, hch_anc⟩ := ih ch hch_node (hlen_lt_k ch hch_child)
          obtain ⟨sub, hsub, hrsub, hy_sub⟩ :=
            isAncestor_iff.mp ((hch_anc x y).mpr ⟨hx_node, hy_node, hch_x, hxy⟩)
          exact isAncestor_iff.mpr
            ⟨sub, by rw [hbuild_eq]; exact .child ((hmem_cs _).mpr ⟨ch, hch_child, rfl⟩) hsub,
              hrsub, hy_sub⟩

/-- `suffixTreeRTree w` has distinct node labels. -/
theorem suffixTreeRTree_nodup {w : List α} {sent : α} (hw : HasUniqueSentinel w sent) :
    (suffixTreeRTree w).Nodup :=
  (buildSTAux_spec hw (w.length + 1) [] (isSTNode_nil w) (by simp)).2.1

/-- The nodes of `suffixTreeRTree w` are exactly the explicit nodes of `ST(w)`. -/
theorem mem_suffixTreeRTree_nodes_iff {w u : List α} {sent : α} (hw : HasUniqueSentinel w sent) :
    u ∈ (suffixTreeRTree w).nodes ↔ IsSTNode w u := by
  have h := (buildSTAux_spec hw (w.length + 1) [] (isSTNode_nil w) (by simp)).2.2.1 u
  simpa [suffixTreeRTree] using h

/-- Ancestry in `suffixTreeRTree w` is exactly prefix order on explicit nodes of `ST(w)`. -/
theorem suffixTreeRTree_isAncestor_iff {w u v : List α} {sent : α} (hw : HasUniqueSentinel w sent) :
    (suffixTreeRTree w).IsAncestor u v ↔ IsSTNode w u ∧ IsSTNode w v ∧ u <+: v := by
  have h := (buildSTAux_spec hw (w.length + 1) [] (isSTNode_nil w) (by simp)).2.2.2 u v
  simpa [suffixTreeRTree] using h

/-- Hard W-link coloring is an explicit coloring whose induced fringe coloring is exactly
`HasWLink w` (`main.tex` lines 337–340). -/
theorem suffixTree_isColored_hardWLink_iff {w u : List α} {sent x : α}
    (hw : HasUniqueSentinel w sent) :
    IsColored (suffixTreeRTree w) (HasHardWLink w) u x ↔ HasWLink w u x := by
  rw [isColored_iff]
  constructor
  · rintro ⟨d, hud, hd_hard⟩
    obtain ⟨hu, _, huv⟩ := (suffixTreeRTree_isAncestor_iff hw).mp hud
    exact lem_SREreversed_ii hd_hard.hasWLink hu huv
  · intro hwx
    have hu_node := (hasWLink_iff.mp hwx).1
    by_cases hhard : IsSTNode w (x :: u)
    · exact ⟨u, (suffixTreeRTree_isAncestor_iff hw).mpr ⟨hu_node, hu_node, List.prefix_refl u⟩,
        hasHardWLink_iff.mpr ⟨hu_node, hhard⟩⟩
    · obtain ⟨v, hv_node, huv, _, hv_hard⟩ :=
        lem_SREreversed_iii hw (hasSoftWLink_iff.mpr ⟨hwx, hhard⟩)
      exact ⟨v, (suffixTreeRTree_isAncestor_iff hw).mpr ⟨hu_node, hv_node, huv⟩, hv_hard⟩

/-- **Application of Lemma 2 to Weiner's suffix tree** (`main.tex` lines 337–340):
Using only hard W-links as explicit colorings on the Euler tour of `ST(w)`, `lowestAncOpt`
recovers the exact lowest `x`-link ancestor `a` of the leaf `w`. -/
theorem suffixTree_lowestWLinkAncestor_eq_euler {w a : List α} {sent x : α}
    (hw : HasUniqueSentinel w sent) :
    IsLowestWLinkAncestor w x a ↔
      let exp := fun u c => by classical exact decide (HasHardWLink w u c)
      lowestAncOpt (suffixTreeRTree w) w
        (eulerPred (suffixTreeRTree w) exp w x)
        (eulerSucc (suffixTreeRTree w) exp w x) = some a := by
  classical
  let exp : List α → α → Bool := fun u c => decide (HasHardWLink w u c)
  have hexp_iff : ∀ u c, exp u c = true ↔ HasHardWLink w u c := fun _ _ => decide_eq_true_iff
  have hcol_iff : ∀ u, IsColored (suffixTreeRTree w) (fun v c => exp v c = true) u x ↔
      HasWLink w u x := by
    intro u
    rw [← suffixTree_isColored_hardWLink_iff hw]
    simp only [isColored_iff, hexp_iff]
  have hw_node : IsSTNode w w := isSTNode_of_suffix hw.ne_nil (List.suffix_refl w)
  have hw_mem : w ∈ (suffixTreeRTree w).nodes := (mem_suffixTreeRTree_nodes_iff hw).mpr hw_node
  have hnot_w : ¬ IsColored (suffixTreeRTree w) (fun v c => exp v c = true) w x := by
    rw [hcol_iff]
    intro hwx
    exact ((lem_SREreversed_i hw hw_node).mp ⟨x, hwx⟩) rfl
  rw [← lem_KN (suffixTreeRTree_nodup hw) exp hw_mem hnot_w, isLowestColoredAncestor_iff,
    isLowestWLinkAncestor_iff]
  simp only [suffixTreeRTree_isAncestor_iff hw, hcol_iff, hw_node, true_and]
  constructor
  · rintro ⟨ha, haw, hax, hmax⟩
    exact ⟨⟨ha, haw⟩, hax, fun b ⟨hb, hbw⟩ hbx => ⟨hb, ha, hmax b hb hbw hbx⟩⟩
  · rintro ⟨⟨ha, haw⟩, hax, hmax⟩
    exact ⟨ha, haw, hax, fun b hb hbw hbx => (hmax b ⟨hb, hbw⟩ hbx).2.2⟩

/-- **Soft W-link recovery via Euler tour successor** (Kucherov–Nekrich 2017 Theorem 1,
`main.tex` line 341): if `u` has a soft `x`-link with destination `t = W_x(u)`, then the first
hard-`x`-link node after `(u, false)` in the Euler tour of `ST(w)` is the unique closest
hard-`x`-link descendant `v` of `u`, satisfying `t = x :: v` and `HasHardWLink w v x`. -/
theorem suffixTree_softWLink_eq_eulerSucc {w u t : List α} {sent x : α}
    (hw : HasUniqueSentinel w sent) (hsoft : HasSoftWLink w u x) (ht : IsWLinkTarget w u x t) :
    let exp := fun node c => by classical exact decide (HasHardWLink w node c)
    ∃ v : List α,
      eulerSuccAt (suffixTreeRTree w).eulerTour exp (entryIdx (suffixTreeRTree w) u) x = some v ∧
      t = x :: v ∧ HasHardWLink w v x := by
  classical
  let T := suffixTreeRTree w
  let exp : List α → α → Bool := fun node c => decide (HasHardWLink w node c)
  have hnd : T.Nodup := suffixTreeRTree_nodup hw
  have hu_node : IsSTNode w u := (hasWLink_iff.mp (hasSoftWLink_iff.mp hsoft).1).1
  obtain ⟨v, htx, hv_node, huv, hune, hv_hard, _, hv_min⟩ :=
    soft_wLink_unique_closest_hard_descendant hsoft ht
  have hu_mem : u ∈ T.nodes := (mem_suffixTreeRTree_nodes_iff hw).mpr hu_node
  have hv_mem : v ∈ T.nodes := (mem_suffixTreeRTree_nodes_iff hw).mpr hv_node
  have hu_lt := entryIdx_lt_exitIdx hnd hu_mem
  have hv_lt := entryIdx_lt_exitIdx hnd hv_mem
  have huv_anc : T.IsAncestor u v := (suffixTreeRTree_isAncestor_iff hw).mpr ⟨hu_node, hv_node, huv⟩
  have huv_iv := (isAncestor_iff_euler_interval hnd hu_mem hv_mem).mp huv_anc
  have hlt_uv : entryIdx T u < entryIdx T v := by
    rcases Nat.lt_or_eq_of_le huv_iv.1 with h | h
    · exact h
    · exfalso
      have h1 := getElem_entryIdx hnd hu_mem
      have h2 := getElem_entryIdx hnd hv_mem
      have h3 : (u, false) = (v, false) := by rw [← h1, ← h2]; congr 1
      exact hune (Prod.mk.inj h3).1
  refine ⟨v, ?_, htx, hv_hard⟩
  change eulerSuccAt T.eulerTour exp (entryIdx T u) x = some v
  rw [eulerSuccAt_eq_some_iff]
  have hget_v := getElem_entryIdx hnd hv_mem
  refine ⟨entryIdx T v, by omega, hlt_uv, by simp [exp, hget_v, hv_hard], by simp [hget_v],
    fun j hj hju hjex => ?_⟩
  by_cases hj_in : j ≤ exitIdx T u
  · have hj_anc : T.IsAncestor u (T.eulerTour[j]'hj).1 :=
      (isAncestor_getElem_eulerTour_iff hnd hu_mem hj).mpr ⟨by omega, hj_in⟩
    have hj_hard : HasHardWLink w (T.eulerTour[j]'hj).1 x := of_decide_eq_true hjex
    have hj_node : IsSTNode w (T.eulerTour[j]'hj).1 := (hasHardWLink_iff.mp hj_hard).1
    have hv_j : v <+: (T.eulerTour[j]'hj).1 :=
      hv_min _ ((suffixTreeRTree_isAncestor_iff hw).mp hj_anc).2.2 hj_hard
    have hv_j_anc : T.IsAncestor v (T.eulerTour[j]'hj).1 :=
      (suffixTreeRTree_isAncestor_iff hw).mpr ⟨hv_node, hj_node, hv_j⟩
    exact ((isAncestor_getElem_eulerTour_iff hnd hv_mem hj).mp hv_j_anc).1
  · omega

end SuffixTreeBridge

end RTree

end Papers.arxiv_2604_27548
