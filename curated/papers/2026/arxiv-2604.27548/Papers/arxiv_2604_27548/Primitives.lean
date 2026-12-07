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

public import Papers.arxiv_2604_27548.DynamicTree
public import CslibFrontier.DataStructure.StateTransition.CostHoare
public import CslibFrontier.DataStructure.StateTransition.Composition
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Dynamic Data Structure Primitives, Fringe Colored Ancestor, and Asymptotic Transport

This module defines the reusable `Cslib.DataStructure` building blocks shared by the online
near-real-time algorithms of arXiv:2604.27548 (Theorems 5, 8, and 13):

## Main definitions

* `coloredPredSpec`, `dynamicLCASpec`, `bitVectorSpec`, `regSpec`: deterministic
  `StateTransitionSpec`s for dynamic `\textsc{colored predecessor}` (Section 3.3), dynamic LCA
  (Cole–Hariharan 2005, Section 3.2), growable bit vectors (Brodnik et al. 1999, Sections 4.1–4.2),
  and `O(1)` metadata registers.
* `moduleProd`, `prodCharge`: horizontal product of verified `Cslib.DataStructure.Module`s and
  their per-operation cost charges.
* `canonicalImpl`: unconditional concrete `StateTransitionImpl` realization for any deterministic
  specification.
* `fringeColoredAncestorSpec`, `fringeColoredAncestorModule`: Euler-tour implementation of the
  dynamic fringe colored ancestor problem on `coloredPredSpec × dynamicLCASpec` via Lemma 2
  (`RTree.lem_KN`) and dynamic tree updates (`RTree.insertLeaf_eulerTour`,
  `RTree.splitEdge_eulerTour`).

## Main results

* `IsSuffixTreeRTree.nodes_length_le`, `IsSuffixTreeRTree.eulerTour_length_le`: any tree
  representing `ST(w)` has `≤ 2 * w.length` nodes and Euler tour length `≤ 4 * w.length`.
* `chargeBound_prod`, `chargeBound_id`, `chargeBound_mono`, `bound_canonicalImpl`: compositional
  resource-bound combinators.
* `fringeColoredAncestor_chargeBound`: exact constant-factor `Module.ChargeBound` for the fringe
  colored ancestor module.
* `isBigO_log_log_linear`, `isBigO_log_log_sq_linear`, `isBigO_const_log_log`,
  `isBigO_const_log_log_sq`, `isBigO_log_log_sq_of_log_log`, `isBigO_comp_linear`: Mathlib
  `Asymptotics.IsBigO` transport lemmas for `O(log log n)` and `O((log log n)^2)`.
-/

public section

namespace Papers.arxiv_2604_27548

open Cslib.DataStructure

universe u

/-! ## Suffix tree node and Euler-tour size bounds -/

section TreeSize

private theorem sum_map_two_mul {ι : Type u} (f : ι → ℕ) (l : List ι) :
    (l.map fun x => 2 * f x).sum = 2 * (l.map f).sum := by
  induction l with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons, List.sum_cons, ih]; omega

private theorem length_eulerTour_eq_two_mul_nodes {V : Type u} (s : RTree V) :
    s.eulerTour.length = 2 * s.nodes.length := by
  match s with
  | .node r cs =>
    rw [RTree.eulerTour_node, RTree.nodes_node]
    simp only [List.length_append, List.length_cons, List.length_nil, List.length_flatMap]
    have hmap : cs.map (fun c => c.eulerTour.length) = cs.map (fun c => 2 * c.nodes.length) := by
      refine List.map_congr_left fun c hc => ?_
      have : sizeOf c < sizeOf (RTree.node r cs) := by
        have := List.sizeOf_lt_of_mem hc
        simp only [RTree.node.sizeOf_spec]; omega
      exact length_eulerTour_eq_two_mul_nodes c
    rw [hmap, sum_map_two_mul]
    omega
termination_by sizeOf s

private def rtreeLeaves {V : Type u} : RTree V → List V
  | .node v [] => [v]
  | .node _ cs => cs.flatMap rtreeLeaves

private theorem mem_rtreeLeaves_iff {V : Type u} {s : RTree V} (hs : s.Nodup) {u : V} :
    u ∈ rtreeLeaves s ↔ u ∈ s.nodes ∧ ∀ v, s.IsAncestor u v → v = u := by
  match s with
  | .node r [] =>
    simp only [rtreeLeaves, List.mem_singleton, RTree.nodes_node, List.flatMap_nil]
    constructor
    · rintro rfl
      refine ⟨rfl, fun v hv => ?_⟩
      obtain ⟨sub, hsub, _, hv_mem⟩ := RTree.isAncestor_iff.mp hv
      cases hsub with
      | refl =>
        rw [RTree.nodes_node, List.flatMap_nil, List.mem_singleton] at hv_mem
        exact hv_mem
      | child hc _ => exact (List.not_mem_nil hc).elim
    · exact fun h => h.1
  | .node r (c :: cs') =>
    have hnd := RTree.nodup_iff.mp hs
    rw [RTree.nodes_node, List.nodup_cons] at hnd
    simp only [rtreeLeaves, List.mem_flatMap]
    constructor
    · rintro ⟨d, hd, hud⟩
      have hd_nd : d.Nodup :=
        RTree.nodup_iff.mpr ((List.nodup_flatMap.mp hnd.2).1 d hd)
      have : sizeOf d < sizeOf (RTree.node r (c :: cs')) := by
        have := List.sizeOf_lt_of_mem hd
        simp only [RTree.node.sizeOf_spec]; omega
      obtain ⟨hu_d, hmax_d⟩ := (mem_rtreeLeaves_iff hd_nd).mp hud
      refine ⟨(by rw [RTree.nodes_node]
                  exact List.mem_cons_of_mem r (List.mem_flatMap.mpr ⟨d, hd, hu_d⟩)),
        fun v hv => ?_⟩
      obtain ⟨sub, hsub, hroot, hv_mem⟩ := RTree.isAncestor_iff.mp hv
      cases hsub with
      | refl =>
        rw [RTree.root_node] at hroot
        subst hroot
        exact absurd (List.mem_flatMap.mpr ⟨d, hd, hu_d⟩) hnd.1
      | child hd' hsub' =>
        rename_i d'
        have hdeq : d = d' := by
          by_contra hne
          have hpw := (List.nodup_flatMap.mp hnd.2).2
          have hu_d' : u ∈ d'.nodes := hsub'.nodes_subset u (hroot ▸ RTree.root_mem_nodes sub)
          have hdisj : List.Disjoint d.nodes d'.nodes := by
            rw [List.pairwise_iff_getElem] at hpw
            obtain ⟨i, hi, hdi⟩ := List.getElem_of_mem hd
            obtain ⟨j, hj, hdj⟩ := List.getElem_of_mem hd'
            rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
            · have := hpw i j hi hj hlt
              rwa [hdi, hdj] at this
            · exact absurd (hdi.symm.trans hdj) hne
            · have := hpw j i hj hi hgt
              rw [hdj, hdi] at this
              exact this.symm
          exact hdisj hu_d hu_d'
        subst hdeq
        exact hmax_d v (RTree.isAncestor_iff.mpr ⟨sub, hsub', hroot, hv_mem⟩)
    · rintro ⟨hu_mem, hmax⟩
      rw [RTree.nodes_node, List.mem_cons, List.mem_flatMap] at hu_mem
      rcases hu_mem with rfl | ⟨d, hd, hu_d⟩
      · exfalso
        have hcr_mem : c.root ∈ (RTree.node u (c :: cs')).nodes := by
          rw [RTree.nodes_node]
          exact List.mem_cons_of_mem u (List.mem_flatMap.mpr ⟨c, List.mem_cons_self,
            RTree.root_mem_nodes c⟩)
        have hanc : (RTree.node u (c :: cs')).IsAncestor u c.root :=
          RTree.isAncestor_iff.mpr ⟨_, .refl _, RTree.root_node _ _, hcr_mem⟩
        have heq := hmax c.root hanc
        exact hnd.1 (List.mem_flatMap.mpr ⟨c, List.mem_cons_self, heq ▸ RTree.root_mem_nodes c⟩)
      · have hd_nd : d.Nodup :=
          RTree.nodup_iff.mpr ((List.nodup_flatMap.mp hnd.2).1 d hd)
        have : sizeOf d < sizeOf (RTree.node r (c :: cs')) := by
          have := List.sizeOf_lt_of_mem hd
          simp only [RTree.node.sizeOf_spec]; omega
        refine ⟨d, hd, (mem_rtreeLeaves_iff hd_nd).mpr ⟨hu_d, fun v hv => ?_⟩⟩
        obtain ⟨sub, hsub, hroot, hv_mem⟩ := RTree.isAncestor_iff.mp hv
        exact hmax v (RTree.isAncestor_iff.mpr ⟨sub, .child hd hsub, hroot, hv_mem⟩)
termination_by sizeOf s

private theorem rtreeLeaves_nodup {V : Type u} {s : RTree V} (hs : s.Nodup) :
    (rtreeLeaves s).Nodup := by
  match s with
  | .node r [] => simp [rtreeLeaves]
  | .node r (c :: cs') =>
    have hnd := RTree.nodup_iff.mp hs
    rw [RTree.nodes_node, List.nodup_cons] at hnd
    simp only [rtreeLeaves, List.nodup_flatMap]
    refine ⟨fun d hd => ?_, ?_⟩
    · have hd_nd : d.Nodup := RTree.nodup_iff.mpr ((List.nodup_flatMap.mp hnd.2).1 d hd)
      have : sizeOf d < sizeOf (RTree.node r (c :: cs')) := by
        have := List.sizeOf_lt_of_mem hd
        simp only [RTree.node.sizeOf_spec]; omega
      exact rtreeLeaves_nodup hd_nd
    · have hpw := (List.nodup_flatMap.mp hnd.2).2
      have hall_nd := (List.nodup_flatMap.mp hnd.2).1
      refine List.Pairwise.imp_of_mem (fun {d₁ d₂} hd₁ hd₂ hdisj => ?_) hpw
      intro x hx₁ hx₂
      have h1 := ((mem_rtreeLeaves_iff (RTree.nodup_iff.mpr (hall_nd d₁ hd₁))).mp hx₁).1
      have h2 := ((mem_rtreeLeaves_iff (RTree.nodup_iff.mpr (hall_nd d₂ hd₂))).mp hx₂).1
      exact hdisj h1 h2
termination_by sizeOf s

private theorem nodes_length_le_two_mul_leaves {V : Type u} (s : RTree V)
    (hbranch : ∀ sub : RTree V, s.IsSubtree sub →
      ∀ r cs, sub = .node r cs → cs = [] ∨ 2 ≤ cs.length) :
    s.nodes.length + 1 ≤ 2 * (rtreeLeaves s).length := by
  match s with
  | .node r [] => simp [RTree.nodes_node, rtreeLeaves]
  | .node r (c :: cs') =>
    have hlen : 2 ≤ (c :: cs').length :=
      (hbranch (.node r (c :: cs')) (.refl _) r (c :: cs') rfl).resolve_left
        (List.cons_ne_nil c cs')
    rw [RTree.nodes_node]
    simp only [rtreeLeaves, List.length_cons, List.length_flatMap]
    have hih : ∀ d ∈ c :: cs', d.nodes.length + 1 ≤ 2 * (rtreeLeaves d).length := by
      intro d hd
      have : sizeOf d < sizeOf (RTree.node r (c :: cs')) := by
        have := List.sizeOf_lt_of_mem hd
        simp only [RTree.node.sizeOf_spec]; omega
      exact nodes_length_le_two_mul_leaves d (fun sub hsub => hbranch sub (.child hd hsub))
    have hsum : ∀ l : List (RTree V),
        (∀ d ∈ l, d.nodes.length + 1 ≤ 2 * (rtreeLeaves d).length) →
        (l.map fun d => d.nodes.length).sum + l.length ≤
          2 * (l.map fun d => (rtreeLeaves d).length).sum := by
      intro l hl
      induction l with
      | nil => simp
      | cons d ds ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        have h1 := hl d List.mem_cons_self
        have h2 := ih (fun e he => hl e (List.mem_cons_of_mem d he))
        omega
    have htot := hsum (c :: cs') hih
    simp only [List.length_cons] at hlen htot ⊢
    omega
termination_by sizeOf s

private theorem getElem?_of_prefix_append_cons {α : Type u} {r s k : List α} {c : α}
    (h : (r ++ c :: k) <+: s) : s[r.length]? = some c := by
  obtain ⟨t, ht⟩ := h
  have := congrArg (fun l => l[r.length]?) ht
  simpa [List.append_assoc, List.getElem?_append_right le_rfl] using this.symm

/-- **Suffix tree node bound**: any rooted tree representing `ST(w)` for a sentinel-terminated
string `w` has at most `2 * w.length` nodes. -/
theorem IsSuffixTreeRTree.nodes_length_le {α : Type u} {w : List α}
    {t : RTree (List α)} {sent : α} (hw : HasUniqueSentinel w sent) (ht : IsSuffixTreeRTree w t) :
    t.nodes.length ≤ 2 * w.length := by
  classical
  by_cases hlen : 2 ≤ w.length
  · have hbranch : ∀ sub : RTree (List α), t.IsSubtree sub →
        ∀ r cs, sub = .node r cs → cs = [] ∨ 2 ≤ cs.length := by
      intro sub hsub r cs hsub_eq
      subst hsub_eq
      by_cases hcs : cs = []
      · exact Or.inl hcs
      · right
        have hr_mem : r ∈ t.nodes := hsub.nodes_subset r (by rw [RTree.nodes_node]; simp)
        have hr_node : IsSTNode w r := (ht.mem_nodes_iff r).mp hr_mem
        have hr_rm : IsRightMaximal w r := by
          rcases isSTNode_iff.mp hr_node with rfl | hrm | ⟨hne, hsuf⟩
          · exact hw.isRightMaximal_nil hlen
          · exact hrm
          · exfalso
            cases cs with
            | nil => exact hcs rfl
            | cons c cs' =>
              have hc_mem : c.root ∈ (RTree.node r (c :: cs')).nodes := by
                rw [RTree.nodes_node]
                exact List.mem_cons_of_mem r (List.mem_flatMap.mpr
                  ⟨c, List.mem_cons_self, RTree.root_mem_nodes c⟩)
              have hanc : t.IsAncestor r c.root :=
                RTree.isAncestor_iff.mpr ⟨.node r (c :: cs'), hsub, RTree.root_node _ _, hc_mem⟩
              obtain ⟨_, hcr_node, hr_cr⟩ := (ht.isAncestor_iff r c.root).mp hanc
              have hne_rc : r ≠ c.root := by
                have hnd := RTree.nodup_iff.mp (hsub.nodup ht.nodup)
                rw [RTree.nodes_node, List.nodup_cons] at hnd
                intro heq; subst heq
                exact hnd.1 (List.mem_flatMap.mpr ⟨c, List.mem_cons_self, RTree.root_mem_nodes c⟩)
              obtain ⟨k, hk⟩ := hr_cr
              cases k with
              | nil => exact hne_rc (by simpa using hk)
              | cons ch k' =>
                have hinf : (r ++ [ch]) <:+: w := by
                  have hp : (r ++ [ch]) <+: (r ++ ch :: k') :=
                    ⟨k', by simp [List.append_assoc]⟩
                  exact hp.isInfix.trans (hk ▸ hcr_node.isInfix)
                exact hw.not_infix_append_of_suffix hne hsuf hinf
        obtain ⟨c₁, c₂, hcne, h1, h2⟩ := isRightMaximal_iff.mp hr_rm
        obtain ⟨s₁, hs₁_suf, hs₁_pref⟩ : ∃ s₁, s₁ <:+ w ∧ (r ++ [c₁]) <+: s₁ := by
          obtain ⟨l, r', hlr⟩ := h1
          exact ⟨(r ++ [c₁]) ++ r', ⟨l, by simpa [List.append_assoc] using hlr⟩,
            List.prefix_append _ _⟩
        obtain ⟨s₂, hs₂_suf, hs₂_pref⟩ : ∃ s₂, s₂ <:+ w ∧ (r ++ [c₂]) <+: s₂ := by
          obtain ⟨l, r', hlr⟩ := h2
          exact ⟨(r ++ [c₂]) ++ r', ⟨l, by simpa [List.append_assoc] using hlr⟩,
            List.prefix_append _ _⟩
        have hs₁_ne : s₁ ≠ [] := fun h => by have := hs₁_pref.length_le; simp [h] at this
        have hs₂_ne : s₂ ≠ [] := fun h => by have := hs₂_pref.length_le; simp [h] at this
        have hs₁_node : IsSTNode w s₁ := isSTNode_of_suffix hs₁_ne hs₁_suf
        have hs₂_node : IsSTNode w s₂ := isSTNode_of_suffix hs₂_ne hs₂_suf
        have hanc₁ : t.IsAncestor r s₁ :=
          (ht.isAncestor_iff r s₁).mpr
            ⟨hr_node, hs₁_node, (List.prefix_append r [c₁]).trans hs₁_pref⟩
        have hanc₂ : t.IsAncestor r s₂ :=
          (ht.isAncestor_iff r s₂).mpr
            ⟨hr_node, hs₂_node, (List.prefix_append r [c₂]).trans hs₂_pref⟩
        obtain ⟨sub₁, hsub₁, hroot₁, hs₁_in⟩ := RTree.isAncestor_iff.mp hanc₁
        have heq₁ : sub₁ = .node r cs :=
          RTree.IsSubtree.eq_of_root_eq ht.nodup hsub₁ hsub
            (hroot₁.trans (RTree.root_node r cs).symm)
        subst heq₁
        obtain ⟨sub₂, hsub₂, hroot₂, hs₂_in⟩ := RTree.isAncestor_iff.mp hanc₂
        have heq₂ : sub₂ = .node r cs :=
          RTree.IsSubtree.eq_of_root_eq ht.nodup hsub₂ hsub
            (hroot₂.trans (RTree.root_node r cs).symm)
        subst heq₂
        have hr_ne_s₁ : s₁ ≠ r := fun h => by have := hs₁_pref.length_le; simp [h] at this
        have hr_ne_s₂ : s₂ ≠ r := fun h => by have := hs₂_pref.length_le; simp [h] at this
        rw [RTree.nodes_node, List.mem_cons, List.mem_flatMap] at hs₁_in hs₂_in
        obtain ⟨d₁, hd₁, hs₁_d₁⟩ := hs₁_in.resolve_left hr_ne_s₁
        obtain ⟨d₂, hd₂, hs₂_d₂⟩ := hs₂_in.resolve_left hr_ne_s₂
        have hd_ne : d₁ ≠ d₂ := by
          intro hdeq; subst hdeq
          have hanc_d1 : t.IsAncestor d₁.root s₁ :=
            RTree.isAncestor_iff.mpr ⟨d₁, hsub.trans (.child hd₁ (.refl d₁)), rfl, hs₁_d₁⟩
          have hanc_d2 : t.IsAncestor d₁.root s₂ :=
            RTree.isAncestor_iff.mpr ⟨d₁, hsub.trans (.child hd₁ (.refl d₁)), rfl, hs₂_d₂⟩
          have hanc_rd : t.IsAncestor r d₁.root :=
            RTree.isAncestor_iff.mpr ⟨.node r cs, hsub, RTree.root_node _ _,
              (by rw [RTree.nodes_node]
                  exact List.mem_cons_of_mem r (List.mem_flatMap.mpr
                    ⟨d₁, hd₁, RTree.root_mem_nodes d₁⟩))⟩
          have hr_d : r <+: d₁.root := ((ht.isAncestor_iff r d₁.root).mp hanc_rd).2.2
          have hd_s₁ : d₁.root <+: s₁ := ((ht.isAncestor_iff d₁.root s₁).mp hanc_d1).2.2
          have hd_s₂ : d₁.root <+: s₂ := ((ht.isAncestor_iff d₁.root s₂).mp hanc_d2).2.2
          have hne_rd : r ≠ d₁.root := by
            have hnd := RTree.nodup_iff.mp (hsub.nodup ht.nodup)
            rw [RTree.nodes_node, List.nodup_cons] at hnd
            intro heq; subst heq
            exact hnd.1 (List.mem_flatMap.mpr ⟨d₁, hd₁, RTree.root_mem_nodes d₁⟩)
          obtain ⟨k, hk⟩ := hr_d
          cases k with
          | nil => exact hne_rd (by simpa using hk)
          | cons ch k' =>
            have h1' := getElem?_of_prefix_append_cons hs₁_pref
            have h2' := getElem?_of_prefix_append_cons hs₂_pref
            have h3' := getElem?_of_prefix_append_cons (hk ▸ hd_s₁)
            have h4' := getElem?_of_prefix_append_cons (hk ▸ hd_s₂)
            exact hcne (Option.some.inj ((h1'.symm.trans h3').trans (h4'.symm.trans h2')))
        cases cs with
        | nil => exact (List.not_mem_nil hd₁).elim
        | cons a cs' =>
          cases cs' with
          | nil =>
            simp only [List.mem_singleton] at hd₁ hd₂
            exact absurd (hd₁.trans hd₂.symm) hd_ne
          | cons b cs'' => simp
    have htree := nodes_length_le_two_mul_leaves t hbranch
    have hleaves_suf : ∀ u ∈ rtreeLeaves t, u ≠ [] ∧ u <:+ w := by
      intro u hu
      obtain ⟨hu_mem, hmax⟩ := (mem_rtreeLeaves_iff ht.nodup).mp hu
      have hu_node : IsSTNode w u := (ht.mem_nodes_iff u).mp hu_mem
      rcases isSTNode_iff.mp hu_node with rfl | hrm | ⟨hne, hsuf⟩
      · exfalso
        have hw_node : IsSTNode w w := isSTNode_of_suffix hw.ne_nil (List.suffix_refl w)
        have hanc : t.IsAncestor [] w :=
          (ht.isAncestor_iff [] w).mpr ⟨hu_node, hw_node, List.nil_prefix⟩
        exact hw.ne_nil (hmax w hanc)
      · exfalso
        obtain ⟨c₁, _, _, h1, _⟩ := isRightMaximal_iff.mp hrm
        obtain ⟨l, r', hlr⟩ := h1
        let s₁ := (u ++ [c₁]) ++ r'
        have hs₁_suf : s₁ <:+ w := ⟨l, by simpa [s₁, List.append_assoc] using hlr⟩
        have hs₁_node : IsSTNode w s₁ := isSTNode_of_suffix (by simp [s₁]) hs₁_suf
        have hu_s₁ : u <+: s₁ := (List.prefix_append u [c₁]).trans (List.prefix_append _ _)
        have heq := hmax s₁ ((ht.isAncestor_iff u s₁).mpr ⟨hu_node, hs₁_node, hu_s₁⟩)
        have := congrArg List.length heq
        simp [s₁] at this
      · exact ⟨hne, hsuf⟩
    have hleaves_le : (rtreeLeaves t).length ≤ w.length := by
      have hcard : (rtreeLeaves t).toFinset.card = (rtreeLeaves t).length :=
        List.toFinset_card_of_nodup (rtreeLeaves_nodup ht.nodup)
      have hinj : Set.InjOn List.length ((rtreeLeaves t).toFinset : Set (List α)) := by
        intro u₁ hu₁ u₂ hu₂ hlen_eq
        obtain ⟨p₁, hp₁⟩ := (hleaves_suf u₁ (List.mem_toFinset.mp hu₁)).2
        obtain ⟨p₂, hp₂⟩ := (hleaves_suf u₂ (List.mem_toFinset.mp hu₂)).2
        have hp_len : p₁.length = p₂.length := by
          have h1 := congrArg List.length hp₁
          have h2 := congrArg List.length hp₂
          simp only [List.length_append] at h1 h2; omega
        have hd1 : w.drop p₁.length = u₁ := by rw [← hp₁, List.drop_left]
        have hd2 : w.drop p₂.length = u₂ := by rw [← hp₂, List.drop_left]
        rw [← hd1, ← hd2, hp_len]
      have hsub_icc : (rtreeLeaves t).toFinset.image List.length ⊆ Finset.Icc 1 w.length := by
        intro k hk
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hk
        obtain ⟨hne, hsuf⟩ := hleaves_suf u (List.mem_toFinset.mp hu)
        exact Finset.mem_Icc.mpr ⟨List.length_pos_of_ne_nil hne, hsuf.length_le⟩
      have h1 := Finset.card_le_card hsub_icc
      rw [Finset.card_image_of_injOn hinj, hcard, Nat.card_Icc] at h1
      omega
    omega
  · have hw1 : w.length = 1 := by
      have := List.length_pos_of_ne_nil hw.ne_nil; omega
    have hw_eq : w = [sent] := by
      cases w with
      | nil => exact (hw.ne_nil rfl).elim
      | cons a tl =>
        cases tl with
        | nil =>
          have h1 := (hasUniqueSentinel_iff.mp hw).1
          simp only [List.getLast?_singleton, Option.some.injEq] at h1
          rw [h1]
        | cons _ _ => simp at hw1
    subst hw_eq
    have hsub : t.nodes.toFinset ⊆ {[], [sent]} := by
      intro u hu
      have hu_node : IsSTNode [sent] u := (ht.mem_nodes_iff u).mp (List.mem_toFinset.mp hu)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rcases isSTNode_iff.mp hu_node with rfl | hrm | ⟨hne, hsuf⟩
      · exact Or.inl rfl
      · exfalso
        obtain ⟨c₁, c₂, hne, h1, h2⟩ := isRightMaximal_iff.mp hrm
        have hlen1 := h1.length_le
        simp only [List.length_append, List.length_singleton] at hlen1
        have hu_nil : u = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hu_nil
        simp only [List.nil_append] at h1 h2
        exact hne ((List.mem_singleton.mp (h1.subset List.mem_cons_self)).trans
          (List.mem_singleton.mp (h2.subset List.mem_cons_self)).symm)
      · right
        obtain ⟨p, hp⟩ := hsuf
        cases p with
        | nil => simpa using hp
        | cons _ _ =>
          have h1 := congrArg List.length hp
          have h2 := List.length_pos_of_ne_nil hne
          simp only [List.length_append, List.length_cons, List.length_nil] at h1; omega
    have hcard := Finset.card_le_card hsub
    rw [List.toFinset_card_of_nodup (RTree.nodup_iff.mp ht.nodup)] at hcard
    have h2 : ({[], [sent]} : Finset (List α)).card ≤ 2 := Finset.card_le_two
    simp only [List.length_singleton]
    omega

/-- **Euler tour length bound**: any rooted tree representing `ST(w)` has Euler tour length at most
`4 * w.length`. -/
theorem IsSuffixTreeRTree.eulerTour_length_le {α : Type u} {w : List α}
    {t : RTree (List α)} {sent : α} (hw : HasUniqueSentinel w sent) (ht : IsSuffixTreeRTree w t) :
    t.eulerTour.length ≤ 4 * w.length := by
  have h1 := length_eulerTour_eq_two_mul_nodes t
  have h2 := ht.nodes_length_le hw
  omega

end TreeSize

/-! ## Generic module product and unconditional canonical realization -/

section ModuleCombinators

/-- Combined per-operation cost on a product specification `product D E`. -/
@[expose] def prodCharge {D E : StateTransitionSpec.{u, u, u}}
    (cD : D.State → D.Op → ℕ) (cE : E.State → E.Op → ℕ) :
    (product D E).State → (product D E).Op → ℕ
  | s, .inl o => cD s.1 o
  | s, .inr o => cE s.2 o

@[simp] theorem prodCharge_inl {D E : StateTransitionSpec.{u, u, u}}
    (cD : D.State → D.Op → ℕ) (cE : E.State → E.Op → ℕ)
    (s : (product D E).State) (o : D.Op) :
    prodCharge cD cE s (.inl o) = cD s.1 o := rfl

@[simp] theorem prodCharge_inr {D E : StateTransitionSpec.{u, u, u}}
    (cD : D.State → D.Op → ℕ) (cE : E.State → E.Op → ℕ)
    (s : (product D E).State) (o : E.Op) :
    prodCharge cD cE s (.inr o) = cE s.2 o := rfl

private def liftLeftClient {D E : StateTransitionSpec.{u, u, u}} {α : Type u} :
    D.Client α → (product D E).Client α
  | .pure a => .pure a
  | .liftBind o k => .liftBind (.inl o) (fun a => liftLeftClient (k a))

private def liftRightClient {D E : StateTransitionSpec.{u, u, u}} {α : Type u} :
    E.Client α → (product D E).Client α
  | .pure a => .pure a
  | .liftBind o k => .liftBind (.inr o) (fun a => liftRightClient (k a))

private theorem liftLeftClient_valid {D E : StateTransitionSpec.{u, u, u}} {α : Type u}
    (p : D.Client α) {s₁ : D.State} {s₂ : E.State} (hv : D.DemonicValid s₁ p) :
    (product D E).DemonicValid (s₁, s₂) (liftLeftClient p) := by
  induction p generalizing s₁ with
  | pure a => exact StateTransitionSpec.DemonicValid.pure (D := product D E) (s₁, s₂) a
  | liftBind o k ih =>
    obtain ⟨hvo, hvk⟩ := (D.demonicValid_liftBind_iff s₁ o k).mp hv
    exact StateTransitionSpec.DemonicValid.liftBind (D := product D E) (Sum.inl o)
      (fun a => liftLeftClient (k a)) hvo fun s' a hstep => by
        obtain ⟨hstep₁, rfl⟩ := hstep
        exact ih a (hvk s'.1 a hstep₁)

private theorem liftRightClient_valid {D E : StateTransitionSpec.{u, u, u}} {α : Type u}
    (p : E.Client α) {s₁ : D.State} {s₂ : E.State} (hv : E.DemonicValid s₂ p) :
    (product D E).DemonicValid (s₁, s₂) (liftRightClient p) := by
  induction p generalizing s₂ with
  | pure a => exact StateTransitionSpec.DemonicValid.pure (D := product D E) (s₁, s₂) a
  | liftBind o k ih =>
    obtain ⟨hvo, hvk⟩ := (E.demonicValid_liftBind_iff s₂ o k).mp hv
    exact StateTransitionSpec.DemonicValid.liftBind (D := product D E) (Sum.inr o)
      (fun a => liftRightClient (k a)) hvo fun s' a hstep => by
        obtain ⟨rfl, hstep₂⟩ := hstep
        exact ih a (hvk s'.2 a hstep₂)

/-- Length of `insertAt l i e` is always `l.length + 1`. -/
theorem length_insertAt {γ : Type u} (l : List γ) (i : ℕ) (e : γ) :
    (insertAt l i e).length = l.length + 1 := by
  rw [insertAt_eq]
  simp only [List.length_append, List.length_cons, List.length_take, List.length_drop]
  omega

private theorem liftLeftClient_run {D E : StateTransitionSpec.{u, u, u}} {α : Type u}
    (p : D.Client α) {s₁ : D.State} {s₂ : E.State} {a : α} {s' : D.State × E.State}
    {tr : (product D E).Transcript}
    (hrun : (product D E).ClientRun (s₁, s₂) (liftLeftClient p) a s' tr) :
    ∃ tr₁ : D.Transcript, D.ClientRun s₁ p a s'.1 tr₁ ∧ s'.2 = s₂ ∧
      ∀ cD cE, (product D E).totalCostTranscript (prodCharge cD cE) (s₁, s₂) tr =
        D.totalCostTranscript cD s₁ tr₁ := by
  induction p generalizing s₁ tr with
  | pure v =>
    obtain ⟨rfl, hs', rfl⟩ :=
      ((product D E).clientRun_pure_iff (s₁, s₂) v a s' tr).mp hrun
    have h1 : s'.1 = s₁ := congrArg Prod.fst hs'
    have h2 : s'.2 = s₂ := congrArg Prod.snd hs'
    exact ⟨[], h1.symm ▸ .pure s₁ a, h2, fun _ _ => rfl⟩
  | liftBind o k ih =>
    obtain ⟨hv, res, ⟨m₁, m₂⟩, tr', ⟨hstep₁, heq₂⟩, hrest, rfl⟩ :=
      ((product D E).clientRun_liftBind_iff (s₁, s₂) (.inl o) _ a s' tr).mp hrun
    dsimp only at heq₂ hstep₁
    subst heq₂
    obtain ⟨tr₁, hrun₁, hs₂, hcost⟩ := ih res hrest
    refine ⟨⟨o, res, m₁⟩ :: tr₁, .liftBind o k res hv hstep₁ hrun₁, hs₂, fun cD cE => ?_⟩
    simp only [StateTransitionSpec.totalCostTranscript_cons, prodCharge, hcost cD cE]

private theorem liftRightClient_run {D E : StateTransitionSpec.{u, u, u}} {α : Type u}
    (p : E.Client α) {s₁ : D.State} {s₂ : E.State} {a : α} {s' : D.State × E.State}
    {tr : (product D E).Transcript}
    (hrun : (product D E).ClientRun (s₁, s₂) (liftRightClient p) a s' tr) :
    ∃ tr₂ : E.Transcript, E.ClientRun s₂ p a s'.2 tr₂ ∧ s'.1 = s₁ ∧
      ∀ cD cE, (product D E).totalCostTranscript (prodCharge cD cE) (s₁, s₂) tr =
        E.totalCostTranscript cE s₂ tr₂ := by
  induction p generalizing s₂ tr with
  | pure v =>
    obtain ⟨rfl, hs', rfl⟩ :=
      ((product D E).clientRun_pure_iff (s₁, s₂) v a s' tr).mp hrun
    have h1 : s'.1 = s₁ := congrArg Prod.fst hs'
    have h2 : s'.2 = s₂ := congrArg Prod.snd hs'
    exact ⟨[], h2.symm ▸ .pure s₂ a, h1, fun _ _ => rfl⟩
  | liftBind o k ih =>
    obtain ⟨hv, res, ⟨m₁, m₂⟩, tr', ⟨heq₁, hstep₂⟩, hrest, rfl⟩ :=
      ((product D E).clientRun_liftBind_iff (s₁, s₂) (.inr o) _ a s' tr).mp hrun
    dsimp only at heq₁ hstep₂
    subst heq₁
    obtain ⟨tr₂, hrun₂, hs₁, hcost⟩ := ih res hrest
    refine ⟨⟨o, res, m₂⟩ :: tr₂, .liftBind o k res hv hstep₂ hrun₂, hs₁, fun cD cE => ?_⟩
    simp only [StateTransitionSpec.totalCostTranscript_cons, prodCharge, hcost cD cE]

/-- Horizontal product of two verified modules `M₁ : Module D₁ E₁` and `M₂ : Module D₂ E₂`. -/
def moduleProd {D₁ D₂ E₁ E₂ : StateTransitionSpec.{u, u, u}}
    (M₁ : Module D₁ E₁) (M₂ : Module D₂ E₂) : Module (product D₁ D₂) (product E₁ E₂) where
  methods
    | .inl o => liftLeftClient (M₁.methods o)
    | .inr o => liftRightClient (M₂.methods o)
  rep s e := M₁.rep s.1 e.1 ∧ M₂.rep s.2 e.2
  valid
    | .inl o, hr, hv => liftLeftClient_valid (M₁.methods o) (M₁.valid o hr.1 hv)
    | .inr o, hr, hv => liftRightClient_valid (M₂.methods o) (M₂.valid o hr.2 hv)
  correct {s e} o {a e' tr} hr hv hrun := by
    cases o with
    | inl o₁ =>
      obtain ⟨tr₁, hrun₁, heq₂, _⟩ := liftLeftClient_run (M₁.methods o₁) hrun
      obtain ⟨s₁', hstep₁, hr₁'⟩ := M₁.correct o₁ hr.1 hv hrun₁
      exact ⟨(s₁', s.2), ⟨hstep₁, rfl⟩, hr₁', heq₂.symm ▸ hr.2⟩
    | inr o₂ =>
      obtain ⟨tr₂, hrun₂, heq₁, _⟩ := liftRightClient_run (M₂.methods o₂) hrun
      obtain ⟨s₂', hstep₂, hr₂'⟩ := M₂.correct o₂ hr.2 hv hrun₂
      exact ⟨(s.1, s₂'), ⟨rfl, hstep₂⟩, heq₁.symm ▸ hr.1, hr₂'⟩

/-- Unfolding characterization of `(moduleProd M₁ M₂).rep`. -/
theorem moduleProd_rep_iff {D₁ D₂ E₁ E₂ : StateTransitionSpec.{u, u, u}}
    (M₁ : Module D₁ E₁) (M₂ : Module D₂ E₂) {s : D₁.State × D₂.State} {e : E₁.State × E₂.State} :
    (moduleProd M₁ M₂).rep s e ↔ M₁.rep s.1 e.1 ∧ M₂.rep s.2 e.2 := by
  rfl

/-- Resource refinements compose horizontally across `moduleProd`. -/
theorem chargeBound_prod {D₁ D₂ E₁ E₂ : StateTransitionSpec.{u, u, u}}
    {M₁ : Module D₁ E₁} {M₂ : Module D₂ E₂}
    {l₁ : E₁.State → E₁.Op → ℕ} {u₁ : D₁.State → D₁.Op → ℕ}
    {l₂ : E₂.State → E₂.Op → ℕ} {u₂ : D₂.State → D₂.Op → ℕ}
    (B₁ : M₁.ChargeBound l₁ u₁) (B₂ : M₂.ChargeBound l₂ u₂) :
    (moduleProd M₁ M₂).ChargeBound (prodCharge l₁ l₂) (prodCharge u₁ u₂) := by
  rintro ⟨s₁, s₂⟩ ⟨e₁, e₂⟩ o a ⟨e'₁, e'₂⟩ tr ⟨hr₁, hr₂⟩ hv hrun
  cases o with
  | inl o₁ =>
    obtain ⟨tr₁, hrun₁, _, hcost⟩ := liftLeftClient_run (M₁.methods o₁) hrun
    rw [hcost l₁ l₂]
    exact B₁ o₁ hr₁ hv hrun₁
  | inr o₂ =>
    obtain ⟨tr₂, hrun₂, _, hcost⟩ := liftRightClient_run (M₂.methods o₂) hrun
    rw [hcost l₁ l₂]
    exact B₂ o₂ hr₂ hv hrun₂

/-- Identity charge bound for `Module.id`. -/
theorem chargeBound_id (D : StateTransitionSpec.{u, u, u}) (c : D.State → D.Op → ℕ) :
    (Module.id D).ChargeBound c c := by
  rintro s e o a e' tr rfl _ hrun
  cases hrun with
  | liftBind _ _ res _ _ hrest =>
    cases hrest
    simp [StateTransitionSpec.totalCostTranscript]

/-- Charge bound monotonicity: any upper bound can be relaxed pointwise. -/
theorem chargeBound_mono {D E : StateTransitionSpec.{u, u, u}} {M : Module D E}
    {lower : E.State → E.Op → ℕ} {u₁ u₂ : D.State → D.Op → ℕ}
    (B : M.ChargeBound lower u₁) (hle : ∀ s o, D.valid s o → u₁ s o ≤ u₂ s o) :
    M.ChargeBound lower u₂ :=
  fun {_ _} o {_ _ _} hr hv hrun => (B o hr hv hrun).trans (hle _ o hv)

/-- Unconditional concrete execution of a deterministic specification charging `charge s o` per
step. Used to instantiate `Module.realize` and certify joint non-vacuity. -/
def canonicalExec (D : StateTransitionSpec.{u, u, u})
    {f : (s : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn f]
    (charge : D.State → D.Op → ℕ) : Execution D D.State (ULift.{u} ℕ) :=
  fun s o a s' tr => s' = (D.stepFn s o).1 ∧ a = (D.stepFn s o).2 ∧ tr.down = charge s o

/-- Canonical unconditional `StateTransitionImpl` for any deterministic specification. -/
def canonicalImpl (D : StateTransitionSpec.{u, u, u})
    {f : (s : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn f]
    (charge : D.State → D.Op → ℕ) : StateTransitionImpl D (canonicalExec D charge) :=
  StateTransitionImpl.ofFn Eq
    (fun o hr _ => by
      subst hr
      exact ⟨(D.stepFn _ o).2, (D.stepFn _ o).1, ⟨charge _ o⟩, rfl, rfl, rfl⟩)
    (fun hr _ he => by subst hr; exact ⟨he.2.1, he.1.symm⟩)

/-- `canonicalImpl` unconditionally satisfies `Bound` with weight `ULift.down` and exact charge. -/
theorem bound_canonicalImpl (D : StateTransitionSpec.{u, u, u})
    {f : (s : D.State) → (o : D.Op) → D.State × D.Result o} [D.HasStepFn f]
    (charge : D.State → D.Op → ℕ) :
    Bound (canonicalImpl D charge) ULift.down charge := by
  rintro s c o a c' tr rfl _ ⟨_, _, htr⟩
  exact htr.le

end ModuleCombinators

/-! ## Primitive specifications: Colored Predecessor, Dynamic LCA, Bit Vector, Register -/

section Primitives

/-- State of a dynamic colored list (`\textsc{colored predecessor}`, Section 3.3). -/
structure ColoredPredState (V C : Type u) where
  /-- Dynamic ordered list of Euler-tour entries `(v, isExit)`. -/
  items : List (V × Bool)
  /-- Explicit color predicate on node labels. -/
  exp : V → C → Bool

/-- Operations on the colored predecessor problem. -/
inductive ColoredPredOp (V C : Type u) : Type u where
  /-- Colored predecessor strictly before `idx` with color `c`. -/
  | pred (idx : ℕ) (c : C)
  /-- Colored successor strictly after `idx` with color `c`. -/
  | succ (idx : ℕ) (c : C)
  /-- Membership test for explicit color `(v, c)`. -/
  | hasColor (v : V) (c : C)
  /-- Insert entry `x` at position `idx`. -/
  | insertAt (idx : ℕ) (x : V × Bool)
  /-- Explicitly mark node `v` with color `c` (updates both entry and exit visits in `items`). -/
  | addColor (v : V) (c : C)

/-- Result type for each `ColoredPredOp`. -/
@[expose] def ColoredPredResult (V C : Type u) : ColoredPredOp V C → Type u
  | .pred _ _ => Option V
  | .succ _ _ => Option V
  | .hasColor _ _ => ULift.{u} Bool
  | .insertAt _ _ => PUnit.{u + 1}
  | .addColor _ _ => PUnit.{u + 1}

/-- Transition function for `coloredPredSpec`. -/
@[expose] def coloredPredStep {V C : Type u} [DecidableEq V] [DecidableEq C]
    (s : ColoredPredState V C) : (o : ColoredPredOp V C) →
    ColoredPredState V C × ColoredPredResult V C o
  | .pred idx c => (s, RTree.eulerPredAt s.items s.exp idx c)
  | .succ idx c => (s, RTree.eulerSuccAt s.items s.exp idx c)
  | .hasColor v c => (s, ⟨s.exp v c⟩)
  | .insertAt idx x => ({ s with items := insertAt s.items idx x }, .unit)
  | .addColor v c =>
    ({ s with exp := fun u d => if u = v ∧ d = c then true else s.exp u d }, .unit)

/-- Admissibility for `coloredPredSpec`: `insertAt` requires `idx ≤ items.length`. -/
@[expose] def coloredPredValid {V C : Type u} (s : ColoredPredState V C) :
    ColoredPredOp V C → Prop
  | .insertAt idx _ => idx ≤ s.items.length
  | _ => True

/-- Deterministic specification of the dynamic `\textsc{colored predecessor}` problem. -/
abbrev coloredPredSpec (V C : Type u) [DecidableEq V] [DecidableEq C] :
    StateTransitionSpec.{u, u, u} :=
  StateTransitionSpec.ofFn (coloredPredStep (V := V) (C := C)) (coloredPredValid (V := V) (C := C))

/-- Per-operation worst-case charge on `coloredPredSpec` parameterized by a single-item operation
time bound `T_CP : ℕ → ℕ` (coloring a node marks both its entry and exit visits, costing
`2 * T_CP`). -/
@[expose] def coloredPredCharge {V C : Type u} (T_CP : ℕ → ℕ)
    (s : ColoredPredState V C) : ColoredPredOp V C → ℕ
  | .pred _ _ => T_CP s.items.length
  | .succ _ _ => T_CP s.items.length
  | .hasColor _ _ => T_CP s.items.length
  | .insertAt _ _ => T_CP s.items.length
  | .addColor _ _ => 2 * T_CP s.items.length

/-- Operations on the dynamic LCA + tree-handle structure (Cole–Hariharan 2005, Section 3.2). -/
inductive DynamicLCAOp (V : Type u) : Type u where
  /-- Lowest common ancestor of `u` and `v`. -/
  | lca (u v : V)
  /-- First Euler-tour index of `u`. -/
  | entryIdx (u : V)
  /-- Last Euler-tour index of `u`. -/
  | exitIdx (u : V)
  /-- Attach fresh leaf `leaf` under `parent`. -/
  | insertLeaf (parent leaf : V)
  /-- Insert fresh node `mid` directly above `child`. -/
  | splitEdge (child mid : V)

/-- Result type for each `DynamicLCAOp`. -/
@[expose] def DynamicLCAResult (V : Type u) : DynamicLCAOp V → Type u
  | .lca _ _ => V
  | .entryIdx _ => ULift.{u} ℕ
  | .exitIdx _ => ULift.{u} ℕ
  | .insertLeaf _ _ => PUnit.{u + 1}
  | .splitEdge _ _ => PUnit.{u + 1}

/-- Transition function for `dynamicLCASpec`. -/
@[expose] noncomputable def dynamicLCAStep {V : Type u} [DecidableEq V]
    (t : RTree V) : (o : DynamicLCAOp V) → RTree V × DynamicLCAResult V o
  | .lca u v => (t, t.lca u v)
  | .entryIdx u => (t, ⟨RTree.entryIdx t u⟩)
  | .exitIdx u => (t, ⟨RTree.exitIdx t u⟩)
  | .insertLeaf parent leaf => (t.insertLeaf parent leaf, .unit)
  | .splitEdge child mid => (t.splitEdge child mid, .unit)

/-- Admissibility for `dynamicLCASpec`. -/
@[expose] def dynamicLCAValid {V : Type u} (t : RTree V) : DynamicLCAOp V → Prop
  | .lca u v => t.Nodup ∧ u ∈ t.nodes ∧ v ∈ t.nodes
  | .entryIdx u => t.Nodup ∧ u ∈ t.nodes
  | .exitIdx u => t.Nodup ∧ u ∈ t.nodes
  | .insertLeaf parent leaf => t.Nodup ∧ parent ∈ t.nodes ∧ leaf ∉ t.nodes
  | .splitEdge child mid => t.Nodup ∧ child ∈ t.nodes ∧ mid ∉ t.nodes

/-- Deterministic specification of the dynamic LCA + tree-topology structure. -/
noncomputable abbrev dynamicLCASpec (V : Type u) [DecidableEq V] :
    StateTransitionSpec.{u, u, u} :=
  StateTransitionSpec.ofFn (dynamicLCAStep (V := V)) (dynamicLCAValid (V := V))

/-- Uniform constant worst-case charge `T_LCA` per dynamic LCA operation (Cole–Hariharan 2005). -/
@[expose] def dynamicLCACharge {V : Type u} (T_LCA : ℕ) : RTree V → DynamicLCAOp V → ℕ :=
  fun _ _ => T_LCA

/-- State of a growable bit vector (Brodnik et al. 1999, Sections 4.1–4.2), modeled abstractly by
its finite set of `1`-bit positions. -/
structure BitVecState : Type u where
  /-- Positions currently storing `1`. -/
  bits : Finset ℕ

/-- Operations on the growable bit vector. -/
inductive BitVecOp : Type u where
  /-- Set bit `i` to `1`. -/
  | setBit (i : ℕ)
  /-- Clear bit `i` to `0`. -/
  | clearBit (i : ℕ)
  /-- Flip bit `i`. -/
  | flipBit (i : ℕ)
  /-- Read bit `i`. -/
  | getBit (i : ℕ)
  /-- Return the number of `1`-bits. -/
  | countOnes

/-- Result type for each `BitVecOp`. -/
@[expose] def BitVecResult : BitVecOp.{u} → Type u
  | .setBit _ => PUnit.{u + 1}
  | .clearBit _ => PUnit.{u + 1}
  | .flipBit _ => PUnit.{u + 1}
  | .getBit _ => ULift.{u} Bool
  | .countOnes => ULift.{u} ℕ

/-- Transition function for `bitVectorSpec`. -/
@[expose] def bitVecStep (s : BitVecState.{u}) :
    (o : BitVecOp.{u}) → BitVecState.{u} × BitVecResult o
  | .setBit i => ({ bits := insert i s.bits }, .unit)
  | .clearBit i => ({ bits := s.bits.erase i }, .unit)
  | .flipBit i => ({ bits := if i ∈ s.bits then s.bits.erase i else insert i s.bits }, .unit)
  | .getBit i => (s, ⟨decide (i ∈ s.bits)⟩)
  | .countOnes => (s, ⟨s.bits.card⟩)

/-- Deterministic specification of the growable bit vector. -/
abbrev bitVectorSpec : StateTransitionSpec.{u, u, u} :=
  StateTransitionSpec.ofFn bitVecStep.{u} (fun _ _ => True)

/-- Uniform constant worst-case charge `T_BV` per bit-vector operation (Brodnik et al. 1999). -/
@[expose] def bitVecCharge (T_BV : ℕ) : BitVecState.{u} → BitVecOp.{u} → ℕ :=
  fun _ _ => T_BV

@[simp] theorem bitVecStep_flipBit (s : BitVecState.{u}) (i : ℕ) :
    bitVecStep s (.flipBit i) =
      ({ bits := if i ∈ s.bits then s.bits.erase i else insert i s.bits }, .unit) := rfl

@[simp] theorem bitVecStep_getBit (s : BitVecState.{u}) (i : ℕ) :
    bitVecStep s (.getBit i) = (s, ⟨decide (i ∈ s.bits)⟩) := rfl

@[simp] theorem bitVecStep_countOnes (s : BitVecState.{u}) :
    bitVecStep s .countOnes = (s, ⟨s.bits.card⟩) := rfl

@[simp] theorem bitVecCharge_flipBit (T_BV : ℕ) (s : BitVecState.{u}) (i : ℕ) :
    bitVecCharge T_BV s (.flipBit i) = T_BV := rfl

@[simp] theorem bitVecCharge_getBit (T_BV : ℕ) (s : BitVecState.{u}) (i : ℕ) :
    bitVecCharge T_BV s (.getBit i) = T_BV := rfl

@[simp] theorem bitVecCharge_countOnes (T_BV : ℕ) (s : BitVecState.{u}) :
    bitVecCharge T_BV s .countOnes = T_BV := rfl

/-- Operations on an `O(1)` metadata register holding a value of type `S`. -/
inductive RegOp (S : Type u) : Type u where
  /-- Read the current value. -/
  | get
  /-- Replace the current value with `x`. -/
  | set (x : S)

/-- Result type for `RegOp`. -/
@[expose] def RegResult (S : Type u) : RegOp S → Type u
  | .get => S
  | .set _ => PUnit.{u + 1}

/-- Transition function for `regSpec`. -/
@[expose] def regStep {S : Type u} (s : S) : (o : RegOp S) → S × RegResult S o
  | .get => (s, s)
  | .set x => (x, .unit)

/-- Deterministic specification of an `O(1)` metadata register. -/
abbrev regSpec (S : Type u) : StateTransitionSpec.{u, u, u} :=
  StateTransitionSpec.ofFn (regStep (S := S)) (fun _ _ => True)

/-- Uniform constant charge `T_reg` per register access. -/
@[expose] def regCharge {S : Type u} (T_reg : ℕ) : S → RegOp S → ℕ :=
  fun _ _ => T_reg

@[simp] theorem regStep_get {S : Type u} (s : S) : regStep s .get = (s, s) := rfl

@[simp] theorem regStep_set {S : Type u} (s x : S) : regStep s (.set x) = (x, .unit) := rfl

@[simp] theorem regCharge_get {S : Type u} (T_reg : ℕ) (s : S) :
    regCharge T_reg s .get = T_reg := rfl

@[simp] theorem regCharge_set {S : Type u} (T_reg : ℕ) (s x : S) :
    regCharge T_reg s (.set x) = T_reg := rfl

end Primitives

/-! ## Fringe Colored Ancestor Module (Section 3.2, Lemma 2) -/

section FringeColoredAncestor

variable {V C : Type u} [DecidableEq V] [DecidableEq C]

/-- Mathematical state of the dynamic fringe colored ancestor problem. -/
structure FringeState (V C : Type u) where
  /-- Underlying rooted tree. -/
  tree : RTree V
  /-- Explicit color table. -/
  exp : V → C → Bool

/-- Operations on the fringe colored ancestor problem. -/
inductive FringeOp (V C : Type u) : Type u where
  /-- Lowest `c`-colored ancestor of an uncolored node `u`. -/
  | lowestColoredAnc (u : V) (c : C)
  /-- First explicitly `c`-colored entry strictly after `entryIdx u` (used for soft W-links and
  subtree color tests). -/
  | firstColoredDesc (u : V) (c : C)
  /-- Test whether `(v, c)` is explicitly colored. -/
  | hasColor (v : V) (c : C)
  /-- Explicitly mark `(v, c)`. -/
  | addColor (v : V) (c : C)
  /-- Attach fresh leaf `leaf` under `parent`. -/
  | insertLeaf (parent leaf : V)
  /-- Insert fresh node `mid` directly above `child`. -/
  | splitEdge (child mid : V)
  /-- First Euler-tour index of `u`. -/
  | entryIdx (u : V)
  /-- Last Euler-tour index of `u`. -/
  | exitIdx (u : V)

/-- Result type for `FringeOp`. -/
@[expose] def FringeResult (V C : Type u) : FringeOp V C → Type u
  | .lowestColoredAnc _ _ => Option V
  | .firstColoredDesc _ _ => Option V
  | .hasColor _ _ => ULift.{u} Bool
  | .addColor _ _ => PUnit.{u + 1}
  | .insertLeaf _ _ => PUnit.{u + 1}
  | .splitEdge _ _ => PUnit.{u + 1}
  | .entryIdx _ => ULift.{u} ℕ
  | .exitIdx _ => ULift.{u} ℕ

/-- Transition function for `fringeColoredAncestorSpec`. -/
@[expose] noncomputable def fringeStep (s : FringeState V C) :
    (o : FringeOp V C) → FringeState V C × FringeResult V C o
  | .lowestColoredAnc u c =>
    (s, RTree.lowestAncOpt s.tree u
      (RTree.eulerPred s.tree s.exp u c) (RTree.eulerSucc s.tree s.exp u c))
  | .firstColoredDesc u c =>
    (s, RTree.eulerSuccAt s.tree.eulerTour s.exp (RTree.entryIdx s.tree u) c)
  | .hasColor v c => (s, ⟨s.exp v c⟩)
  | .addColor v c =>
    ({ s with exp := fun u d => if u = v ∧ d = c then true else s.exp u d }, .unit)
  | .insertLeaf parent leaf => ({ s with tree := s.tree.insertLeaf parent leaf }, .unit)
  | .splitEdge child mid => ({ s with tree := s.tree.splitEdge child mid }, .unit)
  | .entryIdx u => (s, ⟨RTree.entryIdx s.tree u⟩)
  | .exitIdx u => (s, ⟨RTree.exitIdx s.tree u⟩)

/-- Admissibility for `fringeColoredAncestorSpec`. -/
@[expose] def fringeValid (s : FringeState V C) : FringeOp V C → Prop
  | .lowestColoredAnc u c =>
    s.tree.Nodup ∧ u ∈ s.tree.nodes ∧ ¬ RTree.IsColored s.tree (fun v d => s.exp v d = true) u c
  | .firstColoredDesc u _ => s.tree.Nodup ∧ u ∈ s.tree.nodes
  | .hasColor _ _ => True
  | .addColor _ _ => True
  | .insertLeaf parent leaf => s.tree.Nodup ∧ parent ∈ s.tree.nodes ∧ leaf ∉ s.tree.nodes
  | .splitEdge child mid => s.tree.Nodup ∧ child ∈ s.tree.nodes ∧ mid ∉ s.tree.nodes
  | .entryIdx u => s.tree.Nodup ∧ u ∈ s.tree.nodes
  | .exitIdx u => s.tree.Nodup ∧ u ∈ s.tree.nodes

@[simp] theorem fringeStep_lowestColoredAnc (s : FringeState V C) (u : V) (c : C) :
    fringeStep s (.lowestColoredAnc u c) = (s, RTree.lowestAncOpt s.tree u
      (RTree.eulerPred s.tree s.exp u c) (RTree.eulerSucc s.tree s.exp u c)) := rfl

@[simp] theorem fringeStep_firstColoredDesc (s : FringeState V C) (u : V) (c : C) :
    fringeStep s (.firstColoredDesc u c) =
      (s, RTree.eulerSuccAt s.tree.eulerTour s.exp (RTree.entryIdx s.tree u) c) := rfl

@[simp] theorem fringeStep_hasColor (s : FringeState V C) (v : V) (c : C) :
    fringeStep s (.hasColor v c) = (s, ⟨s.exp v c⟩) := rfl

@[simp] theorem fringeStep_addColor (s : FringeState V C) (v : V) (c : C) :
    fringeStep s (.addColor v c) =
      ({ s with exp := fun u d => if u = v ∧ d = c then true else s.exp u d }, .unit) := rfl

@[simp] theorem fringeStep_insertLeaf (s : FringeState V C) (parent leaf : V) :
    fringeStep s (.insertLeaf parent leaf) =
      ({ s with tree := s.tree.insertLeaf parent leaf }, .unit) := rfl

@[simp] theorem fringeStep_splitEdge (s : FringeState V C) (child mid : V) :
    fringeStep s (.splitEdge child mid) =
      ({ s with tree := s.tree.splitEdge child mid }, .unit) := rfl

@[simp] theorem fringeStep_entryIdx (s : FringeState V C) (u : V) :
    fringeStep s (.entryIdx u) = (s, ⟨RTree.entryIdx s.tree u⟩) := rfl

@[simp] theorem fringeStep_exitIdx (s : FringeState V C) (u : V) :
    fringeStep s (.exitIdx u) = (s, ⟨RTree.exitIdx s.tree u⟩) := rfl

end FringeColoredAncestor

section FringeValidAPI

variable {V C : Type u}

theorem fringeValid_lowestColoredAnc (s : FringeState V C) (u : V) (c : C) :
    fringeValid s (.lowestColoredAnc u c) =
      (s.tree.Nodup ∧ u ∈ s.tree.nodes ∧
        ¬ RTree.IsColored s.tree (fun v d => s.exp v d = true) u c) := rfl

theorem fringeValid_firstColoredDesc (s : FringeState V C) (u : V) (c : C) :
    fringeValid s (.firstColoredDesc u c) = (s.tree.Nodup ∧ u ∈ s.tree.nodes) := rfl

@[simp] theorem fringeValid_hasColor (s : FringeState V C) (v : V) (c : C) :
    fringeValid s (.hasColor v c) = True := rfl

@[simp] theorem fringeValid_addColor (s : FringeState V C) (v : V) (c : C) :
    fringeValid s (.addColor v c) = True := rfl

theorem fringeValid_insertLeaf (s : FringeState V C) (parent leaf : V) :
    fringeValid s (.insertLeaf parent leaf) =
      (s.tree.Nodup ∧ parent ∈ s.tree.nodes ∧ leaf ∉ s.tree.nodes) := rfl

theorem fringeValid_splitEdge (s : FringeState V C) (child mid : V) :
    fringeValid s (.splitEdge child mid) =
      (s.tree.Nodup ∧ child ∈ s.tree.nodes ∧ mid ∉ s.tree.nodes) := rfl

theorem fringeValid_entryIdx (s : FringeState V C) (u : V) :
    fringeValid s (.entryIdx u) = (s.tree.Nodup ∧ u ∈ s.tree.nodes) := rfl

theorem fringeValid_exitIdx (s : FringeState V C) (u : V) :
    fringeValid s (.exitIdx u) = (s.tree.Nodup ∧ u ∈ s.tree.nodes) := rfl

end FringeValidAPI

/-- Deterministic specification of the dynamic fringe colored ancestor problem. -/
noncomputable abbrev fringeColoredAncestorSpec (V C : Type u)
    [DecidableEq V] [DecidableEq C] : StateTransitionSpec.{u, u, u} :=
  StateTransitionSpec.ofFn (fringeStep (V := V) (C := C)) (fringeValid (V := V) (C := C))

section FringeColoredAncestor

variable {V C : Type u} [DecidableEq V] [DecidableEq C]

/-- Representation invariant linking `FringeState` to `(coloredPredSpec × dynamicLCASpec)`. -/
def fringeRep (s : FringeState V C) (e : ColoredPredState V C × RTree V) : Prop :=
  e.1.items = s.tree.eulerTour ∧ e.1.exp = s.exp ∧ e.2 = s.tree

omit [DecidableEq V] [DecidableEq C] in
/-- Unfolding characterization of `fringeRep`. -/
theorem fringeRep_iff {s : FringeState V C} {e : ColoredPredState V C × RTree V} :
    fringeRep s e ↔ e.1.items = s.tree.eulerTour ∧ e.1.exp = s.exp ∧ e.2 = s.tree := by
  rfl

/-- Method implementations of `fringeColoredAncestorSpec` on
`product (coloredPredSpec V C) (dynamicLCASpec V)` (Section 3.2, Lemma 2). -/
def fringeMethods :
    Methods (fringeColoredAncestorSpec V C) (product (coloredPredSpec V C) (dynamicLCASpec V))
  | .lowestColoredAnc u c =>
    .liftBind (.inr (.entryIdx u)) fun en =>
    .liftBind (.inl (.pred en.down c)) fun p =>
    .liftBind (.inl (.succ en.down c)) fun q =>
      match p, q with
      | none, none => .pure none
      | some uL, none =>
        .liftBind (.inr (.lca uL u)) fun l1 => .pure (some l1)
      | none, some uR =>
        .liftBind (.inr (.lca u uR)) fun l2 => .pure (some l2)
      | some uL, some uR =>
        .liftBind (.inr (.lca uL u)) fun l1 =>
        .liftBind (.inr (.lca u uR)) fun l2 =>
        .liftBind (.inr (.entryIdx l1)) fun i1 =>
        .liftBind (.inr (.entryIdx l2)) fun i2 =>
          .pure (some (if i1.down ≤ i2.down then l2 else l1))
  | .firstColoredDesc u c =>
    .liftBind (.inr (.entryIdx u)) fun en =>
    .liftBind (.inl (.succ en.down c)) fun ans => .pure ans
  | .hasColor v c =>
    .liftBind (.inl (.hasColor v c)) fun b => .pure b
  | .addColor v c =>
    .liftBind (.inl (.addColor v c)) fun _ => .pure .unit
  | .insertLeaf parent leaf =>
    .liftBind (.inr (.entryIdx parent)) fun en =>
    .liftBind (.inl (.insertAt (en.down + 1) (leaf, true))) fun _ =>
    .liftBind (.inl (.insertAt (en.down + 1) (leaf, false))) fun _ =>
    .liftBind (.inr (.insertLeaf parent leaf)) fun _ => .pure .unit
  | .splitEdge child mid =>
    .liftBind (.inr (.entryIdx child)) fun en =>
    .liftBind (.inr (.exitIdx child)) fun ex =>
    .liftBind (.inl (.insertAt en.down (mid, false))) fun _ =>
    .liftBind (.inl (.insertAt (ex.down + 2) (mid, true))) fun _ =>
    .liftBind (.inr (.splitEdge child mid)) fun _ => .pure .unit
  | .entryIdx u =>
    .liftBind (.inr (.entryIdx u)) fun en => .pure en
  | .exitIdx u =>
    .liftBind (.inr (.exitIdx u)) fun ex => .pure ex

omit [DecidableEq V] [DecidableEq C] in
private theorem mem_nodes_of_eulerPredAt_eq_some {t : RTree V} {exp : V → C → Bool}
    {idx : ℕ} {x : C} {v : V}
    (h : RTree.eulerPredAt t.eulerTour exp idx x = some v) : v ∈ t.nodes := by
  obtain ⟨i, hi, _, _, rfl, _⟩ := (RTree.eulerPredAt_eq_some_iff ..).mp h
  have hmem : t.eulerTour[i]'hi ∈ t.eulerTour := List.getElem_mem hi
  cases hb : (t.eulerTour[i]'hi).2
  · have hpair : t.eulerTour[i]'hi = ((t.eulerTour[i]'hi).1, false) := Prod.ext rfl hb
    exact (RTree.mem_eulerTour_iff t _ false).mp (hpair ▸ hmem)
  · have hpair : t.eulerTour[i]'hi = ((t.eulerTour[i]'hi).1, true) := Prod.ext rfl hb
    exact (RTree.mem_eulerTour_iff t _ true).mp (hpair ▸ hmem)

omit [DecidableEq V] [DecidableEq C] in
private theorem mem_nodes_of_eulerSuccAt_eq_some {t : RTree V} {exp : V → C → Bool}
    {idx : ℕ} {x : C} {v : V}
    (h : RTree.eulerSuccAt t.eulerTour exp idx x = some v) : v ∈ t.nodes := by
  obtain ⟨i, hi, _, _, rfl, _⟩ := (RTree.eulerSuccAt_eq_some_iff ..).mp h
  have hmem : t.eulerTour[i]'hi ∈ t.eulerTour := List.getElem_mem hi
  cases hb : (t.eulerTour[i]'hi).2
  · have hpair : t.eulerTour[i]'hi = ((t.eulerTour[i]'hi).1, false) := Prod.ext rfl hb
    exact (RTree.mem_eulerTour_iff t _ false).mp (hpair ▸ hmem)
  · have hpair : t.eulerTour[i]'hi = ((t.eulerTour[i]'hi).1, true) := Prod.ext rfl hb
    exact (RTree.mem_eulerTour_iff t _ true).mp (hpair ▸ hmem)

/-- Verified module implementing `fringeColoredAncestorSpec` on
`coloredPredSpec × dynamicLCASpec`. -/
noncomputable def fringeColoredAncestorModule :
    Module (fringeColoredAncestorSpec V C) (product (coloredPredSpec V C) (dynamicLCASpec V)) :=
  Module.ofFn fringeMethods fringeRep
    (fun {s e} o hr hv => by
      rcases e with ⟨cp, lcaT⟩
      dsimp only [fringeRep] at hr
      obtain ⟨hitems, hexp, rfl⟩ := hr
      cases o with
      | lowestColoredAnc u c =>
        obtain ⟨ht, hu, _⟩ := hv
        have hp_mem : ∀ uL,
            RTree.eulerPredAt cp.items cp.exp (RTree.entryIdx s.tree u) c = some uL →
            uL ∈ s.tree.nodes := fun uL h => by
          rw [hitems, hexp] at h; exact mem_nodes_of_eulerPredAt_eq_some h
        have hq_mem : ∀ uR,
            RTree.eulerSuccAt cp.items cp.exp (RTree.entryIdx s.tree u) c = some uR →
            uR ∈ s.tree.nodes := fun uR h => by
          rw [hitems, hexp] at h; exact mem_nodes_of_eulerSuccAt_eq_some h
        dsimp only [fringeMethods, StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
          StateTransitionSpec.stepFn, productStepFn, coloredPredStep, dynamicLCAStep]
        cases hp : RTree.eulerPredAt cp.items cp.exp (RTree.entryIdx s.tree u) c with
        | none =>
          cases hq : RTree.eulerSuccAt cp.items cp.exp (RTree.entryIdx s.tree u) c with
          | none =>
            dsimp only [StateTransitionSpec.runClient, StateTransitionSpec.stepFn, productStepFn,
              coloredPredStep, dynamicLCAStep]
            simp [StateTransitionSpec.ValidHistory, coloredPredValid, dynamicLCAValid, ht, hu]
          | some uR =>
            have huR := hq_mem uR hq
            dsimp only [StateTransitionSpec.runClient, StateTransitionSpec.stepFn, productStepFn,
              coloredPredStep, dynamicLCAStep]
            simp [StateTransitionSpec.ValidHistory, dynamicLCAStep,
              coloredPredValid, dynamicLCAValid, ht, hu, huR]
        | some uL =>
          have huL := hp_mem uL hp
          cases hq : RTree.eulerSuccAt cp.items cp.exp (RTree.entryIdx s.tree u) c with
          | none =>
            dsimp only [StateTransitionSpec.runClient, StateTransitionSpec.stepFn, productStepFn,
              coloredPredStep, dynamicLCAStep]
            simp [StateTransitionSpec.ValidHistory, dynamicLCAStep,
              coloredPredValid, dynamicLCAValid, ht, hu, huL]
          | some uR =>
            have huR := hq_mem uR hq
            have hl1 : s.tree.lca uL u ∈ s.tree.nodes :=
              (RTree.isLCA_iff.mp (RTree.isLCA_lca ht huL hu)).1.mem_left
            have hl2 : s.tree.lca u uR ∈ s.tree.nodes :=
              (RTree.isLCA_iff.mp (RTree.isLCA_lca ht hu huR)).1.mem_left
            dsimp only [StateTransitionSpec.runClient, StateTransitionSpec.stepFn, productStepFn,
              coloredPredStep, dynamicLCAStep]
            simp [StateTransitionSpec.ValidHistory, dynamicLCAStep,
              coloredPredValid, dynamicLCAValid, ht, hu, huL, huR, hl1, hl2]
      | firstColoredDesc u c =>
        obtain ⟨ht, hu⟩ := hv
        dsimp only [fringeMethods, StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
          StateTransitionSpec.stepFn, productStepFn, coloredPredStep, dynamicLCAStep]
        simp [StateTransitionSpec.ValidHistory, coloredPredValid, dynamicLCAValid, ht, hu]
      | hasColor v c =>
        dsimp only [fringeMethods, StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
          StateTransitionSpec.stepFn, productStepFn, coloredPredStep, dynamicLCAStep]
        simp [StateTransitionSpec.ValidHistory, coloredPredValid]
      | addColor v c =>
        dsimp only [fringeMethods, StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
          StateTransitionSpec.stepFn, productStepFn, coloredPredStep, dynamicLCAStep]
        simp [StateTransitionSpec.ValidHistory, coloredPredValid]
      | insertLeaf parent leaf =>
        obtain ⟨ht, hpar, hfresh⟩ := hv
        have hlt := RTree.entryIdx_lt_exitIdx ht hpar
        dsimp only [fringeMethods, StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
          StateTransitionSpec.stepFn, productStepFn, coloredPredStep, dynamicLCAStep]
        simp only [StateTransitionSpec.ValidHistory, coloredPredStep, dynamicLCAStep,
          coloredPredValid, dynamicLCAValid, hitems, length_insertAt, and_true]
        exact ⟨⟨ht, hpar⟩, by omega, by omega, ht, hpar, hfresh⟩
      | splitEdge child mid =>
        obtain ⟨ht, hch, hfresh⟩ := hv
        have hlt := RTree.entryIdx_lt_exitIdx ht hch
        dsimp only [fringeMethods, StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
          StateTransitionSpec.stepFn, productStepFn, coloredPredStep, dynamicLCAStep]
        simp only [StateTransitionSpec.ValidHistory, coloredPredStep, dynamicLCAStep,
          coloredPredValid, dynamicLCAValid, hitems, length_insertAt, and_true]
        exact ⟨⟨ht, hch⟩, ⟨ht, hch⟩, by omega, by omega, ht, hch, hfresh⟩
      | entryIdx u =>
        obtain ⟨ht, hu⟩ := hv
        dsimp only [fringeMethods, StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
          StateTransitionSpec.stepFn, productStepFn, coloredPredStep, dynamicLCAStep]
        simp [StateTransitionSpec.ValidHistory, dynamicLCAValid, ht, hu]
      | exitIdx u =>
        obtain ⟨ht, hu⟩ := hv
        dsimp only [fringeMethods, StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
          StateTransitionSpec.stepFn, productStepFn, coloredPredStep, dynamicLCAStep]
        simp [StateTransitionSpec.ValidHistory, dynamicLCAValid, ht, hu])
    (fun {s e} o hr hv => by
      rcases e with ⟨cp, lcaT⟩
      dsimp only [fringeRep] at hr
      obtain ⟨hitems, hexp, rfl⟩ := hr
      cases o with
      | lowestColoredAnc u c =>
        obtain ⟨ht, hu, hnot⟩ := hv
        have hunamb := (RTree.euler_pred_succ_unambiguous ht s.exp hu hnot).2
        dsimp only [fringeMethods, StateTransitionSpec.clientResult,
          StateTransitionSpec.clientState, StateTransitionSpec.runClient,
          StateTransitionSpec.stepFn, productStepFn, coloredPredStep, dynamicLCAStep,
          fringeStep, fringeRep]
        rw [RTree.eulerPred_eq_eulerPredAt, RTree.eulerSucc_eq_eulerSuccAt, ← hunamb]
        cases hp : RTree.eulerPredAt cp.items cp.exp (RTree.entryIdx s.tree u) c with
        | none =>
          cases hq : RTree.eulerSuccAt cp.items cp.exp (RTree.entryIdx s.tree u) c with
          | none =>
            rw [hitems, hexp] at hp hq
            rw [hp, hq]
            exact ⟨(RTree.lowestAncOpt_none_none s.tree u).symm, hitems, hexp, rfl⟩
          | some uR =>
            rw [hitems, hexp] at hp hq
            rw [hp, hq]
            exact ⟨(RTree.lowestAncOpt_none_some s.tree u uR).symm, hitems, hexp, rfl⟩
        | some uL =>
          cases hq : RTree.eulerSuccAt cp.items cp.exp (RTree.entryIdx s.tree u) c with
          | none =>
            rw [hitems, hexp] at hp hq
            rw [hp, hq]
            exact ⟨(RTree.lowestAncOpt_some_none s.tree u uL).symm, hitems, hexp, rfl⟩
          | some uR =>
            rw [hitems, hexp] at hp hq
            rw [hp, hq]
            exact ⟨(RTree.lowestAncOpt_some_some s.tree u uL uR).symm, hitems, hexp, rfl⟩
      | firstColoredDesc u c =>
        dsimp only [fringeMethods, StateTransitionSpec.clientResult,
          StateTransitionSpec.clientState, StateTransitionSpec.runClient,
          StateTransitionSpec.stepFn, productStepFn, coloredPredStep, dynamicLCAStep,
          fringeStep, fringeRep]
        exact ⟨by rw [hitems, hexp], hitems, hexp, rfl⟩
      | hasColor v c =>
        dsimp only [fringeMethods, StateTransitionSpec.clientResult,
          StateTransitionSpec.clientState, StateTransitionSpec.runClient,
          StateTransitionSpec.stepFn, productStepFn, coloredPredStep, dynamicLCAStep,
          fringeStep, fringeRep]
        exact ⟨by rw [hexp], hitems, hexp, rfl⟩
      | addColor v c =>
        dsimp only [fringeMethods, StateTransitionSpec.clientResult,
          StateTransitionSpec.clientState, StateTransitionSpec.runClient,
          StateTransitionSpec.stepFn, productStepFn, coloredPredStep, dynamicLCAStep,
          fringeStep, fringeRep]
        exact ⟨rfl, hitems, by rw [hexp], rfl⟩
      | insertLeaf parent leaf =>
        obtain ⟨ht, hpar, _⟩ := hv
        have het := RTree.insertLeaf_eulerTour (leaf := leaf) ht hpar
        dsimp only [fringeMethods, StateTransitionSpec.clientResult,
          StateTransitionSpec.clientState, StateTransitionSpec.runClient,
          StateTransitionSpec.stepFn, productStepFn, coloredPredStep, dynamicLCAStep,
          fringeStep, fringeRep]
        exact ⟨rfl, by rw [hitems, het], hexp, rfl⟩
      | splitEdge child mid =>
        obtain ⟨ht, hch, _⟩ := hv
        have het := RTree.splitEdge_eulerTour (mid := mid) ht hch
        dsimp only [fringeMethods, StateTransitionSpec.clientResult,
          StateTransitionSpec.clientState, StateTransitionSpec.runClient,
          StateTransitionSpec.stepFn, productStepFn, coloredPredStep, dynamicLCAStep,
          fringeStep, fringeRep]
        exact ⟨rfl, by rw [hitems, het], hexp, rfl⟩
      | entryIdx u =>
        dsimp only [fringeMethods, StateTransitionSpec.clientResult,
          StateTransitionSpec.clientState, StateTransitionSpec.runClient,
          StateTransitionSpec.stepFn, productStepFn, coloredPredStep, dynamicLCAStep,
          fringeStep, fringeRep]
        exact ⟨rfl, hitems, hexp, rfl⟩
      | exitIdx u =>
        dsimp only [fringeMethods, StateTransitionSpec.clientResult,
          StateTransitionSpec.clientState, StateTransitionSpec.runClient,
          StateTransitionSpec.stepFn, productStepFn, coloredPredStep, dynamicLCAStep,
          fringeStep, fringeRep]
        exact ⟨rfl, hitems, hexp, rfl⟩)

/-- Unfolding characterization of `fringeColoredAncestorModule.rep`. -/
theorem fringeColoredAncestorModule_rep_iff {s : FringeState V C}
    {e : ColoredPredState V C × RTree V} :
    (fringeColoredAncestorModule (V := V) (C := C)).rep s e ↔ fringeRep s e := by
  rfl

/-- Worst-case per-operation charge on `fringeColoredAncestorSpec` in terms of `T_CP` and `T_LCA`.
-/
@[expose] def fringeCharge (T_CP : ℕ → ℕ) (T_LCA : ℕ) (s : FringeState V C) : FringeOp V C → ℕ
  | .lowestColoredAnc _ _ => 2 * T_CP s.tree.eulerTour.length + 5 * T_LCA
  | .firstColoredDesc _ _ => T_CP s.tree.eulerTour.length + T_LCA
  | .hasColor _ _ => T_CP s.tree.eulerTour.length
  | .addColor _ _ => 2 * T_CP s.tree.eulerTour.length
  | .insertLeaf _ _ => 2 * T_CP (s.tree.eulerTour.length + 1) + 2 * T_LCA
  | .splitEdge _ _ => 2 * T_CP (s.tree.eulerTour.length + 1) + 3 * T_LCA
  | .entryIdx _ => T_LCA
  | .exitIdx _ => T_LCA

end FringeColoredAncestor

section FringeChargeAPI

variable {V C : Type u}

@[simp] theorem fringeCharge_lowestColoredAnc (T_CP : ℕ → ℕ) (T_LCA : ℕ) (s : FringeState V C)
    (u : V) (c : C) :
    fringeCharge T_CP T_LCA s (.lowestColoredAnc u c) =
      2 * T_CP s.tree.eulerTour.length + 5 * T_LCA := rfl

@[simp] theorem fringeCharge_firstColoredDesc (T_CP : ℕ → ℕ) (T_LCA : ℕ) (s : FringeState V C)
    (u : V) (c : C) :
    fringeCharge T_CP T_LCA s (.firstColoredDesc u c) =
      T_CP s.tree.eulerTour.length + T_LCA := rfl

@[simp] theorem fringeCharge_hasColor (T_CP : ℕ → ℕ) (T_LCA : ℕ) (s : FringeState V C)
    (v : V) (c : C) :
    fringeCharge T_CP T_LCA s (.hasColor v c) = T_CP s.tree.eulerTour.length := rfl

@[simp] theorem fringeCharge_addColor (T_CP : ℕ → ℕ) (T_LCA : ℕ) (s : FringeState V C)
    (v : V) (c : C) :
    fringeCharge T_CP T_LCA s (.addColor v c) = 2 * T_CP s.tree.eulerTour.length := rfl

@[simp] theorem fringeCharge_insertLeaf (T_CP : ℕ → ℕ) (T_LCA : ℕ) (s : FringeState V C)
    (parent leaf : V) :
    fringeCharge T_CP T_LCA s (.insertLeaf parent leaf) =
      2 * T_CP (s.tree.eulerTour.length + 1) + 2 * T_LCA := rfl

@[simp] theorem fringeCharge_splitEdge (T_CP : ℕ → ℕ) (T_LCA : ℕ) (s : FringeState V C)
    (child mid : V) :
    fringeCharge T_CP T_LCA s (.splitEdge child mid) =
      2 * T_CP (s.tree.eulerTour.length + 1) + 3 * T_LCA := rfl

@[simp] theorem fringeCharge_entryIdx (T_CP : ℕ → ℕ) (T_LCA : ℕ) (s : FringeState V C) (u : V) :
    fringeCharge T_CP T_LCA s (.entryIdx u) = T_LCA := rfl

@[simp] theorem fringeCharge_exitIdx (T_CP : ℕ → ℕ) (T_LCA : ℕ) (s : FringeState V C) (u : V) :
    fringeCharge T_CP T_LCA s (.exitIdx u) = T_LCA := rfl

end FringeChargeAPI

section FringeColoredAncestor

variable {V C : Type u} [DecidableEq V] [DecidableEq C]

/-- Exact constant-factor `Module.ChargeBound` for `fringeColoredAncestorModule` under any
monotone colored-predecessor time bound `T_CP` and constant LCA bound `T_LCA`. -/
theorem fringeColoredAncestor_chargeBound {T_CP : ℕ → ℕ} (hmono : Monotone T_CP) (T_LCA : ℕ) :
    (fringeColoredAncestorModule (V := V) (C := C)).ChargeBound
      (prodCharge (coloredPredCharge T_CP) (dynamicLCACharge T_LCA))
      (fringeCharge T_CP T_LCA) := by
  refine Module.ChargeBound.ofFn fun {s e} o hr hv => ?_
  rcases e with ⟨cp, lcaT⟩
  dsimp only [fringeRep] at hr
  obtain ⟨hitems, hexp, rfl⟩ := hr
  cases o with
  | lowestColoredAnc u c =>
    dsimp only [fringeColoredAncestorModule, Module.ofFn, fringeMethods,
      StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
      StateTransitionSpec.stepFn, productStepFn, coloredPredStep, dynamicLCAStep,
      fringeCharge]
    cases RTree.eulerPredAt cp.items cp.exp (RTree.entryIdx s.tree u) c <;>
    cases RTree.eulerSuccAt cp.items cp.exp (RTree.entryIdx s.tree u) c <;>
    · dsimp only [StateTransitionSpec.runClient, StateTransitionSpec.totalCost, prodCharge,
        coloredPredCharge, dynamicLCACharge, StateTransitionSpec.stepFn, productStepFn,
        coloredPredStep, dynamicLCAStep]
      rw [hitems]
      omega
  | firstColoredDesc u c =>
    dsimp only [fringeColoredAncestorModule, Module.ofFn, fringeMethods,
      StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
      StateTransitionSpec.totalCost, prodCharge, coloredPredCharge, dynamicLCACharge,
      StateTransitionSpec.stepFn, productStepFn, coloredPredStep, dynamicLCAStep, fringeCharge]
    rw [hitems]
    omega
  | hasColor v c =>
    dsimp only [fringeColoredAncestorModule, Module.ofFn, fringeMethods,
      StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
      StateTransitionSpec.totalCost, prodCharge, coloredPredCharge,
      StateTransitionSpec.stepFn, productStepFn, coloredPredStep, fringeCharge]
    rw [hitems]
    omega
  | addColor v c =>
    dsimp only [fringeColoredAncestorModule, Module.ofFn, fringeMethods,
      StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
      StateTransitionSpec.totalCost, prodCharge, coloredPredCharge,
      StateTransitionSpec.stepFn, productStepFn, coloredPredStep, fringeCharge]
    rw [hitems]
    omega
  | insertLeaf parent leaf =>
    have hle1 : T_CP s.tree.eulerTour.length ≤ T_CP (s.tree.eulerTour.length + 1) :=
      hmono (Nat.le_succ _)
    dsimp only [fringeColoredAncestorModule, Module.ofFn, fringeMethods,
      StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
      StateTransitionSpec.totalCost, prodCharge, coloredPredCharge, dynamicLCACharge,
      StateTransitionSpec.stepFn, productStepFn, coloredPredStep, dynamicLCAStep, fringeCharge]
    rw [hitems, length_insertAt]
    omega
  | splitEdge child mid =>
    have hle1 : T_CP s.tree.eulerTour.length ≤ T_CP (s.tree.eulerTour.length + 1) :=
      hmono (Nat.le_succ _)
    dsimp only [fringeColoredAncestorModule, Module.ofFn, fringeMethods,
      StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
      StateTransitionSpec.totalCost, prodCharge, coloredPredCharge, dynamicLCACharge,
      StateTransitionSpec.stepFn, productStepFn, coloredPredStep, dynamicLCAStep, fringeCharge]
    rw [hitems, length_insertAt]
    omega
  | entryIdx u =>
    dsimp only [fringeColoredAncestorModule, Module.ofFn, fringeMethods,
      StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
      StateTransitionSpec.totalCost, prodCharge, dynamicLCACharge,
      StateTransitionSpec.stepFn, productStepFn, dynamicLCAStep, fringeCharge]
    omega
  | exitIdx u =>
    dsimp only [fringeColoredAncestorModule, Module.ofFn, fringeMethods,
      StateTransitionSpec.clientHistory, StateTransitionSpec.runClient,
      StateTransitionSpec.totalCost, prodCharge, dynamicLCACharge,
      StateTransitionSpec.stepFn, productStepFn, dynamicLCAStep, fringeCharge]
    omega

end FringeColoredAncestor

/-! ## Asymptotic `IsBigO` transport (`O(log^2 log n)` and `O(log log n)`) -/

section Asymptotics

private theorem exp_two_lt_sixteen : Real.exp 2 < 16 := by
  have h1 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h0 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  nlinarith

/-- `log (log (C * n + K)) = O(log (log n))` as `n → ∞` for any `C > 0` and `K : ℕ`. -/
theorem isBigO_log_log_linear (C K : ℕ) (hC : 0 < C) :
    (fun n : ℕ => Real.log (Real.log ((C * n + K : ℕ) : ℝ))) =O[Filter.atTop]
      (fun n : ℕ => Real.log (Real.log (n : ℝ))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨2, Filter.eventually_atTop.mpr ⟨max (C + K) 16, fun n hn => ?_⟩⟩
  have hn16 : 16 ≤ n := le_trans (le_max_right _ _) hn
  have hnCK : C + K ≤ n := le_trans (le_max_left _ _) hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlogn_gt2 : 2 < Real.log (n : ℝ) := by
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2)
      (lt_of_lt_of_le exp_two_lt_sixteen (by exact_mod_cast hn16))
  have hloglogn_pos : 0 < Real.log (Real.log (n : ℝ)) := Real.log_pos (by linarith)
  have hlin_le : (C * n + K : ℕ) ≤ n * n := by
    have : K ≤ K * n := Nat.le_mul_of_pos_right K (by omega)
    have : (C + K) * n ≤ n * n := Nat.mul_le_mul_right n hnCK
    rw [Nat.add_mul] at this; omega
  have hlin_ge : n ≤ C * n + K := by have := Nat.mul_le_mul_right n hC; omega
  have hlin_pos : (0 : ℝ) < ((C * n + K : ℕ) : ℝ) := by exact_mod_cast (show 0 < C * n + K by omega)
  have hlog_ge : Real.log (n : ℝ) ≤ Real.log ((C * n + K : ℕ) : ℝ) :=
    Real.log_le_log hn_pos (by exact_mod_cast hlin_ge)
  have hlog_le : Real.log ((C * n + K : ℕ) : ℝ) ≤ (Real.log (n : ℝ)) ^ 2 := by
    calc Real.log ((C * n + K : ℕ) : ℝ)
        ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log hlin_pos (by rw [sq]; exact_mod_cast hlin_le)
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; norm_num
      _ ≤ (Real.log (n : ℝ)) ^ 2 := by rw [sq]; nlinarith
  have hloglog_le :
      Real.log (Real.log ((C * n + K : ℕ) : ℝ)) ≤ 2 * Real.log (Real.log (n : ℝ)) := by
    calc Real.log (Real.log ((C * n + K : ℕ) : ℝ))
        ≤ Real.log ((Real.log (n : ℝ)) ^ 2) := Real.log_le_log (by linarith) hlog_le
      _ = 2 * Real.log (Real.log (n : ℝ)) := by rw [Real.log_pow]; norm_num
  rw [Real.norm_of_nonneg (Real.log_nonneg (by linarith)), Real.norm_of_nonneg hloglogn_pos.le]
  exact hloglog_le

/-- `(log (log (C * n + K))) ^ 2 = O((log (log n)) ^ 2)` as `n → ∞`. -/
theorem isBigO_log_log_sq_linear (C K : ℕ) (hC : 0 < C) :
    (fun n : ℕ => (Real.log (Real.log ((C * n + K : ℕ) : ℝ))) ^ 2) =O[Filter.atTop]
      (fun n : ℕ => (Real.log (Real.log (n : ℝ))) ^ 2) := by
  have h := isBigO_log_log_linear C K hC
  simpa only [sq] using h.mul h

/-- `1 = O(log (log n))` as `n → ∞`. -/
theorem isBigO_const_log_log (c : ℝ) :
    (fun _ : ℕ => c) =O[Filter.atTop] (fun n : ℕ => Real.log (Real.log (n : ℝ))) := by
  rw [Asymptotics.isBigO_iff]
  refine ⟨|c| / Real.log 2 + 1, Filter.eventually_atTop.mpr ⟨16, fun n hn => ?_⟩⟩
  have hn_gt_exp2 : Real.exp 2 < (n : ℝ) :=
    lt_of_lt_of_le exp_two_lt_sixteen (by exact_mod_cast hn)
  have hlogn_gt2 : 2 < Real.log (n : ℝ) := by
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2) hn_gt_exp2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hll_ge : Real.log 2 ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log (by norm_num) hlogn_gt2.le
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (le_trans hlog2_pos.le hll_ge)]
  have hdiv : |c| = (|c| / Real.log 2) * Real.log 2 := by field_simp
  have hnonneg : 0 ≤ |c| / Real.log 2 := div_nonneg (abs_nonneg c) hlog2_pos.le
  nlinarith

/-- `1 = O((log (log n)) ^ 2)` as `n → ∞`. -/
theorem isBigO_const_log_log_sq (c : ℝ) :
    (fun _ : ℕ => c) =O[Filter.atTop] (fun n : ℕ => (Real.log (Real.log (n : ℝ))) ^ 2) := by
  have h1 := isBigO_const_log_log c
  have h2 := isBigO_const_log_log (1 : ℝ)
  simpa only [mul_one, sq] using h1.mul h2

/-- `log (log n) = O((log (log n)) ^ 2)` as `n → ∞`. -/
theorem isBigO_log_log_sq_of_log_log :
    (fun n : ℕ => Real.log (Real.log (n : ℝ))) =O[Filter.atTop]
      (fun n : ℕ => (Real.log (Real.log (n : ℝ))) ^ 2) := by
  have h := isBigO_const_log_log (1 : ℝ)
  have hid : (fun n : ℕ => Real.log (Real.log (n : ℝ))) =O[Filter.atTop]
      (fun n : ℕ => Real.log (Real.log (n : ℝ))) := Asymptotics.isBigO_refl _ _
  simpa only [one_mul, sq] using h.mul hid

/-- Pulling a linear scaling `n ↦ C * n + K` back through `IsBigO` at `Filter.atTop`. -/
theorem isBigO_comp_linear {f g : ℕ → ℝ} (h : f =O[Filter.atTop] g) (C K : ℕ) (hC : 0 < C) :
    (fun n : ℕ => f (C * n + K)) =O[Filter.atTop] (fun n : ℕ => g (C * n + K)) := by
  have htend : Filter.Tendsto (fun n : ℕ => C * n + K) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨b, fun n hn => ?_⟩
    have : 1 * n ≤ C * n := Nat.mul_le_mul_right n hC
    omega
  exact h.comp_tendsto htend

end Asymptotics

end Papers.arxiv_2604_27548
