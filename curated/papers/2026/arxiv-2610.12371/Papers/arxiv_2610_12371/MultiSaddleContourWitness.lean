module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathaniel Gorski, Xin Liang, Hanqi Guo, Bei
   Wang, "FeatureZ: A General Framework for Feature-Preserving Compression via Pointwise Bounds
   and Star Classification", arXiv:2610.12371 (v1), https://arxiv.org/abs/2610.12371. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homotopy.Contractible
public import Papers.arxiv_2610_12371.ContourTree
public import Papers.arxiv_2610_12371.ContourTreeBounds
public import Papers.arxiv_2610_12371.ContourTreePreservation
public import Papers.arxiv_2610_12371.DomainConnectivity
public import Papers.arxiv_2610_12371.MergeTree
public import Papers.arxiv_2610_12371.PersistenceDiagram
public import Papers.arxiv_2610_12371.Quantization
public import Papers.arxiv_2610_12371.SimplicialField
public import Papers.arxiv_2610_12371.SimplifiedMergeTree
public import Papers.arxiv_2610_12371.StarCorrection
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

import Mathlib.Tactic.Linarith

/-!
# Intended-Domain 3D Multi-Saddle Contour Tree Witness

Constructs a concrete, non-degenerate multi-saddle 3D Freudenthal–Kuhn contour tree witness on
`structuredGrid3D 1 1 1` with injective field `f3Fn`, exercising join and split saddles,
Carr–Snoeyink–Axen leaf peeling (`contourTreeEdges`), 0D persistence diagrams, off-node bounds,
lossy quantization, and simplified FeatureZ contour-tree preservation.

## Main declarations

- `Papers.arxiv_2610_12371.witness_multi_saddle_3d_contour_tree`: multi-saddle 3D Freudenthal–
  Kuhn contour tree witness (`structuredGrid3D 1 1 1`, `f3Fn`, join saddle `(0, 0, 0)`, split
  saddle `(1, 1, 1)`, 6 contour tree nodes, 5 edges, 3 persistence pairs, off-node bounds at
  `(1, 0, 1)` and `(0, 1, 1)`, lossy output, and simplified FeatureZ preservation).
-/

public section

open AbstractSimplicialComplex Set

namespace Papers.arxiv_2610_12371

section MultiSaddleWitnessHelpers

private lemma initQuant_eq_of_half_window {V : Type*} (L U f g : V → ℝ) (P : ℕ) {x : V} {n : ℤ}
    (hL : L x < g x + (n : ℝ)) (hU : g x + (n : ℝ) < U x)
    (herr : |g x + (n : ℝ) - f x| < (1 / 2 : ℝ)) :
    (initQuantState L U f g (1 / 2) P).val x = g x + (n : ℝ) ∧
      (initQuantState L U f g (1 / 2) P).prec x = 0 := by
  refine initQuant_eq_of_unique_int L U f g P hL hU herr.le fun m _ _ hm ↦ ?_
  have hdiff : |(m : ℝ) - n| < 1 := by
    rw [show (m : ℝ) - n = (g x + m - f x) - (g x + n - f x) by ring]
    exact lt_of_le_of_lt (abs_sub _ _) (by linarith)
  have hzi : |m - n| < 1 := by exact_mod_cast hdiff
  rcases abs_lt.mp hzi with ⟨_, _⟩
  omega

private lemma initQuant_eq_of_node {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [Fintype V] [Nonempty V] {f : V → ℝ} (g : V → ℝ) {ξ η : ℝ} (P : ℕ)
    (hξ : 0 ≤ ξ) {x : V} (hx : IsSimplifiedContourTreeNode K f η x) :
    (initQuantState (clampedContourTreeLowerBound K f ξ η)
      (clampedContourTreeUpperBound K f ξ η) f g ξ P).val x = f x := by
  have hadm := (isAdmissibleState_initQuantState (clampedContourTreeLowerBound K f ξ η)
    (clampedContourTreeUpperBound K f ξ η) f g ξ P).1 x
  have hL : clampedContourTreeLowerBound K f ξ η x = f x := by
    rw [clampedContourTreeLowerBound_def, contourTreeLowerBound_of_node K hx]
    exact max_eq_right (by linarith)
  have hU : clampedContourTreeUpperBound K f ξ η x = f x := by
    rw [clampedContourTreeUpperBound_def, contourTreeUpperBound_of_node K hx]
    exact min_eq_right (by linarith)
  exact isInBounds_tight_eq hL hU hadm

end MultiSaddleWitnessHelpers

section MultiSaddle3DWitness

private lemma grid111_mergeTreeLe_facts :
    let K := structuredGrid3D 1 1 1
    MergeTreeLe K f3Fn (0, 0, 1) (0, 0, 0) ∧
    MergeTreeLe K f3Fn (1, 1, 0) (0, 0, 0) ∧
    MergeTreeLe K f3Fn (0, 0, 0) (0, 1, 0) ∧
    MergeTreeLe K f3Fn (0, 0, 1) (0, 1, 0) ∧
    MergeTreeLe K f3Fn (1, 1, 0) (0, 1, 0) := by
  intro K
  obtain ⟨h001, h110, h000, _, _, _, _, h010⟩ := grid111_f3Fn_val_eq
  have h1 : MergeTreeLe K f3Fn (0, 0, 1) (0, 0, 0) :=
    (mergeTreeLe_iff_edgePath K f3Fn_inj (0, 0, 1) (0, 0, 0)).mpr ⟨by linarith,
      EdgePathIn.single K (by linarith) le_rfl (pair_mem_grid111_iff.mpr (by decide))⟩
  have h2 : MergeTreeLe K f3Fn (1, 1, 0) (0, 0, 0) :=
    (mergeTreeLe_iff_edgePath K f3Fn_inj (1, 1, 0) (0, 0, 0)).mpr ⟨by linarith,
      EdgePathIn.single K (by linarith) le_rfl (pair_mem_grid111_iff.mpr (by decide))⟩
  have h3 : MergeTreeLe K f3Fn (0, 0, 0) (0, 1, 0) :=
    (mergeTreeLe_iff_edgePath K f3Fn_inj (0, 0, 0) (0, 1, 0)).mpr ⟨by linarith,
      EdgePathIn.single K (by linarith) le_rfl (pair_mem_grid111_iff.mpr (by decide))⟩
  exact ⟨h1, h2, h3, mergeTreeLe_trans K h1 h3, mergeTreeLe_trans K h2 h3⟩

private lemma grid111_splitTreeLe_facts :
    let K := structuredGrid3D 1 1 1
    let fn := fun z ↦ -f3Fn z
    MergeTreeLe K fn (0, 1, 0) (1, 1, 1) ∧
    MergeTreeLe K fn (1, 0, 0) (1, 1, 1) ∧
    MergeTreeLe K fn (1, 1, 1) (0, 0, 1) ∧
    MergeTreeLe K fn (0, 1, 0) (0, 0, 1) ∧
    MergeTreeLe K fn (1, 0, 0) (0, 0, 1) := by
  intro K fn
  have hinj : Function.Injective fn := fun _ _ h ↦ f3Fn_inj (neg_inj.mp h)
  obtain ⟨h001, _, _, h111, _, h100, _, h010⟩ := grid111_f3Fn_val_eq
  have h1 : MergeTreeLe K fn (0, 1, 0) (1, 1, 1) :=
    (mergeTreeLe_iff_edgePath K hinj (0, 1, 0) (1, 1, 1)).mpr
      ⟨by change -f3Fn _ ≤ -f3Fn _; linarith,
       EdgePathIn.single K (by change -f3Fn _ ≤ -f3Fn _; linarith) le_rfl
         (pair_mem_grid111_iff.mpr (by decide))⟩
  have h2 : MergeTreeLe K fn (1, 0, 0) (1, 1, 1) :=
    (mergeTreeLe_iff_edgePath K hinj (1, 0, 0) (1, 1, 1)).mpr
      ⟨by change -f3Fn _ ≤ -f3Fn _; linarith,
       EdgePathIn.single K (by change -f3Fn _ ≤ -f3Fn _; linarith) le_rfl
         (pair_mem_grid111_iff.mpr (by decide))⟩
  have h3 : MergeTreeLe K fn (1, 1, 1) (0, 0, 1) :=
    (mergeTreeLe_iff_edgePath K hinj (1, 1, 1) (0, 0, 1)).mpr
      ⟨by change -f3Fn _ ≤ -f3Fn _; linarith,
       EdgePathIn.single K (by change -f3Fn _ ≤ -f3Fn _; linarith) le_rfl
         (pair_mem_grid111_iff.mpr (by decide))⟩
  exact ⟨h1, h2, h3, mergeTreeLe_trans K h1 h3, mergeTreeLe_trans K h2 h3⟩

private lemma grid111_simplifiedMergeEdge_of_ge62 {η : ℝ} (hη1 : η ≤ 1)
    {x : GridPoint3D 1 1 1} (hx : f3Fn (1, 1, 1) ≤ f3Fn x) (hx_max : x ≠ (0, 1, 0)) :
    simplifiedMergeEdge (structuredGrid3D 1 1 1) f3Fn η (vertex _ x) =
      ((0, 0, 0), (0, 1, 0)) := by
  let K := structuredGrid3D 1 1 1
  have hconn := isConnectedComplex_structuredGrid3D_one
  have hnf := grid111_node_facts hη1
  obtain ⟨hm1, hm2, hm3, _, _⟩ := grid111_mergeTreeLe_facts
  obtain ⟨h001, h110, h000, h111, _, _, _, h010⟩ := grid111_f3Fn_val_eq
  have hη_lt : η < f3Fn (globalMax f3Fn) - f3Fn (globalMin f3Fn) := by
    rw [f3Fn_globalMax, f3Fn_globalMin]; linarith
  have hlt_max : plExtension K f3Fn (vertex K x) < f3Fn (globalMax f3Fn) := by
    rw [plExtension_vertex, f3Fn_globalMax]
    exact lt_of_le_of_ne (by rw [← f3Fn_globalMax]; exact isGlobalMax_globalMax f3Fn x)
      fun h ↦ hx_max (f3Fn_inj h)
  have hreg := inSimplifiedMergeRegion_simplifiedMergeEdge K hconn f3Fn_inj hη_lt
    (p := vertex K x) hlt_max
  obtain ⟨e₁, e₂, he_eq⟩ : ∃ a b, simplifiedMergeEdge K f3Fn η (vertex K x) = (a, b) :=
    ⟨_, _, rfl⟩
  rw [he_eq] at hreg; dsimp only at hreg
  have hlt_xb : f3Fn x < f3Fn e₂ := by simpa using hreg.lt_upper
  have hxb_62 : f3Fn (1, 1, 1) < f3Fn e₂ := lt_of_le_of_lt hx hlt_xb
  have hb_eq : e₂ = (0, 1, 0) := by
    rcases (hnf.2.2.1 e₂).mp hreg.1.2.1 with h | h | h | h
    · rw [h] at hxb_62; linarith
    · rw [h] at hxb_62; linarith
    · rw [h] at hxb_62; linarith
    · exact h
  have ha_ne : e₁ ≠ (0, 1, 0) := hb_eq ▸ hreg.1.2.2.2.1
  have ha_eq : e₁ = (0, 0, 0) := by
    rcases (hnf.2.2.1 e₁).mp hreg.1.1 with rfl | rfl | rfl | rfl
    · exfalso
      rcases hreg.1.2.2.2.2 (0, 0, 0) ((hnf.2.2.1 (0, 0, 0)).mpr (Or.inr (Or.inr (Or.inl rfl))))
        hm1 (hb_eq ▸ hm3) with he | he
      · exact absurd he (by decide)
      · exact absurd (he.trans hb_eq) (by decide)
    · exfalso
      rcases hreg.1.2.2.2.2 (0, 0, 0) ((hnf.2.2.1 (0, 0, 0)).mpr (Or.inr (Or.inr (Or.inl rfl))))
        hm2 (hb_eq ▸ hm3) with he | he
      · exact absurd he (by decide)
      · exact absurd (he.trans hb_eq) (by decide)
    · rfl
    · exact absurd rfl ha_ne
  rw [he_eq]
  exact Prod.ext ha_eq hb_eq

private lemma grid111_simplifiedSplitEdge_of_lt62 {η : ℝ} (hη1 : η ≤ 1)
    {x : GridPoint3D 1 1 1} (hx : f3Fn x < f3Fn (1, 1, 1)) (hx_min : x ≠ (0, 0, 1)) :
    simplifiedSplitEdge (structuredGrid3D 1 1 1) f3Fn η (vertex _ x) =
      ((0, 0, 1), (1, 1, 1)) := by
  let K := structuredGrid3D 1 1 1
  have hconn := isConnectedComplex_structuredGrid3D_one
  have hnf := grid111_node_facts hη1
  obtain ⟨hs1, hs2, hs3, _, _⟩ := grid111_splitTreeLe_facts
  obtain ⟨h001, h110, h000, h111, _, h100, _, h010⟩ := grid111_f3Fn_val_eq
  have hη_lt : η < f3Fn (globalMax f3Fn) - f3Fn (globalMin f3Fn) := by
    rw [f3Fn_globalMax, f3Fn_globalMin]; linarith
  have hreg := inSimplifiedSplitRegion_simplifiedSplitEdge_vertex K hconn f3Fn_inj hη_lt
    (x := x) (f3Fn_globalMin.symm ▸ hx_min)
  obtain ⟨s₁, s₂, hs_eq⟩ : ∃ a b, simplifiedSplitEdge K f3Fn η (vertex K x) = (a, b) :=
    ⟨_, _, rfl⟩
  rw [hs_eq] at hreg; dsimp only at hreg
  have hlt_cx : f3Fn s₁ < f3Fn x := by simpa using hreg.gt_lower
  have hlt_c62 : f3Fn s₁ < f3Fn (1, 1, 1) := lt_trans hlt_cx hx
  have hc_eq : s₁ = (0, 0, 1) := by
    rcases (hnf.2.2.2 s₁).mp hreg.1.2.1 with h | h | h | h
    · rw [h] at hlt_c62; linarith
    · rw [h] at hlt_c62; linarith
    · rw [h] at hlt_c62; linarith
    · exact h
  have hd_ne : s₂ ≠ (0, 0, 1) := hc_eq ▸ hreg.1.2.2.2.1
  have hd_eq : s₂ = (1, 1, 1) := by
    rcases (hnf.2.2.2 s₂).mp hreg.1.1 with rfl | rfl | rfl | rfl
    · exfalso
      rcases hreg.1.2.2.2.2 (1, 1, 1) ((hnf.2.2.2 (1, 1, 1)).mpr (Or.inr (Or.inr (Or.inl rfl))))
        hs1 (hc_eq ▸ hs3) with he | he
      · exact absurd he (by decide)
      · exact absurd (he.trans hc_eq) (by decide)
    · exfalso
      rcases hreg.1.2.2.2.2 (1, 1, 1) ((hnf.2.2.2 (1, 1, 1)).mpr (Or.inr (Or.inr (Or.inl rfl))))
        hs2 (hc_eq ▸ hs3) with he | he
      · exact absurd he (by decide)
      · exact absurd (he.trans hc_eq) (by decide)
    · rfl
    · exact absurd rfl hd_ne
  rw [hs_eq]
  exact Prod.ext hc_eq hd_eq

private lemma grid111_simplifiedSplitEdge_101 {η : ℝ} (hη1 : η ≤ 1) :
    simplifiedSplitEdge (structuredGrid3D 1 1 1) f3Fn η (vertex _ (1, 0, 1)) =
      ((1, 1, 1), (1, 0, 0)) := by
  let K := structuredGrid3D 1 1 1
  have hconn := isConnectedComplex_structuredGrid3D_one
  have hnf := grid111_node_facts hη1
  obtain ⟨h001, _, _, h111, h101, h100, _, h010⟩ := grid111_f3Fn_val_eq
  have hη_lt : η < f3Fn (globalMax f3Fn) - f3Fn (globalMin f3Fn) := by
    rw [f3Fn_globalMax, f3Fn_globalMin]; linarith
  have hreg := inSimplifiedSplitRegion_simplifiedSplitEdge_vertex K hconn f3Fn_inj hη_lt
    (x := (1, 0, 1)) (by rw [f3Fn_globalMin]; decide)
  obtain ⟨s₁, s₂, hs_eq⟩ : ∃ a b, simplifiedSplitEdge K f3Fn η (vertex K (1, 0, 1)) = (a, b) :=
    ⟨_, _, rfl⟩
  rw [hs_eq] at hreg; dsimp only at hreg
  have hw : (1, 0, 1) ∈ belowLinkVertices K (fun z ↦ -f3Fn z) (1, 1, 1) :=
    (mem_belowLinkVertices_iff K).mpr
      ⟨mem_linkVertices_grid111_iff.mpr ⟨by decide, by decide⟩, by linarith⟩
  have h111_anc : (1, 1, 1) ∈ mergeNodeAncestors K (fun z ↦ -f3Fn z) η (vertex K (1, 0, 1)) :=
    (mem_mergeNodeAncestors_iff K).mpr ⟨(hnf.2.2.2 (1, 1, 1)).mpr (Or.inr (Or.inr (Or.inl rfl))),
      by rw [plExtension_vertex]; linarith,
      (1, 0, 1), hw, JoinedIn.refl
          (by simp only [mem_strictSublevelSet_iff, plExtension_vertex]; linarith)⟩
  have hc_min := hreg.2.2.1 (1, 1, 1) h111_anc
  have hc_le : f3Fn (1, 1, 1) ≤ f3Fn s₁ := by
    change -f3Fn s₁ ≤ -f3Fn (1, 1, 1) at hc_min; linarith
  have hc_lt : f3Fn s₁ < f3Fn (1, 0, 1) := by simpa using hreg.gt_lower
  have hc_eq : s₁ = (1, 1, 1) := by
    rcases (hnf.2.2.2 s₁).mp hreg.1.2.1 with h | h | h | h
    · rw [h] at hc_lt; linarith
    · rw [h] at hc_lt; linarith
    · exact h
    · rw [h] at hc_le; linarith
  have hd_eq : s₂ = (1, 0, 0) := by
    rcases hreg.2.2.2 with ⟨_, _, hjx, hj0⟩ | ⟨hno, _⟩
    · have hj_x0 : JoinedIn (strictSublevelSet K (fun z ↦ -f3Fn z) (-f3Fn (1, 1, 1)))
          (vertex K (1, 0, 1)) (vertex K s₂) :=
        hc_eq ▸ (hjx.trans hj0.symm)
      have hpath : EdgePathIn K (fun z ↦ 62 < f3Val z) (1, 0, 1) s₂ :=
        edgePath_mono K (fun z hz ↦ (f3Fn_lt_iff (1, 1, 1) z).mp (neg_lt_neg_iff.mp hz))
          (edgePath_of_joinedIn_strictSublevel K hj_x0)
      have hs2_ne : s₂ ≠ (0, 1, 0) := by
        intro heq; subst heq
        exact edgePathIn_closed_of_barrier K (fun w ↦ decide (w.1 = 1)) (1, 0, 1) (0, 1, 0)
          (by decide) (by decide) (fun a b ha hb hK hBa ↦ by
            rw [pair_mem_grid111_iff] at hK; revert a b ha hb hK hBa; decide) hpath
      rcases (hnf.2.2.2 s₂).mp hreg.1.1 with h | h | h | h
      · exact absurd h hs2_ne
      · exact h
      · exact absurd (h.trans hc_eq.symm) hreg.1.2.2.2.1
      · exfalso
        have hlt := hreg.1.lt; change -f3Fn s₂ < -f3Fn s₁ at hlt
        rw [h, hc_eq] at hlt; linarith
    · exfalso
      have he100 : IsSimplifiedSplitEdge K f3Fn η (1, 1, 1) (1, 0, 0) := by
        refine ⟨(hnf.2.2.2 (1, 0, 0)).mpr (Or.inr (Or.inl rfl)),
          (hnf.2.2.2 (1, 1, 1)).mpr (Or.inr (Or.inr (Or.inl rfl))),
          grid111_splitTreeLe_facts.2.1, by decide, fun c hc hc1 hc2 ↦ ?_⟩
        have hc_le' : f3Fn c ≤ f3Fn (1, 0, 0) := by
          have := mergeTreeLe_le K hc1; change -f3Fn (1, 0, 0) ≤ -f3Fn c at this; linarith
        rcases (hnf.2.2.2 c).mp hc with rfl | rfl | rfl | rfl
        · linarith
        · exact Or.inl rfl
        · exact Or.inr rfl
        · have h_le := mergeTreeLe_le K hc2
          change -f3Fn (0, 0, 1) ≤ -f3Fn (1, 1, 1) at h_le; linarith
      have hw_100 : (1, 0, 0) ∈ belowLinkVertices K (fun z ↦ -f3Fn z) (1, 1, 1) :=
        (mem_belowLinkVertices_iff K).mpr
          ⟨mem_linkVertices_grid111_iff.mpr ⟨by decide, by decide⟩, by linarith⟩
      exact (hc_eq ▸ hno) (1, 0, 0) he100 ⟨(1, 0, 0), hw_100,
        joinedIn_strictSublevel_of_edgePath K (by change -f3Fn _ < -f3Fn _; linarith)
          (EdgePathIn.single K (by change -f3Fn _ < -f3Fn _; linarith)
            (by change -f3Fn _ < -f3Fn _; linarith) (pair_mem_grid111_iff.mpr (by decide))),
        JoinedIn.refl
          (by simp only [mem_strictSublevelSet_iff, plExtension_vertex]; linarith)⟩
  rw [hs_eq]
  exact Prod.ext hc_eq hd_eq

private lemma grid111_simplifiedSplitEdge_011 {η : ℝ} (hη1 : η ≤ 1) :
    simplifiedSplitEdge (structuredGrid3D 1 1 1) f3Fn η (vertex _ (0, 1, 1)) =
      ((1, 1, 1), (0, 1, 0)) := by
  let K := structuredGrid3D 1 1 1
  have hconn := isConnectedComplex_structuredGrid3D_one
  have hnf := grid111_node_facts hη1
  obtain ⟨h001, _, _, h111, _, h100, h011, h010⟩ := grid111_f3Fn_val_eq
  have hη_lt : η < f3Fn (globalMax f3Fn) - f3Fn (globalMin f3Fn) := by
    rw [f3Fn_globalMax, f3Fn_globalMin]; linarith
  have hreg := inSimplifiedSplitRegion_simplifiedSplitEdge_vertex K hconn f3Fn_inj hη_lt
    (x := (0, 1, 1)) (by rw [f3Fn_globalMin]; decide)
  obtain ⟨s₁, s₂, hs_eq⟩ : ∃ a b, simplifiedSplitEdge K f3Fn η (vertex K (0, 1, 1)) = (a, b) :=
    ⟨_, _, rfl⟩
  rw [hs_eq] at hreg; dsimp only at hreg
  have hw : (0, 1, 1) ∈ belowLinkVertices K (fun z ↦ -f3Fn z) (1, 1, 1) :=
    (mem_belowLinkVertices_iff K).mpr
      ⟨mem_linkVertices_grid111_iff.mpr ⟨by decide, by decide⟩, by linarith⟩
  have h111_anc : (1, 1, 1) ∈ mergeNodeAncestors K (fun z ↦ -f3Fn z) η (vertex K (0, 1, 1)) :=
    (mem_mergeNodeAncestors_iff K).mpr ⟨(hnf.2.2.2 (1, 1, 1)).mpr (Or.inr (Or.inr (Or.inl rfl))),
      by rw [plExtension_vertex]; linarith,
      (0, 1, 1), hw, JoinedIn.refl
          (by simp only [mem_strictSublevelSet_iff, plExtension_vertex]; linarith)⟩
  have hc_min := hreg.2.2.1 (1, 1, 1) h111_anc
  have hc_le : f3Fn (1, 1, 1) ≤ f3Fn s₁ := by
    change -f3Fn s₁ ≤ -f3Fn (1, 1, 1) at hc_min; linarith
  have hc_lt : f3Fn s₁ < f3Fn (0, 1, 1) := by simpa using hreg.gt_lower
  have hc_eq : s₁ = (1, 1, 1) := by
    rcases (hnf.2.2.2 s₁).mp hreg.1.2.1 with h | h | h | h
    · rw [h] at hc_lt; linarith
    · exfalso
      have hmle := hreg.splitTreeLe
      rw [h] at hmle
      have hinj_neg : Function.Injective (fun z ↦ -f3Fn z) :=
        fun _ _ h' ↦ f3Fn_inj (neg_inj.mp h')
      have hpath := ((mergeTreeLe_iff_edgePath K hinj_neg (0, 1, 1) (1, 0, 0)).mp hmle).2
      exact edgePathIn_closed_of_barrier K (fun w ↦ decide (w.1 = 0)) (0, 1, 1) (1, 0, 0)
        (by decide) (by decide) (fun a b ha hb hK hBa ↦ by
          rw [pair_mem_grid111_iff] at hK
          have ha' : f3Val (1, 0, 0) ≤ f3Val a := not_lt.mp fun hlt ↦
            not_le_of_gt (neg_lt_neg_iff.mpr ((f3Fn_lt_iff a (1, 0, 0)).mpr hlt)) ha
          have hb' : f3Val (1, 0, 0) ≤ f3Val b := not_lt.mp fun hlt ↦
            not_le_of_gt (neg_lt_neg_iff.mpr ((f3Fn_lt_iff b (1, 0, 0)).mpr hlt)) hb
          exact (by decide : ∀ x y : GridPoint3D 1 1 1,
            f3Val (1, 0, 0) ≤ f3Val x → f3Val (1, 0, 0) ≤ f3Val y →
            grid111Adj x y = true → decide (x.1 = 0) = true →
            decide (y.1 = 0) = true) a b ha' hb' hK hBa) hpath
    · exact h
    · rw [h] at hc_le; linarith
  have hd_eq : s₂ = (0, 1, 0) := by
    rcases hreg.2.2.2 with ⟨_, _, hjx, hj0⟩ | ⟨hno, _⟩
    · have hj_x0 : JoinedIn (strictSublevelSet K (fun z ↦ -f3Fn z) (-f3Fn (1, 1, 1)))
          (vertex K (0, 1, 1)) (vertex K s₂) :=
        hc_eq ▸ (hjx.trans hj0.symm)
      have hpath : EdgePathIn K (fun z ↦ 62 < f3Val z) (0, 1, 1) s₂ :=
        edgePath_mono K (fun z hz ↦ (f3Fn_lt_iff (1, 1, 1) z).mp (neg_lt_neg_iff.mp hz))
          (edgePath_of_joinedIn_strictSublevel K hj_x0)
      have hs2_ne : s₂ ≠ (1, 0, 0) := by
        intro heq; subst heq
        exact edgePathIn_closed_of_barrier K (fun w ↦ decide (w.1 = 0)) (0, 1, 1) (1, 0, 0)
          (by decide) (by decide) (fun a b ha hb hK hBa ↦ by
            rw [pair_mem_grid111_iff] at hK; revert a b ha hb hK hBa; decide) hpath
      rcases (hnf.2.2.2 s₂).mp hreg.1.1 with h | h | h | h
      · exact h
      · exact absurd h hs2_ne
      · exact absurd (h.trans hc_eq.symm) hreg.1.2.2.2.1
      · exfalso
        have hlt := hreg.1.lt; change -f3Fn s₂ < -f3Fn s₁ at hlt
        rw [h, hc_eq] at hlt; linarith
    · exfalso
      have he010 : IsSimplifiedSplitEdge K f3Fn η (1, 1, 1) (0, 1, 0) := by
        refine ⟨(hnf.2.2.2 (0, 1, 0)).mpr (Or.inl rfl),
          (hnf.2.2.2 (1, 1, 1)).mpr (Or.inr (Or.inr (Or.inl rfl))),
          grid111_splitTreeLe_facts.1, by decide, fun c hc hc1 hc2 ↦ ?_⟩
        have hc_le' : f3Fn c ≤ f3Fn (0, 1, 0) := by
          have := mergeTreeLe_le K hc1; change -f3Fn (0, 1, 0) ≤ -f3Fn c at this; linarith
        rcases (hnf.2.2.2 c).mp hc with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exfalso
          rcases hc1.resolve_left (by decide) with ⟨_, w, hw_lk, hw_lt, _⟩
          have hlt' : f3Fn (1, 0, 0) < f3Fn w := neg_lt_neg_iff.mp hw_lt
          exact absurd hlt' (not_lt_of_gt (isLocalMax_f3Fn_iff.mpr (Or.inl rfl) w hw_lk))
        · exact Or.inr rfl
        · have h_le := mergeTreeLe_le K hc2
          change -f3Fn (0, 0, 1) ≤ -f3Fn (1, 1, 1) at h_le; linarith
      have hw_010 : (0, 1, 0) ∈ belowLinkVertices K (fun z ↦ -f3Fn z) (1, 1, 1) :=
        (mem_belowLinkVertices_iff K).mpr
          ⟨mem_linkVertices_grid111_iff.mpr ⟨by decide, by decide⟩, by linarith⟩
      exact (hc_eq ▸ hno) (0, 1, 0) he010 ⟨(0, 1, 0), hw_010,
        joinedIn_strictSublevel_of_edgePath K (by change -f3Fn _ < -f3Fn _; linarith)
          (EdgePathIn.single K (by change -f3Fn _ < -f3Fn _; linarith)
            (by change -f3Fn _ < -f3Fn _; linarith) (pair_mem_grid111_iff.mpr (by decide))),
        JoinedIn.refl
          (by simp only [mem_strictSublevelSet_iff, plExtension_vertex]; linarith)⟩
  rw [hs_eq]
  exact Prod.ext hc_eq hd_eq

private def f3Rank : GridPoint3D 1 1 1 → ℕ
  | (0, 0, 1) => 0
  | (1, 1, 0) => 1
  | (0, 0, 0) => 2
  | (1, 1, 1) => 3
  | (1, 0, 0) => 4
  | (0, 1, 0) => 5
  | _ => 6

private def f3MergeOrd (u v : GridPoint3D 1 1 1) : Bool :=
  let r := f3Rank u; let s := f3Rank v
  (r == s) || (r == 0 && 2 ≤ s) || (r == 1 && 2 ≤ s) || (r == 2 && 3 ≤ s) ||
    (r == 3 && 4 ≤ s) || (r == 4 && s == 5)

private def f3SplitOrd (u v : GridPoint3D 1 1 1) : Bool :=
  let r := f3Rank u; let s := f3Rank v
  (r == s) || (r == 5 && (s == 3 || s == 2 || s == 1 || s == 0)) ||
    (r == 4 && (s == 3 || s == 2 || s == 1 || s == 0)) ||
    (r == 3 && (s == 2 || s == 1 || s == 0)) ||
    (r == 2 && (s == 1 || s == 0)) ||
    (r == 1 && s == 0)

private def f3MergeLow (x : GridPoint3D 1 1 1) : GridPoint3D 1 1 1 :=
  if x == (1, 1, 1) || x == (1, 0, 0) then (0, 0, 0) else x

private def f3MergeUpp (x : GridPoint3D 1 1 1) : GridPoint3D 1 1 1 :=
  if x == (1, 1, 1) || x == (1, 0, 0) then (0, 1, 0) else x

private def f3SplitLow (x : GridPoint3D 1 1 1) : GridPoint3D 1 1 1 :=
  if x == (0, 0, 0) || x == (1, 1, 0) then (1, 1, 1) else x

private def f3SplitUpp (x : GridPoint3D 1 1 1) : GridPoint3D 1 1 1 :=
  if x == (0, 0, 0) || x == (1, 1, 0) then (0, 0, 1) else x

private lemma grid111_mem_activeChildren_iff {V : Type*} [DecidableEq V]
    {A : Finset V} {Q : V → V → Prop} {u v : V} :
    v ∈ activeChildren A Q u ↔
      v ∈ activeDescendants A Q u ∧ ∀ w ∈ activeDescendants A Q u, Q v w → w = v := by
  classical
  exact Finset.mem_filter

private def grid111Nodes : Finset (GridPoint3D 1 1 1) :=
  {(0, 0, 1), (1, 1, 0), (0, 0, 0), (1, 1, 1), (1, 0, 0), (0, 1, 0)}

private lemma grid111_augMergeLe_iff :
    ∀ u ∈ grid111Nodes, ∀ v ∈ grid111Nodes,
      AugMergeLe (structuredGrid3D 1 1 1) f3Fn 1 u v ↔ f3MergeOrd u v = true := by
  let K := structuredGrid3D 1 1 1
  have hnf := grid111_node_facts (ε := 1) le_rfl
  obtain ⟨h001, h110, h000, h111, _, h100, _, h010⟩ := grid111_f3Fn_val_eq
  obtain ⟨hm1, hm2, hm3, hm4, hm5⟩ := grid111_mergeTreeLe_facts
  have hnot_m111 : ¬ IsSimplifiedMergeNode K f3Fn 1 (1, 1, 1) := by rw [hnf.2.2.1]; decide
  have hnot_m100 : ¬ IsSimplifiedMergeNode K f3Fn 1 (1, 0, 0) := by rw [hnf.2.2.1]; decide
  have hme111 : simplifiedMergeEdge K f3Fn 1 (vertex K (1, 1, 1)) = ((0, 0, 0), (0, 1, 0)) :=
    grid111_simplifiedMergeEdge_of_ge62 le_rfl le_rfl (by decide)
  have hme100 : simplifiedMergeEdge K f3Fn 1 (vertex K (1, 0, 0)) = ((0, 0, 0), (0, 1, 0)) :=
    grid111_simplifiedMergeEdge_of_ge62 le_rfl (by linarith) (by decide)
  have hno_mt_110 : ∀ u, u ≠ (1, 1, 0) → ¬ MergeTreeLe K f3Fn u (1, 1, 0) := fun u hu h ↦ by
    rcases h.resolve_left hu with ⟨_, w, hw_lk, hw_lt, _⟩
    exact absurd hw_lt (not_lt_of_gt (isLocalMin_f3Fn_iff.mpr (Or.inr rfl) w hw_lk))
  have hm001L : augMergeLower K f3Fn 1 (0, 0, 1) = (0, 0, 1) :=
    augMergeLower_of_node K ((hnf.2.2.1 _).mpr (by decide))
  have hm110L : augMergeLower K f3Fn 1 (1, 1, 0) = (1, 1, 0) :=
    augMergeLower_of_node K ((hnf.2.2.1 _).mpr (by decide))
  have hm000L : augMergeLower K f3Fn 1 (0, 0, 0) = (0, 0, 0) :=
    augMergeLower_of_node K ((hnf.2.2.1 _).mpr (by decide))
  have hm111L : augMergeLower K f3Fn 1 (1, 1, 1) = (0, 0, 0) :=
    (augMergeLower_of_not_node K hnot_m111).trans (by rw [hme111])
  have hm100L : augMergeLower K f3Fn 1 (1, 0, 0) = (0, 0, 0) :=
    (augMergeLower_of_not_node K hnot_m100).trans (by rw [hme100])
  have hm010L : augMergeLower K f3Fn 1 (0, 1, 0) = (0, 1, 0) :=
    augMergeLower_of_node K ((hnf.2.2.1 _).mpr (by decide))
  have hm001U : augMergeUpper K f3Fn 1 (0, 0, 1) = (0, 0, 1) :=
    augMergeUpper_of_node K ((hnf.2.2.1 _).mpr (by decide))
  have hm110U : augMergeUpper K f3Fn 1 (1, 1, 0) = (1, 1, 0) :=
    augMergeUpper_of_node K ((hnf.2.2.1 _).mpr (by decide))
  have hm000U : augMergeUpper K f3Fn 1 (0, 0, 0) = (0, 0, 0) :=
    augMergeUpper_of_node K ((hnf.2.2.1 _).mpr (by decide))
  have hm111U : augMergeUpper K f3Fn 1 (1, 1, 1) = (0, 1, 0) :=
    (augMergeUpper_of_not_node K hnot_m111).trans (by rw [hme111])
  have hm100U : augMergeUpper K f3Fn 1 (1, 0, 0) = (0, 1, 0) :=
    (augMergeUpper_of_not_node K hnot_m100).trans (by rw [hme100])
  have hm010U : augMergeUpper K f3Fn 1 (0, 1, 0) = (0, 1, 0) :=
    augMergeUpper_of_node K ((hnf.2.2.1 _).mpr (by decide))
  intro u hu v hv
  change AugMergeLe K f3Fn 1 u v ↔ f3MergeOrd u v = true
  simp only [grid111Nodes, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rw [augMergeLe_def]
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [hm001L, hm110L, hm000L, hm111L, hm100L, hm010L,
      hm001U, hm110U, hm000U, hm111U, hm100U, hm010U] <;>
    first
    | (refine ⟨fun _ ↦ ?_, fun _ ↦ Or.inl trivial⟩; decide)
    | (refine ⟨fun _ ↦ ?_, fun _ ↦
        Or.inr (Or.inl ⟨hnot_m111, hnot_m100, hme111.trans hme100.symm, by linarith⟩)⟩; decide)
    | (constructor <;>
        [ (intro _; decide);
          (intro _; refine Or.inr (Or.inr ?_)
           first | exact mergeTreeLe_refl _ _ _ | exact hm1 | exact hm2 | exact hm3 |
             exact hm4 | exact hm5) ])
    | (refine ⟨fun h ↦ False.elim ?_, fun h ↦ absurd h (by decide)⟩
       rcases h with h | ⟨hno1, hno2, _, hlt⟩ | hmt
       · exact absurd h (by decide)
       · first
         | (exfalso; apply hno1; dsimp only [K]; rw [hnf.2.2.1]; decide)
         | (exfalso; apply hno2; dsimp only [K]; rw [hnf.2.2.1]; decide)
         | linarith
       · first
         | (have := mergeTreeLe_le K hmt; linarith)
         | exact hno_mt_110 (0, 0, 1) (by decide) hmt)

private lemma grid111_augSplitLe_iff :
    ∀ u ∈ grid111Nodes, ∀ v ∈ grid111Nodes,
      AugSplitLe (structuredGrid3D 1 1 1) f3Fn 1 u v ↔ f3SplitOrd u v = true := by
  let K := structuredGrid3D 1 1 1
  have hnf := grid111_node_facts (ε := 1) le_rfl
  obtain ⟨h001, h110, h000, h111, _, h100, _, h010⟩ := grid111_f3Fn_val_eq
  obtain ⟨hs1, hs2, hs3, hs4, hs5⟩ := grid111_splitTreeLe_facts
  have hnot_s000 : ¬ IsSimplifiedSplitNode K f3Fn 1 (0, 0, 0) := by rw [hnf.2.2.2]; decide
  have hnot_s110 : ¬ IsSimplifiedSplitNode K f3Fn 1 (1, 1, 0) := by rw [hnf.2.2.2]; decide
  have hse000 : simplifiedSplitEdge K f3Fn 1 (vertex K (0, 0, 0)) = ((0, 0, 1), (1, 1, 1)) :=
    grid111_simplifiedSplitEdge_of_lt62 le_rfl (by linarith) (by decide)
  have hse110 : simplifiedSplitEdge K f3Fn 1 (vertex K (1, 1, 0)) = ((0, 0, 1), (1, 1, 1)) :=
    grid111_simplifiedSplitEdge_of_lt62 le_rfl (by linarith) (by decide)
  have hno_st_100 : ∀ u, u ≠ (1, 0, 0) →
      ¬ MergeTreeLe K (fun z ↦ -f3Fn z) u (1, 0, 0) := fun u hu h ↦ by
    rcases h.resolve_left hu with ⟨_, w, hw_lk, hw_lt, _⟩
    have hlt' : f3Fn (1, 0, 0) < f3Fn w := neg_lt_neg_iff.mp hw_lt
    exact absurd hlt' (not_lt_of_gt (isLocalMax_f3Fn_iff.mpr (Or.inl rfl) w hw_lk))
  have hs001L : augSplitLower K f3Fn 1 (0, 0, 1) = (0, 0, 1) :=
    augSplitLower_of_node K ((hnf.2.2.2 _).mpr (by decide))
  have hs110L : augSplitLower K f3Fn 1 (1, 1, 0) = (1, 1, 1) :=
    (augSplitLower_of_not_node K hnot_s110).trans (by rw [hse110])
  have hs000L : augSplitLower K f3Fn 1 (0, 0, 0) = (1, 1, 1) :=
    (augSplitLower_of_not_node K hnot_s000).trans (by rw [hse000])
  have hs111L : augSplitLower K f3Fn 1 (1, 1, 1) = (1, 1, 1) :=
    augSplitLower_of_node K ((hnf.2.2.2 _).mpr (by decide))
  have hs100L : augSplitLower K f3Fn 1 (1, 0, 0) = (1, 0, 0) :=
    augSplitLower_of_node K ((hnf.2.2.2 _).mpr (by decide))
  have hs010L : augSplitLower K f3Fn 1 (0, 1, 0) = (0, 1, 0) :=
    augSplitLower_of_node K ((hnf.2.2.2 _).mpr (by decide))
  have hs001U : augSplitUpper K f3Fn 1 (0, 0, 1) = (0, 0, 1) :=
    augSplitUpper_of_node K ((hnf.2.2.2 _).mpr (by decide))
  have hs110U : augSplitUpper K f3Fn 1 (1, 1, 0) = (0, 0, 1) :=
    (augSplitUpper_of_not_node K hnot_s110).trans (by rw [hse110])
  have hs000U : augSplitUpper K f3Fn 1 (0, 0, 0) = (0, 0, 1) :=
    (augSplitUpper_of_not_node K hnot_s000).trans (by rw [hse000])
  have hs111U : augSplitUpper K f3Fn 1 (1, 1, 1) = (1, 1, 1) :=
    augSplitUpper_of_node K ((hnf.2.2.2 _).mpr (by decide))
  have hs100U : augSplitUpper K f3Fn 1 (1, 0, 0) = (1, 0, 0) :=
    augSplitUpper_of_node K ((hnf.2.2.2 _).mpr (by decide))
  have hs010U : augSplitUpper K f3Fn 1 (0, 1, 0) = (0, 1, 0) :=
    augSplitUpper_of_node K ((hnf.2.2.2 _).mpr (by decide))
  intro u hu v hv
  change AugSplitLe K f3Fn 1 u v ↔ f3SplitOrd u v = true
  simp only [grid111Nodes, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rw [augSplitLe_def]
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [hs001L, hs110L, hs000L, hs111L, hs100L, hs010L,
      hs001U, hs110U, hs000U, hs111U, hs100U, hs010U] <;>
    first
    | (refine ⟨fun _ ↦ ?_, fun _ ↦ Or.inl trivial⟩; decide)
    | (refine ⟨fun _ ↦ ?_, fun _ ↦
        Or.inr (Or.inl ⟨hnot_s000, hnot_s110, hse000.trans hse110.symm, by linarith⟩)⟩; decide)
    | (constructor <;>
        [ (intro _; decide);
          (intro _; refine Or.inr (Or.inr ?_)
           first | exact mergeTreeLe_refl _ _ _ | exact hs1 | exact hs2 | exact hs3 |
             exact hs4 | exact hs5) ])
    | (refine ⟨fun h ↦ False.elim ?_, fun h ↦ absurd h (by decide)⟩
       rcases h with h | ⟨hno1, hno2, _, hlt⟩ | hmt
       · exact absurd h (by decide)
       · first
         | (exfalso; apply hno1; dsimp only [K]; rw [hnf.2.2.2]; decide)
         | (exfalso; apply hno2; dsimp only [K]; rw [hnf.2.2.2]; decide)
         | linarith
       · first
         | (have hle := mergeTreeLe_le K hmt; change -f3Fn _ ≤ -f3Fn _ at hle; linarith)
         | exact hno_st_100 (0, 1, 0) (by decide) hmt)

private lemma grid111_ch_le1 (B : Finset (GridPoint3D 1 1 1))
    (S : GridPoint3D 1 1 1 → GridPoint3D 1 1 1 → Prop) (c u : GridPoint3D 1 1 1)
    (hcB : c ∈ B) (hcu : c ≠ u) (hScu : S c u)
    (hc : ∀ w ∈ B, w ≠ u → S w u → w ≠ c → S w c) :
    (activeChildren B S u).card ≤ 1 := by
  have hsub : activeChildren B S u ⊆ {c} := fun w hw ↦ by
    rw [Finset.mem_singleton]
    by_contra hne
    have hw_mem := grid111_mem_activeChildren_iff.mp hw
    have hw' := mem_activeDescendants_iff.mp hw_mem.1
    exact hne (hw_mem.2 c (mem_activeDescendants_iff.mpr ⟨hcB, hcu, hScu⟩)
      (hc w hw'.1 hw'.2.1 hw'.2.2 hne)).symm
  exact (Finset.card_le_card hsub).trans (by simp)

private lemma grid111_peel_step0 :
    let M : GridPoint3D 1 1 1 → GridPoint3D 1 1 1 → Prop := fun u v ↦ f3MergeOrd u v = true
    let S : GridPoint3D 1 1 1 → GridPoint3D 1 1 1 → Prop := fun u v ↦ f3SplitOrd u v = true
    peelContourTree grid111Nodes M S = insert s((0, 0, 1), (0, 0, 0))
      (insert s((1, 1, 0), (0, 0, 0))
        (peelContourTree ((grid111Nodes.erase (0, 0, 1)).erase (1, 1, 0)) M S)) := by
  intro M S
  have hA : ∀ x : GridPoint3D 1 1 1, x ∈ grid111Nodes ↔ x = (0, 0, 1) ∨ x = (1, 1, 0) ∨
      x = (0, 0, 0) ∨ x = (1, 1, 1) ∨ x = (1, 0, 0) ∨ x = (0, 1, 0) := fun _ ↦ by
    simp [grid111Nodes]
  have hdesc_empty : ∀ B : Finset (GridPoint3D 1 1 1), B ⊆ grid111Nodes →
      ∀ u : GridPoint3D 1 1 1, (∀ w ∈ grid111Nodes, w ≠ u → ¬ M w u) →
      activeDescendants B M u = ∅ := fun B hB u hu ↦ by
    ext w; simp only [mem_activeDescendants_iff, Finset.notMem_empty, iff_false, not_and]
    intro hwB hne hMw; exact hu w (hB hwB) hne hMw
  have hcardA : 1 < grid111Nodes.card := by
    have hsub : ({(0, 0, 1), (0, 1, 0)} : Finset (GridPoint3D 1 1 1)) ⊆ grid111Nodes := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> decide
    exact lt_of_lt_of_le (by rw [Finset.card_pair (by decide)]; decide) (Finset.card_le_card hsub)
  refine peelContourTree_two_merge hcardA (by decide) (by decide) (by decide)
    (by simp [grid111Nodes]) (by decide) (by decide)
    (fun w hw hne ↦ by
      rcases mem_activeAncestors_iff.mp hw with ⟨hwA, hwu, hM0⟩
      rcases (hA w).mp hwA with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hwu | exact absurd rfl hne | (revert hM0; decide))
    (fun w hw hMw ↦ by
      rcases mem_activeAncestors_iff.mp hw with ⟨hwA, hw0, hM0w⟩
      rcases (hA w).mp hwA with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hw0 | rfl | (revert hM0w hMw; decide))
    (fun w hw hne ↦ by
      rcases mem_activeAncestors_iff.mp hw with ⟨hwA, hwu, hM0⟩
      rcases (hA w).mp hwA with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hwu | exact absurd rfl hne | (revert hM0; decide))
    (fun w hw hMw ↦ by
      rcases mem_activeAncestors_iff.mp hw with ⟨hwA, hw0, hM0w⟩
      rcases (hA w).mp hwA with rfl | rfl | rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hw0 | rfl | (revert hM0w hMw; decide))
    (fun v ↦ ⟨fun hv ↦ by
      rcases (hA v).mp hv.1 with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have hm : (0, 0, 1) ∈ activeDescendants grid111Nodes M (0, 0, 0) :=
          mem_activeDescendants_iff.mpr ⟨by simp [grid111Nodes], by decide, by decide⟩
        rw [hv.2.1] at hm; exact False.elim (Finset.notMem_empty _ hm)
      · have hm : (0, 0, 1) ∈ activeDescendants grid111Nodes M (1, 1, 1) :=
          mem_activeDescendants_iff.mpr ⟨by simp [grid111Nodes], by decide, by decide⟩
        rw [hv.2.1] at hm; exact False.elim (Finset.notMem_empty _ hm)
      · have hm : (0, 0, 1) ∈ activeDescendants grid111Nodes M (1, 0, 0) :=
          mem_activeDescendants_iff.mpr ⟨by simp [grid111Nodes], by decide, by decide⟩
        rw [hv.2.1] at hm; exact False.elim (Finset.notMem_empty _ hm)
      · have hm : (0, 0, 1) ∈ activeDescendants grid111Nodes M (0, 1, 0) :=
          mem_activeDescendants_iff.mpr ⟨by simp [grid111Nodes], by decide, by decide⟩
        rw [hv.2.1] at hm; exact False.elim (Finset.notMem_empty _ hm),
      by
        rintro (rfl | rfl)
        · refine ⟨by simp [grid111Nodes], hdesc_empty grid111Nodes Finset.Subset.rfl (0, 0, 1)
              fun w hw hne hMw ↦ ?_,
            ⟨(0, 0, 0), mem_activeAncestors_iff.mpr
              ⟨by simp [grid111Nodes], by decide, by decide⟩⟩,
            grid111_ch_le1 grid111Nodes S (1, 1, 0) (0, 0, 1) (by simp [grid111Nodes]) (by decide)
              (by decide) fun w hwB hne _ hwc ↦ ?_⟩
          · rcases (hA w).mp hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl hne | (revert hMw; decide)
          · rcases (hA w).mp hwB with rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl hne | exact absurd rfl hwc | decide
        · refine ⟨by simp [grid111Nodes], hdesc_empty grid111Nodes Finset.Subset.rfl (1, 1, 0)
              fun w hw hne hMw ↦ ?_,
            ⟨(0, 0, 0), mem_activeAncestors_iff.mpr
              ⟨by simp [grid111Nodes], by decide, by decide⟩⟩,
            grid111_ch_le1 grid111Nodes S (0, 0, 0) (1, 1, 0) (by simp [grid111Nodes]) (by decide)
              (by decide) fun w hwB hwu hSw hwc ↦ ?_⟩
          · rcases (hA w).mp hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl hne | (revert hMw; decide)
          · rcases (hA w).mp hwB with rfl | rfl | rfl | rfl | rfl | rfl <;>
              first | exact absurd rfl hwu | exact absurd rfl hwc | (revert hSw; decide)⟩)
    (fun v ↦ ⟨fun hv ↦ by
      have hvA := Finset.erase_subset _ _ hv.1
      rcases (hA v).mp hvA with rfl | rfl | rfl | rfl | rfl | rfl
      · exact False.elim ((Finset.mem_erase.mp hv.1).1 rfl)
      · rfl
      · have hm : (1, 1, 0) ∈ activeDescendants (grid111Nodes.erase (0, 0, 1)) M (0, 0, 0) :=
          mem_activeDescendants_iff.mpr ⟨by simp [grid111Nodes], by decide, by decide⟩
        rw [hv.2.1] at hm; exact False.elim (Finset.notMem_empty _ hm)
      · have hm : (1, 1, 0) ∈ activeDescendants (grid111Nodes.erase (0, 0, 1)) M (1, 1, 1) :=
          mem_activeDescendants_iff.mpr ⟨by simp [grid111Nodes], by decide, by decide⟩
        rw [hv.2.1] at hm; exact False.elim (Finset.notMem_empty _ hm)
      · have hm : (1, 1, 0) ∈ activeDescendants (grid111Nodes.erase (0, 0, 1)) M (1, 0, 0) :=
          mem_activeDescendants_iff.mpr ⟨by simp [grid111Nodes], by decide, by decide⟩
        rw [hv.2.1] at hm; exact False.elim (Finset.notMem_empty _ hm)
      · have hm : (1, 1, 0) ∈ activeDescendants (grid111Nodes.erase (0, 0, 1)) M (0, 1, 0) :=
          mem_activeDescendants_iff.mpr ⟨by simp [grid111Nodes], by decide, by decide⟩
        rw [hv.2.1] at hm; exact False.elim (Finset.notMem_empty _ hm),
      fun hv ↦ by
        subst hv
        refine ⟨by simp [grid111Nodes], hdesc_empty _ (Finset.erase_subset _ _) (1, 1, 0)
            fun w hw hne hMw ↦ ?_,
          ⟨(0, 0, 0), mem_activeAncestors_iff.mpr
            ⟨by simp [grid111Nodes], by decide, by decide⟩⟩,
          grid111_ch_le1 _ S (0, 0, 0) (1, 1, 0) (by simp [grid111Nodes]) (by decide) (by decide)
            fun w hwB hwu hSw hwc ↦ ?_⟩
        · rcases (hA w).mp hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl hne | (revert hMw; decide)
        · rcases (hA w).mp (Finset.erase_subset _ _ hwB) with
            rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl hwu | exact absurd rfl hwc | (revert hSw; decide)⟩)
    (fun v ↦ ⟨fun hv ↦ by
      have hvA := Finset.erase_subset _ _ hv.1
      rcases (hA v).mp hvA with rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · exact False.elim ((Finset.mem_erase.mp hv.1).1 rfl)
      · have hm : (0, 0, 1) ∈ activeDescendants (grid111Nodes.erase (1, 1, 0)) M (0, 0, 0) :=
          mem_activeDescendants_iff.mpr ⟨by simp [grid111Nodes], by decide, by decide⟩
        rw [hv.2.1] at hm; exact False.elim (Finset.notMem_empty _ hm)
      · have hm : (0, 0, 1) ∈ activeDescendants (grid111Nodes.erase (1, 1, 0)) M (1, 1, 1) :=
          mem_activeDescendants_iff.mpr ⟨by simp [grid111Nodes], by decide, by decide⟩
        rw [hv.2.1] at hm; exact False.elim (Finset.notMem_empty _ hm)
      · have hm : (0, 0, 1) ∈ activeDescendants (grid111Nodes.erase (1, 1, 0)) M (1, 0, 0) :=
          mem_activeDescendants_iff.mpr ⟨by simp [grid111Nodes], by decide, by decide⟩
        rw [hv.2.1] at hm; exact False.elim (Finset.notMem_empty _ hm)
      · have hm : (0, 0, 1) ∈ activeDescendants (grid111Nodes.erase (1, 1, 0)) M (0, 1, 0) :=
          mem_activeDescendants_iff.mpr ⟨by simp [grid111Nodes], by decide, by decide⟩
        rw [hv.2.1] at hm; exact False.elim (Finset.notMem_empty _ hm),
      fun hv ↦ by
        subst hv
        refine ⟨by simp [grid111Nodes], hdesc_empty _ (Finset.erase_subset _ _) (0, 0, 1)
            fun w hw hne hMw ↦ ?_,
          ⟨(0, 0, 0), mem_activeAncestors_iff.mpr
            ⟨by simp [grid111Nodes], by decide, by decide⟩⟩,
          grid111_ch_le1 _ S (0, 0, 0) (0, 0, 1) (by simp [grid111Nodes]) (by decide) (by decide)
            fun w hwB hwu hSw hwc ↦ ?_⟩
        · rcases (hA w).mp hw with rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl hne | (revert hMw; decide)
        · have h110 : w ≠ (1, 1, 0) := (Finset.mem_erase.mp hwB).1
          rcases (hA w).mp (Finset.erase_subset _ _ hwB) with
            rfl | rfl | rfl | rfl | rfl | rfl <;>
            first | exact absurd rfl hwu | exact absurd rfl hwc | exact absurd rfl h110 |
              (revert hSw; decide)⟩)

private lemma grid111_peel_step1 :
    let M : GridPoint3D 1 1 1 → GridPoint3D 1 1 1 → Prop := fun u v ↦ f3MergeOrd u v = true
    let S : GridPoint3D 1 1 1 → GridPoint3D 1 1 1 → Prop := fun u v ↦ f3SplitOrd u v = true
    let A₁ : Finset (GridPoint3D 1 1 1) := {(0, 0, 0), (1, 1, 1), (1, 0, 0), (0, 1, 0)}
    peelContourTree A₁ M S =
      insert s((0, 0, 0), (1, 1, 1)) (peelContourTree (A₁.erase (0, 0, 0)) M S) := by
  intro M S A₁
  have hA1 : ∀ x : GridPoint3D 1 1 1, x ∈ A₁ ↔
      x = (0, 0, 0) ∨ x = (1, 1, 1) ∨ x = (1, 0, 0) ∨ x = (0, 1, 0) := fun _ ↦ by simp [A₁]
  have hcardA1 : 1 < A₁.card := by
    have hsub : ({(0, 0, 0), (0, 1, 0)} : Finset (GridPoint3D 1 1 1)) ⊆ A₁ := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> decide
    exact lt_of_lt_of_le (by rw [Finset.card_pair (by decide)]; decide) (Finset.card_le_card hsub)
  refine peelContourTree_step_merge hcardA1 (fun v ↦ ⟨fun hv ↦ ?_, fun hv ↦ ?_⟩)
    (mem_activeAncestors_iff.mpr ⟨by simp [A₁], by decide, by decide⟩)
    (fun w hw hne ↦ by
      rcases mem_activeAncestors_iff.mp hw with ⟨hwA, hwu, hM0⟩
      rcases (hA1 w).mp hwA with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hwu | exact absurd rfl hne | (revert hM0; decide))
    (fun w hw hMw ↦ by
      rcases mem_activeAncestors_iff.mp hw with ⟨hwA, hw0, hM0w⟩
      rcases (hA1 w).mp hwA with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hw0 | rfl | (revert hM0w hMw; decide))
  · rcases (hA1 v).mp hv.1 with rfl | rfl | rfl | rfl
    · rfl
    · have hm : (0, 0, 0) ∈ activeDescendants A₁ M (1, 1, 1) :=
        mem_activeDescendants_iff.mpr ⟨by simp [A₁], by decide, by decide⟩
      rw [hv.2.1] at hm; exact False.elim (Finset.notMem_empty _ hm)
    · have hm : (0, 0, 0) ∈ activeDescendants A₁ M (1, 0, 0) :=
        mem_activeDescendants_iff.mpr ⟨by simp [A₁], by decide, by decide⟩
      rw [hv.2.1] at hm; exact False.elim (Finset.notMem_empty _ hm)
    · have hm : (0, 0, 0) ∈ activeDescendants A₁ M (0, 1, 0) :=
        mem_activeDescendants_iff.mpr ⟨by simp [A₁], by decide, by decide⟩
      rw [hv.2.1] at hm; exact False.elim (Finset.notMem_empty _ hm)
  · subst hv
    refine ⟨by simp [A₁], ?_,
      ⟨(1, 1, 1), mem_activeAncestors_iff.mpr ⟨by simp [A₁], by decide, by decide⟩⟩,
      grid111_ch_le1 A₁ S (1, 1, 1) (0, 0, 0) (by simp [A₁]) (by decide) (by decide)
        fun w hwB hwu hSw hwc ↦ ?_⟩
    · ext w; simp only [mem_activeDescendants_iff, Finset.notMem_empty, iff_false, not_and]
      intro hwB hne hMw
      rcases (hA1 w).mp hwB with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hne | (revert hMw; decide)
    · rcases (hA1 w).mp hwB with rfl | rfl | rfl | rfl <;>
        first | exact absurd rfl hwu | exact absurd rfl hwc | (revert hSw; decide)

private lemma grid111_contourTreeEdges :
    contourTreeEdges (structuredGrid3D 1 1 1) f3Fn 1 =
      {s((0, 0, 1), (0, 0, 0)), s((1, 1, 0), (0, 0, 0)), s((0, 0, 0), (1, 1, 1)),
       s((1, 0, 0), (1, 1, 1)), s((0, 1, 0), (1, 1, 1))} := by
  classical
  let K := structuredGrid3D 1 1 1
  have hnf := grid111_node_facts (ε := 1) le_rfl
  have hnodes : simplifiedContourTreeNodes K f3Fn 1 = grid111Nodes := by
    ext v
    rw [mem_simplifiedContourTreeNodes_iff, isSimplifiedContourTreeNode_iff, hnf.2.2.1 v,
      hnf.2.2.2 v]
    simp only [grid111Nodes, Finset.mem_insert, Finset.mem_singleton]
    rcases (by revert v; decide : ∀ v : GridPoint3D 1 1 1, v = (0, 0, 1) ∨ v = (1, 1, 0) ∨
      v = (0, 0, 0) ∨ v = (1, 1, 1) ∨ v = (1, 0, 0) ∨ v = (0, 1, 0) ∨
      v = (1, 0, 1) ∨ v = (0, 1, 1)) v with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  rw [contourTreeEdges_def, hnodes,
    peelContourTree_congr grid111Nodes grid111_augMergeLe_iff grid111_augSplitLe_iff]
  let M : GridPoint3D 1 1 1 → GridPoint3D 1 1 1 → Prop := fun u v ↦ f3MergeOrd u v = true
  let S : GridPoint3D 1 1 1 → GridPoint3D 1 1 1 → Prop := fun u v ↦ f3SplitOrd u v = true
  let A₁ : Finset (GridPoint3D 1 1 1) := {(0, 0, 0), (1, 1, 1), (1, 0, 0), (0, 1, 0)}
  have hA1_eq : (grid111Nodes.erase (0, 0, 1)).erase (1, 1, 0) = A₁ := by
    ext x
    simp only [grid111Nodes, A₁, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    rcases (by revert x; decide : ∀ x : GridPoint3D 1 1 1, x = (0, 0, 1) ∨ x = (1, 1, 0) ∨
      x = (0, 0, 0) ∨ x = (1, 1, 1) ∨ x = (1, 0, 0) ∨ x = (0, 1, 0) ∨
      x = (1, 0, 1) ∨ x = (0, 1, 1)) x with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hA2_eq : A₁.erase (0, 0, 0) = {(1, 0, 0), (0, 1, 0), (1, 1, 1)} := by
    ext x
    simp only [A₁, Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    rcases (by revert x; decide : ∀ x : GridPoint3D 1 1 1, x = (0, 0, 0) ∨ x = (1, 1, 1) ∨
      x = (1, 0, 0) ∨ x = (0, 1, 0) ∨ x = (0, 0, 1) ∨ x = (1, 1, 0) ∨
      x = (1, 0, 1) ∨ x = (0, 1, 1)) x with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have hpeel_three : peelContourTree ({(1, 0, 0), (0, 1, 0), (1, 1, 1)} :
      Finset (GridPoint3D 1 1 1)) M S = {s((1, 0, 0), (1, 1, 1)), s((0, 1, 0), (1, 1, 1))} :=
    peelContourTree_three_split (by decide) (by decide) (by decide)
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
      ⟨by decide, by decide⟩ ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
  rw [grid111_peel_step0, hA1_eq, grid111_peel_step1, hA2_eq, hpeel_three]

/-- **Multi-Saddle 3D Contour Tree Witness**: on `K = structuredGrid3D 1 1 1` with injective field
`f3Fn`, predictor `g p = (p.1 : ℝ) / 8 + 1 / 4`, `ξ = 1 / 2`, `ε = 1`, `P = 4`, and column-major
enumeration `e = columnMajorEquiv3D 1 1 1`, `(0, 0, 0)` is a join saddle and `(1, 1, 1)` is a
split saddle of `T_1(f3Fn)`; the contour tree has 6 nodes, 5 edges (via Carr–Snoeyink–Axen leaf
peeling), and 3 0D persistence pairs; the off-node vertices `(1, 0, 1)` and `(0, 1, 1)` receive
non-trivial contour-tree bounds and lossy quantized values `67 / 8` and `41 / 4`; and
`simplifiedMergeTree_preserved_featureZ`, `simplifiedContourTree_preserved_featureZ`, and
`persistenceDiagram0D_preserved_featureZ` all hold jointly. -/
theorem witness_multi_saddle_3d_contour_tree :
    let K := structuredGrid3D 1 1 1
    let f := f3Fn
    let g : GridPoint3D 1 1 1 → ℝ := fun p ↦ (p.1 : ℝ) / 8 + 1 / 4
    let ξ : ℝ := 1 / 2
    let ε : ℝ := 1
    let P : ℕ := 4
    let e := columnMajorEquiv3D 1 1 1
    let st := simplifiedContourTreeState K f g ξ ε P
    ContractibleSpace (Realization K) ∧ SimplyConnectedSpace (Realization K) ∧
      Function.Injective f ∧ (∀ x, g x ≠ 0) ∧
      IsSimplifiedJoinSaddle K f ε (0, 0, 0) ∧
      IsSimplifiedSplitSaddle K f ε (1, 1, 1) ∧
      simplifiedContourTreeNodes K f ε =
        {(0, 0, 1), (1, 1, 0), (0, 0, 0), (1, 1, 1), (1, 0, 0), (0, 1, 0)} ∧
      ¬ IsSimplifiedContourTreeNode K f ε (1, 0, 1) ∧
      ¬ IsSimplifiedContourTreeNode K f ε (0, 1, 1) ∧
      (contourTreeLowerBound K f 0 (1, 0, 1) = 62 / 10 ∧
        contourTreeUpperBound K f 0 (1, 0, 1) = 86 / 10 ∧
        clampedContourTreeLowerBound K f ξ 0 (1, 0, 1) = 77 / 10 ∧
        clampedContourTreeUpperBound K f ξ 0 (1, 0, 1) = 86 / 10) ∧
      (contourTreeLowerBound K f 0 (0, 1, 1) = 62 / 10 ∧
        contourTreeUpperBound K f 0 (0, 1, 1) = 122 / 10 ∧
        clampedContourTreeLowerBound K f ξ 0 (0, 1, 1) = 97 / 10 ∧
        clampedContourTreeUpperBound K f ξ 0 (0, 1, 1) = 107 / 10) ∧
      contourTreeEdges K f ε =
        {s((0, 0, 1), (0, 0, 0)), s((1, 1, 0), (0, 0, 0)), s((0, 0, 0), (1, 1, 1)),
         s((1, 0, 0), (1, 1, 1)), s((0, 1, 0), (1, 1, 1))} ∧
      (contourTreeEdges K f ε).card = 5 ∧
      (persistenceDiagram0D K f ε).card = 3 ∧
      (st.val (1, 0, 1) = 67 / 8 ∧ st.val (1, 0, 1) ≠ f (1, 0, 1)) ∧
      (st.val (0, 1, 1) = 41 / 4 ∧ st.val (0, 1, 1) ≠ f (0, 1, 1)) ∧
      ((∀ x, |st.val x - f x| ≤ ξ) ∧
        (∀ x, IsSimplifiedMergeNodeSOS K e st.val ε x ↔ IsSimplifiedMergeNode K f ε x) ∧
        (∀ a b, IsSimplifiedMergeNode K f ε a → IsSimplifiedMergeNode K f ε b →
          (MergeTreeLeSOS K e st.val a b ↔ MergeTreeLe K f a b)) ∧
        (∀ a b, IsSimplifiedMergeEdgeSOS K e st.val ε a b ↔ IsSimplifiedMergeEdge K f ε a b) ∧
        contourTreeEdgesSOS K e st.val ε = contourTreeEdges K f ε ∧
        persistenceDiagram0DSOS K e st.val ε = persistenceDiagram0D K f ε) := by
  intro K f g ξ ε P e st
  have hsc := simplyConnectedSpace_realization_structuredGrid3D_one
  have hc := contractibleSpace_realization_structuredGrid3D_one
  have hg : ∀ x : GridPoint3D 1 1 1, g x ≠ 0 := fun x ↦ by
    have : (0 : ℝ) ≤ (x.1 : ℝ) := Nat.cast_nonneg _
    dsimp only [g]; linarith
  have hnf1 := grid111_node_facts (ε := 1) le_rfl
  have hnf0 := grid111_node_facts (ε := 0) (by norm_num)
  obtain ⟨h001, h110, h000, h111, h101, h100, h011, h010⟩ := grid111_f3Fn_val_eq
  have hnodes1 : simplifiedContourTreeNodes K f ε =
      {(0, 0, 1), (1, 1, 0), (0, 0, 0), (1, 1, 1), (1, 0, 0), (0, 1, 0)} := by
    ext v; rw [mem_simplifiedContourTreeNodes_iff, isSimplifiedContourTreeNode_iff,
      hnf1.2.2.1 v, hnf1.2.2.2 v]
    simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  have hnot101_1 : ¬ IsSimplifiedContourTreeNode K f ε (1, 0, 1) := by
    rw [isSimplifiedContourTreeNode_iff, hnf1.2.2.1, hnf1.2.2.2]; decide
  have hnot011_1 : ¬ IsSimplifiedContourTreeNode K f ε (0, 1, 1) := by
    rw [isSimplifiedContourTreeNode_iff, hnf1.2.2.1, hnf1.2.2.2]; decide
  have hnot101_0 : ¬ IsSimplifiedContourTreeNode K f 0 (1, 0, 1) := by
    rw [isSimplifiedContourTreeNode_iff, hnf0.2.2.1, hnf0.2.2.2]; decide
  have hnot011_0 : ¬ IsSimplifiedContourTreeNode K f 0 (0, 1, 1) := by
    rw [isSimplifiedContourTreeNode_iff, hnf0.2.2.1, hnf0.2.2.2]; decide
  have hme101 : simplifiedMergeEdge K f 0 (vertex K (1, 0, 1)) = ((0, 0, 0), (0, 1, 0)) :=
    grid111_simplifiedMergeEdge_of_ge62 (by norm_num) (by linarith) (by decide)
  have hme011 : simplifiedMergeEdge K f 0 (vertex K (0, 1, 1)) = ((0, 0, 0), (0, 1, 0)) :=
    grid111_simplifiedMergeEdge_of_ge62 (by norm_num) (by linarith) (by decide)
  have hse101 : simplifiedSplitEdge K f 0 (vertex K (1, 0, 1)) = ((1, 1, 1), (1, 0, 0)) :=
    grid111_simplifiedSplitEdge_101 (by norm_num)
  have hse011 : simplifiedSplitEdge K f 0 (vertex K (0, 1, 1)) = ((1, 1, 1), (0, 1, 0)) :=
    grid111_simplifiedSplitEdge_011 (by norm_num)
  have hL101 : contourTreeLowerBound K f 0 (1, 0, 1) = 62 / 10 := by
    rw [contourTreeLowerBound_of_not_node K hnot101_0, hme101, hse101]
    dsimp only [f]; rw [h000, h111, h101]; norm_num
  have hU101 : contourTreeUpperBound K f 0 (1, 0, 1) = 86 / 10 := by
    rw [contourTreeUpperBound_of_not_node K hnot101_0, hme101, hse101]
    dsimp only [f]; rw [h010, h100, h101]; norm_num
  have hcL101 : clampedContourTreeLowerBound K f ξ 0 (1, 0, 1) = 77 / 10 := by
    rw [clampedContourTreeLowerBound_def, hL101]; dsimp only [f, ξ]; rw [h101]; norm_num
  have hcU101 : clampedContourTreeUpperBound K f ξ 0 (1, 0, 1) = 86 / 10 := by
    rw [clampedContourTreeUpperBound_def, hU101]; dsimp only [f, ξ]; rw [h101]; norm_num
  have hL011 : contourTreeLowerBound K f 0 (0, 1, 1) = 62 / 10 := by
    rw [contourTreeLowerBound_of_not_node K hnot011_0, hme011, hse011]
    dsimp only [f]; rw [h000, h111, h011]; norm_num
  have hU011 : contourTreeUpperBound K f 0 (0, 1, 1) = 122 / 10 := by
    rw [contourTreeUpperBound_of_not_node K hnot011_0, hme011, hse011]
    dsimp only [f]; rw [h010, h011]; norm_num
  have hcL011 : clampedContourTreeLowerBound K f ξ 0 (0, 1, 1) = 97 / 10 := by
    rw [clampedContourTreeLowerBound_def, hL011]; dsimp only [f, ξ]; rw [h011]; norm_num
  have hcU011 : clampedContourTreeUpperBound K f ξ 0 (0, 1, 1) = 107 / 10 := by
    rw [clampedContourTreeUpperBound_def, hU011]; dsimp only [f, ξ]; rw [h011]; norm_num
  have hct := grid111_contourTreeEdges
  have hct_card : (contourTreeEdges K f ε).card = 5 := by
    rw [hct]
    have h1 : s(((0, 0, 1) : GridPoint3D 1 1 1), (0, 0, 0)) ∉
        ({s((1, 1, 0), (0, 0, 0)), s((0, 0, 0), (1, 1, 1)), s((1, 0, 0), (1, 1, 1)),
          s((0, 1, 0), (1, 1, 1))} : Finset _) := by decide
    have h2 : s(((1, 1, 0) : GridPoint3D 1 1 1), (0, 0, 0)) ∉
        ({s((0, 0, 0), (1, 1, 1)), s((1, 0, 0), (1, 1, 1)),
          s((0, 1, 0), (1, 1, 1))} : Finset _) := by decide
    have h3 : s(((0, 0, 0) : GridPoint3D 1 1 1), (1, 1, 1)) ∉
        ({s((1, 0, 0), (1, 1, 1)), s((0, 1, 0), (1, 1, 1))} : Finset _) := by decide
    have h4 : s(((1, 0, 0) : GridPoint3D 1 1 1), (1, 1, 1)) ≠
        s(((0, 1, 0) : GridPoint3D 1 1 1), (1, 1, 1)) := by decide
    rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2,
      Finset.card_insert_of_notMem h3, Finset.card_pair h4]
  have hpd_card : (persistenceDiagram0D K f ε).card = 3 := by
    have hs1 : ∀ m : GridPoint3D 1 1 1,
        m ∈ ({(0, 0, 1), (1, 1, 0)} : Finset _) ↔ IsSimplifiedMin K f ε m := fun m ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hm
        have hm_node := (hnf1.2.2.1 m).mpr (by tauto)
        rcases hm_node with hmin | hsad | hmax
        · exact hmin
        · exfalso; obtain ⟨w, hw, _⟩ := hsad
          have hlm := isLocalMin_f3Fn_iff.mpr hm
          exact absurd ((mem_belowLinkVertices_iff K).mp hw).2
            (not_lt_of_gt (hlm w ((mem_belowLinkVertices_iff K).mp hw).1))
        · exfalso; rw [← globalMax_eq_iff f3Fn_inj, f3Fn_globalMax] at hmax
          rcases hm with rfl | rfl <;> cases hmax
      · intro hmin; exact isLocalMin_f3Fn_iff.mp hmin.1
    have hs2 : ∀ m : GridPoint3D 1 1 1,
        m ∈ ({(1, 0, 0)} : Finset _) ↔ IsSimplifiedMax K f ε m ∧ ¬ IsGlobalMax f m := fun m ↦ by
      rw [Finset.mem_singleton]
      constructor
      · rintro rfl
        refine ⟨?_, fun hmax ↦ ?_⟩
        · have hs_node := (hnf1.2.2.2 (1, 0, 0)).mpr (Or.inr (Or.inl rfl))
          rcases hs_node with hmax | hsad | hmin
          · exact hmax
          · exfalso; obtain ⟨w, hw, _⟩ := hsad
            have hlt : f (1, 0, 0) < f w :=
              neg_lt_neg_iff.mp ((mem_belowLinkVertices_iff K).mp hw).2
            exact absurd hlt (not_lt_of_gt
              (isLocalMax_f3Fn_iff.mpr (Or.inl rfl) w ((mem_belowLinkVertices_iff K).mp hw).1))
          · exfalso
            have hgm : IsGlobalMin f (1, 0, 0) := fun w ↦ neg_le_neg_iff.mp (hmin w)
            rw [← globalMin_eq_iff f3Fn_inj, f3Fn_globalMin] at hgm; cases hgm
        · rw [← globalMax_eq_iff f3Fn_inj, f3Fn_globalMax] at hmax; cases hmax
      · rintro ⟨hmax, hnot⟩
        rcases isLocalMax_f3Fn_iff.mp (fun w hw ↦ neg_lt_neg_iff.mp (hmax.1 w hw)) with rfl | rfl
        · rfl
        · exact absurd (f3Fn_globalMax ▸ isGlobalMax_globalMax f) hnot
    rw [persistenceDiagram0D_card_of_eq K hs1 hs2, Finset.card_pair (by decide),
      Finset.card_singleton]
  have hst_eq : st.val = (initQuantState (clampedContourTreeLowerBound K f ξ (ε - 2 * ξ))
      (clampedContourTreeUpperBound K f ξ (ε - 2 * ξ)) f g ξ P).val :=
    featureZPipeline_val_eq_init_of_label_eq K _ _ _ f g ξ P fun _ ↦ rfl
  have hη_zero : ε - 2 * ξ = 0 := by dsimp only [ε, ξ]; norm_num
  have hinit101 : st.val (1, 0, 1) = 67 / 8 := by
    rw [hst_eq, hη_zero]
    have h := initQuant_eq_of_half_window (clampedContourTreeLowerBound K f ξ 0)
      (clampedContourTreeUpperBound K f ξ 0) f g P (x := (1, 0, 1)) (n := 8)
      (by rw [hcL101]; dsimp only [g]; norm_num)
      (by rw [hcU101]; dsimp only [g]; norm_num)
      (by dsimp only [f, g]; rw [h101]; norm_num)
    rw [h.1]; dsimp only [g]; norm_num
  have hinit011 : st.val (0, 1, 1) = 41 / 4 := by
    rw [hst_eq, hη_zero]
    have h := initQuant_eq_of_half_window (clampedContourTreeLowerBound K f ξ 0)
      (clampedContourTreeUpperBound K f ξ 0) f g P (x := (0, 1, 1)) (n := 10)
      (by rw [hcL011]; dsimp only [g]; norm_num)
      (by rw [hcU011]; dsimp only [g]; norm_num)
      (by dsimp only [f, g]; rw [h011]; norm_num)
    rw [h.1]; dsimp only [g]; norm_num
  have hε_lt : ε < f (globalMax f) - f (globalMin f) := by
    dsimp only [f, ε]; rw [f3Fn_globalMax, f3Fn_globalMin, h010, h001]; norm_num
  have hm_pres := simplifiedMergeTree_preserved_featureZ K e f g (ξ := ξ) (ε := ε) P (by norm_num)
    (by dsimp only [ξ, ε]; norm_num) hε_lt f3Fn_inj
  have hct_pres := simplifiedContourTree_preserved_featureZ K e f g (ξ := ξ) (ε := ε) P
    (by norm_num) (by dsimp only [ξ, ε]; norm_num) hε_lt f3Fn_inj
  have hpd_pres := persistenceDiagram0D_preserved_featureZ K e f g (ξ := ξ) (ε := ε) P
    (by norm_num) (by dsimp only [ξ, ε]; norm_num) hε_lt f3Fn_inj
  exact ⟨hc, hsc, f3Fn_inj, hg, hnf1.1, hnf1.2.1, hnodes1, hnot101_1, hnot011_1,
    ⟨hL101, hU101, hcL101, hcU101⟩, ⟨hL011, hU011, hcL011, hcU011⟩,
    hct, hct_card, hpd_card,
    ⟨hinit101, by rw [hinit101]; dsimp only [f]; rw [h101]; norm_num⟩,
    ⟨hinit011, by rw [hinit011]; dsimp only [f]; rw [h011]; norm_num⟩,
    ⟨hm_pres.1, hm_pres.2.2.1, hm_pres.2.2.2.1, hm_pres.2.2.2.2,
     hct_pres.2.2, hpd_pres.2.2⟩⟩

end MultiSaddle3DWitness

end Papers.arxiv_2610_12371
