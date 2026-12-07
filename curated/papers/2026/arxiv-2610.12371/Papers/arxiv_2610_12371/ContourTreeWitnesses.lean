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
public import Papers.arxiv_2610_12371.SimulationOfSimplicity
public import Papers.arxiv_2610_12371.StarCorrection
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Intended-Domain Path-Complex Contour Tree and Persistence Witnesses

Constructs concrete, non-degenerate intended-domain witnesses exercising Carr–Snoeyink–Axen
leaf-peeling (`contourTreeEdges`), 0-dimensional persistence diagrams (`persistenceDiagram0D`),
Simulation of Simplicity tie-breaking on colliding quantized values, and all six simplified and
unsimplified FeatureZ preservation theorems on simply connected path simplicial complexes
(`pathComplex 2`, `pathComplex 4`, and `pathComplex 7`).

## Main declarations

- `Papers.arxiv_2610_12371.witness_pathComplex_contour_tree_eval`: exact non-empty
  `contourTreeEdges` and single-essential-pair `persistenceDiagram0D` evaluations on
  `pathComplex 2` and `pathComplex 4`.
- `Papers.arxiv_2610_12371.witness_contour_tree_nonvacuous`: 7-vertex zig-zag path complex
  witness (`pathComplex 7`, `f7Fn`) realizing colliding quantized off-nodes (`st.val 4 = st.val 5`),
  nontrivial SOS tie-breaking precision passes under vertex permutation, non-empty contour trees
  (`card = 3`), 0D persistence diagrams (`card = 3`), and all 6 simplified/unsimplified FeatureZ
  preservation theorems jointly.
-/

public section

open AbstractSimplicialComplex Set

namespace Papers.arxiv_2610_12371

section ContourWitnessHelpers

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

end ContourWitnessHelpers

section PathComplexContourEvaluations

private lemma f4_inj : Function.Injective (![0, 3, 1, 6] : Fin 4 → ℝ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢

private lemma f4_globalMin : globalMin (![0, 3, 1, 6] : Fin 4 → ℝ) = 0 :=
  (globalMin_eq_iff f4_inj 0).mpr fun v ↦ by fin_cases v <;> norm_num

private lemma f4_globalMax : globalMax (![0, 3, 1, 6] : Fin 4 → ℝ) = 3 :=
  (globalMax_eq_iff f4_inj 3).mpr fun v ↦ by fin_cases v <;> norm_num

private lemma f4_node_facts :
    let K := pathComplex 4
    let f : Fin 4 → ℝ := ![0, 3, 1, 6]
    (∀ v : Fin 4, IsSimplifiedMergeNode K f 1 v) ∧
    (∀ v : Fin 4, IsSimplifiedSplitNode K f 1 v) ∧
    (∀ m : Fin 4, IsSimplifiedMin K f 1 m ↔ m = 0 ∨ m = 2) ∧
    (∀ m : Fin 4, IsSimplifiedMax K f 1 m ∧ ¬ IsGlobalMax f m ↔ m = 1) := by
  intro K f
  have hconn : IsConnectedComplex K := by
    have := simplyConnectedSpace_realization_pathComplex 3
    exact isConnectedComplex_of_simplyConnectedSpace K
  have hinj_neg : Function.Injective (fun z ↦ -f z) := fun _ _ h ↦ f4_inj (neg_inj.mp h)
  have hmin0 : IsLocalMin K f 0 := isLocalMin_pathComplex_iff.mpr fun w hne h1 h2 ↦ by
    fin_cases w <;> simp at hne h1 h2 ⊢; norm_num [f]
  have hmin2 : IsLocalMin K f 2 := isLocalMin_pathComplex_iff.mpr fun w hne h1 h2 ↦ by
    fin_cases w <;> simp at hne h1 h2 ⊢ <;> norm_num [f]
  have hmax1 : IsLocalMax K f 1 := (isLocalMax_iff K).mpr fun w hw ↦ by
    rw [mem_linkVertices_pathComplex_iff] at hw
    fin_cases w <;> simp at hw ⊢ <;> norm_num [f]
  have hmax3 : IsLocalMax K f 3 := (isLocalMax_iff K).mpr fun w hw ↦ by
    rw [mem_linkVertices_pathComplex_iff] at hw
    fin_cases w <;> simp at hw ⊢; norm_num [f]
  have hgm3 : IsGlobalMax f 3 := f4_globalMax ▸ isGlobalMax_globalMax f
  have hgm0 : IsGlobalMin f 0 := f4_globalMin ▸ isGlobalMin_globalMin f
  have hsmin0 : IsSimplifiedMin K f 1 0 := by
    refine ⟨hmin0, ?_⟩
    rw [minPersistence_def, ← f4_globalMin, elderDeath_globalMin K f4_inj, f4_globalMin,
      f4_globalMax]
    norm_num [f]
  have hsmin2 : IsSimplifiedMin K f 1 2 := by
    refine ⟨hmin2, ?_⟩
    rw [minPersistence_def]
    have hdeath : f 1 ≤ f (elderDeath K f 2) := by
      by_cases hcand : (deathCandidates K f 2).Nonempty
      · have hm := (mem_deathCandidates_iff K).mp (elderDeath_spec_of_nonempty K hcand).1
        set s := elderDeath K f 2
        by_contra hlt; push Not at hlt
        obtain ⟨z, hz_mem, hz_lt⟩ : ∃ z ∈ closedSublevelComp K f s 2, f z < f 2 := by
          by_contra hnone; push Not at hnone
          exact hm.2 ((closedCompMin_eq_iff K f4_inj s 2 2).mpr
            ⟨self_mem_closedSublevelComp K f s 2, fun w hw ↦ hnone w hw⟩)
        have hz0 : z = 0 := by
          fin_cases z <;> norm_num [f] at hz_lt
          rfl
        subst hz0
        have hpath : EdgePathIn K (fun w ↦ f w < f 1) 0 2 :=
          edgePath_mono K (fun w hw ↦ lt_of_le_of_lt hw hlt)
            ((mem_closedSublevelComp_iff K).mp hz_mem).symm
        exact not_edgePathIn_pathComplex_of_barrier (P := fun w ↦ f w < f 1) (u := (0 : Fin 4))
          (z := (1 : Fin 4)) (v := (2 : Fin 4)) (by decide) (by decide) (lt_irrefl _) hpath
      · rw [elderDeath_eq_globalMax K hcand, f4_globalMax]; norm_num [f]
    norm_num [f] at hdeath ⊢; linarith
  have hsad1 : IsSimplifiedJoinSaddle K f 1 1 := by
    refine ⟨0, (mem_belowLinkVertices_iff K).mpr
      ⟨mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩, by norm_num [f]⟩,
      2, (mem_belowLinkVertices_iff K).mpr
      ⟨mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩, by norm_num [f]⟩,
      not_edgePathIn_pathComplex_of_barrier (u := (0 : Fin 4)) (z := (1 : Fin 4))
        (v := (2 : Fin 4)) (by decide) (by decide) (by norm_num [f]), ?_, ?_⟩
    · have := compMin_le K f 1 0 (self_mem_sublevelComp K f 1 0); norm_num [f] at this ⊢; linarith
    · have := compMin_le K f 1 2 (self_mem_sublevelComp K f 1 2); norm_num [f] at this ⊢; linarith
  have hsmax3 : IsSimplifiedMax K f 1 3 := by
    refine ⟨fun w hw ↦ neg_lt_neg_iff.mpr (hmax3 w hw), ?_⟩
    rw [minPersistence_def]
    have hgmin : (3 : Fin 4) = globalMin (fun z ↦ -f z) :=
      eq_comm.mp ((globalMin_eq_iff hinj_neg 3).mpr fun w ↦ by fin_cases w <;> norm_num [f])
    have hgmax : globalMax (fun z ↦ -f z) = 0 :=
      (globalMax_eq_iff hinj_neg 0).mpr fun w ↦ by fin_cases w <;> norm_num [f]
    rw [hgmin, elderDeath_globalMin K hinj_neg, hgmax, ← hgmin]; norm_num [f]
  have hsmax1 : IsSimplifiedMax K f 1 1 := by
    refine ⟨fun w hw ↦ neg_lt_neg_iff.mpr (hmax1 w hw), ?_⟩
    rw [minPersistence_def]
    have hdeath : (-f) 2 ≤ (-f) (elderDeath K (fun z ↦ -f z) 1) := by
      by_cases hcand : (deathCandidates K (fun z ↦ -f z) 1).Nonempty
      · have hm := (mem_deathCandidates_iff K).mp (elderDeath_spec_of_nonempty K hcand).1
        set s := elderDeath K (fun z ↦ -f z) 1
        by_contra hlt; push Not at hlt
        obtain ⟨z, hz_mem, hz_lt⟩ :
            ∃ z ∈ closedSublevelComp K (fun w ↦ -f w) s 1, f 1 < f z := by
          by_contra hnone; push Not at hnone
          exact hm.2 ((closedCompMin_eq_iff K hinj_neg s 1 1).mpr
            ⟨self_mem_closedSublevelComp _ _ s _, fun w hw ↦ neg_le_neg (hnone w hw)⟩)
        have hz3 : z = 3 := by
          fin_cases z <;> norm_num [f] at hz_lt
          rfl
        subst hz3
        have hpath : EdgePathIn K (fun w ↦ f 2 < f w) 1 3 :=
          edgePath_mono K (fun w (hw : -f w ≤ -f s) ↦ by
            have : f s ≤ f w := neg_le_neg_iff.mp hw
            have hlt' : f 2 < f s := neg_lt_neg_iff.mp hlt
            linarith) ((mem_closedSublevelComp_iff K).mp hz_mem)
        exact not_edgePathIn_pathComplex_of_barrier (P := fun w ↦ f 2 < f w) (u := (1 : Fin 4))
          (z := (2 : Fin 4)) (v := (3 : Fin 4)) (by decide) (by decide) (lt_irrefl _) hpath
      · rw [elderDeath_eq_globalMax K hcand]
        have hgmax : globalMax (fun z ↦ -f z) = 0 :=
          (globalMax_eq_iff hinj_neg 0).mpr fun w ↦ by fin_cases w <;> norm_num [f]
        rw [hgmax]; norm_num [f]
    change 1 < (-f) (elderDeath K (fun z ↦ -f z) 1) - (-f) 1
    have h2 : (-f) 2 = -1 := by norm_num [f]
    have h1 : (-f) 1 = -3 := by norm_num [f]
    linarith
  have hsp2 : IsSimplifiedSplitSaddle K f 1 2 := by
    rw [isSimplifiedSplitSaddle_iff]
    refine ⟨1, (mem_belowLinkVertices_iff K).mpr
      ⟨mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩, by norm_num [f]⟩,
      3, (mem_belowLinkVertices_iff K).mpr
      ⟨mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩, by norm_num [f]⟩,
      not_edgePathIn_pathComplex_of_barrier (u := 1) (z := 2) (v := 3)
        (by decide) (by decide) (by norm_num [f]), ?_, ?_⟩
    · have := compMin_le K (fun z ↦ -f z) 2 1 (self_mem_sublevelComp K _ 2 1)
      change -f (compMin K (fun z ↦ -f z) 2 1) ≤ -f 1 at this; norm_num [f] at this ⊢; linarith
    · have := compMin_le K (fun z ↦ -f z) 2 3 (self_mem_sublevelComp K _ 2 3)
      change -f (compMin K (fun z ↦ -f z) 2 3) ≤ -f 3 at this; norm_num [f] at this ⊢; linarith
  have hm_all : ∀ v : Fin 4, IsSimplifiedMergeNode K f 1 v := fun v ↦ by
    fin_cases v
    · exact Or.inl hsmin0
    · exact Or.inr (Or.inl hsad1)
    · exact Or.inl hsmin2
    · exact Or.inr (Or.inr hgm3)
  have hs_all : ∀ v : Fin 4, IsSimplifiedSplitNode K f 1 v := fun v ↦ by
    fin_cases v
    · exact Or.inr (Or.inr fun w ↦ neg_le_neg (hgm0 w))
    · exact Or.inl hsmax1
    · exact Or.inr (Or.inl hsp2)
    · exact Or.inl hsmax3
  refine ⟨hm_all, hs_all, fun m ↦ ⟨fun hm ↦ ?_, fun hm ↦ ?_⟩,
    fun m ↦ ⟨fun ⟨hm, hng⟩ ↦ ?_, fun hm ↦ ?_⟩⟩
  · fin_cases m
    · exact Or.inl rfl
    · exact False.elim (not_lt_of_gt (hm.1 0
        (mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩)) (by norm_num [f]))
    · exact Or.inr rfl
    · exact False.elim (not_lt_of_gt (hm.1 2
        (mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩)) (by norm_num [f]))
  · rcases hm with rfl | rfl <;> [exact hsmin0; exact hsmin2]
  · fin_cases m
    · exact False.elim (not_lt_of_gt (neg_lt_neg_iff.mp (hm.1 1
        (mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩))) (by norm_num [f]))
    · rfl
    · exact False.elim (not_lt_of_gt (neg_lt_neg_iff.mp (hm.1 3
        (mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩))) (by norm_num [f]))
    · exact False.elim (hng hgm3)
  · subst hm; exact ⟨hsmax1, fun hg ↦ by
      rw [← globalMax_eq_iff f4_inj, f4_globalMax] at hg; cases hg⟩

/-- **Exact Path-Complex Contour Tree and 0D Persistence Evaluations**: verifies that
`persistenceDiagram0D (pathComplex 2) ![0, 1] 0` emits the single essential `(min, max)` pair
(`card = 1`), and that on the zig-zag field `f4 = ![0, 3, 1, 6]` over `pathComplex 4`,
`contourTreeEdges (pathComplex 4) ![0, 3, 1, 6] 1 = {s(0, 1), s(3, 2), s(2, 1)}` (`card = 3`) and
`(persistenceDiagram0D (pathComplex 4) ![0, 3, 1, 6] 1).card = 3`. -/
theorem witness_pathComplex_contour_tree_eval :
    (persistenceDiagram0D (pathComplex 2) ![0, 1] 0).card = 1 ∧
      contourTreeEdges (pathComplex 4) ![0, 3, 1, 6] 1 = {s(0, 1), s(3, 2), s(2, 1)} ∧
      (contourTreeEdges (pathComplex 4) ![0, 3, 1, 6] 1).card = 3 ∧
      (persistenceDiagram0D (pathComplex 4) ![0, 3, 1, 6] 1).card = 3 := by
  let K2 := pathComplex 2
  let f2 : Fin 2 → ℝ := ![0, 1]
  have hinj2 : Function.Injective f2 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [f2] at hij ⊢
  have hconn2 : IsConnectedComplex K2 := by
    have := simplyConnectedSpace_realization_pathComplex 1
    exact isConnectedComplex_of_simplyConnectedSpace K2
  have hmax2 : globalMax f2 = 1 :=
    (globalMax_eq_iff hinj2 1).mpr fun w ↦ by fin_cases w <;> norm_num [f2]
  have hgm2 : IsGlobalMax f2 1 := hmax2 ▸ isGlobalMax_globalMax f2
  have hpd2 : (persistenceDiagram0D K2 f2 0).card = 1 := by
    have hs1 : ∀ m : Fin 2, m ∈ ({0} : Finset (Fin 2)) ↔ IsSimplifiedMin K2 f2 0 m := fun m ↦ by
      have hne : ∃ v : Fin 2, v ≠ m := ⟨m + 1, fun h ↦ by fin_cases m <;> cases h⟩
      rw [Finset.mem_singleton, isSimplifiedMin_zero_iff K2 hconn2 hinj2 hne]
      fin_cases m
      · exact ⟨fun _ ↦ isLocalMin_pathComplex_iff.mpr fun w hw _ _ ↦ by
          fin_cases w <;> simp_all [f2], fun _ ↦ rfl⟩
      · exact ⟨fun h ↦ absurd h (by decide), fun hm ↦
          absurd (isLocalMin_pathComplex_iff.mp hm (0 : Fin 2)
            (by decide) (by decide) (by decide)) (by norm_num [f2])⟩
    have hs2 : ∀ m : Fin 2, m ∈ (∅ : Finset (Fin 2)) ↔
        IsSimplifiedMax K2 f2 0 m ∧ ¬ IsGlobalMax f2 m := fun m ↦ by
      simp only [Finset.notMem_empty, false_iff, not_and]
      intro hm hgm
      fin_cases m
      · exact absurd (neg_lt_neg_iff.mp (hm.1 1
          (mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩))) (by norm_num [f2])
      · exact hgm hgm2
    rw [persistenceDiagram0D_card_of_eq K2 hs1 hs2, Finset.card_singleton, Finset.card_empty]
  let K4 := pathComplex 4
  let f4 : Fin 4 → ℝ := ![0, 3, 1, 6]
  have hinj_neg4 : Function.Injective (fun z ↦ -f4 z) := fun _ _ h ↦ f4_inj (neg_inj.mp h)
  have hnf := f4_node_facts
  have hm01 : MergeTreeLe K4 f4 0 1 := (mergeTreeLe_iff_edgePath K4 f4_inj 0 1).mpr
    ⟨by norm_num [f4], EdgePathIn.single K4 (by norm_num [f4]) (by norm_num [f4])
      ((pair_mem_pathComplex_iff 0 1).mpr (by decide))⟩
  have hm21 : MergeTreeLe K4 f4 2 1 := (mergeTreeLe_iff_edgePath K4 f4_inj 2 1).mpr
    ⟨by norm_num [f4], EdgePathIn.single K4 (by norm_num [f4]) (by norm_num [f4])
      ((pair_mem_pathComplex_iff 2 1).mpr (by decide))⟩
  have hm13 : MergeTreeLe K4 f4 1 3 := (mergeTreeLe_iff_edgePath K4 f4_inj 1 3).mpr
    ⟨by norm_num [f4], (EdgePathIn.single K4 (by norm_num [f4]) (by norm_num [f4])
      ((pair_mem_pathComplex_iff 1 2).mpr (by decide))).trans
      (EdgePathIn.single K4 (by norm_num [f4]) (by norm_num [f4])
        ((pair_mem_pathComplex_iff 2 3).mpr (by decide)))⟩
  have hm03 := mergeTreeLe_trans K4 hm01 hm13
  have hm23 := mergeTreeLe_trans K4 hm21 hm13
  have hs12 : MergeTreeLe K4 (fun z ↦ -f4 z) 1 2 := (mergeTreeLe_iff_edgePath K4 hinj_neg4 1 2).mpr
    ⟨by norm_num [f4], EdgePathIn.single K4 (by norm_num [f4]) (by norm_num [f4])
      ((pair_mem_pathComplex_iff 1 2).mpr (by decide))⟩
  have hs32 : MergeTreeLe K4 (fun z ↦ -f4 z) 3 2 := (mergeTreeLe_iff_edgePath K4 hinj_neg4 3 2).mpr
    ⟨by norm_num [f4], EdgePathIn.single K4 (by norm_num [f4]) (by norm_num [f4])
      ((pair_mem_pathComplex_iff 3 2).mpr (by decide))⟩
  have hs20 : MergeTreeLe K4 (fun z ↦ -f4 z) 2 0 := (mergeTreeLe_iff_edgePath K4 hinj_neg4 2 0).mpr
    ⟨by norm_num [f4], (EdgePathIn.single K4 (by norm_num [f4]) (by norm_num [f4])
      ((pair_mem_pathComplex_iff 2 1).mpr (by decide))).trans
      (EdgePathIn.single K4 (by norm_num [f4]) (by norm_num [f4])
        ((pair_mem_pathComplex_iff 1 0).mpr (by decide)))⟩
  have hs10 := mergeTreeLe_trans K4 hs12 hs20
  have hs30 := mergeTreeLe_trans K4 hs32 hs20
  have hm02_not : ¬ MergeTreeLe K4 f4 0 2 := fun h ↦
    not_edgePathIn_pathComplex_of_barrier (u := (0 : Fin 4)) (z := (1 : Fin 4)) (v := (2 : Fin 4))
      (by decide) (by decide) (by norm_num [f4]) ((mergeTreeLe_iff_edgePath K4 f4_inj 0 2).mp h).2
  have hs13_not : ¬ MergeTreeLe K4 (fun z ↦ -f4 z) 1 3 := fun h ↦
    absurd (mergeTreeLe_le K4 h) (by norm_num [f4])
  have hs31_not : ¬ MergeTreeLe K4 (fun z ↦ -f4 z) 3 1 := fun h ↦
    not_edgePathIn_pathComplex_of_barrier (u := (1 : Fin 4)) (z := (2 : Fin 4)) (v := (3 : Fin 4))
      (by decide) (by decide) (by norm_num [f4])
      ((mergeTreeLe_iff_edgePath K4 hinj_neg4 3 1).mp h).2.symm
  have hnodes4 : simplifiedContourTreeNodes K4 f4 1 = {0, 1, 2, 3} := by
    ext v
    rw [mem_simplifiedContourTreeNodes_iff, isSimplifiedContourTreeNode_iff]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun _ ↦ by fin_cases v <;> simp, fun _ ↦ Or.inl (hnf.1 v)⟩
  have hM_iff : ∀ u v : Fin 4, AugMergeLe K4 f4 1 u v ↔ MergeTreeLe K4 f4 u v := fun u v ↦ by
    rw [augMergeLe_def, augMergeUpper_of_node K4 (hnf.1 u), augMergeLower_of_node K4 (hnf.1 v)]
    refine ⟨fun h ↦ ?_, Or.inr ∘ Or.inr⟩
    rcases h with rfl | ⟨hno, _⟩ | h
    · exact mergeTreeLe_refl _ _ _
    · exact absurd (hnf.1 u) hno
    · exact h
  have hS_iff : ∀ u v : Fin 4,
      AugSplitLe K4 f4 1 u v ↔ MergeTreeLe K4 (fun z ↦ -f4 z) u v := fun u v ↦ by
    rw [augSplitLe_def, augSplitUpper_of_node K4 (hnf.2.1 u), augSplitLower_of_node K4 (hnf.2.1 v)]
    refine ⟨fun h ↦ ?_, Or.inr ∘ Or.inr⟩
    rcases h with rfl | ⟨hno, _⟩ | h
    · exact mergeTreeLe_refl _ _ _
    · exact absurd (hnf.2.1 u) hno
    · exact h
  have hct4 : contourTreeEdges K4 f4 1 = {s(0, 1), s(3, 2), s(2, 1)} := by
    rw [contourTreeEdges_def, hnodes4,
      peelContourTree_congr _ (fun u _ v _ ↦ hM_iff u v) (fun u _ v _ ↦ hS_iff u v)]
    refine peelContourTree_four_zig_zag (u₀ := (0 : Fin 4)) (u₁ := 1) (u₂ := 2) (u₃ := 3)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun v _ ↦ ⟨fun h ↦ by
        rcases (by decide : ∀ y : Fin 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) v with
          rfl | rfl | rfl | rfl
        · rfl
        · exact absurd (mergeTreeLe_le K4 h) (by norm_num [f4])
        · exact absurd (mergeTreeLe_le K4 h) (by norm_num [f4])
        · exact absurd (mergeTreeLe_le K4 h) (by norm_num [f4]),
        fun h ↦ h ▸ mergeTreeLe_refl _ _ _⟩)
      (fun v _ ↦ ⟨⟨fun h ↦ by
          rcases (by decide : ∀ y : Fin 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) v with
            rfl | rfl | rfl | rfl <;> first | decide | exact absurd h hm02_not,
        fun h ↦ by rcases h with rfl | rfl | rfl <;>
          first | exact mergeTreeLe_refl _ _ _ | exact hm01 | exact hm03⟩,
        ⟨fun h ↦ by
          rcases (by decide : ∀ y : Fin 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) v with
            rfl | rfl | rfl | rfl <;>
            first | decide | exact absurd (mergeTreeLe_le K4 h) (by norm_num [f4]),
        fun h ↦ by rcases h with rfl | rfl | rfl <;>
          first | exact hm01 | exact mergeTreeLe_refl _ _ _ | exact hm21⟩⟩)
      (fun v _ ↦ ⟨⟨fun h ↦ by
          rcases (by decide : ∀ y : Fin 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) v with
            rfl | rfl | rfl | rfl <;>
            first | decide | exact absurd (mergeTreeLe_le K4 h) (by norm_num [f4]),
        fun h ↦ by rcases h with rfl | rfl | rfl <;>
          first | exact mergeTreeLe_refl _ _ _ | exact hm21 | exact hm23⟩,
        ⟨fun h ↦ by
          rcases (by decide : ∀ y : Fin 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) v with
            rfl | rfl | rfl | rfl
          · exact absurd h hm02_not
          · exact absurd (mergeTreeLe_le K4 h) (by norm_num [f4])
          · rfl
          · exact absurd (mergeTreeLe_le K4 h) (by norm_num [f4]),
          fun h ↦ h ▸ mergeTreeLe_refl _ _ _⟩⟩)
      (fun v _ ↦ ⟨⟨fun _ ↦ by
          rcases (by decide : ∀ y : Fin 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) v with
            rfl | rfl | rfl | rfl <;> decide,
        fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;>
          first | exact hm03 | exact hm13 | exact hm23 | exact mergeTreeLe_refl _ _ _⟩,
        fun h ↦ by
          rcases (by decide : ∀ y : Fin 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) v with
            rfl | rfl | rfl | rfl <;>
            first | decide | exact absurd (mergeTreeLe_le K4 h) (by norm_num [f4]),
        fun h ↦ h ▸ mergeTreeLe_refl _ _ _⟩)
      (fun v _ ↦ ⟨⟨fun h ↦ by
          rcases (by decide : ∀ y : Fin 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) v with
            rfl | rfl | rfl | rfl <;>
            first | rfl | exact absurd (mergeTreeLe_le K4 h) (by norm_num [f4]),
        fun h ↦ h ▸ mergeTreeLe_refl _ _ _⟩,
        ⟨fun _ ↦ by
          rcases (by decide : ∀ y : Fin 4, y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3) v with
            rfl | rfl | rfl | rfl <;> decide,
        fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;>
          first | exact mergeTreeLe_refl _ _ _ | exact hs10 | exact hs20 | exact hs30⟩⟩)
      ⟨⟨hs12, fun h ↦ absurd (mergeTreeLe_le K4 h) (by norm_num [f4])⟩,
       ⟨hs32, fun h ↦ absurd (mergeTreeLe_le K4 h) (by norm_num [f4])⟩,
       ⟨hs13_not, hs31_not⟩⟩
  have hct4_card : (contourTreeEdges K4 f4 1).card = 3 := by
    rw [hct4, Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
  have hpd4_card : (persistenceDiagram0D K4 f4 1).card = 3 := by
    have hs1 : ∀ m : Fin 4, m ∈ ({0, 2} : Finset (Fin 4)) ↔ IsSimplifiedMin K4 f4 1 m := fun m ↦ by
      rw [Finset.mem_insert, Finset.mem_singleton, hnf.2.2.1 m]
    have hs2 : ∀ m : Fin 4, m ∈ ({1} : Finset (Fin 4)) ↔
        IsSimplifiedMax K4 f4 1 m ∧ ¬ IsGlobalMax f4 m := fun m ↦ by
      rw [Finset.mem_singleton, hnf.2.2.2 m]
    rw [persistenceDiagram0D_card_of_eq K4 hs1 hs2, Finset.card_pair (by decide),
      Finset.card_singleton]
  exact ⟨hpd2, hct4, hct4_card, hpd4_card⟩

end PathComplexContourEvaluations

section Path7ContourWitness

private lemma f7Fn_eq_div (i : Fin 7) (n : ℤ) (h : f7Val i = n) : f7Fn i = (n : ℝ) / 10 := by
  rw [← h]; rfl

private lemma path7_f7Fn_val_eq :
    f7Fn 0 = 3 / 10 ∧ f7Fn 1 = 23 / 10 ∧ f7Fn 2 = 63 / 10 ∧ f7Fn 3 = 31 / 10 ∧
    f7Fn 4 = 42 / 10 ∧ f7Fn 5 = 44 / 10 ∧ f7Fn 6 = 93 / 10 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (first
      | rw [f7Fn_eq_div 0 3 rfl]
      | rw [f7Fn_eq_div 1 23 rfl]
      | rw [f7Fn_eq_div 2 63 rfl]
      | rw [f7Fn_eq_div 3 31 rfl]
      | rw [f7Fn_eq_div 4 42 rfl]
      | rw [f7Fn_eq_div 5 44 rfl]
      | rw [f7Fn_eq_div 6 93 rfl]) <;>
    norm_num

private lemma path7_mergeEdges_characterization {η : ℝ} (hη : η ≤ 2) :
    let K := pathComplex 7
    IsSimplifiedMergeEdge K f7Fn η 0 2 ∧
    IsSimplifiedMergeEdge K f7Fn η 3 2 ∧
    IsSimplifiedMergeEdge K f7Fn η 2 6 ∧
    (∀ a b : Fin 7, IsSimplifiedMergeEdge K f7Fn η a b →
      (a = 0 ∧ b = 2) ∨ (a = 3 ∧ b = 2) ∨ (a = 2 ∧ b = 6)) := by
  intro K
  have hnf := f7_node_facts hη
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := path7_f7Fn_val_eq
  obtain ⟨hm02, hm32, hm26, hm36, hm03⟩ := hnf.2.2.2.2.1
  have h02 : IsSimplifiedMergeEdge K f7Fn η 0 2 := by
    refine ⟨(hnf.2.2.1 0).mpr (Or.inl rfl), (hnf.2.2.1 2).mpr (Or.inr (Or.inr (Or.inl rfl))),
      hm02, by decide, fun c hc h0c hc2 ↦ ?_⟩
    rcases (hnf.2.2.1 c).mp hc with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact False.elim (hm03 h0c)
    · exact Or.inr rfl
    · exact absurd (mergeTreeLe_le K hc2) (by linarith)
  have h32 : IsSimplifiedMergeEdge K f7Fn η 3 2 := by
    refine ⟨(hnf.2.2.1 3).mpr (Or.inr (Or.inl rfl)),
      (hnf.2.2.1 2).mpr (Or.inr (Or.inr (Or.inl rfl))), hm32, by decide, fun c hc h3c hc2 ↦ ?_⟩
    rcases (hnf.2.2.1 c).mp hc with rfl | rfl | rfl | rfl
    · exact absurd (mergeTreeLe_le K h3c) (by linarith)
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd (mergeTreeLe_le K hc2) (by linarith)
  have h26 : IsSimplifiedMergeEdge K f7Fn η 2 6 := by
    refine ⟨(hnf.2.2.1 2).mpr (Or.inr (Or.inr (Or.inl rfl))),
      (hnf.2.2.1 6).mpr (Or.inr (Or.inr (Or.inr rfl))), hm26, by decide, fun c hc h2c _ ↦ ?_⟩
    rcases (hnf.2.2.1 c).mp hc with rfl | rfl | rfl | rfl
    · exact absurd (mergeTreeLe_le K h2c) (by linarith)
    · exact absurd (mergeTreeLe_le K h2c) (by linarith)
    · exact Or.inl rfl
    · exact Or.inr rfl
  have h06_not : ¬ IsSimplifiedMergeEdge K f7Fn η 0 6 := fun h ↦ by
    rcases h.2.2.2.2 2 ((hnf.2.2.1 2).mpr (Or.inr (Or.inr (Or.inl rfl)))) hm02 hm26 with
      c | c <;> cases c
  have h36_not : ¬ IsSimplifiedMergeEdge K f7Fn η 3 6 := fun h ↦ by
    rcases h.2.2.2.2 2 ((hnf.2.2.1 2).mpr (Or.inr (Or.inr (Or.inl rfl)))) hm32 hm26 with
      c | c <;> cases c
  refine ⟨h02, h32, h26, fun a b hab ↦ ?_⟩
  have hlt := hab.lt
  rcases (hnf.2.2.1 a).mp hab.1 with rfl | rfl | rfl | rfl <;>
    rcases (hnf.2.2.1 b).mp hab.2.1 with rfl | rfl | rfl | rfl <;>
    first
    | decide
    | exact absurd hlt (lt_irrefl _)
    | linarith
    | exact False.elim (hm03 hab.2.2.1)
    | exact False.elim (h06_not hab)
    | exact False.elim (h36_not hab)

private lemma path7_splitEdges_characterization {η : ℝ} (hη : η ≤ 2) :
    let K := pathComplex 7
    IsSimplifiedSplitEdge K f7Fn η 3 2 ∧
    IsSimplifiedSplitEdge K f7Fn η 3 6 ∧
    IsSimplifiedSplitEdge K f7Fn η 0 3 ∧
    (∀ c d : Fin 7, IsSimplifiedSplitEdge K f7Fn η c d →
      (c = 3 ∧ d = 2) ∨ (c = 3 ∧ d = 6) ∨ (c = 0 ∧ d = 3)) := by
  intro K
  have hnf := f7_node_facts hη
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := path7_f7Fn_val_eq
  obtain ⟨hs23, hs63, hs30, hs62⟩ := hnf.2.2.2.2.2
  have h32 : IsSimplifiedSplitEdge K f7Fn η 3 2 := by
    rw [isSimplifiedSplitEdge_iff]
    refine ⟨(hnf.2.2.2.1 2).mpr (Or.inr (Or.inr (Or.inl rfl))),
      (hnf.2.2.2.1 3).mpr (Or.inr (Or.inl rfl)), hs23, by decide, fun c hc h2c hc3 ↦ ?_⟩
    rcases (hnf.2.2.2.1 c).mp hc with rfl | rfl | rfl | rfl
    · have := mergeTreeLe_le K hc3; change -f7Fn 0 ≤ -f7Fn 3 at this; linarith
    · exact Or.inr rfl
    · exact Or.inl rfl
    · have := mergeTreeLe_le K h2c; change -f7Fn _ ≤ -f7Fn _ at this; linarith
  have h36 : IsSimplifiedSplitEdge K f7Fn η 3 6 := by
    rw [isSimplifiedSplitEdge_iff]
    refine ⟨(hnf.2.2.2.1 6).mpr (Or.inr (Or.inr (Or.inr rfl))),
      (hnf.2.2.2.1 3).mpr (Or.inr (Or.inl rfl)), hs63, by decide, fun c hc h6c hc3 ↦ ?_⟩
    rcases (hnf.2.2.2.1 c).mp hc with rfl | rfl | rfl | rfl
    · have := mergeTreeLe_le K hc3; change -f7Fn 0 ≤ -f7Fn 3 at this; linarith
    · exact Or.inr rfl
    · exact False.elim (hs62 h6c)
    · exact Or.inl rfl
  have h03 : IsSimplifiedSplitEdge K f7Fn η 0 3 := by
    rw [isSimplifiedSplitEdge_iff]
    refine ⟨(hnf.2.2.2.1 3).mpr (Or.inr (Or.inl rfl)),
      (hnf.2.2.2.1 0).mpr (Or.inl rfl), hs30, by decide, fun c hc h3c _ ↦ ?_⟩
    rcases (hnf.2.2.2.1 c).mp hc with rfl | rfl | rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · have := mergeTreeLe_le K h3c; change -f7Fn _ ≤ -f7Fn _ at this; linarith
    · have := mergeTreeLe_le K h3c; change -f7Fn _ ≤ -f7Fn _ at this; linarith
  have h02_not : ¬ IsSimplifiedSplitEdge K f7Fn η 0 2 := fun h ↦ by
    rw [isSimplifiedSplitEdge_iff] at h
    rcases h.2.2.2.2 3 ((hnf.2.2.2.1 3).mpr (Or.inr (Or.inl rfl))) hs23 hs30 with
      c | c <;> cases c
  have h06_not : ¬ IsSimplifiedSplitEdge K f7Fn η 0 6 := fun h ↦ by
    rw [isSimplifiedSplitEdge_iff] at h
    rcases h.2.2.2.2 3 ((hnf.2.2.2.1 3).mpr (Or.inr (Or.inl rfl))) hs63 hs30 with
      c | c <;> cases c
  refine ⟨h32, h36, h03, fun c d hcd ↦ ?_⟩
  have hlt := hcd.lt
  rw [isSimplifiedSplitEdge_iff] at hcd
  rcases (hnf.2.2.2.1 c).mp hcd.2.1 with rfl | rfl | rfl | rfl <;>
    rcases (hnf.2.2.2.1 d).mp hcd.1 with rfl | rfl | rfl | rfl <;>
    first
    | decide
    | exact absurd hlt (lt_irrefl _)
    | linarith
    | exact False.elim (hs62 hcd.2.2.1)
    | exact False.elim (h02_not ((isSimplifiedSplitEdge_iff K).mpr hcd))
    | exact False.elim (h06_not ((isSimplifiedSplitEdge_iff K).mpr hcd))

private lemma path7_offNode_edges {η : ℝ} (hη : η ≤ 2) :
    let K := pathComplex 7
    simplifiedMergeEdge K f7Fn η (vertex K 1) = (0, 2) ∧
    simplifiedMergeEdge K f7Fn η (vertex K 4) = (3, 2) ∧
    simplifiedMergeEdge K f7Fn η (vertex K 5) = (3, 2) ∧
    simplifiedSplitEdge K f7Fn η (vertex K 1) = (0, 3) ∧
    simplifiedSplitEdge K f7Fn η (vertex K 4) = (3, 6) ∧
    simplifiedSplitEdge K f7Fn η (vertex K 5) = (3, 6) := by
  intro K
  have hconn : IsConnectedComplex K := by
    have := simplyConnectedSpace_realization_pathComplex 6
    exact isConnectedComplex_of_simplyConnectedSpace K
  have hnf := f7_node_facts hη
  have hme := path7_mergeEdges_characterization hη
  have hse := path7_splitEdges_characterization hη
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := path7_f7Fn_val_eq
  have hη_lt : η < f7Fn (globalMax f7Fn) - f7Fn (globalMin f7Fn) := by
    rw [f7Fn_globalMax, f7Fn_globalMin]; linarith
  have hw1 : (1 : Fin 7) ∈ belowLinkVertices K f7Fn 2 :=
    (mem_belowLinkVertices_iff K).mpr
      ⟨mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩, by linarith⟩
  have hw3 : (3 : Fin 7) ∈ belowLinkVertices K f7Fn 2 :=
    (mem_belowLinkVertices_iff K).mpr
      ⟨mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩, by linarith⟩
  have hm1 : simplifiedMergeEdge K f7Fn η (vertex K 1) = (0, 2) := by
    have hreg := inSimplifiedMergeRegion_simplifiedMergeEdge K hconn f7Fn_inj hη_lt
      (p := vertex K 1) (by rw [plExtension_vertex, f7Fn_globalMax]; linarith)
    obtain ⟨e₁, e₂, he_eq⟩ : ∃ a b, simplifiedMergeEdge K f7Fn η (vertex K 1) = (a, b) :=
      ⟨_, _, rfl⟩
    rw [he_eq] at hreg; dsimp only at hreg
    have h2_anc : (2 : Fin 7) ∈ mergeNodeAncestors K f7Fn η (vertex K 1) :=
      (mem_mergeNodeAncestors_iff K).mpr ⟨(hnf.2.2.1 2).mpr (Or.inr (Or.inr (Or.inl rfl))),
        by rw [plExtension_vertex]; linarith, 1, hw1,
        JoinedIn.refl
          (by simp only [mem_strictSublevelSet_iff, plExtension_vertex]; linarith)⟩
    have hb_le := hreg.2.2.1 2 h2_anc
    have hb2 : e₂ = 2 := by
      rcases hme.2.2.2 e₁ e₂ hreg.1 with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩
      · exact hb
      · exact hb
      · rw [hb] at hb_le; linarith
    have ha0 : e₁ = 0 := by
      rcases hreg.2.2.2 with ⟨w, _, hj1, hj0⟩ | ⟨hno, _⟩
      · have hpath : EdgePathIn K (fun z ↦ f7Fn z < f7Fn 2) 1 e₁ :=
          edgePath_of_joinedIn_strictSublevel K (hb2 ▸ (hj1.trans hj0.symm))
        rcases hme.2.2.2 e₁ e₂ hreg.1 with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨_, hb⟩
        · exact ha
        · exfalso; rw [ha] at hpath
          exact not_edgePathIn_pathComplex_of_barrier (P := fun z ↦ f7Fn z < f7Fn 2)
            (u := (1 : Fin 7)) (z := (2 : Fin 7)) (v := (3 : Fin 7))
            (by decide) (by decide) (lt_irrefl _) hpath
        · exact absurd (hb.symm.trans hb2) (by decide)
      · exfalso
        exact (hb2 ▸ hno) 0 hme.1 ⟨1, hw1,
          JoinedIn.refl
          (by simp only [mem_strictSublevelSet_iff, plExtension_vertex]; linarith),
          joinedIn_strictSublevel_of_edgePath K (by linarith)
            (EdgePathIn.single K (by linarith) (by linarith)
              ((pair_mem_pathComplex_iff 0 1).mpr (by decide)))⟩
    rw [he_eq]
    exact Prod.ext ha0 hb2
  have hm45 : ∀ x : Fin 7, (x = 4 ∨ x = 5) →
      simplifiedMergeEdge K f7Fn η (vertex K x) = (3, 2) := fun x hx ↦ by
    have hx_lt : f7Fn x < f7Fn 2 := by rcases hx with rfl | rfl <;> linarith
    have hx3 : EdgePathIn K (fun z ↦ f7Fn z < f7Fn 2) x 3 := by
      rcases hx with rfl | rfl
      · exact EdgePathIn.single K hx_lt (by linarith)
          ((pair_mem_pathComplex_iff 4 3).mpr (by decide))
      · exact (EdgePathIn.single K hx_lt (by linarith)
          ((pair_mem_pathComplex_iff 5 4).mpr (by decide))).trans
          (EdgePathIn.single K (by linarith) (by linarith)
            ((pair_mem_pathComplex_iff 4 3).mpr (by decide)))
    have hreg := inSimplifiedMergeRegion_simplifiedMergeEdge K hconn f7Fn_inj hη_lt
      (p := vertex K x) (by rw [plExtension_vertex, f7Fn_globalMax]; linarith)
    obtain ⟨e₁, e₂, he_eq⟩ : ∃ a b, simplifiedMergeEdge K f7Fn η (vertex K x) = (a, b) :=
      ⟨_, _, rfl⟩
    rw [he_eq] at hreg; dsimp only at hreg
    have h2_anc : (2 : Fin 7) ∈ mergeNodeAncestors K f7Fn η (vertex K x) :=
      (mem_mergeNodeAncestors_iff K).mpr ⟨(hnf.2.2.1 2).mpr (Or.inr (Or.inr (Or.inl rfl))),
        by rw [plExtension_vertex]; exact hx_lt, 3, hw3,
        joinedIn_strictSublevel_of_edgePath K hx_lt hx3⟩
    have hb_le := hreg.2.2.1 2 h2_anc
    have hb2 : e₂ = 2 := by
      rcases hme.2.2.2 e₁ e₂ hreg.1 with ⟨_, hb⟩ | ⟨_, hb⟩ | ⟨_, hb⟩
      · exact hb
      · exact hb
      · rw [hb] at hb_le; linarith
    have ha3 : e₁ = 3 := by
      rcases hreg.2.2.2 with ⟨_, _, hjx, hj0⟩ | ⟨hno, _⟩
      · have hpath : EdgePathIn K (fun z ↦ f7Fn z < f7Fn 2) e₁ x :=
          edgePath_of_joinedIn_strictSublevel K (hb2 ▸ (hj0.trans hjx.symm))
        rcases hme.2.2.2 e₁ e₂ hreg.1 with ⟨ha, _⟩ | ⟨ha, _⟩ | ⟨_, hb⟩
        · exfalso; rw [ha] at hpath
          have hzx : (2 : ℕ) < x := by rcases hx with rfl | rfl <;> decide
          exact not_edgePathIn_pathComplex_of_barrier (P := fun z ↦ f7Fn z < f7Fn 2)
            (u := (0 : Fin 7)) (z := (2 : Fin 7)) (v := x)
            (by decide) hzx (lt_irrefl _) hpath
        · exact ha
        · exact absurd (hb.symm.trans hb2) (by decide)
      · exfalso
        exact (hb2 ▸ hno) 3 hme.2.1 ⟨3, hw3,
          joinedIn_strictSublevel_of_edgePath K hx_lt hx3,
          JoinedIn.refl
          (by simp only [mem_strictSublevelSet_iff, plExtension_vertex]; linarith)⟩
    rw [he_eq]
    exact Prod.ext ha3 hb2
  have hs1 : simplifiedSplitEdge K f7Fn η (vertex K 1) = (0, 3) := by
    have hreg := inSimplifiedSplitRegion_simplifiedSplitEdge_vertex K hconn f7Fn_inj hη_lt
      (x := (1 : Fin 7)) (by rw [f7Fn_globalMin]; decide)
    obtain ⟨s₁, s₂, hs_eq⟩ : ∃ a b, simplifiedSplitEdge K f7Fn η (vertex K 1) = (a, b) :=
      ⟨_, _, rfl⟩
    rw [hs_eq] at hreg; dsimp only at hreg
    have hlt_c1 : f7Fn s₁ < f7Fn 1 := by simpa using hreg.gt_lower
    rw [hs_eq]
    rcases hse.2.2.2 s₁ s₂ hreg.1 with ⟨hc, hd⟩ | ⟨hc, hd⟩ | ⟨hc, hd⟩
    · rw [hc] at hlt_c1; linarith
    · rw [hc] at hlt_c1; linarith
    · exact Prod.ext hc hd
  have hw4_neg : (4 : Fin 7) ∈ belowLinkVertices K (fun z ↦ -f7Fn z) 3 :=
    (mem_belowLinkVertices_iff K).mpr
      ⟨mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩, by linarith⟩
  have hs45 : ∀ x : Fin 7, (x = 4 ∨ x = 5) →
      simplifiedSplitEdge K f7Fn η (vertex K x) = (3, 6) := fun x hx ↦ by
    have hx_gt : f7Fn 3 < f7Fn x := by rcases hx with rfl | rfl <;> linarith
    have hx4 : EdgePathIn K (fun z ↦ -f7Fn z < -f7Fn 3) x 4 := by
      rcases hx with rfl | rfl
      · exact EdgePathIn.refl K _ 4
      · exact EdgePathIn.single K (by linarith) (by linarith)
          ((pair_mem_pathComplex_iff 5 4).mpr (by decide))
    have h64 : EdgePathIn K (fun z ↦ -f7Fn z < -f7Fn 3) 6 4 :=
      (EdgePathIn.single K (by linarith) (by linarith)
        ((pair_mem_pathComplex_iff 6 5).mpr (by decide))).trans
        (EdgePathIn.single K (by linarith) (by linarith)
          ((pair_mem_pathComplex_iff 5 4).mpr (by decide)))
    have hreg := inSimplifiedSplitRegion_simplifiedSplitEdge_vertex K hconn f7Fn_inj hη_lt
      (x := x) (by rw [f7Fn_globalMin]; rcases hx with rfl | rfl <;> decide)
    obtain ⟨s₁, s₂, hs_eq⟩ : ∃ a b, simplifiedSplitEdge K f7Fn η (vertex K x) = (a, b) :=
      ⟨_, _, rfl⟩
    rw [hs_eq] at hreg; dsimp only at hreg
    have h3_anc : (3 : Fin 7) ∈ mergeNodeAncestors K (fun z ↦ -f7Fn z) η (vertex K x) :=
      (mem_mergeNodeAncestors_iff K).mpr ⟨(hnf.2.2.2.1 3).mpr (Or.inr (Or.inl rfl)),
        by rw [plExtension_vertex]; linarith,
        4, hw4_neg, joinedIn_strictSublevel_of_edgePath K (by linarith) hx4⟩
    have hc_min := hreg.2.2.1 3 h3_anc
    have hc_le : f7Fn 3 ≤ f7Fn s₁ := by change -f7Fn s₁ ≤ -f7Fn 3 at hc_min; linarith
    have hc3 : s₁ = 3 := by
      rcases hse.2.2.2 s₁ s₂ hreg.1 with ⟨hc, _⟩ | ⟨hc, _⟩ | ⟨hc, _⟩
      · exact hc
      · exact hc
      · rw [hc] at hc_le; linarith
    have hd6 : s₂ = 6 := by
      rcases hreg.2.2.2 with ⟨_, _, hjx, hj0⟩ | ⟨hno, _⟩
      · have hpath : EdgePathIn K (fun z ↦ -f7Fn z < -f7Fn 3) s₂ x :=
          edgePath_of_joinedIn_strictSublevel K (hc3 ▸ (hj0.trans hjx.symm))
        rcases hse.2.2.2 s₁ s₂ hreg.1 with ⟨_, hd⟩ | ⟨_, hd⟩ | ⟨hc, _⟩
        · exfalso; rw [hd] at hpath
          have hzx : (3 : ℕ) < x := by rcases hx with rfl | rfl <;> decide
          exact not_edgePathIn_pathComplex_of_barrier (P := fun z ↦ -f7Fn z < -f7Fn 3)
            (u := (2 : Fin 7)) (z := (3 : Fin 7)) (v := x)
            (by decide) hzx (lt_irrefl _) hpath
        · exact hd
        · exact absurd (hc.symm.trans hc3) (by decide)
      · exfalso
        exact (hc3 ▸ hno) 6 hse.2.1 ⟨4, hw4_neg,
          joinedIn_strictSublevel_of_edgePath K
            (by change -f7Fn _ < -f7Fn _; linarith) hx4,
          joinedIn_strictSublevel_of_edgePath K
            (by change -f7Fn _ < -f7Fn _; linarith) h64⟩
    rw [hs_eq]
    exact Prod.ext hc3 hd6
  exact ⟨hm1, hm45 4 (Or.inl rfl), hm45 5 (Or.inr rfl), hs1, hs45 4 (Or.inl rfl),
    hs45 5 (Or.inr rfl)⟩

private lemma path7_initQuantState_eval {η : ℝ} (hη : η ≤ 2) :
    let K := pathComplex 7
    let f := f7Fn
    let g : Fin 7 → ℝ := fun i ↦ if i = 0 then 3 / 8 else 1 / 4
    let init := initQuantState (clampedContourTreeLowerBound K f (1 / 2) η)
      (clampedContourTreeUpperBound K f (1 / 2) η) f g (1 / 2) 4
    init.val 0 = 3 / 10 ∧ init.val 1 = 9 / 4 ∧ init.val 2 = 63 / 10 ∧
    init.val 3 = 31 / 10 ∧ init.val 4 = 17 / 4 ∧ init.val 5 = 17 / 4 ∧
    init.val 6 = 93 / 10 := by
  intro K f g init
  have hnf := f7_node_facts hη
  have hoe := path7_offNode_edges hη
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := path7_f7Fn_val_eq
  have hn0 : init.val 0 = 3 / 10 := by
    rw [initQuant_eq_of_node K g 4 (by norm_num) ((isSimplifiedContourTreeNode_iff K).mpr
      (Or.inl ((hnf.2.2.1 0).mpr (Or.inl rfl))))]; exact h0
  have hn2 : init.val 2 = 63 / 10 := by
    rw [initQuant_eq_of_node K g 4 (by norm_num) ((isSimplifiedContourTreeNode_iff K).mpr
      (Or.inl ((hnf.2.2.1 2).mpr (Or.inr (Or.inr (Or.inl rfl))))))]; exact h2
  have hn3 : init.val 3 = 31 / 10 := by
    rw [initQuant_eq_of_node K g 4 (by norm_num) ((isSimplifiedContourTreeNode_iff K).mpr
      (Or.inl ((hnf.2.2.1 3).mpr (Or.inr (Or.inl rfl)))))]; exact h3
  have hn6 : init.val 6 = 93 / 10 := by
    rw [initQuant_eq_of_node K g 4 (by norm_num) ((isSimplifiedContourTreeNode_iff K).mpr
      (Or.inl ((hnf.2.2.1 6).mpr (Or.inr (Or.inr (Or.inr rfl))))))]; exact h6
  have hnot1 : ¬ IsSimplifiedContourTreeNode K f η 1 := by
    rw [isSimplifiedContourTreeNode_iff, hnf.2.2.1, hnf.2.2.2.1]; decide
  have hnot4 : ¬ IsSimplifiedContourTreeNode K f η 4 := by
    rw [isSimplifiedContourTreeNode_iff, hnf.2.2.1, hnf.2.2.2.1]; decide
  have hnot5 : ¬ IsSimplifiedContourTreeNode K f η 5 := by
    rw [isSimplifiedContourTreeNode_iff, hnf.2.2.1, hnf.2.2.2.1]; decide
  have hcL1 : clampedContourTreeLowerBound K f (1 / 2) η 1 = 18 / 10 := by
    rw [clampedContourTreeLowerBound_def, contourTreeLowerBound_of_not_node K hnot1,
      hoe.1, hoe.2.2.2.1]
    dsimp only [f]; rw [h0, h1]; norm_num
  have hcU1 : clampedContourTreeUpperBound K f (1 / 2) η 1 = 28 / 10 := by
    rw [clampedContourTreeUpperBound_def, contourTreeUpperBound_of_not_node K hnot1,
      hoe.1, hoe.2.2.2.1]
    dsimp only [f]; rw [h2, h3, h1]; norm_num
  have hcL4 : clampedContourTreeLowerBound K f (1 / 2) η 4 = 37 / 10 := by
    rw [clampedContourTreeLowerBound_def, contourTreeLowerBound_of_not_node K hnot4,
      hoe.2.1, hoe.2.2.2.2.1]
    dsimp only [f]; rw [h3, h4]; norm_num
  have hcU4 : clampedContourTreeUpperBound K f (1 / 2) η 4 = 47 / 10 := by
    rw [clampedContourTreeUpperBound_def, contourTreeUpperBound_of_not_node K hnot4,
      hoe.2.1, hoe.2.2.2.2.1]
    dsimp only [f]; rw [h2, h6, h4]; norm_num
  have hcL5 : clampedContourTreeLowerBound K f (1 / 2) η 5 = 39 / 10 := by
    rw [clampedContourTreeLowerBound_def, contourTreeLowerBound_of_not_node K hnot5,
      hoe.2.2.1, hoe.2.2.2.2.2]
    dsimp only [f]; rw [h3, h5]; norm_num
  have hcU5 : clampedContourTreeUpperBound K f (1 / 2) η 5 = 49 / 10 := by
    rw [clampedContourTreeUpperBound_def, contourTreeUpperBound_of_not_node K hnot5,
      hoe.2.2.1, hoe.2.2.2.2.2]
    dsimp only [f]; rw [h2, h6, h5]; norm_num
  have hn1 : init.val 1 = 9 / 4 := by
    have h := initQuant_eq_of_half_window (clampedContourTreeLowerBound K f (1 / 2) η)
      (clampedContourTreeUpperBound K f (1 / 2) η) f g 4 (x := 1) (n := 2)
      (by rw [hcL1]; dsimp only [g]; norm_num)
      (by rw [hcU1]; dsimp only [g]; norm_num)
      (by dsimp only [f, g]; rw [h1]; norm_num)
    rw [h.1]; dsimp only [g]; norm_num
  have hn4 : init.val 4 = 17 / 4 := by
    have h := initQuant_eq_of_half_window (clampedContourTreeLowerBound K f (1 / 2) η)
      (clampedContourTreeUpperBound K f (1 / 2) η) f g 4 (x := 4) (n := 4)
      (by rw [hcL4]; dsimp only [g]; norm_num)
      (by rw [hcU4]; dsimp only [g]; norm_num)
      (by dsimp only [f, g]; rw [h4]; norm_num)
    rw [h.1]; dsimp only [g]; norm_num
  have hn5 : init.val 5 = 17 / 4 := by
    have h := initQuant_eq_of_half_window (clampedContourTreeLowerBound K f (1 / 2) η)
      (clampedContourTreeUpperBound K f (1 / 2) η) f g 4 (x := 5) (n := 4)
      (by rw [hcL5]; dsimp only [g]; norm_num)
      (by rw [hcU5]; dsimp only [g]; norm_num)
      (by dsimp only [f, g]; rw [h5]; norm_num)
    rw [h.1]; dsimp only [g]; norm_num
  exact ⟨hn0, hn1, hn2, hn3, hn4, hn5, hn6⟩

private lemma path7_contourTree_and_pd {η : ℝ} (hη : η ≤ 2) :
    let K := pathComplex 7
    contourTreeEdges K f7Fn η = {s(0, 2), s(6, 3), s(3, 2)} ∧
    (contourTreeEdges K f7Fn η).card = 3 ∧
    (persistenceDiagram0D K f7Fn η).card = 3 := by
  intro K
  have hnf := f7_node_facts hη
  obtain ⟨h0, _, h2, h3, _, _, h6⟩ := path7_f7Fn_val_eq
  obtain ⟨hm02, hm32, hm26, hm36, hm03⟩ := hnf.2.2.2.2.1
  obtain ⟨hs23, hs63, hs30, hs62⟩ := hnf.2.2.2.2.2
  have hm06 := mergeTreeLe_trans K hm02 hm26
  have hs20 := mergeTreeLe_trans K hs23 hs30
  have hs60 := mergeTreeLe_trans K hs63 hs30
  have hm0_not : ∀ v : Fin 7, v = 0 ∨ v = 3 ∨ v = 2 ∨ v = 6 →
      (MergeTreeLe K f7Fn v 0 ↔ v = 0) := fun v _ ↦ by
    refine ⟨fun h ↦ ?_, fun h ↦ h ▸ mergeTreeLe_refl _ _ _⟩
    have := mergeTreeLe_le K h
    fin_cases v <;> simp at this ⊢ <;> linarith
  have hnodes : simplifiedContourTreeNodes K f7Fn η = {0, 2, 3, 6} := by
    ext v
    rw [mem_simplifiedContourTreeNodes_iff, isSimplifiedContourTreeNode_iff, hnf.2.2.1 v,
      hnf.2.2.2.1 v]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  let A : Finset (Fin 7) := {0, 2, 3, 6}
  have hM : ∀ u ∈ A, ∀ v ∈ A, AugMergeLe K f7Fn η u v ↔ MergeTreeLe K f7Fn u v := fun u hu v hv ↦ by
    have huA : IsSimplifiedMergeNode K f7Fn η u := by
      rw [hnf.2.2.1]; simp only [A, Finset.mem_insert, Finset.mem_singleton] at hu; tauto
    have hvA : IsSimplifiedMergeNode K f7Fn η v := by
      rw [hnf.2.2.1]; simp only [A, Finset.mem_insert, Finset.mem_singleton] at hv; tauto
    rw [augMergeLe_def, augMergeUpper_of_node K huA, augMergeLower_of_node K hvA]
    refine ⟨fun h ↦ ?_, Or.inr ∘ Or.inr⟩
    rcases h with rfl | ⟨hno, _⟩ | h
    · exact mergeTreeLe_refl _ _ _
    · exact absurd huA hno
    · exact h
  have hS : ∀ u ∈ A, ∀ v ∈ A,
      AugSplitLe K f7Fn η u v ↔ MergeTreeLe K (fun z ↦ -f7Fn z) u v := fun u hu v hv ↦ by
    have huA : IsSimplifiedSplitNode K f7Fn η u := by
      rw [hnf.2.2.2.1]; simp only [A, Finset.mem_insert, Finset.mem_singleton] at hu; tauto
    have hvA : IsSimplifiedSplitNode K f7Fn η v := by
      rw [hnf.2.2.2.1]; simp only [A, Finset.mem_insert, Finset.mem_singleton] at hv; tauto
    rw [augSplitLe_def, augSplitUpper_of_node K huA, augSplitLower_of_node K hvA]
    refine ⟨fun h ↦ ?_, Or.inr ∘ Or.inr⟩
    rcases h with rfl | ⟨hno, _⟩ | h
    · exact mergeTreeLe_refl _ _ _
    · exact absurd huA hno
    · exact h
  have hct : contourTreeEdges K f7Fn η = {s(0, 2), s(6, 3), s(3, 2)} := by
    rw [contourTreeEdges_def, hnodes, peelContourTree_congr A hM hS]
    refine peelContourTree_four_zig_zag (u₀ := (0 : Fin 7)) (u₁ := 2) (u₂ := 3) (u₃ := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (fun v hv ↦ hm0_not v (by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv; tauto))
      (fun v hv ↦ ⟨⟨fun h ↦ by
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact Or.inl rfl
          · rcases Finset.mem_insert.mp hv with rfl | hv
            · exact Or.inr (Or.inl rfl)
            · rcases Finset.mem_insert.mp hv with rfl | hv
              · exact absurd h hm03
              · rw [Finset.mem_singleton] at hv; subst hv; exact Or.inr (Or.inr rfl),
        fun h ↦ by rcases h with rfl | rfl | rfl <;>
          first | exact mergeTreeLe_refl _ _ _ | exact hm02 | exact hm06⟩,
        ⟨fun h ↦ by
          have := mergeTreeLe_le K h
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact Or.inl rfl
          · rcases Finset.mem_insert.mp hv with rfl | hv
            · exact Or.inr (Or.inl rfl)
            · rcases Finset.mem_insert.mp hv with rfl | hv
              · exact Or.inr (Or.inr rfl)
              · rw [Finset.mem_singleton] at hv; subst hv; linarith,
        fun h ↦ by rcases h with rfl | rfl | rfl <;>
          first | exact hm02 | exact mergeTreeLe_refl _ _ _ | exact hm32⟩⟩)
      (fun v hv ↦ ⟨⟨fun h ↦ by
          have := mergeTreeLe_le K h
          rcases Finset.mem_insert.mp hv with rfl | hv
          · linarith
          · rcases Finset.mem_insert.mp hv with rfl | hv
            · exact Or.inr (Or.inl rfl)
            · rcases Finset.mem_insert.mp hv with rfl | hv
              · exact Or.inl rfl
              · rw [Finset.mem_singleton] at hv; subst hv; exact Or.inr (Or.inr rfl),
        fun h ↦ by rcases h with rfl | rfl | rfl <;>
          first | exact mergeTreeLe_refl _ _ _ | exact hm32 | exact hm36⟩,
        ⟨fun h ↦ by
          have := mergeTreeLe_le K h
          rcases Finset.mem_insert.mp hv with rfl | hv
          · exact absurd h hm03
          · rcases Finset.mem_insert.mp hv with rfl | hv
            · linarith
            · rcases Finset.mem_insert.mp hv with rfl | hv
              · rfl
              · rw [Finset.mem_singleton] at hv; subst hv; linarith,
        fun h ↦ h ▸ mergeTreeLe_refl _ _ _⟩⟩)
      (fun v hv ↦ ⟨⟨fun _ ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hv; tauto,
        fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;>
          first | exact hm06 | exact hm26 | exact hm36 | exact mergeTreeLe_refl _ _ _⟩,
        fun h ↦ by
          have := mergeTreeLe_le K h
          rcases Finset.mem_insert.mp hv with rfl | hv
          · linarith
          · rcases Finset.mem_insert.mp hv with rfl | hv
            · linarith
            · rcases Finset.mem_insert.mp hv with rfl | hv
              · linarith
              · exact Finset.mem_singleton.mp hv,
        fun h ↦ h ▸ mergeTreeLe_refl _ _ _⟩)
      (fun v hv ↦ ⟨⟨fun h ↦ by
          have := mergeTreeLe_le K h; change -f7Fn 0 ≤ -f7Fn v at this
          rcases Finset.mem_insert.mp hv with rfl | hv
          · rfl
          · rcases Finset.mem_insert.mp hv with rfl | hv
            · linarith
            · rcases Finset.mem_insert.mp hv with rfl | hv
              · linarith
              · rw [Finset.mem_singleton] at hv; subst hv; linarith,
        fun h ↦ h ▸ mergeTreeLe_refl _ _ _⟩,
        ⟨fun _ ↦ by simp only [Finset.mem_insert, Finset.mem_singleton] at hv; tauto,
        fun h ↦ by rcases h with rfl | rfl | rfl | rfl <;>
          first | exact mergeTreeLe_refl _ _ _ | exact hs20 | exact hs30 | exact hs60⟩⟩)
      ⟨⟨hs23, fun h ↦ by have := mergeTreeLe_le K h; change -f7Fn _ ≤ -f7Fn _ at this; linarith⟩,
       ⟨hs63, fun h ↦ by have := mergeTreeLe_le K h; change -f7Fn _ ≤ -f7Fn _ at this; linarith⟩,
       ⟨fun h ↦ by have := mergeTreeLe_le K h; change -f7Fn _ ≤ -f7Fn _ at this; linarith, hs62⟩⟩
  have hct_card : (contourTreeEdges K f7Fn η).card = 3 := by
    rw [hct, Finset.card_insert_of_notMem (by decide), Finset.card_pair (by decide)]
  have hpd_card : (persistenceDiagram0D K f7Fn η).card = 3 := by
    have hs1 : ∀ m : Fin 7, m ∈ ({0, 3} : Finset (Fin 7)) ↔ IsSimplifiedMin K f7Fn η m := by
      intro m
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hm
        rcases (hnf.2.2.1 m).mpr (by tauto) with hmin | hsad | hmax
        · exact hmin
        · exfalso; obtain ⟨w, hw, _⟩ := hsad
          exact absurd ((mem_belowLinkVertices_iff K).mp hw).2
            (not_lt_of_gt (isLocalMin_f7Fn_iff.mpr hm w ((mem_belowLinkVertices_iff K).mp hw).1))
        · exfalso; rw [← globalMax_eq_iff f7Fn_inj, f7Fn_globalMax] at hmax
          rcases hm with rfl | rfl <;> cases hmax
      · intro hmin; exact isLocalMin_f7Fn_iff.mp hmin.1
    have hs2 : ∀ m : Fin 7, m ∈ ({2} : Finset (Fin 7)) ↔
        IsSimplifiedMax K f7Fn η m ∧ ¬ IsGlobalMax f7Fn m := fun m ↦ by
      rw [Finset.mem_singleton]
      constructor
      · rintro rfl
        refine ⟨?_, fun hmax ↦ ?_⟩
        · rcases (hnf.2.2.2.1 2).mpr (Or.inr (Or.inr (Or.inl rfl))) with hmax | hsad | hmin
          · exact hmax
          · exfalso; obtain ⟨w, hw, _⟩ := hsad
            have hlt : f7Fn 2 < f7Fn w :=
              neg_lt_neg_iff.mp ((mem_belowLinkVertices_iff K).mp hw).2
            exact absurd hlt (not_lt_of_gt
              (isLocalMax_f7Fn_iff.mpr (Or.inl rfl) w ((mem_belowLinkVertices_iff K).mp hw).1))
          · exfalso
            have hgm : IsGlobalMin f7Fn 2 := fun w ↦ neg_le_neg_iff.mp (hmin w)
            rw [← globalMin_eq_iff f7Fn_inj, f7Fn_globalMin] at hgm; cases hgm
        · rw [← globalMax_eq_iff f7Fn_inj, f7Fn_globalMax] at hmax; cases hmax
      · rintro ⟨hmax, hnot⟩
        rcases isLocalMax_f7Fn_iff.mp (fun w hw ↦ neg_lt_neg_iff.mp (hmax.1 w hw)) with rfl | rfl
        · rfl
        · exact absurd (f7Fn_globalMax ▸ isGlobalMax_globalMax f7Fn) hnot
    rw [persistenceDiagram0D_card_of_eq K hs1 hs2, Finset.card_pair (by decide),
      Finset.card_singleton]
  exact ⟨hct, hct_card, hpd_card⟩

/-- **Joint Non-Vacuity Witness (Contour Trees & 0D Persistence)**: on `K = pathComplex 7` (whose
realization is contractible and simply connected) with non-grid-aligned injective scalar field
`f7Fn` (`0.3, 2.3, 6.3, 3.1, 4.2, 4.4, 9.3`), nonzero predictor
`g i = if i = 0 then 3 / 8 else 1 / 4`, `ξ = 1 / 2`, `ε = 2`, and `P = 4`, `(2, 3)` realizes
both a join saddle and a split saddle, `contourTreeEdges` and `persistenceDiagram0D` have
cardinality `3`, the simplified (`st_simp`) and unsimplified (`st_unsimp` under `Equiv.refl`)
pipelines produce non-injective, lossy reconstructions (`st.val 4 = st.val 5 = 17 / 4` and
`st.val 1 = 9 / 4 ≠ f 1`) whose contour trees and 0D persistence diagrams are nonetheless
unconditionally preserved via SOS tie-breaking, while swapping tie-break indices `4` and `5`
(`e_swap = Equiv.swap 4 5`) triggers nontrivial star-correction passes (`2 ≤ featureZPasses`) and
precision increments on `st_swap`, and all six simplified and unsimplified merge tree, contour
tree, and 0D persistence diagram preservation theorems hold jointly. -/
theorem witness_contour_tree_nonvacuous :
    let K := pathComplex 7
    let f := f7Fn
    let g : Fin 7 → ℝ := fun i ↦ if i = 0 then 3 / 8 else 1 / 4
    let ξ : ℝ := 1 / 2
    let ε : ℝ := 2
    let P : ℕ := 4
    let e : Fin 7 ≃ Fin (Fintype.card (Fin 7)) := Equiv.refl (Fin 7)
    let e_swap : Fin 7 ≃ Fin (Fintype.card (Fin 7)) := Equiv.swap (4 : Fin 7) 5
    let st_simp := simplifiedContourTreeState K f g ξ ε P
    let L₀ := clampedContourTreeLowerBound K f ξ 0
    let U₀ := clampedContourTreeUpperBound K f ξ 0
    let st_unsimp := featureZPipeline K (extremumStarClassifierSOS K e) L₀ U₀ f g ξ P
    let st_swap := featureZPipeline K (extremumStarClassifierSOS K e_swap) L₀ U₀ f g ξ P
    ContractibleSpace (Realization K) ∧ SimplyConnectedSpace (Realization K) ∧
      Function.Injective f ∧ (∀ x, g x ≠ 0) ∧
      IsSimplifiedJoinSaddle K f ε 2 ∧ IsSimplifiedSplitSaddle K f ε 3 ∧
      contourTreeEdges K f ε = {s(0, 2), s(6, 3), s(3, 2)} ∧
      (contourTreeEdges K f ε).card = 3 ∧
      (persistenceDiagram0D K f ε).card = 3 ∧
      (st_simp.val 4 = 17 / 4 ∧ st_simp.val 5 = 17 / 4 ∧ ¬ Function.Injective st_simp.val ∧
        st_simp.val 1 = 9 / 4 ∧ st_simp.val 1 ≠ f 1) ∧
      (st_unsimp.val 4 = 17 / 4 ∧ st_unsimp.val 5 = 17 / 4 ∧ ¬ Function.Injective st_unsimp.val ∧
        st_unsimp.val 1 = 9 / 4 ∧ st_unsimp.val 1 ≠ f 1) ∧
      ((∃ z : Fin 7, st_swap.val z ≠ (initQuantState L₀ U₀ f g ξ P).val z) ∧
        (∃ z : Fin 7, (initQuantState L₀ U₀ f g ξ P).prec z < st_swap.prec z) ∧
        2 ≤ featureZPasses K (extremumStarClassifierSOS K e_swap) L₀ U₀ f g ξ P ∧
        1 ≤ featureZInnerSteps K (extremumStarClassifierSOS K e_swap) L₀ U₀ f g ξ P ∧
        7 < featureZStarVisits K (extremumStarClassifierSOS K e_swap) L₀ U₀ f g ξ P) ∧
      ((∀ x, |st_simp.val x - f x| ≤ ξ) ∧
        (∀ x, IsSimplifiedMergeNodeSOS K e st_simp.val ε x ↔ IsSimplifiedMergeNode K f ε x) ∧
        (∀ a b, IsSimplifiedMergeNode K f ε a → IsSimplifiedMergeNode K f ε b →
          (MergeTreeLeSOS K e st_simp.val a b ↔ MergeTreeLe K f a b)) ∧
        (∀ a b, IsSimplifiedMergeEdgeSOS K e st_simp.val ε a b ↔ IsSimplifiedMergeEdge K f ε a b) ∧
        contourTreeEdgesSOS K e st_simp.val ε = contourTreeEdges K f ε ∧
        persistenceDiagram0DSOS K e st_simp.val ε = persistenceDiagram0D K f ε) ∧
      ((∀ x, |st_unsimp.val x - f x| ≤ ξ) ∧
        (∀ x, IsSimplifiedMergeNodeSOS K e st_unsimp.val 0 x ↔ IsSimplifiedMergeNode K f 0 x) ∧
        (∀ a b, IsSimplifiedMergeNode K f 0 a → IsSimplifiedMergeNode K f 0 b →
          (MergeTreeLeSOS K e st_unsimp.val a b ↔ MergeTreeLe K f a b)) ∧
        (∀ a b, IsSimplifiedMergeEdgeSOS K e st_unsimp.val 0 a b ↔
          IsSimplifiedMergeEdge K f 0 a b) ∧
        contourTreeEdgesSOS K e st_unsimp.val 0 = contourTreeEdges K f 0 ∧
        persistenceDiagram0DSOS K e st_unsimp.val 0 = persistenceDiagram0D K f 0) ∧
      ((∀ x, |st_swap.val x - f x| ≤ ξ) ∧
        contourTreeEdgesSOS K e_swap st_swap.val 0 = contourTreeEdges K f 0 ∧
        persistenceDiagram0DSOS K e_swap st_swap.val 0 = persistenceDiagram0D K f 0) := by
  intro K f g ξ ε P e e_swap st_simp L₀ U₀ st_unsimp st_swap
  have hc := contractibleSpace_realization_pathComplex 6
  have hsc := simplyConnectedSpace_realization_pathComplex 6
  have hg : ∀ x : Fin 7, g x ≠ 0 := fun x ↦ by
    by_cases hx : x = 0 <;> simp [g, hx]
  have hnf2 := f7_node_facts (η := 2) le_rfl
  obtain ⟨hct2, hct2_card, hpd2_card⟩ := path7_contourTree_and_pd (η := 2) le_rfl
  obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := path7_f7Fn_val_eq
  have hinit1 := path7_initQuantState_eval (η := 1) (by norm_num)
  have hinit0 := path7_initQuantState_eval (η := 0) (by norm_num)
  have hst_simp_eq : st_simp.val = (initQuantState (clampedContourTreeLowerBound K f ξ (ε - 2 * ξ))
      (clampedContourTreeUpperBound K f ξ (ε - 2 * ξ)) f g ξ P).val :=
    featureZPipeline_val_eq_init_of_label_eq K _ _ _ f g ξ P fun _ ↦ rfl
  have hη1 : ε - 2 * ξ = 1 := by dsimp only [ε, ξ]; norm_num
  have hsimp_451 : st_simp.val 4 = 17 / 4 ∧ st_simp.val 5 = 17 / 4 ∧
      ¬ Function.Injective st_simp.val ∧ st_simp.val 1 = 9 / 4 ∧ st_simp.val 1 ≠ f 1 := by
    rw [hst_simp_eq, hη1]
    refine ⟨hinit1.2.2.2.2.1, hinit1.2.2.2.2.2.1, fun hinj ↦ ?_, hinit1.2.1, ?_⟩
    · have : (4 : Fin 7) = 5 := hinj (hinit1.2.2.2.2.1.trans hinit1.2.2.2.2.2.1.symm)
      cases this
    · rw [hinit1.2.1]; dsimp only [f]; rw [h1]; norm_num
  let init0 := initQuantState L₀ U₀ f g ξ P
  have hinit0_vals : init0.val 0 = 3 / 10 ∧ init0.val 1 = 9 / 4 ∧ init0.val 2 = 63 / 10 ∧
      init0.val 3 = 31 / 10 ∧ init0.val 4 = 17 / 4 ∧ init0.val 5 = 17 / 4 ∧
      init0.val 6 = 93 / 10 := hinit0
  have hmin_init0 : ∀ x : Fin 7, IsLocalMinBy K (sosRel e init0.val) x ↔ IsLocalMin K f x := by
    intro x
    rw [isLocalMinBy_iff, isLocalMin_f7Fn_iff]
    constructor
    · intro h
      rcases (by decide : ∀ y : Fin 7,
          y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6) x with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exfalso
        have hlt := h 0 (mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩)
        rw [sosRel_iff] at hlt
        rcases hlt with hl | ⟨heq, _⟩ <;> linarith [hinit0_vals]
      · exfalso
        have hlt := h 1 (mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩)
        rw [sosRel_iff] at hlt
        rcases hlt with hl | ⟨heq, _⟩ <;> linarith [hinit0_vals]
      · exact Or.inr rfl
      · exfalso
        have hlt := h 3 (mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩)
        rw [sosRel_iff] at hlt
        rcases hlt with hl | ⟨heq, _⟩ <;> linarith [hinit0_vals]
      · exfalso
        have hlt := h 4 (mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩)
        rw [sosRel_iff] at hlt
        rcases hlt with hl | ⟨_, hk⟩
        · linarith [hinit0_vals]
        · exact absurd hk (by decide)
      · exfalso
        have hlt := h 5 (mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩)
        rw [sosRel_iff] at hlt
        rcases hlt with hl | ⟨heq, _⟩ <;> linarith [hinit0_vals]
    · rintro (rfl | rfl) w hw
      · rw [mem_linkVertices_pathComplex_iff] at hw
        have hw1 : w = 1 := by fin_cases w <;> simp at hw ⊢
        rw [hw1, sosRel_iff]; left; linarith [hinit0_vals]
      · rw [mem_linkVertices_pathComplex_iff] at hw
        have hw24 : w = 2 ∨ w = 4 := by fin_cases w <;> simp at hw ⊢
        rw [sosRel_iff]; left; rcases hw24 with rfl | rfl <;> linarith [hinit0_vals]
  have hmax_init0 : ∀ x : Fin 7, IsLocalMaxBy K (sosRel e init0.val) x ↔ IsLocalMax K f x := by
    intro x
    rw [isLocalMaxBy_iff, isLocalMax_f7Fn_iff]
    constructor
    · intro h
      rcases (by decide : ∀ y : Fin 7,
          y = 0 ∨ y = 1 ∨ y = 2 ∨ y = 3 ∨ y = 4 ∨ y = 5 ∨ y = 6) x with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exfalso
        have hlt := h 1 (mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩)
        rw [sosRel_iff] at hlt
        rcases hlt with hl | ⟨heq, _⟩ <;> linarith [hinit0_vals]
      · exfalso
        have hlt := h 2 (mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩)
        rw [sosRel_iff] at hlt
        rcases hlt with hl | ⟨heq, _⟩ <;> linarith [hinit0_vals]
      · exact Or.inl rfl
      · exfalso
        have hlt := h 2 (mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩)
        rw [sosRel_iff] at hlt
        rcases hlt with hl | ⟨heq, _⟩ <;> linarith [hinit0_vals]
      · exfalso
        have hlt := h 5 (mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩)
        rw [sosRel_iff] at hlt
        rcases hlt with hl | ⟨_, hk⟩
        · linarith [hinit0_vals]
        · exact absurd hk (by decide)
      · exfalso
        have hlt := h 6 (mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩)
        rw [sosRel_iff] at hlt
        rcases hlt with hl | ⟨heq, _⟩ <;> linarith [hinit0_vals]
      · exact Or.inr rfl
    · rintro (rfl | rfl) w hw
      · rw [mem_linkVertices_pathComplex_iff] at hw
        have hw13 : w = 1 ∨ w = 3 := by fin_cases w <;> simp at hw ⊢
        rw [sosRel_iff]; left; rcases hw13 with rfl | rfl <;> linarith [hinit0_vals]
      · rw [mem_linkVertices_pathComplex_iff] at hw
        have hw5 : w = 5 := by fin_cases w <;> simp at hw ⊢
        rw [hw5, sosRel_iff]; left; linarith [hinit0_vals]
  have hst_unsimp_eq : st_unsimp.val = init0.val :=
    featureZPipeline_val_eq_init_of_label_eq K _ L₀ U₀ f g ξ P fun x ↦ by
      rw [extremumStarClassifierSOS_label_eq_iff]
      have hm : IsLocalMinBy K (sosRel e f) x ↔ IsLocalMin K f x := by
        rw [isLocalMinBy_iff, isLocalMin_iff]; dsimp only [f]
        simp only [sosRel_iff_lt e f7Fn_inj]
      have hM : IsLocalMaxBy K (sosRel e f) x ↔ IsLocalMax K f x := by
        rw [isLocalMaxBy_iff, isLocalMax_iff]; dsimp only [f]
        simp only [sosRel_iff_lt e f7Fn_inj]
      exact ⟨hm.trans (hmin_init0 x).symm, hM.trans (hmax_init0 x).symm⟩
  have hunsimp_451 : st_unsimp.val 4 = 17 / 4 ∧ st_unsimp.val 5 = 17 / 4 ∧
      ¬ Function.Injective st_unsimp.val ∧ st_unsimp.val 1 = 9 / 4 ∧ st_unsimp.val 1 ≠ f 1 := by
    rw [hst_unsimp_eq]
    refine ⟨hinit0_vals.2.2.2.2.1, hinit0_vals.2.2.2.2.2.1, fun hinj ↦ ?_, hinit0_vals.2.1, ?_⟩
    · have : (4 : Fin 7) = 5 := hinj (hinit0_vals.2.2.2.2.1.trans hinit0_vals.2.2.2.2.2.1.symm)
      cases this
    · rw [hinit0_vals.2.1]; dsimp only [f]; rw [h1]; norm_num
  have hmis_swap : (extremumStarClassifierSOS K e_swap).label f 4 ≠
      (extremumStarClassifierSOS K e_swap).label init0.val 4 := by
    intro hlbl
    rw [extremumStarClassifierSOS_label_eq_iff] at hlbl
    have hf4_not_max : ¬ IsLocalMaxBy K (sosRel e_swap f) 4 := fun h ↦ by
      have h5_lt := h 5 (mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩)
      dsimp only [f] at h5_lt
      rw [sosRel_iff_lt e_swap f7Fn_inj] at h5_lt
      linarith
    have hi4_max : IsLocalMaxBy K (sosRel e_swap init0.val) 4 := fun w hw ↦ by
      rw [mem_linkVertices_pathComplex_iff] at hw
      have hw35 : w = 3 ∨ w = 5 := by fin_cases w <;> simp at hw ⊢
      rcases hw35 with rfl | rfl
      · rw [sosRel_iff]; left; linarith [hinit0_vals]
      · rw [sosRel_iff]; right; refine ⟨by linarith [hinit0_vals], ?_⟩
        dsimp only [e_swap]; decide
    exact hf4_not_max (hlbl.2.mpr hi4_max)
  have hnt_swap := featureZPipeline_nontrivial_of_init_misclassified K
    (extremumStarClassifierSOS K e_swap) g ξ (P := P) hmis_swap
  have hcard7 : Fintype.card (Fin 7) = 7 := Fintype.card_fin 7
  have hε_lt : ε < f (globalMax f) - f (globalMin f) := by
    dsimp only [f, ε]; rw [f7Fn_globalMax, f7Fn_globalMin, h6, h0]; norm_num
  have hrange : 0 < f (globalMax f) - f (globalMin f) := by
    dsimp only [f]; rw [f7Fn_globalMax, f7Fn_globalMin, h6, h0]; norm_num
  have hm_simp := simplifiedMergeTree_preserved_featureZ K e f g (ξ := ξ) (ε := ε) P (by norm_num)
    (by dsimp only [ξ, ε]; norm_num) hε_lt f7Fn_inj
  have hct_simp := simplifiedContourTree_preserved_featureZ K e f g (ξ := ξ) (ε := ε) P
    (by norm_num) (by dsimp only [ξ, ε]; norm_num) hε_lt f7Fn_inj
  have hpd_simp := persistenceDiagram0D_preserved_featureZ K e f g (ξ := ξ) (ε := ε) P
    (by norm_num) (by dsimp only [ξ, ε]; norm_num) hε_lt f7Fn_inj
  have hm_un := unsimplifiedMergeTree_preserved_featureZ K e f g (ξ := ξ) P (by norm_num) hrange
    f7Fn_inj
  have hct_un := unsimplifiedContourTree_preserved_featureZ K e f g (ξ := ξ) P (by norm_num) hrange
    f7Fn_inj
  have hpd_un := unsimplifiedPersistenceDiagram0D_preserved_featureZ K e f g (ξ := ξ) P
    (by norm_num) hrange f7Fn_inj
  have hct_sw := unsimplifiedContourTree_preserved_featureZ K e_swap f g (ξ := ξ) P (by norm_num)
    hrange f7Fn_inj
  have hpd_sw := unsimplifiedPersistenceDiagram0D_preserved_featureZ K e_swap f g (ξ := ξ) P
    (by norm_num) hrange f7Fn_inj
  exact ⟨hc, hsc, f7Fn_inj, hg, hnf2.1, hnf2.2.1, hct2, hct2_card, hpd2_card,
    hsimp_451, hunsimp_451,
    ⟨hnt_swap.1, hnt_swap.2.1, hnt_swap.2.2.1, hnt_swap.2.2.2.1,
      lt_of_eq_of_lt hcard7.symm hnt_swap.2.2.2.2⟩,
    ⟨hm_simp.1, hm_simp.2.2.1, hm_simp.2.2.2.1, hm_simp.2.2.2.2, hct_simp.2.2, hpd_simp.2.2⟩,
    ⟨hm_un.1, hm_un.2.2.1, hm_un.2.2.2.1, hm_un.2.2.2.2, hct_un.2.2, hpd_un.2.2⟩,
    ⟨hct_sw.1, hct_sw.2.2, hpd_sw.2.2⟩⟩

end Path7ContourWitness

end Papers.arxiv_2610_12371
