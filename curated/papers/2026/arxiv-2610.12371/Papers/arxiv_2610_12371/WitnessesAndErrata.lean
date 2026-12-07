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
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2610_12371.ContourTreeBounds
public import Papers.arxiv_2610_12371.DomainConnectivity
public import Papers.arxiv_2610_12371.MergeTree
public import Papers.arxiv_2610_12371.Quantization
public import Papers.arxiv_2610_12371.SimplicialField
public import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Basic

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Compiled-Source Discrepancy Counterexamples (`arXiv:2610.12371v1`)

Constructs compiling counterexamples on genuine simply connected simplicial complexes
(`pathComplex`) for the three mathematical discrepancies identified in the compiled LaTeX source
of Gorski, Liang, Guo, and Wang (`arXiv:2610.12371v1`):

1. **Min/max transposition in contour tree bounds** (`sec-feature-preservation.tex`): the printed
   upper bound `max (f b) (min (f d) (f x))` collapses to `f b` whenever `f x < f b`, permitting
   `f' x > f d` when `f x < f d < f b`, violating `ε`-boundedness and altering the split and
   contour trees.
2. **Closed versus strict sublevel path connectivity** (`appendix-proofs.tex`): a path in
   `f⁻¹(-∞, f b]` from `x ∈ π⁻¹_{M_ε(f)}(a, b)` to `y` can pass through `b` and leave the strict
   sublevel component of `x` in `f⁻¹(-∞, f b)`.
3. **Root child count and strict upper endpoint inequality** (`appendix-proofs.tex`):
   - (a) the global maximum root `s₂` of `M_ε(f)` can have only one child in `M_ε(f)` and one
     lower-link neighbor;
   - (b) when `y = globalMax f` is assigned to the top edge `(c, y)`, `f y = f d` violates strict
     `f y < f d`;
   - (c) when an adjacent edge crosses into the lower endpoint `y = c` of `(c, d)`, `f c = f y`
     violates strict `f c < f y`.

## Main declarations

- `Papers.arxiv_2610_12371.printedContourUpperBound`,
  `Papers.arxiv_2610_12371.printedContourLowerBound`,
  `Papers.arxiv_2610_12371.correctedContourUpperBound`,
  `Papers.arxiv_2610_12371.erratum1_printed_vs_transposed_values`,
  `Papers.arxiv_2610_12371.erratum1_bound_transposition_counterexample`
- `Papers.arxiv_2610_12371.erratum2_closed_vs_strict_sublevel_counterexample`
- `Papers.arxiv_2610_12371.erratum3a_root_one_child_counterexample`,
  `Papers.arxiv_2610_12371.erratum3b_globalMax_strict_bound_counterexample`,
  `Papers.arxiv_2610_12371.erratum3c_lower_endpoint_equality_counterexample`
-/

@[expose] public section

open AbstractSimplicialComplex Set

namespace Papers.arxiv_2610_12371

section Erratum1

/-- Printed upper bound formula for a non-node vertex `x` lying on merge-tree edge `(a, b)` and
split-tree edge `(c, d)`: `max (f b) (min (f d) (f x))`. -/
def printedContourUpperBound {V : Type*} (f : V → ℝ) (b d x : V) : ℝ :=
  max (f b) (min (f d) (f x))

/-- Printed lower bound formula for a non-node vertex `x` lying on merge-tree edge `(a, b)` and
split-tree edge `(c, d)`: `min (f c) (max (f a) (f x))`. -/
def printedContourLowerBound {V : Type*} (f : V → ℝ) (a c x : V) : ℝ :=
  min (f c) (max (f a) (f x))

/-- Corrected (transposed) upper bound formula `min (f b) (max (f d) (f x))` matching the
appendix `ε`-boundedness conditions. -/
def correctedContourUpperBound {V : Type*} (f : V → ℝ) (b d x : V) : ℝ :=
  min (f b) (max (f d) (f x))

/-- Algebraic comparison of the printed and transposed contour tree upper bounds: when
`f a < f c < f x < f b < f d`, both evaluate to `f b`, whereas when `f a < f c < f x < f d < f b`,
the printed formula evaluates to `f b` while the transposed formula evaluates to `f d`. -/
theorem erratum1_printed_vs_transposed_values {V : Type*} (f : V → ℝ) (a b c d x : V) :
    (f a = 0 → f c = 1 → f x = 3 / 2 → f b = 2 → f d = 4 →
      printedContourUpperBound f b d x = 2 ∧ correctedContourUpperBound f b d x = 2) ∧
    (f a = 0 → f c = 1 → f x = 3 / 2 → f d = 2 → f b = 4 →
      printedContourUpperBound f b d x = 4 ∧ correctedContourUpperBound f b d x = 2) := by
  refine ⟨fun _ _ hx hb hd ↦ ?_, fun _ _ hx hd hb ↦ ?_⟩ <;>
    simp only [printedContourUpperBound, correctedContourUpperBound, hb, hd, hx] <;> norm_num

private lemma erratum1_f_inj :
    Function.Injective (![2, (3 / 2 : ℝ), 0, 4] : Fin 4 → ℝ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> norm_num at hij

private lemma erratum1_f'_inj :
    Function.Injective (![2, (3 : ℝ), 0, 4] : Fin 4 → ℝ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢

private lemma erratum1_mergeNode_iff (v : Fin 4) :
    IsSimplifiedMergeNode (pathComplex 4) ![2, (3 / 2 : ℝ), 0, 4] 0 v ↔ v = 2 ∨ v = 3 := by
  let K := pathComplex 4
  let f : Fin 4 → ℝ := ![2, (3 / 2 : ℝ), 0, 4]
  have hconn : IsConnectedComplex K := by
    have := simplyConnectedSpace_realization_pathComplex 3
    exact isConnectedComplex_of_simplyConnectedSpace K
  have hne : ∃ w : Fin 4, w ≠ v := ⟨v + 1, fun h ↦ by fin_cases v <;> cases h⟩
  rw [isSimplifiedMergeNode_iff, isSimplifiedMin_zero_iff K hconn erratum1_f_inj hne,
    isSimplifiedJoinSaddle_zero_iff]
  fin_cases v
  · refine ⟨?_, fun h ↦ by rcases h with h | h <;> cases h⟩
    rintro (hmin | hjoin | hmax)
    · have hlt := isLocalMin_pathComplex_iff.mp hmin 1 (by decide) (by decide) (by decide)
      norm_num at hlt
    · refine False.elim (not_isJoinSaddle_pathComplex4 1 (fun u hne h1 h2 ↦ ?_) hjoin)
      fin_cases u <;> simp at hne h1 h2 ⊢
    · have hle := hmax 3; norm_num at hle
  · refine ⟨?_, fun h ↦ by rcases h with h | h <;> cases h⟩
    rintro (hmin | hjoin | hmax)
    · have hlt := isLocalMin_pathComplex_iff.mp hmin 2 (by decide) (by decide) (by decide)
      norm_num at hlt
    · refine False.elim (not_isJoinSaddle_pathComplex4 2 (fun u hne h1 h2 ↦ ?_) hjoin)
      fin_cases u <;> simp at hne h1 h2 ⊢; norm_num
    · have hle := hmax 3; norm_num at hle
  · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl (isLocalMin_pathComplex_iff.mpr
      fun w hne h1 h2 ↦ by fin_cases w <;> simp at hne h1 h2 ⊢)⟩
  · exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ Or.inr (Or.inr fun w ↦ by fin_cases w <;> norm_num [f])⟩

private lemma erratum1_splitNode_iff (v : Fin 4) :
    IsSimplifiedSplitNode (pathComplex 4) ![2, (3 / 2 : ℝ), 0, 4] 0 v ↔
      v = 0 ∨ v = 2 ∨ v = 3 := by
  let K := pathComplex 4
  let f : Fin 4 → ℝ := ![2, (3 / 2 : ℝ), 0, 4]
  have hconn : IsConnectedComplex K := by
    have := simplyConnectedSpace_realization_pathComplex 3
    exact isConnectedComplex_of_simplyConnectedSpace K
  have hinj_neg : Function.Injective (fun z ↦ -f z) := fun _ _ h ↦ erratum1_f_inj (neg_inj.mp h)
  have hne : ∃ w : Fin 4, w ≠ v := ⟨v + 1, fun h ↦ by fin_cases v <;> cases h⟩
  rw [isSimplifiedSplitNode_iff, isSimplifiedMergeNode_iff,
    isSimplifiedMin_zero_iff K hconn hinj_neg hne, isSimplifiedJoinSaddle_zero_iff]
  fin_cases v
  · refine ⟨fun _ ↦ Or.inl rfl, fun _ ↦ Or.inl (isLocalMin_pathComplex_iff.mpr
      fun w hne h1 h2 ↦ ?_)⟩
    fin_cases w <;> simp at hne h1 h2 ⊢; dsimp [f]; norm_num
  · refine ⟨?_, fun h ↦ by rcases h with h | h | h <;> cases h⟩
    rintro (hmin | hjoin | hmax)
    · have hlt := isLocalMin_pathComplex_iff.mp hmin 0 (by decide) (by decide) (by decide)
      dsimp [f] at hlt; norm_num at hlt
    · refine False.elim (not_isJoinSaddle_pathComplex4 0 (fun u hne h1 h2 ↦ ?_) hjoin)
      fin_cases u <;> simp at hne h1 h2 ⊢; norm_num
    · have hle := hmax 2; dsimp at hle; norm_num at hle
  · exact ⟨fun _ ↦ Or.inr (Or.inl rfl),
      fun _ ↦ Or.inr (Or.inr fun w ↦ by fin_cases w <;> norm_num [f])⟩
  · refine ⟨fun _ ↦ Or.inr (Or.inr rfl), fun _ ↦ Or.inl (isLocalMin_pathComplex_iff.mpr
      fun w hne h1 h2 ↦ ?_)⟩
    fin_cases w <;> simp at hne h1 h2 ⊢; dsimp [f]; norm_num

/-- **Erratum 1 counterexample**: on the 4-vertex path complex `K = pathComplex 4` (`0 - 1 - 2 - 3`)
with simply connected realization and injective PL scalar field `f = ![2, 3/2, 0, 4]` at
persistence threshold `η = 0`, vertex `x = 1` is not a node of `T_0(f)` and belongs to merge-tree
edge `(a, b) = (2, 3)` and split-tree edge `(c, d) = (2, 0)` with
`f a = f c = 0 < f x = 3/2 < f d = 2 < f b = 4`. The printed formula
`max (f b) (min (f d) (f x)) = 4` (instead of `min (f b) (max (f d) (f x)) = 2`) admits the
reconstruction `f' = ![2, 3, 0, 4]`, which violates `f' x < f d` when `f x < f d` and alters
the split tree `M_0(-f')` and contour tree node set `simplifiedContourTreeNodes K f' 0`. -/
theorem erratum1_bound_transposition_counterexample :
    let K := pathComplex 4
    let f : Fin 4 → ℝ := ![2, (3 / 2 : ℝ), 0, 4]
    let f' : Fin 4 → ℝ := ![2, 3, 0, 4]
    SimplyConnectedSpace (Realization K) ∧
      Function.Injective f ∧ Function.Injective f' ∧
      ¬ IsSimplifiedContourTreeNode K f 0 1 ∧
      IsSimplifiedMergeEdge K f 0 2 3 ∧
      InSimplifiedMergeRegion K f 0 2 3 (vertex K 1) ∧
      IsSimplifiedSplitEdge K f 0 2 0 ∧ ¬ IsSimplifiedSplitEdge K f' 0 2 0 ∧
      InSimplifiedSplitRegion K f 0 2 0 (vertex K 1) ∧
      printedContourUpperBound f 3 0 1 = 4 ∧ correctedContourUpperBound f 3 0 1 = 2 ∧
      (∀ v : Fin 4, IsSimplifiedContourTreeNode K f 0 v → f' v = f v) ∧
      IsInBounds (printedContourLowerBound f 2 2) (printedContourUpperBound f 3 0) f f' 1 ∧
      (f 1 < f 0 ∧ f 0 < f' 1) ∧
      (IsSimplifiedSplitNode K f 0 0 ∧ ¬ IsSimplifiedSplitNode K f' 0 0) ∧
      (¬ IsSimplifiedSplitNode K f 0 1 ∧ IsSimplifiedSplitNode K f' 0 1) ∧
      simplifiedContourTreeNodes K f' 0 ≠ simplifiedContourTreeNodes K f 0 := by
  classical
  intro K f f'
  have hsc : SimplyConnectedSpace (Realization K) := simplyConnectedSpace_realization_pathComplex 3
  have hconn : IsConnectedComplex K := isConnectedComplex_of_simplyConnectedSpace K
  have hnot_node1 : ¬ IsSimplifiedContourTreeNode K f 0 1 := by
    rw [isSimplifiedContourTreeNode_iff, erratum1_mergeNode_iff, erratum1_splitNode_iff]; decide
  have hme23 : IsSimplifiedMergeEdge K f 0 2 3 := by
    refine ⟨(erratum1_mergeNode_iff 2).mpr (Or.inl rfl),
      (erratum1_mergeNode_iff 3).mpr (Or.inr rfl), ?_, by decide, fun c hc _ _ ↦ ?_⟩
    · rw [mergeTreeLe_iff_edgePath K erratum1_f_inj]
      exact ⟨by norm_num [f], EdgePathIn.single K (by norm_num [f]) (by norm_num [f])
        ((pair_mem_pathComplex_iff 2 3).mpr (by decide))⟩
    · exact (erratum1_mergeNode_iff c).mp hc
  have hreg_m1 : InSimplifiedMergeRegion K f 0 2 3 (vertex K 1) := by
    have hw3 : (2 : Fin 4) ∈ belowLinkVertices K f 3 :=
      (mem_belowLinkVertices_iff K).mpr
        ⟨mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩, by norm_num [f]⟩
    have hj12 : JoinedIn (strictSublevelSet K f (f 3)) (vertex K 1) (vertex K 2) :=
      joinedIn_strictSublevel_of_edgePath K (by norm_num [f])
        (EdgePathIn.single K (by norm_num [f]) (by norm_num [f])
          ((pair_mem_pathComplex_iff 1 2).mpr (by decide)))
    have hb_anc : (3 : Fin 4) ∈ mergeNodeAncestors K f 0 (vertex K 1) :=
      (mem_mergeNodeAncestors_iff K).mpr
        ⟨(erratum1_mergeNode_iff 3).mpr (Or.inr rfl),
          by rw [plExtension_vertex]; dsimp [f]; norm_num, 2, hw3, hj12⟩
    refine ⟨hme23, hb_anc, fun c hc ↦ ?_, Or.inl ⟨2, hw3, hj12, JoinedIn.refl (by simp [f])⟩⟩
    obtain ⟨hc_node, hlt, _⟩ := (mem_mergeNodeAncestors_iff K).mp hc
    rcases (erratum1_mergeNode_iff c).mp hc_node with rfl | rfl
    · simp only [plExtension_vertex] at hlt; dsimp [f] at hlt; norm_num at hlt
    · exact le_rfl
  have hse20 : IsSimplifiedSplitEdge K f 0 2 0 := by
    rw [isSimplifiedSplitEdge_iff]
    have hinj_neg : Function.Injective (fun z ↦ -f z) :=
      fun _ _ h ↦ erratum1_f_inj (neg_inj.mp h)
    refine ⟨(erratum1_splitNode_iff 0).mpr (Or.inl rfl),
      (erratum1_splitNode_iff 2).mpr (Or.inr (Or.inl rfl)), ?_, by decide, fun c hc h0c _ ↦ ?_⟩
    · rw [mergeTreeLe_iff_edgePath K hinj_neg]
      refine ⟨by norm_num [f], (EdgePathIn.single K (by norm_num [f]) (by norm_num [f])
        ((pair_mem_pathComplex_iff 0 1).mpr (by decide))).trans
        (EdgePathIn.single K (by norm_num [f]) (by norm_num [f])
          ((pair_mem_pathComplex_iff 1 2).mpr (by decide)))⟩
    · rcases (erratum1_splitNode_iff c).mp hc with rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
      · have hle := mergeTreeLe_le K h0c; dsimp [f] at hle; norm_num at hle
  have hreg_s1 : InSimplifiedSplitRegion K f 0 2 0 (vertex K 1) := by
    rw [inSimplifiedSplitRegion_def]
    have hw2 : (1 : Fin 4) ∈ belowLinkVertices K (fun z ↦ -f z) 2 :=
      (mem_belowLinkVertices_iff K).mpr
        ⟨mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩, by norm_num [f]⟩
    have hj01 : JoinedIn (strictSublevelSet K (fun z ↦ -f z) (-f 2)) (vertex K 0) (vertex K 1) :=
      joinedIn_strictSublevel_of_edgePath K (by norm_num [f])
        (EdgePathIn.single K (by norm_num [f]) (by norm_num [f])
          ((pair_mem_pathComplex_iff 0 1).mpr (by decide)))
    have hb_anc : (2 : Fin 4) ∈ mergeNodeAncestors K (fun z ↦ -f z) 0 (vertex K 1) :=
      (mem_mergeNodeAncestors_iff K).mpr
        ⟨(erratum1_splitNode_iff 2).mpr (Or.inr (Or.inl rfl)),
          by rw [plExtension_vertex]; dsimp [f]; norm_num, 1, hw2, JoinedIn.refl (by simp [f])⟩
    refine ⟨hse20, hb_anc, fun c hc ↦ ?_, Or.inl ⟨1, hw2, JoinedIn.refl (by simp [f]), hj01⟩⟩
    obtain ⟨hc_node, hlt, _⟩ := (mem_mergeNodeAncestors_iff K).mp hc
    rcases (erratum1_splitNode_iff c).mp hc_node with rfl | rfl | rfl
    · simp only [plExtension_vertex] at hlt; dsimp [f] at hlt; norm_num at hlt
    · exact le_rfl
    · simp only [plExtension_vertex] at hlt; dsimp [f] at hlt; norm_num at hlt
  have hin1 : IsInBounds (printedContourLowerBound f 2 2)
      (printedContourUpperBound f 3 0) f f' 1 :=
    Or.inl ⟨by simp only [printedContourLowerBound]; dsimp [f, f']; norm_num,
      by simp only [printedContourUpperBound]; dsimp [f, f']; norm_num⟩
  have hs0_f : IsSimplifiedSplitNode K f 0 0 := (erratum1_splitNode_iff 0).mpr (Or.inl rfl)
  have hs0_f' : ¬ IsSimplifiedSplitNode K f' 0 0 := by
    have hinj' : Function.Injective (fun z ↦ -f' z) := fun _ _ h ↦ erratum1_f'_inj (neg_inj.mp h)
    rw [isSimplifiedSplitNode_iff, isSimplifiedMergeNode_iff,
      isSimplifiedMin_zero_iff K hconn hinj' ⟨1, by decide⟩, isSimplifiedJoinSaddle_zero_iff]
    rintro (hmin | hjoin | hmax)
    · have hlt := isLocalMin_pathComplex_iff.mp hmin 1 (by decide) (by decide) (by decide)
      dsimp [f'] at hlt; norm_num at hlt
    · exact not_isJoinSaddle_pathComplex4 1 (fun u _ _ _ ↦ Or.inl (Fin.ext (by omega))) hjoin
    · have hle := hmax 2; dsimp [f'] at hle; norm_num at hle
  have hs1_f : ¬ IsSimplifiedSplitNode K f 0 1 := by rw [erratum1_splitNode_iff]; decide
  have hs1_f' : IsSimplifiedSplitNode K f' 0 1 := by
    have hinj' : Function.Injective (fun z ↦ -f' z) := fun _ _ h ↦ erratum1_f'_inj (neg_inj.mp h)
    rw [isSimplifiedSplitNode_iff, isSimplifiedMergeNode_iff,
      isSimplifiedMin_zero_iff K hconn hinj' ⟨2, by decide⟩]
    refine Or.inl (isLocalMin_pathComplex_iff.mpr fun w hne h1 h2 ↦ ?_)
    fin_cases w <;> simp at hne h1 h2 ⊢ <;> norm_num [f']
  have hnodes_ne : simplifiedContourTreeNodes K f' 0 ≠ simplifiedContourTreeNodes K f 0 := by
    intro heq
    have h1 : (1 : Fin 4) ∈ simplifiedContourTreeNodes K f' 0 :=
      (mem_simplifiedContourTreeNodes_iff K).mpr
        ((isSimplifiedContourTreeNode_iff K).mpr (Or.inr hs1_f'))
    rw [heq, mem_simplifiedContourTreeNodes_iff] at h1; exact hnot_node1 h1
  exact ⟨hsc, erratum1_f_inj, erratum1_f'_inj, hnot_node1, hme23, hreg_m1, hse20,
    fun h ↦ hs0_f' h.1, hreg_s1,
    by simp [printedContourUpperBound, f]; norm_num,
    by simp [correctedContourUpperBound, f]; norm_num,
    fun v hv ↦ by fin_cases v <;> first | rfl | exact absurd hv hnot_node1,
    hin1, by dsimp [f, f']; norm_num, ⟨hs0_f, hs0_f'⟩, ⟨hs1_f, hs1_f'⟩, hnodes_ne⟩

end Erratum1

section Erratum2

/-- **Erratum 2 counterexample**: on the 3-vertex path complex `K = pathComplex 3` (`0 - 1 - 2`)
with simply connected realization and injective PL field `f = ![0, 2, 1]` at `ε = 0`, `(0, 1)`
is an edge of `M_0(f)` containing `vertex K 0`, and `vertex K 0` is joined to `vertex K 2` in
the closed sublevel set `sublevelSet K f (f 1)` (via `0 → 1 → 2`, never exceeding `f 1 = 2`),
yet `vertex K 0` and `vertex K 2` are NOT joined in the strict sublevel set
`strictSublevelSet K f (f 1)`. -/
theorem erratum2_closed_vs_strict_sublevel_counterexample :
    let K := pathComplex 3
    let f : Fin 3 → ℝ := ![0, 2, 1]
    SimplyConnectedSpace (Realization K) ∧ Function.Injective f ∧
      IsSimplifiedMergeEdge K f 0 0 1 ∧ InSimplifiedMergeRegion K f 0 0 1 (vertex K 0) ∧
      JoinedIn (sublevelSet K f (f 1)) (vertex K 0) (vertex K 2) ∧
      ¬ JoinedIn (strictSublevelSet K f (f 1)) (vertex K 0) (vertex K 2) ∧
      connectedComponent (⟨vertex K 0, by simp [f]⟩ : strictSublevelSet K f (f 1)) ≠
        connectedComponent ⟨vertex K 2, by simp [f]⟩ := by
  intro K f
  have hinj : Function.Injective f :=
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
  have hsc : SimplyConnectedSpace (Realization K) := simplyConnectedSpace_realization_pathComplex 2
  have hconn : IsConnectedComplex K := isConnectedComplex_of_simplyConnectedSpace K
  have hnode0 : IsSimplifiedMergeNode K f 0 0 := by
    rw [isSimplifiedMergeNode_iff, isSimplifiedMin_zero_iff K hconn hinj ⟨1, by decide⟩]
    exact Or.inl (isLocalMin_pathComplex_iff.mpr fun w hne h1 h2 ↦ by
      fin_cases w <;> simp_all [f])
  have hnode1 : IsSimplifiedMergeNode K f 0 1 :=
    Or.inr (Or.inr fun w ↦ by fin_cases w <;> norm_num [f])
  have hedge : IsSimplifiedMergeEdge K f 0 0 1 := by
    refine ⟨hnode0, hnode1, ?_, by decide, fun c _ h0c _ ↦ ?_⟩
    · exact (mergeTreeLe_iff_edgePath K hinj 0 1).mpr ⟨by norm_num [f], EdgePathIn.single K
        (by norm_num [f]) (by norm_num [f]) ((pair_mem_pathComplex_iff 0 1).mpr (by decide))⟩
    · fin_cases c
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact False.elim (not_edgePathIn_pathComplex_of_barrier (u := 0) (z := 1) (v := 2)
          (by decide) (by decide) (by norm_num [f])
          ((mergeTreeLe_iff_edgePath K hinj 0 2).mp h0c).2)
  have hclosed : JoinedIn (sublevelSet K f (f 1)) (vertex K 0) (vertex K 2) :=
    joinedIn_sublevel_of_edgePath K (by norm_num [f])
      ((EdgePathIn.single K (by norm_num [f]) (by norm_num [f])
        ((pair_mem_pathComplex_iff 0 1).mpr (by decide))).trans
        (EdgePathIn.single K (by norm_num [f]) (by norm_num [f])
          ((pair_mem_pathComplex_iff 1 2).mpr (by decide))))
  have hstrict : ¬ JoinedIn (strictSublevelSet K f (f 1)) (vertex K 0) (vertex K 2) := fun hj ↦
    not_edgePathIn_pathComplex_of_barrier (u := 0) (z := 1) (v := 2)
      (by decide) (by decide) (by norm_num [f]) (edgePath_of_joinedIn_strictSublevel K hj)
  have hcc : connectedComponent (⟨vertex K 0, by simp [f]⟩ : strictSublevelSet K f (f 1)) ≠
      connectedComponent ⟨vertex K 2, by simp [f]⟩ := by
    rwa [Ne, connectedComponent_strictSublevel_iff_joinedIn K (by norm_num [f]) (by norm_num [f])]
  exact ⟨hsc, hinj, hedge, inSimplifiedMergeRegion_of_edge K hinj hedge, hclosed, hstrict, hcc⟩

end Erratum2

section Erratum3

private lemma erratum3b_f_inj : Function.Injective (![0, 2, 1, 3] : Fin 4 → ℝ) := by
  intro i j hij; fin_cases i <;> fin_cases j <;> simp at hij ⊢

/-- **Erratum 3(a) counterexample**: on the 2-vertex 1-simplex complex `K = pathComplex 2` (`0 - 1`)
with simply connected realization and injective field `f = ![0, 1]` at `ε = 0`, the global
maximum `globalMax f = 1` is a node of `M_0(f)` whose lower link `belowLinkVertices K f 1` has
cardinality `1` (`≠ 2`) and whose unique child in `M_0(f)` is `0`. -/
theorem erratum3a_root_one_child_counterexample :
    let K := pathComplex 2
    let f : Fin 2 → ℝ := ![0, 1]
    SimplyConnectedSpace (Realization K) ∧ Function.Injective f ∧ globalMax f = 1 ∧
      IsSimplifiedMergeNode K f 0 1 ∧
      (belowLinkVertices K f 1).card = 1 ∧ (belowLinkVertices K f 1).card ≠ 2 ∧
      IsSimplifiedMergeEdge K f 0 0 1 ∧
      (∀ a : Fin 2, IsSimplifiedMergeEdge K f 0 a 1 → a = 0) := by
  intro K f
  have hinj : Function.Injective f :=
    fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢
  have hsc : SimplyConnectedSpace (Realization K) := simplyConnectedSpace_realization_pathComplex 1
  have hconn : IsConnectedComplex K := isConnectedComplex_of_simplyConnectedSpace K
  have hmax : globalMax f = 1 :=
    (globalMax_eq_iff hinj 1).mpr fun w ↦ by fin_cases w <;> norm_num [f]
  have hnode1 : IsSimplifiedMergeNode K f 0 1 := hmax ▸ isSimplifiedMergeNode_globalMax K f 0
  have hbl : belowLinkVertices K f 1 = {0} := by
    ext w; rw [mem_belowLinkVertices_iff, mem_linkVertices_pathComplex_iff, Finset.mem_singleton]
    fin_cases w <;> simp [f]
  have hedge : IsSimplifiedMergeEdge K f 0 0 1 := by
    refine ⟨?_, hnode1, ?_, by decide, fun c _ _ _ ↦ by fin_cases c <;> simp⟩
    · rw [isSimplifiedMergeNode_iff, isSimplifiedMin_zero_iff K hconn hinj ⟨1, by decide⟩]
      exact Or.inl (isLocalMin_pathComplex_iff.mpr fun w hne h1 h2 ↦ by
        fin_cases w <;> simp_all [f])
    · exact (mergeTreeLe_iff_edgePath K hinj 0 1).mpr ⟨by norm_num [f], EdgePathIn.single K
        (by norm_num [f]) (by norm_num [f]) ((pair_mem_pathComplex_iff 0 1).mpr (by decide))⟩
  exact ⟨hsc, hinj, hmax, hnode1, by rw [hbl, Finset.card_singleton],
    by rw [hbl, Finset.card_singleton]; decide, hedge,
    fun a ha ↦ by fin_cases a <;> first | rfl | exact absurd rfl ha.2.2.2.1⟩

/-- **Erratum 3(b) counterexample**: on the 4-vertex path complex `K = pathComplex 4`
(`0 - 1 - 2 - 3`) with simply connected realization and injective field `f = ![0, 2, 1, 3]` at
`ε = 0`, adjacent vertices `x = 2` and `y = 3 = globalMax f` (`f 2 < f 3`) have `x = 2` in
merge-tree edge `(2, 1)` and `(1, 3)` as the unique edge of `M_0(f)` incident to `y = 3`, so
assigning `y = 3` to `(1, 3)` yields `f y = f 3` (violating strict `f y < f d`) and `vertex K 3`
belongs to no strict-sublevel segmentation region `InSimplifiedMergeRegion K f 0 c d`. -/
theorem erratum3b_globalMax_strict_bound_counterexample :
    let K := pathComplex 4
    let f : Fin 4 → ℝ := ![0, 2, 1, 3]
    SimplyConnectedSpace (Realization K) ∧ Function.Injective f ∧ globalMax f = 3 ∧
      (({2, 3} : Finset (Fin 4)) ∈ K ∧ f 2 < f 3) ∧
      InSimplifiedMergeRegion K f 0 2 1 (vertex K 2) ∧ IsSimplifiedMergeEdge K f 0 1 3 ∧
      (∀ c : Fin 4, IsSimplifiedMergeEdge K f 0 c 3 → c = 1) ∧ ¬ (f 3 < f 3) ∧
      (∀ c d : Fin 4, ¬ InSimplifiedMergeRegion K f 0 c d (vertex K 3)) := by
  intro K f
  have hsc : SimplyConnectedSpace (Realization K) := simplyConnectedSpace_realization_pathComplex 3
  have hconn : IsConnectedComplex K := isConnectedComplex_of_simplyConnectedSpace K
  have hmax : globalMax f = 3 :=
    (globalMax_eq_iff erratum3b_f_inj 3).mpr fun w ↦ by fin_cases w <;> norm_num [f]
  have hnode0 : IsSimplifiedMergeNode K f 0 0 := by
    rw [isSimplifiedMergeNode_iff, isSimplifiedMin_zero_iff K hconn erratum3b_f_inj ⟨1, by decide⟩]
    exact Or.inl (isLocalMin_pathComplex_iff.mpr fun w hne h1 h2 ↦ by
      fin_cases w <;> simp_all [f])
  have hnode1 : IsSimplifiedMergeNode K f 0 1 := by
    rw [isSimplifiedMergeNode_iff, isSimplifiedJoinSaddle_zero_iff]
    refine Or.inr (Or.inl ⟨0, (mem_belowLinkVertices_iff K).mpr
      ⟨mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩, by norm_num [f]⟩,
      2, (mem_belowLinkVertices_iff K).mpr
      ⟨mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩, by norm_num [f]⟩,
      not_edgePathIn_pathComplex_of_barrier (u := 0) (z := 1) (v := 2)
        (by decide) (by decide) (by norm_num [f])⟩)
  have hnode2 : IsSimplifiedMergeNode K f 0 2 := by
    rw [isSimplifiedMergeNode_iff, isSimplifiedMin_zero_iff K hconn erratum3b_f_inj ⟨3, by decide⟩]
    exact Or.inl (isLocalMin_pathComplex_iff.mpr fun w hne h1 h2 ↦ by
      fin_cases w <;> simp_all [f])
  have hnode3 : IsSimplifiedMergeNode K f 0 3 := hmax ▸ isSimplifiedMergeNode_globalMax K f 0
  have hm01 : MergeTreeLe K f 0 1 := (mergeTreeLe_iff_edgePath K erratum3b_f_inj 0 1).mpr
    ⟨by norm_num [f], EdgePathIn.single K (by norm_num [f]) (by norm_num [f])
      ((pair_mem_pathComplex_iff 0 1).mpr (by decide))⟩
  have hm21 : MergeTreeLe K f 2 1 := (mergeTreeLe_iff_edgePath K erratum3b_f_inj 2 1).mpr
    ⟨by norm_num [f], EdgePathIn.single K (by norm_num [f]) (by norm_num [f])
      ((pair_mem_pathComplex_iff 2 1).mpr (by decide))⟩
  have hm13 : MergeTreeLe K f 1 3 := (mergeTreeLe_iff_edgePath K erratum3b_f_inj 1 3).mpr
    ⟨by norm_num [f], (EdgePathIn.single K (by norm_num [f]) (by norm_num [f])
      ((pair_mem_pathComplex_iff 1 2).mpr (by decide))).trans
      (EdgePathIn.single K (by norm_num [f]) (by norm_num [f])
        ((pair_mem_pathComplex_iff 2 3).mpr (by decide)))⟩
  have hedge21 : IsSimplifiedMergeEdge K f 0 2 1 := by
    refine ⟨hnode2, hnode1, hm21, by decide, fun c _ h2c hc1 ↦ ?_⟩
    fin_cases c <;> first | exact Or.inl rfl | exact Or.inr rfl |
      (have h := mergeTreeLe_le K h2c; dsimp [f] at h; linarith) |
      (have h := mergeTreeLe_le K hc1; dsimp [f] at h; linarith)
  have hedge13 : IsSimplifiedMergeEdge K f 0 1 3 := by
    refine ⟨hnode1, hnode3, hm13, by decide, fun c _ h1c _ ↦ ?_⟩
    fin_cases c <;> first | exact Or.inl rfl | exact Or.inr rfl |
      (have h := mergeTreeLe_le K h1c; dsimp [f] at h; linarith)
  have huniq_c : ∀ c : Fin 4, IsSimplifiedMergeEdge K f 0 c 3 → c = 1 := fun c hc ↦ by
    fin_cases c
    · rcases hc.2.2.2.2 1 hnode1 hm01 hm13 with h | h <;> cases h
    · rfl
    · rcases hc.2.2.2.2 1 hnode1 hm21 hm13 with h | h <;> cases h
    · exact absurd rfl hc.2.2.2.1
  exact ⟨hsc, erratum3b_f_inj, hmax,
    ⟨(pair_mem_pathComplex_iff 2 3).mpr (by decide), by norm_num [f]⟩,
    inSimplifiedMergeRegion_of_edge K erratum3b_f_inj hedge21, hedge13, huniq_c, lt_irrefl _,
    fun c d hreg ↦ by
      have hlt := InSimplifiedMergeRegion.lt_upper K hreg
      rw [plExtension_vertex] at hlt; fin_cases d <;> norm_num [f] at hlt⟩

/-- **Erratum 3(c) counterexample**: on the 5-vertex path complex `K = pathComplex 5`
(`0 - 1 - 2 - 3 - 4`) with simply connected realization and injective field
`f = ![5, 0, 3, -10, 10]` at `η = 1`, `1` is a local minimum with persistence `3 > 1` and `2` is a
join saddle with branch persistences `3 > 1` and `13 > 1`, so `(1, 2)` and `(2, 4)` are distinct
edges of `M_1(f)`. Adjacent vertices `x = 1` (`InSimplifiedMergeRegion K f 1 1 2`) and `y = 2`
(`InSimplifiedMergeRegion K f 1 2 4`) satisfy `f 1 < f 2` yet `f c = f 2 = f y`, showing that
Lemma 7's inequality `f c ≤ f y` is non-strict at `y = c`. -/
theorem erratum3c_lower_endpoint_equality_counterexample :
    let K := pathComplex 5
    let f : Fin 5 → ℝ := ![5, 0, 3, -10, 10]
    SimplyConnectedSpace (Realization K) ∧ Function.Injective f ∧
      (({1, 2} : Finset (Fin 5)) ∈ K ∧ f 1 < f 2) ∧
      InSimplifiedMergeRegion K f 1 1 2 (vertex K 1) ∧
      InSimplifiedMergeRegion K f 1 2 4 (vertex K 2) ∧
      ((1 : Fin 5), (2 : Fin 5)) ≠ (2, 4) ∧ ¬ (f 2 < f 2) := by
  intro K f
  have hinj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;> norm_num at hij
  have hsc : SimplyConnectedSpace (Realization K) := simplyConnectedSpace_realization_pathComplex 4
  have hconn : IsConnectedComplex K := isConnectedComplex_of_simplyConnectedSpace K
  have hmin1 : IsLocalMin K f 1 := isLocalMin_pathComplex_iff.mpr fun w hne h1 h2 ↦ by
    fin_cases w <;> simp at hne h1 h2 ⊢ <;> norm_num [f]
  have hmin3 : IsLocalMin K f 3 := isLocalMin_pathComplex_iff.mpr fun w hne h1 h2 ↦ by
    fin_cases w <;> simp at hne h1 h2 ⊢ <;> norm_num [f]
  have hdeath1 : 1 < minPersistence K f 1 := by
    rw [minPersistence_def]
    have hgt : f 1 < f (elderDeath K f 1) :=
      elderDeath_gt_of_ne K hconn hinj hmin1 ⟨2, by decide⟩
    have h2_mem : (2 : Fin 5) ∈ deathCandidates K f 1 := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ 2, by norm_num [f], fun heq ↦ ?_⟩
      have hpath13 : EdgePathIn K (fun u ↦ f u ≤ f 2) 1 3 :=
        (EdgePathIn.single K (by norm_num [f]) (by norm_num [f])
          ((pair_mem_pathComplex_iff 1 2).mpr (by decide))).trans
          (EdgePathIn.single K (by norm_num [f]) (by norm_num [f])
            ((pair_mem_pathComplex_iff 2 3).mpr (by decide)))
      have hle := closedCompMin_le K f 2 1 ((mem_closedSublevelComp_iff K).mpr hpath13)
      rw [heq] at hle
      norm_num [f] at hle
    have hcand : (deathCandidates K f 1).Nonempty := ⟨2, h2_mem⟩
    have hle2 : f (elderDeath K f 1) ≤ f 2 :=
      (elderDeath_spec_of_nonempty K hcand).2 2 h2_mem
    have hcases : elderDeath K f 1 = 0 ∨ elderDeath K f 1 = 1 ∨ elderDeath K f 1 = 2 ∨
        elderDeath K f 1 = 3 ∨ elderDeath K f 1 = 4 := by
      omega
    rcases hcases with h | h | h | h | h
    · rw [h]; norm_num [f]
    · rw [h] at hgt; norm_num [f] at hgt
    · rw [h]; norm_num [f]
    · rw [h] at hgt; norm_num [f] at hgt
    · rw [h] at hle2; norm_num [f] at hle2
  have hnode1 : IsSimplifiedMergeNode K f 1 1 := Or.inl ⟨hmin1, hdeath1⟩
  have hnode3 : IsSimplifiedMergeNode K f 1 3 := by
    refine Or.inl ⟨hmin3, ?_⟩
    have hmin_eq : globalMin f = 3 :=
      (globalMin_eq_iff hinj 3).mpr fun w ↦ by fin_cases w <;> norm_num [f]
    have hmax_eq : globalMax f = 4 :=
      (globalMax_eq_iff hinj 4).mpr fun w ↦ by fin_cases w <;> norm_num [f]
    rw [minPersistence_def, ← hmin_eq, elderDeath_globalMin K hinj, hmax_eq, hmin_eq]
    norm_num [f]
  have hw1 : (1 : Fin 5) ∈ belowLinkVertices K f 2 :=
    (mem_belowLinkVertices_iff K).mpr
      ⟨mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩, by norm_num [f]⟩
  have hw3 : (3 : Fin 5) ∈ belowLinkVertices K f 2 :=
    (mem_belowLinkVertices_iff K).mpr
      ⟨mem_linkVertices_pathComplex_iff.mpr ⟨by decide, by decide⟩, by norm_num [f]⟩
  have hcomp1 : compMin K f 2 1 = 1 := by
    rw [compMin_eq_iff K hinj]
    refine ⟨self_mem_sublevelComp K f 2 1, fun z hz ↦ ?_⟩
    rw [mem_sublevelComp_iff] at hz
    have hz2 : (z : ℕ) < 2 := by
      induction hz with
      | refl => decide
      | @tail a b _ hab ih =>
        have hba : (b : ℕ) ≤ a + 1 := ((pair_mem_pathComplex_iff a b).mp hab.2.2).2
        have hb2 : b ≠ 2 := fun h ↦ absurd (h ▸ hab.2.1) (lt_irrefl _)
        omega
    fin_cases z <;> simp at hz2 ⊢; norm_num [f]
  have hcomp3 : compMin K f 2 3 = 3 := by
    rw [compMin_eq_iff K hinj]
    refine ⟨self_mem_sublevelComp K f 2 3, fun z hz ↦ ?_⟩
    fin_cases z <;> norm_num [f]
  have hnode2 : IsSimplifiedMergeNode K f 1 2 := by
    refine Or.inr (Or.inl ⟨1, hw1, 3, hw3,
      not_edgePathIn_pathComplex_of_barrier (u := 1) (z := 2) (v := 3)
        (by decide) (by decide) (lt_irrefl _), ?_, ?_⟩)
    · rw [hcomp1]; norm_num [f]
    · rw [hcomp3]; norm_num [f]
  have hnode4 : IsSimplifiedMergeNode K f 1 4 :=
    Or.inr (Or.inr fun w ↦ by fin_cases w <;> norm_num [f])
  have hm12 : MergeTreeLe K f 1 2 := (mergeTreeLe_iff_edgePath K hinj 1 2).mpr
    ⟨by norm_num [f], EdgePathIn.single K (by norm_num [f]) (by norm_num [f])
      ((pair_mem_pathComplex_iff 1 2).mpr (by decide))⟩
  have hm24 : MergeTreeLe K f 2 4 := (mergeTreeLe_iff_edgePath K hinj 2 4).mpr
    ⟨by norm_num [f], (EdgePathIn.single K (by norm_num [f]) (by norm_num [f])
      ((pair_mem_pathComplex_iff 2 3).mpr (by decide))).trans
      (EdgePathIn.single K (by norm_num [f]) (by norm_num [f])
        ((pair_mem_pathComplex_iff 3 4).mpr (by decide)))⟩
  have hedge12 : IsSimplifiedMergeEdge K f 1 1 2 := by
    refine ⟨hnode1, hnode2, hm12, by decide, fun c _ h1c hc2 ↦ ?_⟩
    fin_cases c <;> first | exact Or.inl rfl | exact Or.inr rfl |
      (have h := mergeTreeLe_le K h1c; dsimp [f] at h; linarith) |
      (have h := mergeTreeLe_le K hc2; dsimp [f] at h; linarith)
  have hedge24 : IsSimplifiedMergeEdge K f 1 2 4 := by
    refine ⟨hnode2, hnode4, hm24, by decide, fun c hc h2c _ ↦ ?_⟩
    fin_cases c
    · exfalso
      rcases hc with hmin | hsad | hmax
      · have hlt := isLocalMin_pathComplex_iff.mp hmin.1 1 (by decide) (by decide) (by decide)
        norm_num [f] at hlt
      · obtain ⟨w₁, hw₁, w₂, hw₂, hnot, _⟩ := hsad
        rw [mem_belowLinkVertices_iff, mem_linkVertices_pathComplex_iff] at hw₁ hw₂
        have hw1_eq : w₁ = 1 := by fin_cases w₁ <;> simp at hw₁ ⊢
        have hw2_eq : w₂ = 1 := by fin_cases w₂ <;> simp at hw₂ ⊢
        subst hw1_eq hw2_eq
        exact hnot (EdgePathIn.refl K _ 1)
      · have hle := hmax 4
        norm_num [f] at hle
    · have h := mergeTreeLe_le K h2c; dsimp [f] at h; linarith
    · exact Or.inl rfl
    · have h := mergeTreeLe_le K h2c; dsimp [f] at h; linarith
    · exact Or.inr rfl
  exact ⟨hsc, hinj, ⟨(pair_mem_pathComplex_iff 1 2).mpr (by decide), by norm_num [f]⟩,
    inSimplifiedMergeRegion_of_edge K hinj hedge12,
    inSimplifiedMergeRegion_of_edge K hinj hedge24, by decide, lt_irrefl _⟩

end Erratum3

end Papers.arxiv_2610_12371
