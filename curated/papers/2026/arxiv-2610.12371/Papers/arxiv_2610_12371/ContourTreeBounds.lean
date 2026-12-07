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

public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Topology.Connected.PathConnected
public import Papers.arxiv_2610_12371.ContourTree
public import Papers.arxiv_2610_12371.Quantization

import Mathlib.Topology.Connected.LocallyPathConnected
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Contour Tree Pointwise Bounds and Supporting Sublevel/Isocontour Lemmas

Formalizes the corrected pointwise upper and lower bounds (`contourTreeLowerBound`,
`contourTreeUpperBound`), their error-clamped variants (`clampedContourTreeLowerBound`,
`clampedContourTreeUpperBound`), the `η`-boundedness predicate (`IsEpsBounded`, Definition 4),
duality under negation, admissibility from `IsInBounds`, and the supporting contour/sublevel lemmas
and corollary (Lemmas 5–10 and Corollary 1) for contour tree preservation from Section 3.2 and
Appendix A.4.2 of Gorski, Liang, Guo, and Wang (`arXiv:2610.12371v1`).

## Main declarations

- `Papers.arxiv_2610_12371.contourTreeLowerBound`,
  `Papers.arxiv_2610_12371.contourTreeUpperBound`,
  `Papers.arxiv_2610_12371.clampedContourTreeLowerBound`,
  `Papers.arxiv_2610_12371.clampedContourTreeUpperBound`: corrected contour tree pointwise
  bounds and error-clamped bounds.
- `Papers.arxiv_2610_12371.IsEpsBounded`, `Papers.arxiv_2610_12371.isEpsBounded_neg`,
  `Papers.arxiv_2610_12371.isEpsBounded_of_isInBounds`: Definition 4 `η`-boundedness, negation
  duality, and derivation from `IsInBounds` under clamped bounds.
- `Papers.arxiv_2610_12371.inSimplifiedMergeRegion_sublevel_joinedIn` (Lemma 5): sublevel path
  reachability from a simplified merge-tree segmentation region.
- `Papers.arxiv_2610_12371.inSimplifiedMergeRegion_of_disjoint_isocontours`,
  `Papers.arxiv_2610_12371.inSimplifiedSplitRegion_of_disjoint_isocontours` (Lemma 6) and
  `Papers.arxiv_2610_12371.frontier_inSimplifiedMergeRegion_subset`,
  `Papers.arxiv_2610_12371.frontier_inSimplifiedSplitRegion_subset` (Corollary 1):
  invariance of merge-tree and split-tree regions along paths avoiding endpoint isocontours, and
  boundary containment in endpoint isocontours.
- `Papers.arxiv_2610_12371.adjacent_increasing_region`,
  `Papers.arxiv_2610_12371.adjacent_increasing_region_strict` (Lemma 7): monotonicity along an
  increasing edge crossing between distinct simplified merge-tree regions.
- `Papers.arxiv_2610_12371.contours_preserved_at_saddle` (Lemma 8): preservation of saddle-level
  isocontour intersections across region-crossing edges.
- `Papers.arxiv_2610_12371.sublevel_descendant_preserved`,
  `Papers.arxiv_2610_12371.mergeTreeLe_preserved_of_isEpsBounded`,
  `Papers.arxiv_2610_12371.superlevel_descendant_preserved`,
  `Papers.arxiv_2610_12371.splitTreeLe_preserved_of_isEpsBounded` (Lemma 9): preservation of
  sublevel/superlevel descendant paths and merge/split tree ancestor relations.
- `Papers.arxiv_2610_12371.sublevel_components_separated`,
  `Papers.arxiv_2610_12371.superlevel_components_separated` (Lemma 10): separation of distinct
  sublevel and superlevel connected components at simplified merge/split nodes.

## Formalization Notes

- **Section 3.2 (`sec-feature-preservation.tex`, line 38)**: The main-text display swaps `min`
  and `max` in the off-node formulas; the intended formulas matching Definition 4 in Appendix A.4.2
  (`appendix-proofs.tex`, lines 316–328) are
  `L(x) = max (f c) (min (f a) (f x))` and `U(x) = min (f b) (max (f d) (f x))`.
- **Appendix A.4.2, Lemma 7 (`appendix-proofs.tex`, line 288)**: Claims strict inequality
  `f c < f y` whenever `({x, y} : Finset V) ∈ K` with `f x < f y` crosses from
  `InSimplifiedMergeRegion K f η a b` to `InSimplifiedMergeRegion K f η c d`. Because the lower
  endpoint `c` of `(c, d)` belongs to `InSimplifiedMergeRegion K f η c d`, setting `y = c` yields
  `f c = f y`. The sharp unconditional inequality is `f c ≤ f y` (`adjacent_increasing_region`),
  with `f c < f y` holding whenever `y ≠ c` (`adjacent_increasing_region_strict`). Lemma 8
  (`contours_preserved_at_saddle`) holds unconditionally because `f' y = f y = f c` at `y = c`.
- **Appendix A.4.2, Lemmas 9–10 (`appendix-proofs.tex`, lines 349–371)**: Explicitly carry the
  paper's hypotheses that `x` descends from `s` in `M(f)` (`MergeTreeLe K f x s`), as required
  because vertices in pruned branches above `f s` need not remain below `f' s`.
-/

@[expose] public section

open AbstractSimplicialComplex Set

namespace Papers.arxiv_2610_12371

section ContourTreeBoundsDef

variable {V : Type*} (K : AbstractSimplicialComplex V) [DecidableEq V] [Fintype V] [Nonempty V]

/-- Corrected contour tree pointwise lower bound `L(x)` for preserving `T_η(f)`: equals `f x` at
nodes of `T_η(f)`, and `max (f c) (min (f a) (f x))` otherwise, where `(a, b)` is the
simplified merge-tree edge and `(c, d)` is the simplified split-tree edge containing `x`. -/
noncomputable def contourTreeLowerBound (f : V → ℝ) (η : ℝ) (x : V) : ℝ := by
  classical
  exact if IsSimplifiedContourTreeNode K f η x then
    f x
  else
    let e := simplifiedMergeEdge K f η (vertex K x)
    let s := simplifiedSplitEdge K f η (vertex K x)
    max (f s.1) (min (f e.1) (f x))

/-- Corrected contour tree pointwise upper bound `U(x)` for preserving `T_η(f)`: equals `f x` at
nodes of `T_η(f)`, and `min (f b) (max (f d) (f x))` otherwise, where `(a, b)` is the
simplified merge-tree edge and `(c, d)` is the simplified split-tree edge containing `x`. -/
noncomputable def contourTreeUpperBound (f : V → ℝ) (η : ℝ) (x : V) : ℝ := by
  classical
  exact if IsSimplifiedContourTreeNode K f η x then
    f x
  else
    let e := simplifiedMergeEdge K f η (vertex K x)
    let s := simplifiedSplitEdge K f η (vertex K x)
    min (f e.2) (max (f s.2) (f x))

/-- Definitional equation for `contourTreeLowerBound`. -/
theorem contourTreeLowerBound_def (f : V → ℝ) (η : ℝ) (x : V) :
    contourTreeLowerBound K f η x =
      by
        classical
        exact if IsSimplifiedContourTreeNode K f η x then f x
          else max (f (simplifiedSplitEdge K f η (vertex K x)).1)
            (min (f (simplifiedMergeEdge K f η (vertex K x)).1) (f x)) :=
  rfl

/-- Definitional equation for `contourTreeUpperBound`. -/
theorem contourTreeUpperBound_def (f : V → ℝ) (η : ℝ) (x : V) :
    contourTreeUpperBound K f η x =
      by
        classical
        exact if IsSimplifiedContourTreeNode K f η x then f x
          else min (f (simplifiedMergeEdge K f η (vertex K x)).2)
            (max (f (simplifiedSplitEdge K f η (vertex K x)).2) (f x)) :=
  rfl

/-- At every node `x` of `T_η(f)`, `contourTreeLowerBound K f η x = f x`. -/
theorem contourTreeLowerBound_of_node {f : V → ℝ} {η : ℝ} {x : V}
    (hx : IsSimplifiedContourTreeNode K f η x) :
    contourTreeLowerBound K f η x = f x := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- At every node `x` of `T_η(f)`, `contourTreeUpperBound K f η x = f x`. -/
theorem contourTreeUpperBound_of_node {f : V → ℝ} {η : ℝ} {x : V}
    (hx : IsSimplifiedContourTreeNode K f η x) :
    contourTreeUpperBound K f η x = f x := by
  classical
  exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Outside nodes of `T_η(f)`, `contourTreeLowerBound` equals `max (f c) (min (f a) (f x))`. -/
theorem contourTreeLowerBound_of_not_node {f : V → ℝ} {η : ℝ} {x : V}
    (hx : ¬ IsSimplifiedContourTreeNode K f η x) :
    contourTreeLowerBound K f η x =
      max (f (simplifiedSplitEdge K f η (vertex K x)).1)
        (min (f (simplifiedMergeEdge K f η (vertex K x)).1) (f x)) := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- Outside nodes of `T_η(f)`, `contourTreeUpperBound` equals `min (f b) (max (f d) (f x))`. -/
theorem contourTreeUpperBound_of_not_node {f : V → ℝ} {η : ℝ} {x : V}
    (hx : ¬ IsSimplifiedContourTreeNode K f η x) :
    contourTreeUpperBound K f η x =
      min (f (simplifiedMergeEdge K f η (vertex K x)).2)
        (max (f (simplifiedSplitEdge K f η (vertex K x)).2) (f x)) := by
  classical
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- Global-error-clamped contour tree pointwise lower bound `max (f x - ξ) (L x)`. -/
noncomputable def clampedContourTreeLowerBound (f : V → ℝ) (ξ η : ℝ) (x : V) : ℝ :=
  max (f x - ξ) (contourTreeLowerBound K f η x)

/-- Global-error-clamped contour tree pointwise upper bound `min (f x + ξ) (U x)`. -/
noncomputable def clampedContourTreeUpperBound (f : V → ℝ) (ξ η : ℝ) (x : V) : ℝ :=
  min (f x + ξ) (contourTreeUpperBound K f η x)

/-- Definitional equation for `clampedContourTreeLowerBound`. -/
theorem clampedContourTreeLowerBound_def (f : V → ℝ) (ξ η : ℝ) (x : V) :
    clampedContourTreeLowerBound K f ξ η x = max (f x - ξ) (contourTreeLowerBound K f η x) :=
  rfl

/-- Definitional equation for `clampedContourTreeUpperBound`. -/
theorem clampedContourTreeUpperBound_def (f : V → ℝ) (ξ η : ℝ) (x : V) :
    clampedContourTreeUpperBound K f ξ η x = min (f x + ξ) (contourTreeUpperBound K f η x) :=
  rfl

/-- A scalar field `f'` is `η`-bounded relative to `f` (`IsEpsBounded`) if every node of `T_η(f)`
is preserved exactly and every non-node `x` on merge-tree edge `(a, b)` and split-tree edge
`(c, d)` satisfies `f c < f' x < f b` together with the one-sided bounds relative to `f a` and
`f d`. -/
def IsEpsBounded (f : V → ℝ) (η : ℝ) (f' : V → ℝ) : Prop :=
  ∀ x : V,
    (IsSimplifiedContourTreeNode K f η x → f' x = f x) ∧
    (¬ IsSimplifiedContourTreeNode K f η x →
      let e := simplifiedMergeEdge K f η (vertex K x)
      let s := simplifiedSplitEdge K f η (vertex K x)
      f s.1 < f' x ∧ f' x < f e.2 ∧
        (f e.1 < f x → f e.1 < f' x) ∧ (f x ≤ f e.1 → f x ≤ f' x) ∧
        (f x < f s.2 → f' x < f s.2) ∧ (f s.2 ≤ f x → f' x ≤ f x))

/-- Definitional equation for `IsEpsBounded`. -/
theorem isEpsBounded_def (f : V → ℝ) (η : ℝ) (f' : V → ℝ) :
    IsEpsBounded K f η f' ↔
      ∀ x : V,
        (IsSimplifiedContourTreeNode K f η x → f' x = f x) ∧
        (¬ IsSimplifiedContourTreeNode K f η x →
          let e := simplifiedMergeEdge K f η (vertex K x)
          let s := simplifiedSplitEdge K f η (vertex K x)
          f s.1 < f' x ∧ f' x < f e.2 ∧
            (f e.1 < f x → f e.1 < f' x) ∧ (f x ≤ f e.1 → f x ≤ f' x) ∧
            (f x < f s.2 → f' x < f s.2) ∧ (f s.2 ≤ f x → f' x ≤ f x)) :=
  Iff.rfl

/-- Characterization of `IsEpsBounded`. -/
@[simp, grind =]
theorem isEpsBounded_iff {f : V → ℝ} {η : ℝ} {f' : V → ℝ} :
    IsEpsBounded K f η f' ↔
      ∀ x : V,
        (IsSimplifiedContourTreeNode K f η x → f' x = f x) ∧
        (¬ IsSimplifiedContourTreeNode K f η x →
          let e := simplifiedMergeEdge K f η (vertex K x)
          let s := simplifiedSplitEdge K f η (vertex K x)
          f s.1 < f' x ∧ f' x < f e.2 ∧
            (f e.1 < f x → f e.1 < f' x) ∧ (f x ≤ f e.1 → f x ≤ f' x) ∧
            (f x < f s.2 → f' x < f s.2) ∧ (f s.2 ≤ f x → f' x ≤ f x)) :=
  Iff.rfl

/-- Negating `f` preserves the node set of the `η`-simplified contour tree `T_η(f)`. -/
theorem isSimplifiedContourTreeNode_neg_iff (f : V → ℝ) (η : ℝ) (x : V) :
    IsSimplifiedContourTreeNode K (fun z ↦ -f z) η x ↔ IsSimplifiedContourTreeNode K f η x := by
  have hneg : (fun z ↦ -(-f z)) = f := funext fun z ↦ neg_neg (f z)
  rw [isSimplifiedContourTreeNode_iff, isSimplifiedContourTreeNode_iff,
    isSimplifiedSplitNode_iff, isSimplifiedSplitNode_iff, hneg, or_comm]

/-- Duality of `IsEpsBounded` under negation: if `f'` is `η`-bounded relative to `f`, then `-f'`
is `η`-bounded relative to `-f`. -/
theorem isEpsBounded_neg {f f' : V → ℝ} {η : ℝ} (hbnd : IsEpsBounded K f η f') :
    IsEpsBounded K (fun z ↦ -f z) η (fun z ↦ -f' z) := by
  intro x
  have hneg : (fun z ↦ -(-f z)) = f := funext fun z ↦ neg_neg (f z)
  obtain ⟨hnode, hnon⟩ := hbnd x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [isSimplifiedContourTreeNode_neg_iff] at hx
    exact neg_inj.mpr (hnode hx)
  · rw [isSimplifiedContourTreeNode_neg_iff] at hx
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hnon hx
    have hme : simplifiedMergeEdge K (fun z ↦ -f z) η (vertex K x) =
        ((simplifiedSplitEdge K f η (vertex K x)).2,
         (simplifiedSplitEdge K f η (vertex K x)).1) :=
      Prod.ext rfl rfl
    have hse : simplifiedSplitEdge K (fun z ↦ -f z) η (vertex K x) =
        ((simplifiedMergeEdge K f η (vertex K x)).2,
         (simplifiedMergeEdge K f η (vertex K x)).1) := by
      change ((simplifiedMergeEdge K (fun z ↦ -(-f z)) η (vertex K x)).2,
        (simplifiedMergeEdge K (fun z ↦ -(-f z)) η (vertex K x)).1) = _
      rw [hneg]
    dsimp only
    rw [hme, hse]
    dsimp only
    exact ⟨by linarith, by linarith,
      fun h ↦ by have := h5 (by linarith); linarith,
      fun h ↦ by have := h6 (by linarith); linarith,
      fun h ↦ by have := h3 (by linarith); linarith,
      fun h ↦ by have := h4 (by linarith); linarith⟩

/-- For `x ≠ globalMin f` on a connected complex with `η < f (globalMax f) - f (globalMin f)`,
`simplifiedSplitEdge K f η (vertex K x)` witnesses `InSimplifiedSplitRegion`. -/
theorem inSimplifiedSplitRegion_simplifiedSplitEdge_vertex (hconn : IsConnectedComplex K)
    {f : V → ℝ} (hinj : Function.Injective f) {η : ℝ}
    (hη : η < f (globalMax f) - f (globalMin f)) {x : V} (hx : x ≠ globalMin f) :
    InSimplifiedSplitRegion K f η (simplifiedSplitEdge K f η (vertex K x)).1
      (simplifiedSplitEdge K f η (vertex K x)).2 (vertex K x) := by
  have hlt : plExtension K (fun z ↦ -f z) (vertex K x) < (-f) (globalMax fun z ↦ -f z) := by
    rw [plExtension_vertex]
    have hle : -f (globalMin f) ≤ -f (globalMax fun z ↦ -f z) :=
      isGlobalMax_globalMax (fun z ↦ -f z) (globalMin f)
    have hlt_min : f (globalMin f) < f x :=
      lt_of_le_of_ne (isGlobalMin_globalMin f x) fun h ↦ hx (hinj h.symm)
    change -f x < -f (globalMax fun z ↦ -f z)
    linarith
  have hη_neg : η < (-f) (globalMax fun z ↦ -f z) - (-f) (globalMin fun z ↦ -f z) := by
    have h1 : -f (globalMin f) ≤ -f (globalMax fun z ↦ -f z) :=
      isGlobalMax_globalMax (fun z ↦ -f z) (globalMin f)
    have h2 : -f (globalMin fun z ↦ -f z) ≤ -f (globalMax f) :=
      isGlobalMin_globalMin (fun z ↦ -f z) (globalMax f)
    change η < -f (globalMax fun z ↦ -f z) - -f (globalMin fun z ↦ -f z)
    linarith
  exact inSimplifiedMergeRegion_simplifiedMergeEdge K hconn
    (fun _ _ h ↦ hinj (neg_inj.mp h)) hη_neg hlt

/-- On a connected complex with vertex-injective `f` and `η < f (globalMax f) - f (globalMin f)`,
pointwise admissibility in the clamped contour tree bounds implies `IsEpsBounded K f η f'` and
the global error bound `|f' x - f x| ≤ ξ`. -/
theorem isEpsBounded_of_isInBounds (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {ξ η : ℝ} (hξ : 0 ≤ ξ)
    (hη : η < f (globalMax f) - f (globalMin f))
    (hin : ∀ y : V, IsInBounds (clampedContourTreeLowerBound K f ξ η)
      (clampedContourTreeUpperBound K f ξ η) f f' y) (x : V) :
    IsEpsBounded K f η f' ∧ |f' x - f x| ≤ ξ := by
  refine ⟨fun y ↦ ?_, abs_sub_le_of_isInBounds hξ (le_max_left _ _) (min_le_left _ _) (hin x)⟩
  have hy_in : IsInBounds (contourTreeLowerBound K f η) (contourTreeUpperBound K f η) f f' y :=
    (hin y).mono (le_max_right _ _) (min_le_right _ _)
  refine ⟨fun hy_node ↦ isInBounds_tight_eq (contourTreeLowerBound_of_node K hy_node)
    (contourTreeUpperBound_of_node K hy_node) hy_in, fun hy_not ↦ ?_⟩
  have hy_not_m : ¬ IsSimplifiedMergeNode K f η y := fun h ↦ hy_not (Or.inl h)
  have hy_not_s : ¬ IsSimplifiedSplitNode K f η y := fun h ↦ hy_not (Or.inr h)
  have hy_ne_max : y ≠ globalMax f := fun h ↦ hy_not_m (h ▸ isSimplifiedMergeNode_globalMax K f η)
  have hy_ne_min : y ≠ globalMin f := fun h ↦
    hy_not_s (h ▸ Or.inr (Or.inr fun v ↦ neg_le_neg (isGlobalMin_globalMin f v)))
  have hy_lt_max : plExtension K f (vertex K y) < f (globalMax f) := by
    rw [plExtension_vertex]
    exact lt_of_le_of_ne (isGlobalMax_globalMax f y) fun h ↦ hy_ne_max (hinj h)
  have hmerge := inSimplifiedMergeRegion_simplifiedMergeEdge K hconn hinj hη hy_lt_max
  have hsplit := inSimplifiedSplitRegion_simplifiedSplitEdge_vertex K hconn hinj hη hy_ne_min
  have hy_lt_b : f y < f (simplifiedMergeEdge K f η (vertex K y)).2 := by
    simpa using hmerge.lt_upper
  have hc_lt_y : f (simplifiedSplitEdge K f η (vertex K y)).1 < f y := by
    simpa using hsplit.gt_lower
  rw [isInBounds_iff, contourTreeLowerBound_of_not_node K hy_not,
    contourTreeUpperBound_of_not_node K hy_not] at hy_in
  dsimp only
  rcases hy_in with ⟨hL, hU⟩ | heq
  · refine ⟨lt_of_le_of_lt (le_max_left _ _) hL, lt_of_lt_of_le hU (min_le_left _ _),
      fun hay ↦ ?_, fun hya ↦ ?_, fun hyd ↦ ?_, fun hdy ↦ ?_⟩
    · exact lt_of_le_of_lt ((le_max_right _ _).trans_eq' (min_eq_left hay.le)) hL
    · exact le_of_lt (lt_of_le_of_lt ((le_max_right _ _).trans_eq' (min_eq_right hya)) hL)
    · exact lt_of_lt_of_le hU ((min_le_right _ _).trans_eq (max_eq_left hyd.le))
    · exact le_of_lt (lt_of_lt_of_le hU ((min_le_right _ _).trans_eq (max_eq_right hdy)))
  · rw [heq]
    exact ⟨hc_lt_y, hy_lt_b, fun hay ↦ hay, fun _ ↦ le_rfl, fun hyd ↦ hyd, fun _ ↦ le_rfl⟩

/-- Any vertex in `InSimplifiedMergeRegion K f η a b` satisfies `f' x < f b` under
`IsEpsBounded K f η f'`. -/
theorem IsEpsBounded.lt_upper_of_inMergeRegion {f f' : V → ℝ} (hinj : Function.Injective f)
    {η : ℝ} (hbnd : IsEpsBounded K f η f') {a b x : V}
    (hx : InSimplifiedMergeRegion K f η a b (vertex K x)) :
    f' x < f b := by
  by_cases hnode : IsSimplifiedContourTreeNode K f η x
  · rw [(hbnd x).1 hnode]
    simpa using hx.lt_upper
  · have hspec := (hbnd x).2 hnode
    dsimp only at hspec
    rw [simplifiedMergeEdge_eq_of_inRegion K hinj hx] at hspec
    exact hspec.2.1

/-- Any vertex in `InSimplifiedMergeRegion K f η a b` satisfies the lower-endpoint bounds relative
to `f a` under `IsEpsBounded K f η f'`. -/
theorem IsEpsBounded.lower_of_inMergeRegion {f f' : V → ℝ} (hinj : Function.Injective f)
    {η : ℝ} (hbnd : IsEpsBounded K f η f') {a b x : V}
    (hx : InSimplifiedMergeRegion K f η a b (vertex K x)) :
    (f a < f x → f a < f' x) ∧ (f x ≤ f a → f x ≤ f' x) := by
  by_cases hnode : IsSimplifiedContourTreeNode K f η x
  · rw [(hbnd x).1 hnode]
    exact ⟨fun h ↦ h, fun _ ↦ le_rfl⟩
  · have hspec := (hbnd x).2 hnode
    dsimp only at hspec
    rw [simplifiedMergeEdge_eq_of_inRegion K hinj hx] at hspec
    exact ⟨hspec.2.2.1, hspec.2.2.2.1⟩

/-- Any vertex in `InSimplifiedSplitRegion K f η c d` satisfies `f c < f' x` under
`IsEpsBounded K f η f'`. -/
theorem IsEpsBounded.gt_lower_of_inSplitRegion {f f' : V → ℝ} (hinj : Function.Injective f)
    {η : ℝ} (hbnd : IsEpsBounded K f η f') {c d x : V}
    (hx : InSimplifiedSplitRegion K f η c d (vertex K x)) :
    f c < f' x := by
  have h := (isEpsBounded_neg K hbnd).lt_upper_of_inMergeRegion K
    (fun _ _ h ↦ hinj (neg_inj.mp h)) hx
  linarith

/-- Any vertex in `InSimplifiedSplitRegion K f η c d` satisfies the upper-endpoint bounds relative
to `f d` under `IsEpsBounded K f η f'`. -/
theorem IsEpsBounded.upper_of_inSplitRegion {f f' : V → ℝ} (hinj : Function.Injective f)
    {η : ℝ} (hbnd : IsEpsBounded K f η f') {c d x : V}
    (hx : InSimplifiedSplitRegion K f η c d (vertex K x)) :
    (f x < f d → f' x < f d) ∧ (f d ≤ f x → f' x ≤ f x) := by
  obtain ⟨h1, h2⟩ := (isEpsBounded_neg K hbnd).lower_of_inMergeRegion K
    (fun _ _ h ↦ hinj (neg_inj.mp h)) hx
  exact ⟨fun h ↦ by linarith [h1 (by linarith)], fun h ↦ by linarith [h2 (by linarith)]⟩

end ContourTreeBoundsDef

section ContourTreeLemmas

variable {V : Type*} (K : AbstractSimplicialComplex V) [DecidableEq V] [Fintype V] [Nonempty V]

omit [Nonempty V] in
private lemma edgePath_belowLink {f : V → ℝ} {s w : V} {r : ℝ}
    (hw : w ∈ belowLinkVertices K f s) (hs : f s < r) :
    EdgePathIn K (fun z ↦ f z < r) s w := by
  have h := (mem_belowLinkVertices_iff K).mp hw
  exact EdgePathIn.single K hs (lt_trans h.2 hs) ((mem_linkVertices_iff K).mp h.1).2

omit [Nonempty V] in
private lemma joinedIn_belowLink {f : V → ℝ} {s w : V} {r : ℝ}
    (hw : w ∈ belowLinkVertices K f s) (hs : f s < r) :
    JoinedIn (strictSublevelSet K f r) (vertex K s) (vertex K w) :=
  joinedIn_strictSublevel_of_edgePath K hs (edgePath_belowLink K hw hs)

/-- Any vertex `y` joined in `f⁻¹(-∞, f b)` to a point `p` in
`InSimplifiedMergeRegion K f η a b` descends from `b` in `M(f)` and has `b` in
`mergeNodeAncestors K f η (vertex K y)`. -/
theorem inSimplifiedMergeRegion_sublevel_joinedIn_point {f : V → ℝ} {η : ℝ} {a b : V}
    {p : Realization K} {y : V}
    (hp : InSimplifiedMergeRegion K f η a b p)
    (hjoin : JoinedIn (strictSublevelSet K f (f b)) p (vertex K y)) :
    MergeTreeLe K f y b ∧ b ∈ mergeNodeAncestors K f η (vertex K y) := by
  obtain ⟨hb_node, _, w, hw, hpw⟩ := (mem_mergeNodeAncestors_iff K).mp hp.2.1
  have hyb : f y < f b := by simpa using hjoin.target_mem
  have hyw : JoinedIn (strictSublevelSet K f (f b)) (vertex K y) (vertex K w) :=
    hjoin.symm.trans hpw
  have hb_anc : b ∈ mergeNodeAncestors K f η (vertex K y) :=
    (mem_mergeNodeAncestors_iff K).mpr ⟨hb_node, by simpa using hyb, w, hw, hyw⟩
  rw [mem_belowLinkVertices_iff] at hw
  exact ⟨Or.inr ⟨hyb, w, hw.1, hw.2, edgePath_of_joinedIn_strictSublevel K hyw⟩, hb_anc⟩

/-- If `(a, b)` is an edge of `M_η(f)`, `vertex K x` lies in `InSimplifiedMergeRegion K f η a b`,
and `vertex K x` is joined to `vertex K y` in `f⁻¹(-∞, f b)`, then `MergeTreeLe K f y b` and
`b ∈ mergeNodeAncestors K f η (vertex K y)`. -/
theorem inSimplifiedMergeRegion_sublevel_joinedIn {f : V → ℝ} {η : ℝ} {a b x y : V}
    (he : IsSimplifiedMergeEdge K f η a b)
    (hx : InSimplifiedMergeRegion K f η a b (vertex K x))
    (hjoin : JoinedIn (strictSublevelSet K f (f b)) (vertex K x) (vertex K y)) :
    MergeTreeLe K f y b ∧ b ∈ mergeNodeAncestors K f η (vertex K y) :=
  inSimplifiedMergeRegion_sublevel_joinedIn_point K ⟨he, hx.2⟩ hjoin

omit [DecidableEq V] [Fintype V] [Nonempty V] in
private lemma joinedIn_strictSublevel_of_path_ne {f : V → ℝ} {r : ℝ}
    {p q : Realization K} (hp : plExtension K f p < r) (γ : Path p q)
    (hγ : ∀ t : unitInterval, plExtension K f (γ t) ≠ r) :
    JoinedIn (strictSublevelSet K f r) p q := by
  refine ⟨γ, fun t ↦ ?_⟩
  rw [mem_strictSublevelSet_iff]
  by_contra hnot
  have hle : r ≤ plExtension K f (γ t) := not_lt.mp hnot
  let clamp : ℝ → unitInterval := fun s ↦
    ⟨max 0 (min s 1), ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩⟩
  have hcont : Continuous (fun s : ℝ ↦ plExtension K f (γ (clamp s))) :=
    (continuous_plExtension K f).comp (γ.continuous.comp
      (Continuous.subtype_mk (continuous_const.max (continuous_id.min continuous_const)) _))
  have h0 : plExtension K f (γ (clamp 0)) ≤ r := by
    have hc0 : clamp 0 = 0 := Subtype.ext (by simp [clamp])
    simpa [hc0] using hp.le
  have ht : r ≤ plExtension K f (γ (clamp (t : ℝ))) := by
    have hct : clamp (t : ℝ) = t := Subtype.ext (by
      simp [clamp, max_eq_right t.2.1, min_eq_left t.2.2])
    simpa [hct] using hle
  obtain ⟨s, _, hs⟩ := intermediate_value_Icc t.2.1 hcont.continuousOn ⟨h0, ht⟩
  exact hγ (clamp s) hs

private lemma exists_isSimplifiedMergeEdge_between {f : V → ℝ}
    (hinj : Function.Injective f) {η : ℝ} {c b : V}
    (hc : IsSimplifiedMergeNode K f η c) (hb : IsSimplifiedMergeNode K f η b)
    (hcb : MergeTreeLe K f c b) (hlt : f c < f b) :
    ∃ a : V, IsSimplifiedMergeEdge K f η a b ∧ MergeTreeLe K f c a := by
  classical
  let S : Finset V := Finset.univ.filter fun a ↦
    IsSimplifiedMergeNode K f η a ∧ MergeTreeLe K f c a ∧ MergeTreeLe K f a b ∧ a ≠ b
  have hc_ne : c ≠ b := fun h ↦ absurd (h ▸ hlt) (lt_irrefl _)
  have hS : S.Nonempty :=
    ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc, mergeTreeLe_refl K f c, hcb, hc_ne⟩⟩
  obtain ⟨a, ha_mem, ha_max⟩ := S.exists_max_image f hS
  rw [Finset.mem_filter] at ha_mem
  refine ⟨a, ⟨ha_mem.2.1, hb, ha_mem.2.2.2.1, ha_mem.2.2.2.2, fun e he hae heb ↦ ?_⟩, ha_mem.2.2.1⟩
  by_cases heb_eq : e = b
  · exact Or.inr heb_eq
  · have he_mem : e ∈ S := Finset.mem_filter.mpr
      ⟨Finset.mem_univ e, he, mergeTreeLe_trans K ha_mem.2.2.1 hae, heb, heb_eq⟩
    exact Or.inl (hinj (le_antisymm (ha_max e he_mem) (mergeTreeLe_le K hae)))

private lemma eq_of_inSimplifiedMergeRegion_same_upper_joinedIn {f : V → ℝ}
    (hinj : Function.Injective f) {η : ℝ} {a b c : V} {p q : Realization K}
    (ha : InSimplifiedMergeRegion K f η a b p)
    (hc : InSimplifiedMergeRegion K f η c b q)
    (hpq : JoinedIn (strictSublevelSet K f (f b)) p q) : a = c := by
  rcases ha.2.2.2 with ⟨w₁, hw₁, hpw₁, haw₁⟩ | ⟨hno₁, hmin₁⟩
  · rcases hc.2.2.2 with ⟨w₂, _, hqw₂, hcw₂⟩ | ⟨hno₂, _⟩
    · exact eq_of_isSimplifiedMergeEdge_joinedIn K hinj ha.1 hc.1
        ((haw₁.trans hpw₁.symm).trans (hpq.trans (hqw₂.trans hcw₂.symm)))
    · exact False.elim (hno₂ a ha.1 ⟨w₁, hw₁, hpq.symm.trans hpw₁, haw₁⟩)
  · rcases hc.2.2.2 with ⟨w₂, hw₂, hqw₂, hcw₂⟩ | ⟨_, hmin₂⟩
    · exact False.elim (hno₁ c hc.1 ⟨w₂, hw₂, hpq.trans hqw₂, hcw₂⟩)
    · exact hinj (le_antisymm (hmin₁ c hc.1) (hmin₂ a ha.1))

private lemma exists_joinedIn_lower_of_inSimplifiedMergeRegion_joinedIn {f : V → ℝ}
    (hinj : Function.Injective f) {η : ℝ} {c d : V} {p q : Realization K}
    (hp : InSimplifiedMergeRegion K f η c d p)
    (hq_node : ∃ s : V, IsSimplifiedMergeNode K f η s ∧ MergeTreeLe K f s d ∧ f s < f d ∧
      JoinedIn (strictSublevelSet K f (f d)) (vertex K s) q)
    (hqp : JoinedIn (strictSublevelSet K f (f d)) q p) :
    ∃ w ∈ belowLinkVertices K f d,
      JoinedIn (strictSublevelSet K f (f d)) p (vertex K w) ∧
      JoinedIn (strictSublevelSet K f (f d)) (vertex K c) (vertex K w) := by
  rcases hp.2.2.2 with h | ⟨hno, _⟩
  · exact h
  · obtain ⟨s, hs, hsd_mt, hsd_lt, hsq⟩ := hq_node
    obtain ⟨a', ha', hsa'⟩ := exists_isSimplifiedMergeEdge_between K hinj hs hp.1.2.1 hsd_mt hsd_lt
    have ha's : JoinedIn (strictSublevelSet K f (f d)) (vertex K a') (vertex K s) := by
      rcases hsa' with rfl | ⟨_, w_a, hw_a_lk, hw_a_lt, hswa⟩
      · exact JoinedIn.refl (by simpa using hsd_lt)
      · exact (joinedIn_belowLink K
          ((mem_belowLinkVertices_iff K).mpr ⟨hw_a_lk, hw_a_lt⟩) ha'.lt).trans
          (joinedIn_strictSublevel_of_edgePath K hsd_lt
            (edgePath_mono K (fun _ hz ↦ lt_trans hz ha'.lt) hswa)).symm
    obtain ⟨_, _, w_p, hw_p, hpw_p⟩ := (mem_mergeNodeAncestors_iff K).mp hp.2.1
    exact False.elim (hno a' ha' ⟨w_p, hw_p, hpw_p, ((ha's.trans hsq).trans hqp).trans hpw_p⟩)

/-- If `(a, b)` is an edge of `M_η(f)`, `p` lies in `InSimplifiedMergeRegion K f η a b`, and
`γ : Path p q` avoids the `f a`- and `f b`-isocontours, then `q` also lies in
`InSimplifiedMergeRegion K f η a b`. -/
theorem inSimplifiedMergeRegion_of_disjoint_isocontours {f : V → ℝ}
    (hinj : Function.Injective f) {η : ℝ} {a b : V} {p q : Realization K}
    (he : IsSimplifiedMergeEdge K f η a b)
    (hp : InSimplifiedMergeRegion K f η a b p)
    (γ : Path p q)
    (hγ : (∀ t : unitInterval, plExtension K f (γ t) ≠ f a) ∧
      (∀ t : unitInterval, plExtension K f (γ t) ≠ f b)) :
    InSimplifiedMergeRegion K f η a b q := by
  have hpq : JoinedIn (strictSublevelSet K f (f b)) p q :=
    joinedIn_strictSublevel_of_path_ne K hp.lt_upper γ hγ.2
  have hqb : plExtension K f q < f b := by simpa using hpq.target_mem
  obtain ⟨_, _, w, hw, hpw⟩ := (mem_mergeNodeAncestors_iff K).mp hp.2.1
  have hqw : JoinedIn (strictSublevelSet K f (f b)) q (vertex K w) := hpq.symm.trans hpw
  have hb_anc_q : b ∈ mergeNodeAncestors K f η q :=
    (mem_mergeNodeAncestors_iff K).mpr ⟨he.2.1, by simpa using hqb, w, hw, hqw⟩
  have htail_q : (∃ w₁ ∈ belowLinkVertices K f b,
      JoinedIn (strictSublevelSet K f (f b)) q (vertex K w₁) ∧
      JoinedIn (strictSublevelSet K f (f b)) (vertex K a) (vertex K w₁)) ∨
      ((∀ a' : V, IsSimplifiedMergeEdge K f η a' b →
          ¬ ∃ w₁ ∈ belowLinkVertices K f b,
            JoinedIn (strictSublevelSet K f (f b)) q (vertex K w₁) ∧
            JoinedIn (strictSublevelSet K f (f b)) (vertex K a') (vertex K w₁)) ∧
        ∀ a' : V, IsSimplifiedMergeEdge K f η a' b → f a ≤ f a') := by
    rcases hp.2.2.2 with ⟨w₁, hw₁, hpw₁, haw₁⟩ | ⟨hno, hmin⟩
    · exact Or.inl ⟨w₁, hw₁, hpq.symm.trans hpw₁, haw₁⟩
    · exact Or.inr ⟨fun a' ha' ⟨w₁, hw₁, hqw₁, ha'w₁⟩ ↦
        hno a' ha' ⟨w₁, hw₁, hpq.trans hqw₁, ha'w₁⟩, hmin⟩
  refine ⟨he, hb_anc_q, fun c hc_anc ↦ ?_, htail_q⟩
  by_contra hnot
  have hcb_lt : f c < f b := not_le.mp hnot
  obtain ⟨hc_node, hqc, w_c, hw_c, hqw_c⟩ := (mem_mergeNodeAncestors_iff K).mp hc_anc
  have hcw_b : JoinedIn (strictSublevelSet K f (f b)) (vertex K c) (vertex K w) :=
    ((joinedIn_belowLink K hw_c hcb_lt).trans (hqw_c.symm.mono fun _ hz ↦ lt_trans hz hcb_lt)).trans
      hqw
  have hcb_mt : MergeTreeLe K f c b :=
    Or.inr ⟨hcb_lt, w, ((mem_belowLinkVertices_iff K).mp hw).1,
      ((mem_belowLinkVertices_iff K).mp hw).2, edgePath_of_joinedIn_strictSublevel K hcw_b⟩
  obtain ⟨a₂, ha₂_edge, hca₂⟩ :=
    exists_isSimplifiedMergeEdge_between K hinj hc_node he.2.1 hcb_mt hcb_lt
  have hca₂_b : JoinedIn (strictSublevelSet K f (f b)) (vertex K c) (vertex K a₂) :=
    joinedIn_strictSublevel_of_edgePath K hcb_lt
      (edgePath_mono K (fun _ hz ↦ lt_of_le_of_lt hz ha₂_edge.lt)
        ((mergeTreeLe_iff_edgePath K hinj c a₂).mp hca₂).2)
  rcases hp.2.2.2 with ⟨w₁, _, hpw₁, haw₁⟩ | ⟨hno, _⟩
  · have hqw₁ := hpq.symm.trans hpw₁
    have haa₂_b : JoinedIn (strictSublevelSet K f (f b)) (vertex K a) (vertex K a₂) :=
      (haw₁.trans hqw₁.symm).trans ((hqw_c.mono fun _ hz ↦ lt_trans hz hcb_lt).trans
        ((joinedIn_belowLink K hw_c hcb_lt).symm.trans hca₂_b))
    have hca_mt : MergeTreeLe K f c a :=
      (eq_of_isSimplifiedMergeEdge_joinedIn K hinj he ha₂_edge haa₂_b) ▸ hca₂
    have ha_anc_q : a ∈ mergeNodeAncestors K f η q := by
      rcases hca_mt with rfl | ⟨hca_lt, w_a, hw_a_lk, hw_a_lt, hcwa⟩
      · exact hc_anc
      · have hqw_a : JoinedIn (strictSublevelSet K f (f a)) q (vertex K w_a) :=
          ((hqw_c.mono fun _ hz ↦ lt_trans hz hca_lt).trans
            (joinedIn_belowLink K hw_c hca_lt).symm).trans
            (joinedIn_strictSublevel_of_edgePath K hca_lt hcwa)
        exact (mem_mergeNodeAncestors_iff K).mpr ⟨he.1, lt_trans hqc hca_lt, w_a,
          (mem_belowLinkVertices_iff K).mpr ⟨hw_a_lk, hw_a_lt⟩, hqw_a⟩
    obtain ⟨_, hqa, w_a, hw_a, hqw_a⟩ := (mem_mergeNodeAncestors_iff K).mp ha_anc_q
    have hqp_a : JoinedIn (strictSublevelSet K f (f a)) q p :=
      joinedIn_strictSublevel_of_path_ne K hqa γ.symm fun t ↦ by
        simpa [Path.symm_apply] using hγ.1 (unitInterval.symm t)
    have ha_anc_p : a ∈ mergeNodeAncestors K f η p :=
      (mem_mergeNodeAncestors_iff K).mpr
        ⟨he.1, by simpa using hqp_a.target_mem, w_a, hw_a, hqp_a.symm.trans hqw_a⟩
    linarith [hp.2.2.1 a ha_anc_p, he.lt]
  · exact False.elim (hno a₂ ha₂_edge ⟨w, hw, hpw, hca₂_b.symm.trans hcw_b⟩)

/-- Split-tree dual of `inSimplifiedMergeRegion_of_disjoint_isocontours`: invariance of
`InSimplifiedSplitRegion K f η c d` along paths avoiding the `f c`- and `f d`-isocontours. -/
theorem inSimplifiedSplitRegion_of_disjoint_isocontours {f : V → ℝ}
    (hinj : Function.Injective f) {η : ℝ} {c d : V} {p q : Realization K}
    (he : IsSimplifiedSplitEdge K f η c d)
    (hp : InSimplifiedSplitRegion K f η c d p)
    (γ : Path p q)
    (hγ : (∀ t : unitInterval, plExtension K f (γ t) ≠ f c) ∧
      (∀ t : unitInterval, plExtension K f (γ t) ≠ f d)) :
    InSimplifiedSplitRegion K f η c d q :=
  inSimplifiedMergeRegion_of_disjoint_isocontours K
    (fun _ _ h ↦ hinj (neg_inj.mp h)) he hp γ
    ⟨fun t h ↦ hγ.2 t (by simpa using h), fun t h ↦ hγ.1 t (by simpa using h)⟩

/-- **Corollary 1 (`corollary:contour-boundary`)**: If `(a, b)` is an edge of `M_η(f)`, every
point in the topological boundary (`frontier`) of `InSimplifiedMergeRegion K f η a b` lies on the
isocontour of `f a` or `f b`. -/
theorem frontier_inSimplifiedMergeRegion_subset {f : V → ℝ}
    (hinj : Function.Injective f) {η : ℝ} {a b : V} (he : IsSimplifiedMergeEdge K f η a b) :
    frontier {p : Realization K | InSimplifiedMergeRegion K f η a b p} ⊆
      {p : Realization K | plExtension K f p = f a ∨ plExtension K f p = f b} := by
  intro x hx
  by_contra hne
  rw [Set.mem_ofPred_eq, not_or] at hne
  let R : Set (Realization K) := {p | InSimplifiedMergeRegion K f η a b p}
  let U : Set (Realization K) :=
    (plExtension K f ⁻¹' ({f a}ᶜ)) ∩ (plExtension K f ⁻¹' ({f b}ᶜ))
  have hU_open : IsOpen U :=
    (isOpen_compl_singleton.preimage (continuous_plExtension K f)).inter
      (isOpen_compl_singleton.preimage (continuous_plExtension K f))
  have hnhds : pathComponentIn U x ∈ nhds x :=
    locallyPathConnectedSpace_iff_pathComponentIn_mem_nhds.mp inferInstance x U hU_open
      ⟨hne.1, hne.2⟩
  obtain ⟨W, hWR, hW_open, hxW⟩ := mem_nhds_iff.mp hnhds
  obtain ⟨p, hpW, hpR⟩ := mem_closure_iff.mp hx.1 W hW_open hxW
  have hW_sub : W ⊆ R := fun q hqW ↦ by
    have hxp : JoinedIn U x p := hWR hpW
    have hxq : JoinedIn U x q := hWR hqW
    obtain ⟨γ, hγ⟩ := hxp.symm.trans hxq
    exact inSimplifiedMergeRegion_of_disjoint_isocontours K hinj he hpR γ
      ⟨fun t ↦ (hγ t).1, fun t ↦ (hγ t).2⟩
  exact hx.2 (mem_interior.mpr ⟨W, hW_sub, hW_open, hxW⟩)

/-- Dual of `frontier_inSimplifiedMergeRegion_subset` for simplified split-tree regions: if `(c, d)`
is an edge of `M_η(-f)`, the topological boundary of `InSimplifiedSplitRegion K f η c d` is
contained in the isocontours of `f c` and `f d`. -/
theorem frontier_inSimplifiedSplitRegion_subset {f : V → ℝ}
    (hinj : Function.Injective f) {η : ℝ} {c d : V} (he : IsSimplifiedSplitEdge K f η c d) :
    frontier {p : Realization K | InSimplifiedSplitRegion K f η c d p} ⊆
      {p : Realization K | plExtension K f p = f c ∨ plExtension K f p = f d} := by
  intro x hx
  have hx' := frontier_inSimplifiedMergeRegion_subset K
    (fun _ _ h ↦ hinj (neg_inj.mp h)) he hx
  simp only [Set.mem_ofPred_eq, plExtension_neg, neg_inj] at hx' ⊢
  exact hx'.symm

private lemma persistence_gt_of_mergeNode_and_joinSaddle {f : V → ℝ} {η : ℝ} {a q s b w₁ w₂ : V}
    (ha : IsSimplifiedMergeNode K f η a) (hq : IsSimplifiedJoinSaddle K f η q)
    (has : f a < f s) (hqs : f q < f s) (hsb : f s < f b)
    (hw₁ : w₁ ∈ belowLinkVertices K f s) (haw₁ : EdgePathIn K (fun z ↦ f z < f s) a w₁)
    (hw₂ : w₂ ∈ belowLinkVertices K f s) (hqw₂ : EdgePathIn K (fun z ↦ f z < f s) q w₂) :
    η < f s - f (compMin K f s w₁) ∧ η < f s - f (compMin K f s w₂) := by
  obtain ⟨u₂, hu₂, _, _, _, hpu₂, _⟩ := hq
  have hu₂_mem : compMin K f q u₂ ∈ sublevelComp K f s w₂ :=
    (mem_sublevelComp_iff K).mpr ((hqw₂.symm.trans (edgePath_belowLink K hu₂ hqs)).trans
      (edgePath_mono K (fun _ hz ↦ lt_trans hz hqs)
        ((mem_sublevelComp_iff K).mp (compMin_mem K f q u₂))))
  have hpers2 : η < f s - f (compMin K f s w₂) := by
    have := compMin_le K f s w₂ hu₂_mem
    linarith
  have hpers1 : η < f s - f (compMin K f s w₁) := by
    rcases ha with ha_min | ha_sad | ha_max
    · set m₂ := compMin K f s w₂
      have hm₁_le : f (compMin K f s w₁) ≤ f a :=
        compMin_le K f s w₁ ((mem_sublevelComp_iff K).mpr haw₁.symm)
      rcases lt_or_ge (f m₂) (f a) with hm₂a | ham₂
      · have hw₁_lk := (mem_belowLinkVertices_iff K).mp hw₁
        have hw₂_lk := (mem_belowLinkVertices_iff K).mp hw₂
        have hw₁s : EdgePathIn K (fun z ↦ f z ≤ f s) w₁ s :=
          EdgePathIn.single K hw₁_lk.2.le le_rfl
            (Finset.pair_comm s w₁ ▸ ((mem_linkVertices_iff K).mp hw₁_lk.1).2)
        have hsw₂ : EdgePathIn K (fun z ↦ f z ≤ f s) s w₂ :=
          EdgePathIn.single K le_rfl hw₂_lk.2.le ((mem_linkVertices_iff K).mp hw₂_lk.1).2
        have hpath_am₂ : EdgePathIn K (fun z ↦ f z ≤ f s) a m₂ :=
          (edgePath_mono K (fun _ hz ↦ le_of_lt hz) haw₁).trans
            ((hw₁s.trans hsw₂).trans (edgePath_mono K (fun _ hz ↦ le_of_lt hz)
              ((mem_sublevelComp_iff K).mp (compMin_mem K f s w₂))))
        have hm₂_mem : m₂ ∈ closedSublevelComp K f s a :=
          (mem_closedSublevelComp_iff K).mpr hpath_am₂
        have hne : closedCompMin K f s a ≠ a := fun heq ↦
          absurd (lt_of_le_of_lt (closedCompMin_le K f s a hm₂_mem) hm₂a)
            (by rw [heq]; exact lt_irrefl _)
        have hcand : (deathCandidates K f a).Nonempty :=
          ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ s, has.le, hne⟩⟩
        have hdeath : f (elderDeath K f a) ≤ f s := by
          by_contra hnot
          exact absurd
            (edgePath_mono K (fun _ hz ↦ lt_of_le_of_lt hz (not_le.mp hnot)) hpath_am₂)
            (not_edgePath_lt_of_elderDeath K hcand hm₂a)
        have hmp := ha_min.2
        rw [minPersistence_def] at hmp
        linarith
      · linarith
    · obtain ⟨u₁, hu₁, _, _, _, hpu₁, _⟩ := ha_sad
      have hu₁_mem : compMin K f a u₁ ∈ sublevelComp K f s w₁ :=
        (mem_sublevelComp_iff K).mpr ((haw₁.symm.trans (edgePath_belowLink K hu₁ has)).trans
          (edgePath_mono K (fun _ hz ↦ lt_trans hz has)
            ((mem_sublevelComp_iff K).mp (compMin_mem K f a u₁))))
      have := compMin_le K f s w₁ hu₁_mem
      linarith
    · exact absurd (lt_of_lt_of_le (lt_trans has hsb) (ha_max b)) (lt_irrefl _)
  exact ⟨hpers1, hpers2⟩

private lemma mergeTreeLe_or_saddle_of_lt_joinedIn {f : V → ℝ}
    (hinj : Function.Injective f) {η : ℝ} {u v b : V}
    (hu : IsSimplifiedMergeNode K f η u) (hv : IsSimplifiedMergeNode K f η v)
    (hsad_uv : IsSimplifiedJoinSaddle K f η u ∨ IsSimplifiedJoinSaddle K f η v)
    (huv : f u < f v) (hvb : f v < f b)
    (hpath_b : EdgePathIn K (fun z ↦ f z < f b) u v) :
    MergeTreeLe K f u v ∨
      ∃ s : V, f v < f s ∧ f s < f b ∧ IsSimplifiedJoinSaddle K f η s ∧
        MergeTreeLe K f u s ∧
        (∃ w₂ ∈ belowLinkVertices K f s, EdgePathIn K (fun z ↦ f z < f s) v w₂) := by
  classical
  by_cases hmt : MergeTreeLe K f u v
  · exact Or.inl hmt
  · have hnot_v : ¬ EdgePathIn K (fun z ↦ f z < f v) u v := fun hp ↦
      hmt ((mergeTreeLe_iff_edgePath K hinj u v).mpr
        ⟨huv.le, edgePath_mono K (fun _ hz ↦ le_of_lt hz) hp⟩)
    let S : Finset V := Finset.univ.filter fun s ↦
      f u ≤ f s ∧ f v ≤ f s ∧ f s < f b ∧ EdgePathIn K (fun z ↦ f z ≤ f s) u v
    obtain ⟨s₀, hs₀_lt, hus₀, hvs₀, hpaths₀⟩ :=
      exists_max_on_edgePath K f (P := fun z ↦ f z < f b) (lt_trans huv hvb) hpath_b
    have hS : S.Nonempty := ⟨s₀, Finset.mem_filter.mpr
      ⟨Finset.mem_univ s₀, hus₀, hvs₀, hs₀_lt, hpaths₀⟩⟩
    obtain ⟨s, hs_mem, hs_min⟩ := S.exists_min_image f hS
    rw [Finset.mem_filter] at hs_mem
    obtain ⟨hus, hvs, hsb, hpaths⟩ := hs_mem.2
    rcases eq_or_lt_of_le hvs with hvs_eq | hvs_lt
    · have hvs' : v = s := hinj hvs_eq
      rw [← hvs'] at hpaths
      exact Or.inl ((mergeTreeLe_iff_edgePath K hinj u v).mpr ⟨huv.le, hpaths⟩)
    · have hu_ne : u ≠ s := fun h ↦ absurd (h ▸ lt_trans huv hvs_lt) (lt_irrefl _)
      have hv_ne : v ≠ s := fun h ↦ absurd (h ▸ hvs_lt) (lt_irrefl _)
      rcases edgePath_le_split K hinj hu_ne hus hpaths with
        ⟨_, hstrict⟩ | ⟨w₁, hw₁, huw₁, hvs_eq | ⟨w₂, hw₂, hvw₂⟩⟩
      · obtain ⟨s', hs'_lt, hus', hvs', hpaths'⟩ :=
          exists_max_on_edgePath K f (P := fun z ↦ f z < f s) (lt_trans huv hvs_lt) hstrict
        have hs'_mem : s' ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ s', hus', hvs', lt_trans hs'_lt hsb, hpaths'⟩
        exact absurd (hs_min s' hs'_mem) (not_le_of_gt hs'_lt)
      · exact absurd hvs_eq hv_ne
      · have hnotw12 : ¬ EdgePathIn K (fun z ↦ f z < f s) w₁ w₂ := by
          intro hw12
          obtain ⟨s', hs'_lt, hus', hvs', hpaths'⟩ :=
            exists_max_on_edgePath K f (P := fun z ↦ f z < f s)
              (lt_trans huv hvs_lt) (huw₁.trans (hw12.trans hvw₂.symm))
          have hs'_mem : s' ∈ S := Finset.mem_filter.mpr
            ⟨Finset.mem_univ s', hus', hvs', lt_trans hs'_lt hsb, hpaths'⟩
          exact absurd (hs_min s' hs'_mem) (not_le_of_gt hs'_lt)
        obtain ⟨hp1, hp2⟩ : η < f s - f (compMin K f s w₁) ∧ η < f s - f (compMin K f s w₂) := by
          rcases hsad_uv with hu_sad | hv_sad
          · obtain ⟨q2, q1⟩ := persistence_gt_of_mergeNode_and_joinSaddle K hv hu_sad
              hvs_lt (lt_trans huv hvs_lt) hsb hw₂ hvw₂ hw₁ huw₁
            exact ⟨q1, q2⟩
          · exact persistence_gt_of_mergeNode_and_joinSaddle K hu hv_sad
              (lt_trans huv hvs_lt) hvs_lt hsb hw₁ huw₁ hw₂ hvw₂
        have hw₁_lk := (mem_belowLinkVertices_iff K).mp hw₁
        exact Or.inr ⟨s, hvs_lt, hsb, ⟨w₁, hw₁, w₂, hw₂, hnotw12, hp1, hp2⟩,
          Or.inr ⟨lt_trans huv hvs_lt, w₁, hw₁_lk.1, hw₁_lk.2, huw₁⟩, ⟨w₂, hw₂, hvw₂⟩⟩

private lemma mergeTreeLe_of_isSimplifiedMergeEdge_joinedIn {f : V → ℝ}
    (hinj : Function.Injective f) {η : ℝ} {u v b : V}
    (he : IsSimplifiedMergeEdge K f η u b) (hv : IsSimplifiedJoinSaddle K f η v)
    (hvb_mt : MergeTreeLe K f v b) (hvb_lt : f v < f b)
    (hjoin : JoinedIn (strictSublevelSet K f (f b)) (vertex K u) (vertex K v)) :
    MergeTreeLe K f u v ∨ MergeTreeLe K f v u := by
  rcases lt_trichotomy (f u) (f v) with huv | heq | hvu
  · rcases mergeTreeLe_or_saddle_of_lt_joinedIn K hinj he.1 (Or.inr (Or.inl hv)) (Or.inr hv)
      huv hvb_lt (edgePath_of_joinedIn_strictSublevel K hjoin) with hmt |
      ⟨s, hvs, hsb, hs_sad, hus_mt, ⟨w₂, hw₂, hvw₂⟩⟩
    · exact Or.inl hmt
    · have hsb_mt : MergeTreeLe K f s b := mergeTreeLe_of_edgePath_strict K
        ((edgePath_belowLink K hw₂ hsb).trans
          (edgePath_mono K (fun _ hz ↦ lt_trans hz hsb) hvw₂.symm)) hvb_mt
      rcases he.2.2.2.2 s (Or.inr (Or.inl hs_sad)) hus_mt hsb_mt with h | h
      · exact absurd (h ▸ lt_trans huv hvs) (lt_irrefl _)
      · exact absurd (h ▸ hsb) (lt_irrefl _)
  · exact Or.inl ((hinj heq) ▸ mergeTreeLe_refl K f u)
  · rcases mergeTreeLe_or_saddle_of_lt_joinedIn K hinj (Or.inr (Or.inl hv)) he.1 (Or.inl hv)
      hvu he.lt (edgePath_of_joinedIn_strictSublevel K hjoin.symm) with hmt |
      ⟨s, hus, hsb, hs_sad, _, ⟨w₂, hw₂, huw₂⟩⟩
    · exact Or.inr hmt
    · have hw₂_lk := (mem_belowLinkVertices_iff K).mp hw₂
      have hus_mt : MergeTreeLe K f u s := Or.inr ⟨hus, w₂, hw₂_lk.1, hw₂_lk.2, huw₂⟩
      have hsb_mt : MergeTreeLe K f s b := mergeTreeLe_of_edgePath_strict K
        (((edgePath_belowLink K hw₂ hsb).trans
          (edgePath_mono K (fun _ hz ↦ lt_trans hz hsb) huw₂.symm)).trans
          (edgePath_of_joinedIn_strictSublevel K hjoin)) hvb_mt
      rcases he.2.2.2.2 s (Or.inr (Or.inl hs_sad)) hus_mt hsb_mt with h | h
      · exact absurd (h ▸ hus) (lt_irrefl _)
      · exact absurd (h ▸ hsb) (lt_irrefl _)

/-- Monotonicity and merge-tree ancestry across an edge `({x, y} : Finset V) ∈ K` with `f x < f y`
crossing between distinct simplified merge-tree segmentation regions. -/
theorem adjacent_increasing_region {f : V → ℝ} (hinj : Function.Injective f) {η : ℝ}
    {a b c d x y : V} (hxyK : ({x, y} : Finset V) ∈ K) (hxy : f x < f y)
    (hx : InSimplifiedMergeRegion K f η a b (vertex K x))
    (hy : InSimplifiedMergeRegion K f η c d (vertex K y))
    (hne : (a, b) ≠ (c, d)) :
    f x < f b ∧ f b ≤ f c ∧ f c ≤ f y ∧ f y < f d ∧ MergeTreeLe K f b c := by
  have hxb_lt : f x < f b := by simpa using hx.lt_upper
  have hyd_lt : f y < f d := by simpa using hy.lt_upper
  have hxy_join_d : JoinedIn (strictSublevelSet K f (f d)) (vertex K x) (vertex K y) :=
    joinedIn_strictSublevel_of_edgePath K (lt_trans hxy hyd_lt)
      (EdgePathIn.single K (lt_trans hxy hyd_lt) hyd_lt hxyK)
  obtain ⟨hxd_mt, hd_anc_x⟩ :=
    inSimplifiedMergeRegion_sublevel_joinedIn K hy.1 hy hxy_join_d.symm
  have hby_le : f b ≤ f y := by
    by_contra hyb_lt
    have hyb : f y < f b := not_le.mp hyb_lt
    have hxy_b : JoinedIn (strictSublevelSet K f (f b)) (vertex K x) (vertex K y) :=
      joinedIn_strictSublevel_of_edgePath K hxb_lt (EdgePathIn.single K hxb_lt hyb hxyK)
    obtain ⟨_, hb_anc_y⟩ := inSimplifiedMergeRegion_sublevel_joinedIn K hx.1 hx hxy_b
    have hbd_eq : b = d := hinj (le_antisymm (hx.2.2.1 d hd_anc_x) (hy.2.2.1 b hb_anc_y))
    exact hne (Prod.ext (eq_of_inSimplifiedMergeRegion_same_upper_joinedIn K hinj
      hx (hbd_eq ▸ hy) hxy_b) hbd_eq)
  have hbd_lt : f b < f d := lt_of_le_of_lt hby_le hyd_lt
  have hbd_ne : b ≠ d := fun h ↦ absurd (h ▸ hbd_lt) (lt_irrefl _)
  have hbd_mt : MergeTreeLe K f b d :=
    mergeTreeLe_chain_of_le K hinj hx.mergeTreeLe hxd_mt hbd_lt.le
  obtain ⟨_, w₁, hw₁_lk, hw₁_lt, hxw₁⟩ := hx.mergeTreeLe.resolve_left fun h ↦
    absurd (h ▸ hxb_lt) (lt_irrefl _)
  have hb_sad : IsSimplifiedJoinSaddle K f η b := by
    rcases hx.1.2.1 with hb_min | hb_sad | hb_max
    · exact absurd hw₁_lt (not_lt_of_gt (hb_min.1 w₁ hw₁_lk))
    · exact hb_sad
    · exact absurd (lt_of_lt_of_le hbd_lt (hb_max d)) (lt_irrefl _)
  have hb_join_x : JoinedIn (strictSublevelSet K f (f d)) (vertex K b) (vertex K x) :=
    (joinedIn_belowLink K ((mem_belowLinkVertices_iff K).mpr ⟨hw₁_lk, hw₁_lt⟩) hbd_lt).trans
      ((joinedIn_strictSublevel_of_edgePath K hxb_lt hxw₁).mono fun _ hz ↦
        lt_trans hz hbd_lt).symm
  obtain ⟨w₂, _, hyw₂, hcw₂⟩ := exists_joinedIn_lower_of_inSimplifiedMergeRegion_joinedIn K hinj
    hy ⟨b, hx.1.2.1, hbd_mt, hbd_lt, hb_join_x⟩ hxy_join_d
  have hbc_join_d : JoinedIn (strictSublevelSet K f (f d)) (vertex K b) (vertex K c) :=
    ((hb_join_x.trans hxy_join_d).trans hyw₂).trans hcw₂.symm
  have hbc_mt : MergeTreeLe K f b c := by
    rcases mergeTreeLe_of_isSimplifiedMergeEdge_joinedIn K hinj hy.1 hb_sad hbd_mt hbd_lt
      hbc_join_d.symm with hcb | hbc
    · rcases hy.1.2.2.2.2 b (Or.inr (Or.inl hb_sad)) hcb hbd_mt with h | h
      · exact h ▸ mergeTreeLe_refl K f b
      · exact absurd h hbd_ne
    · exact hbc
  have hbc_le : f b ≤ f c := mergeTreeLe_le K hbc_mt
  have hcy_le : f c ≤ f y := by
    by_contra hyc_lt
    have hyc : f y < f c := not_le.mp hyc_lt
    rcases eq_or_lt_of_le hbc_le with hbc_eq | hbc_lt
    · have hbc' : b = c := hinj hbc_eq
      have hyb : f y < f b := by rwa [hbc']
      have hxy_join_b : JoinedIn (strictSublevelSet K f (f b)) (vertex K x) (vertex K y) :=
        joinedIn_strictSublevel_of_edgePath K hxb_lt (EdgePathIn.single K hxb_lt hyb hxyK)
      obtain ⟨_, hb_anc_y⟩ := inSimplifiedMergeRegion_sublevel_joinedIn K hx.1 hx hxy_join_b
      linarith [hy.2.2.1 c (hbc' ▸ hb_anc_y)]
    · obtain ⟨_, w_c, hw_c_lk, hw_c_lt, hbw_c⟩ := hbc_mt.resolve_left (fun h ↦
        absurd (h ▸ hbc_lt) (lt_irrefl _))
      have hxb_path : EdgePathIn K (fun z ↦ f z < f c) x b :=
        edgePath_mono K (fun _ hz ↦ lt_of_le_of_lt hz hbc_lt)
          ((mergeTreeLe_iff_edgePath K hinj x b).mp hx.mergeTreeLe).2
      have hyw_c : EdgePathIn K (fun z ↦ f z < f c) y w_c :=
        ((EdgePathIn.single K (P := fun z ↦ f z < f c) hyc (lt_trans hxb_lt hbc_lt)
          (Finset.pair_comm x y ▸ hxyK)).trans hxb_path).trans hbw_c
      have hc_anc_y : c ∈ mergeNodeAncestors K f η (vertex K y) :=
        (mem_mergeNodeAncestors_iff K).mpr ⟨hy.1.1, by simpa using hyc, w_c,
          (mem_belowLinkVertices_iff K).mpr ⟨hw_c_lk, hw_c_lt⟩,
          joinedIn_strictSublevel_of_edgePath K hyc hyw_c⟩
      linarith [hy.2.2.1 c hc_anc_y, hy.1.lt]
  exact ⟨hxb_lt, hbc_le, hcy_le, hyd_lt, hbc_mt⟩

/-- Strict monotonicity across an edge `({x, y} : Finset V) ∈ K` with `f x < f y` crossing
between distinct simplified merge-tree regions when `y ≠ c`. -/
theorem adjacent_increasing_region_strict {f : V → ℝ} (hinj : Function.Injective f) {η : ℝ}
    {a b c d x y : V} (hxyK : ({x, y} : Finset V) ∈ K) (hxy : f x < f y)
    (hx : InSimplifiedMergeRegion K f η a b (vertex K x))
    (hy : InSimplifiedMergeRegion K f η c d (vertex K y))
    (hne : (a, b) ≠ (c, d)) (hyc : y ≠ c) :
    f x < f b ∧ f b ≤ f c ∧ f c < f y ∧ f y < f d ∧ MergeTreeLe K f b c := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := adjacent_increasing_region K hinj hxyK hxy hx hy hne
  exact ⟨h1, h2, lt_of_le_of_ne h3 fun h ↦ hyc (hinj h.symm), h4, h5⟩

/-- Preservation of saddle-level isocontour intersections across an edge crossing between
distinct simplified merge-tree regions under `IsEpsBounded`. -/
theorem contours_preserved_at_saddle {f f' : V → ℝ} (hinj : Function.Injective f) {η : ℝ}
    (hbnd : IsEpsBounded K f η f') {a b c d x y s : V}
    (hxyK : ({x, y} : Finset V) ∈ K) (hxy : f x < f y)
    (hx : InSimplifiedMergeRegion K f η a b (vertex K x))
    (hy : InSimplifiedMergeRegion K f η c d (vertex K y))
    (hne : (a, b) ≠ (c, d)) (hs : IsSimplifiedContourTreeNode K f η s)
    (hbs : f b ≤ f s) (hsc : f s ≤ f c) :
    ∃ p : Realization K, p.1.support ⊆ {x, y} ∧ plExtension K f' p = f s := by
  obtain ⟨_, _, hcy, _, _⟩ := adjacent_increasing_region K hinj hxyK hxy hx hy hne
  have hf's : f' s = f s := (hbnd s).1 hs
  have hf'x : f' x < f b := hbnd.lt_upper_of_inMergeRegion K hinj hx
  have hf'y : f c ≤ f' y := by
    rcases eq_or_lt_of_le hcy with hcy_eq | hcy_lt
    · rw [← hinj hcy_eq, (hbnd c).1 (Or.inl hy.1.1)]
    · exact (hbnd.lower_of_inMergeRegion K hinj hy).1 hcy_lt |>.le
  rw [← hf's]
  exact (exists_mem_simplex_plExtension_eq_iff K f' hxyK (f' s)).mpr
    ⟨⟨x, by simp, by linarith⟩, ⟨y, by simp, by linarith⟩⟩

private lemma lt_of_mergeTreeLe_of_isEpsBounded (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {η : ℝ}
    (hbnd : IsEpsBounded K f η f') {s z : V}
    (hs : IsSimplifiedMergeNode K f η s) (hz : MergeTreeLe K f z s) (hz_lt : f z < f s) :
    f' z < f' s := by
  have hf's : f' s = f s := (hbnd s).1 (Or.inl hs)
  rw [hf's]
  by_cases hz_node : IsSimplifiedContourTreeNode K f η z
  · rw [(hbnd z).1 hz_node]
    exact hz_lt
  · have hspec := (hbnd z).2 hz_node
    dsimp only at hspec
    have hlt_b : f' z < f (simplifiedMergeEdge K f η (vertex K z)).2 := hspec.2.1
    suffices hle_s : f (simplifiedMergeEdge K f η (vertex K z)).2 ≤ f s from
      lt_of_lt_of_le hlt_b hle_s
    by_cases hex : ∃ e : V × V, InSimplifiedMergeRegion K f η e.1 e.2 (vertex K z)
    · obtain ⟨e, he⟩ := hex
      rw [simplifiedMergeEdge_eq_of_inRegion K hinj he]
      obtain ⟨_, w, hw_lk, hw_lt, hzw⟩ := hz.resolve_left fun h ↦
        absurd (h ▸ hz_lt) (lt_irrefl _)
      have hs_anc : s ∈ mergeNodeAncestors K f η (vertex K z) :=
        (mem_mergeNodeAncestors_iff K).mpr ⟨hs, by simpa using hz_lt, w,
          (mem_belowLinkVertices_iff K).mpr ⟨hw_lk, hw_lt⟩,
          joinedIn_strictSublevel_of_edgePath K hz_lt hzw⟩
      exact he.2.2.1 s hs_anc
    · have hdef : simplifiedMergeEdge K f η (vertex K z) = (globalMin f, globalMax f) := by
        classical
        change (if h : ∃ e : V × V, InSimplifiedMergeRegion K f η e.1 e.2 (vertex K z) then
          Classical.choose h else (globalMin f, globalMax f)) = _
        exact dite_eq_right_iff.mpr fun h ↦ absurd h hex
      rw [hdef]
      dsimp only
      rcases hs with hs_min | hs_sad | hs_max
      · obtain ⟨_, w, hw_lk, hw_lt, _⟩ := hz.resolve_left fun h ↦
          absurd (h ▸ hz_lt) (lt_irrefl _)
        exact absurd hw_lt (not_lt_of_gt (hs_min.1 w hw_lk))
      · obtain ⟨w₁, _, _, _, _, hpers1, _⟩ := hs_sad
        have hη : η < f (globalMax f) - f (globalMin f) := by
          have h1 := isGlobalMax_globalMax f s
          have h2 := isGlobalMin_globalMin f (compMin K f s w₁)
          linarith
        have hz_max : plExtension K f (vertex K z) < f (globalMax f) := by
          rw [plExtension_vertex]
          exact lt_of_lt_of_le hz_lt (isGlobalMax_globalMax f s)
        obtain ⟨a, b, hab⟩ := exists_inSimplifiedMergeRegion K hconn hinj hη hz_max
        exact False.elim (hex ⟨(a, b), hab⟩)
      · rw [(globalMax_eq_iff hinj s).mpr hs_max]

omit [Fintype V] [Nonempty V] in
private lemma eq_of_edgePath_lt_self {f : V → ℝ} {s y : V}
    (h : EdgePathIn K (fun z ↦ f z < f s) s y) : s = y := by
  have aux : ∀ a, EdgePathIn K (fun z ↦ f z < f s) a y → a = s → s = y := by
    intro a ha
    induction ha using Relation.ReflTransGen.head_induction_on with
    | refl => exact fun h ↦ h.symm
    | @head _ _ hab _ _ =>
      intro has
      rw [has] at hab
      exact absurd hab.1 (lt_irrefl _)
  exact aux s h rfl

omit [Nonempty V] in
private lemma mergeTreeLe_of_edgePath_from {f : V → ℝ} {s x y : V}
    (hxs : MergeTreeLe K f x s) (hxy : EdgePathIn K (fun z ↦ f z < f s) x y) :
    MergeTreeLe K f y s := by
  rcases hxs with rfl | hxs'
  · rw [← eq_of_edgePath_lt_self K hxy]
    exact mergeTreeLe_refl K f x
  · exact mergeTreeLe_of_edgePath_strict K hxy.symm (Or.inr hxs')

/-- Preservation of strict sublevel edge paths descending from a simplified merge node under
`IsEpsBounded`. -/
theorem sublevel_descendant_preserved (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {η : ℝ}
    (hbnd : IsEpsBounded K f η f') {s x u : V}
    (hs : IsSimplifiedMergeNode K f η s) (hxs : MergeTreeLe K f x s)
    (hpath : EdgePathIn K (fun z ↦ f z < f s) x u) :
    EdgePathIn K (fun z ↦ f' z < f' s) x u := by
  by_cases hxu : x = u
  · rw [hxu]
    exact EdgePathIn.refl K _ u
  · have hx_lt : f x < f s := by
      cases hpath using Relation.ReflTransGen.head_induction_on with
      | refl => exact absurd rfl hxu
      | @head a b hab _ => exact hab.1
    clear hxu
    induction hpath with
    | refl => exact EdgePathIn.refl K _ x
    | @tail a b hxa hab ih =>
      have ha_lt : f a < f s := by
        cases hxa with
        | refl => exact hx_lt
        | tail _ h => exact h.2.1
      have has : MergeTreeLe K f a s := mergeTreeLe_of_edgePath_from K hxs hxa
      have hbs : MergeTreeLe K f b s :=
        mergeTreeLe_of_edgePath_from K hxs (hxa.trans (EdgePathIn.single K hab.1 hab.2.1 hab.2.2))
      exact ih.trans (EdgePathIn.single K
        (lt_of_mergeTreeLe_of_isEpsBounded K hconn hinj hbnd hs has ha_lt)
        (lt_of_mergeTreeLe_of_isEpsBounded K hconn hinj hbnd hs hbs hab.2.1) hab.2.2)

/-- Preservation of merge-tree ancestry `MergeTreeLe K f x s` at a simplified merge node `s`
under `IsEpsBounded`. -/
theorem mergeTreeLe_preserved_of_isEpsBounded (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {η : ℝ}
    (hbnd : IsEpsBounded K f η f') {s x : V}
    (hs : IsSimplifiedMergeNode K f η s) (hxs : MergeTreeLe K f x s) :
    MergeTreeLe K f' x s := by
  rcases hxs with rfl | ⟨hx_lt, w, hw_lk, hw_lt, hpath⟩
  · exact mergeTreeLe_refl K f' x
  · have hxs' : MergeTreeLe K f x s := Or.inr ⟨hx_lt, w, hw_lk, hw_lt, hpath⟩
    have hws' : MergeTreeLe K f w s := Or.inr ⟨hw_lt, w, hw_lk, hw_lt, EdgePathIn.refl K _ w⟩
    exact Or.inr ⟨lt_of_mergeTreeLe_of_isEpsBounded K hconn hinj hbnd hs hxs' hx_lt, w, hw_lk,
      lt_of_mergeTreeLe_of_isEpsBounded K hconn hinj hbnd hs hws' hw_lt,
      sublevel_descendant_preserved K hconn hinj hbnd hs hxs' hpath⟩

/-- Preservation of strict sublevel edge paths descending from a simplified merge node under
`IsEpsBounded` for any strict total order `lt'` extending `<` on `f'`. -/
theorem sublevel_descendant_preserved_by (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {lt' : V → V → Prop}
    (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v) {η : ℝ}
    (hbnd : IsEpsBounded K f η f') {s x u : V}
    (hs : IsSimplifiedMergeNode K f η s) (hxs : MergeTreeLe K f x s)
    (hpath : EdgePathIn K (fun z ↦ f z < f s) x u) :
    EdgePathIn K (fun z ↦ lt' z s) x u :=
  edgePath_mono K (fun _ hz ↦ hlt' hz)
    (sublevel_descendant_preserved K hconn hinj hbnd hs hxs hpath)

/-- Preservation of merge-tree ancestry `MergeTreeLeBy K lt' x s` at a simplified merge node `s`
under `IsEpsBounded` for any strict total order `lt'` extending `<` on `f'`. -/
theorem mergeTreeLeBy_preserved_of_isEpsBounded (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {lt' : V → V → Prop}
    (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v) {η : ℝ}
    (hbnd : IsEpsBounded K f η f') {s x : V}
    (hs : IsSimplifiedMergeNode K f η s) (hxs : MergeTreeLe K f x s) :
    MergeTreeLeBy K lt' x s := by
  rcases mergeTreeLe_preserved_of_isEpsBounded K hconn hinj hbnd hs hxs with
    rfl | ⟨hx_lt, w, hw_lk, hw_lt, hpath⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hlt' hx_lt, w, hw_lk, hlt' hw_lt, edgePath_mono K (fun _ hz ↦ hlt' hz) hpath⟩

/-- Dual of `sublevel_descendant_preserved` for superlevel edge paths descending from a
simplified split node under `IsEpsBounded`. -/
theorem superlevel_descendant_preserved (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {η : ℝ}
    (hbnd : IsEpsBounded K f η f') {s x u : V}
    (hs : IsSimplifiedSplitNode K f η s) (hxs : MergeTreeLe K (fun z ↦ -f z) x s)
    (hpath : EdgePathIn K (fun z ↦ f s < f z) x u) :
    EdgePathIn K (fun z ↦ f' s < f' z) x u :=
  edgePath_mono K (fun _ h ↦ by linarith)
    (sublevel_descendant_preserved K hconn (fun _ _ h ↦ hinj (neg_inj.mp h))
      (isEpsBounded_neg K hbnd) hs hxs (edgePath_mono K (fun _ h ↦ by linarith) hpath))

/-- Dual of `mergeTreeLe_preserved_of_isEpsBounded` for split-tree ancestry
`MergeTreeLe K (fun z ↦ -f z) x s` at a simplified split node `s`. -/
theorem splitTreeLe_preserved_of_isEpsBounded (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {η : ℝ}
    (hbnd : IsEpsBounded K f η f') {s x : V}
    (hs : IsSimplifiedSplitNode K f η s) (hxs : MergeTreeLe K (fun z ↦ -f z) x s) :
    MergeTreeLe K (fun z ↦ -f' z) x s :=
  mergeTreeLe_preserved_of_isEpsBounded K hconn (fun _ _ h ↦ hinj (neg_inj.mp h))
    (isEpsBounded_neg K hbnd) hs hxs

/-- Dual of `sublevel_descendant_preserved_by` for superlevel edge paths under `lt'`. -/
theorem superlevel_descendant_preserved_by (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {lt' : V → V → Prop}
    (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v) {η : ℝ}
    (hbnd : IsEpsBounded K f η f') {s x u : V}
    (hs : IsSimplifiedSplitNode K f η s) (hxs : MergeTreeLe K (fun z ↦ -f z) x s)
    (hpath : EdgePathIn K (fun z ↦ f s < f z) x u) :
    EdgePathIn K (fun z ↦ lt' s z) x u :=
  edgePath_mono K (fun _ hz ↦ hlt' hz)
    (superlevel_descendant_preserved K hconn hinj hbnd hs hxs hpath)

/-- Dual of `mergeTreeLeBy_preserved_of_isEpsBounded` for split-tree ancestry under `lt'`. -/
theorem splitTreeLeBy_preserved_of_isEpsBounded (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {lt' : V → V → Prop}
    (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v) {η : ℝ}
    (hbnd : IsEpsBounded K f η f') {s x : V}
    (hs : IsSimplifiedSplitNode K f η s) (hxs : MergeTreeLe K (fun z ↦ -f z) x s) :
    MergeTreeLeBy K (fun u v ↦ lt' v u) x s :=
  mergeTreeLeBy_preserved_of_isEpsBounded K hconn (f' := fun z ↦ -f' z)
    (lt' := fun u v ↦ lt' v u) (fun _ _ h ↦ hinj (neg_inj.mp h))
    (fun h ↦ hlt' (neg_lt_neg_iff.mp h)) (isEpsBounded_neg K hbnd) hs hxs

omit [Fintype V] [Nonempty V] in
private lemma exists_max_on_edgePath_mem (f : V → ℝ) {P : V → Prop} {u v : V}
    (hu : P u) (h : EdgePathIn K P u v) :
    ∃ s : V, P s ∧ f u ≤ f s ∧ f v ≤ f s ∧
      EdgePathIn K (fun z ↦ f z ≤ f s) u s ∧ EdgePathIn K (fun z ↦ f z ≤ f s) u v := by
  induction h with
  | refl => exact ⟨u, hu, le_rfl, le_rfl, EdgePathIn.refl K _ u, EdgePathIn.refl K _ u⟩
  | @tail a b hab hbc ih =>
    obtain ⟨s₁, hPs₁, hus₁, has₁, hus_path, huv_path⟩ := ih
    rcases le_total (f b) (f s₁) with hbs₁ | hs₁b
    · exact ⟨s₁, hPs₁, hus₁, hbs₁, hus_path,
        huv_path.trans (EdgePathIn.single K has₁ hbs₁ hbc.2.2)⟩
    · exact ⟨b, hbc.2.1, le_trans hus₁ hs₁b, le_rfl,
        (edgePath_mono K (fun _ hz ↦ le_trans hz hs₁b) huv_path).trans
          (EdgePathIn.single K (le_trans has₁ hs₁b) le_rfl hbc.2.2),
        (edgePath_mono K (fun _ hz ↦ le_trans hz hs₁b) huv_path).trans
          (EdgePathIn.single K (le_trans has₁ hs₁b) le_rfl hbc.2.2)⟩

private lemma exists_mergeRegion_of_lt_of_gt_isEpsBounded (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {η : ℝ}
    (hbnd : IsEpsBounded K f η f') {s z : V}
    (hs : IsSimplifiedMergeNode K f η s) (hf'z : f' z ≤ f s) (hsz : f s < f z) :
    ∃ a b : V, InSimplifiedMergeRegion K f η a b (vertex K z) ∧ f a < f' z := by
  have hz_not : ¬ IsSimplifiedContourTreeNode K f η z := fun h ↦ by
    have := (hbnd z).1 h
    linarith
  have hspec := (hbnd z).2 hz_not
  dsimp only at hspec
  set e := simplifiedMergeEdge K f η (vertex K z)
  have haz_lt : f e.1 < f z := by
    by_contra hle
    linarith [hspec.2.2.2.1 (not_lt.mp hle)]
  have haz_f' : f e.1 < f' z := hspec.2.2.1 haz_lt
  by_cases hex : ∃ e' : V × V, InSimplifiedMergeRegion K f η e'.1 e'.2 (vertex K z)
  · obtain ⟨e', he'⟩ := hex
    have heq := simplifiedMergeEdge_eq_of_inRegion K hinj he'
    exact ⟨e'.1, e'.2, he', (congrArg Prod.fst heq) ▸ haz_f'⟩
  · have hz_lt_max : plExtension K f (vertex K z) < f (globalMax f) := by
      rw [plExtension_vertex]
      exact lt_of_le_of_ne (isGlobalMax_globalMax f z)
        fun h ↦ hz_not (Or.inl (Or.inr (Or.inr fun v ↦ h ▸ isGlobalMax_globalMax f v)))
    have hη : η < f (globalMax f) - f (globalMin f) := by
      rcases hs with hs_min | hs_sad | hs_max
      · have hdeath := elderDeath_gt_of_ne K hconn hinj hs_min.1
          ⟨z, fun h ↦ absurd (h ▸ hsz) (lt_irrefl _)⟩
        have h1 := isGlobalMax_globalMax f (elderDeath K f s)
        have h2 := isGlobalMin_globalMin f s
        have hmp := hs_min.2
        rw [minPersistence_def] at hmp
        linarith
      · obtain ⟨w₁, _, _, _, _, hpers1, _⟩ := hs_sad
        have h1 := isGlobalMax_globalMax f s
        have h2 := isGlobalMin_globalMin f (compMin K f s w₁)
        linarith
      · exact absurd (lt_of_lt_of_le hsz (hs_max z)) (lt_irrefl _)
    obtain ⟨a, b, hab⟩ := exists_inSimplifiedMergeRegion K hconn hinj hη hz_lt_max
    exact False.elim (hex ⟨(a, b), hab⟩)

/-- Separation of distinct connected components of `f⁻¹(-∞, f s)` at a simplified merge node
`s` along closed sublevel paths avoiding `s` under `IsEpsBounded`. -/
theorem sublevel_components_separated_le_ne (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {η : ℝ}
    (hbnd : IsEpsBounded K f η f') {s x y : V}
    (hs : IsSimplifiedMergeNode K f η s) (hxs : MergeTreeLe K f x s)
    (hx : f x < f s) (hnot : ¬ EdgePathIn K (fun z ↦ f z < f s) x y) :
    ¬ EdgePathIn K (fun z ↦ f' z ≤ f' s ∧ z ≠ s) x y := by
  intro hpath'
  have hf's : f' s = f s := (hbnd s).1 (Or.inl hs)
  rw [hf's] at hpath'
  have hf'x : f' x < f s :=
    (lt_of_mergeTreeLe_of_isEpsBounded K hconn hinj hbnd hs hxs hx).trans_eq hf's
  have hx_ne : x ≠ s := fun h ↦ absurd (h ▸ hx) (lt_irrefl _)
  obtain ⟨z, ⟨hz_f', hz_ne⟩, _, _, hxz_le, hxy_le⟩ :=
    exists_max_on_edgePath_mem K f (P := fun z ↦ f' z ≤ f s ∧ z ≠ s) ⟨hf'x.le, hx_ne⟩ hpath'
  have hsz : f s < f z := by
    by_contra hle
    rcases eq_or_lt_of_le (not_lt.mp hle) with hzs_eq | hzs_lt
    · exact hz_ne (hinj hzs_eq)
    · exact hnot (edgePath_mono K (fun _ hw ↦ lt_of_le_of_lt hw hzs_lt) hxy_le)
  obtain ⟨a, b, hz_reg, haz_f'⟩ :=
    exists_mergeRegion_of_lt_of_gt_isEpsBounded K hconn hinj hbnd hs hz_f' hsz
  have has : f a < f s := lt_of_lt_of_le haz_f' hz_f'
  have hzb : f z < f b := by simpa using hz_reg.lt_upper
  have hsb : f s < f b := lt_trans hsz hzb
  have hx_join_z : JoinedIn (strictSublevelSet K f (f b)) (vertex K x) (vertex K z) :=
    joinedIn_strictSublevel_of_edgePath K (lt_trans hx hsb)
      (edgePath_mono K (fun _ hw ↦ lt_of_le_of_lt hw hzb) hxz_le)
  obtain ⟨_, hb_anc_x⟩ := inSimplifiedMergeRegion_sublevel_joinedIn_point K hz_reg hx_join_z.symm
  obtain ⟨_, w_x, hw_x_lk, hw_x_lt, hxw_x⟩ := hxs.resolve_left fun h ↦
    absurd (h ▸ hx) (lt_irrefl _)
  have hs_anc_x : s ∈ mergeNodeAncestors K f η (vertex K x) :=
    (mem_mergeNodeAncestors_iff K).mpr ⟨hs, by simpa using hx, w_x,
      (mem_belowLinkVertices_iff K).mpr ⟨hw_x_lk, hw_x_lt⟩,
      joinedIn_strictSublevel_of_edgePath K hx hxw_x⟩
  have hsb_mt : MergeTreeLe K f s b :=
    mergeNodeAncestors_chain_of_le K hinj hs_anc_x hb_anc_x hsb.le
  have hs_sad : IsSimplifiedJoinSaddle K f η s := by
    rcases hs with hs_min | hs_sad | hs_max
    · exact absurd hw_x_lt (not_lt_of_gt (hs_min.1 w_x hw_x_lk))
    · exact hs_sad
    · exact absurd (lt_of_lt_of_le hsb (hs_max b)) (lt_irrefl _)
  have hxs_join_b : JoinedIn (strictSublevelSet K f (f b)) (vertex K x) (vertex K s) :=
    joinedIn_strictSublevel_of_edgePath K (lt_trans hx hsb)
      ((edgePath_mono K (fun _ hw ↦ lt_trans hw hsb) hxw_x).trans
        (EdgePathIn.single K (lt_trans hw_x_lt hsb) hsb
          (Finset.pair_comm s w_x ▸ ((mem_linkVertices_iff K).mp hw_x_lk).2)))
  obtain ⟨w_b, _, hzw_b, haw_b⟩ := exists_joinedIn_lower_of_inSimplifiedMergeRegion_joinedIn
    K hinj hz_reg ⟨s, hs, hsb_mt, hsb, hxs_join_b.symm⟩ hx_join_z
  have has_join_b : JoinedIn (strictSublevelSet K f (f b)) (vertex K a) (vertex K s) :=
    (((haw_b.trans hzw_b.symm).trans hx_join_z.symm).trans hxs_join_b)
  rcases mergeTreeLe_of_isSimplifiedMergeEdge_joinedIn K hinj hz_reg.1 hs_sad hsb_mt hsb
    has_join_b with has_mt | hsa_mt
  · rcases ((isSimplifiedMergeEdge_iff K).mp hz_reg.1).2.2.2.2 s hs has_mt hsb_mt with h | h
    · exact absurd (h ▸ has) (lt_irrefl _)
    · exact absurd (h ▸ hsb) (lt_irrefl _)
  · exact absurd (mergeTreeLe_le K hsa_mt) (not_le_of_gt has)

/-- Separation of distinct connected components of `f⁻¹(-∞, f s)` at a simplified merge node
`s` under `IsEpsBounded`. -/
theorem sublevel_components_separated (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {η : ℝ}
    (hbnd : IsEpsBounded K f η f') {s x y : V}
    (hs : IsSimplifiedMergeNode K f η s) (hxs : MergeTreeLe K f x s)
    (hx : f x < f s) (hnot : ¬ EdgePathIn K (fun z ↦ f z < f s) x y) :
    ¬ EdgePathIn K (fun z ↦ f' z < f' s) x y :=
  fun h ↦ sublevel_components_separated_le_ne K hconn hinj hbnd hs hxs hx hnot
    (edgePath_mono K (fun _ hz ↦ ⟨hz.le, fun hne ↦ absurd (hne ▸ hz) (lt_irrefl _)⟩) h)

/-- Separation of distinct connected components under any strict total order `lt'` extending `<`
on `f'`. -/
theorem sublevel_components_separated_by (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {lt' : V → V → Prop} [IsStrictTotalOrder V lt']
    (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v) {η : ℝ}
    (hbnd : IsEpsBounded K f η f') {s x y : V}
    (hs : IsSimplifiedMergeNode K f η s) (hxs : MergeTreeLe K f x s)
    (hx : f x < f s) (hnot : ¬ EdgePathIn K (fun z ↦ f z < f s) x y) :
    ¬ EdgePathIn K (fun z ↦ lt' z s) x y :=
  fun h ↦ sublevel_components_separated_le_ne K hconn hinj hbnd hs hxs hx hnot
    (edgePath_mono K (fun _ hz ↦ ⟨le_of_lt_extend (f := f') (lt := lt') (fun {_ _} hlt ↦ hlt' hlt)
      hz, fun hne ↦ irrefl_of lt' s (hne ▸ hz)⟩) h)

/-- Dual of `sublevel_components_separated` for superlevel connected components at a
simplified split node under `IsEpsBounded`. -/
theorem superlevel_components_separated (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {η : ℝ}
    (hbnd : IsEpsBounded K f η f') {s x y : V}
    (hs : IsSimplifiedSplitNode K f η s) (hxs : MergeTreeLe K (fun z ↦ -f z) x s)
    (hx : f s < f x) (hnot : ¬ EdgePathIn K (fun z ↦ f s < f z) x y) :
    ¬ EdgePathIn K (fun z ↦ f' s < f' z) x y :=
  fun h ↦ sublevel_components_separated K hconn (fun _ _ h ↦ hinj (neg_inj.mp h))
    (isEpsBounded_neg K hbnd) hs hxs (neg_lt_neg hx)
    (fun h' ↦ hnot (edgePath_mono K (fun _ hlt ↦ by linarith) h'))
    (edgePath_mono K (fun _ hlt ↦ by linarith) h)

/-- Dual of `sublevel_components_separated_by` for superlevel connected components under `lt'`. -/
theorem superlevel_components_separated_by (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {lt' : V → V → Prop} [IsStrictTotalOrder V lt']
    (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v) {η : ℝ}
    (hbnd : IsEpsBounded K f η f') {s x y : V}
    (hs : IsSimplifiedSplitNode K f η s) (hxs : MergeTreeLe K (fun z ↦ -f z) x s)
    (hx : f s < f x) (hnot : ¬ EdgePathIn K (fun z ↦ f s < f z) x y) :
    ¬ EdgePathIn K (fun z ↦ lt' s z) x y :=
  fun h ↦ sublevel_components_separated_by K hconn (f' := fun z ↦ -f' z)
    (lt' := fun u v ↦ lt' v u) (fun _ _ h ↦ hinj (neg_inj.mp h))
    (fun hlt ↦ hlt' (neg_lt_neg_iff.mp hlt)) (isEpsBounded_neg K hbnd) hs hxs (neg_lt_neg hx)
    (fun h' ↦ hnot (edgePath_mono K (fun _ hlt ↦ by linarith) h')) h

end ContourTreeLemmas

end Papers.arxiv_2610_12371
