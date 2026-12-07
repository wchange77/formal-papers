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
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Sym.Sym2
public import Mathlib.Topology.Connected.PathConnected
public import Papers.arxiv_2610_12371.SimplifiedMergeTree
public import Papers.arxiv_2610_12371.SimulationOfSimplicity

import Mathlib.Tactic.Linarith

/-!
# Split Trees, Augmented Trees, and Leaf-Peeling Contour Trees

Formalizes simplified split trees, augmented merge and split trees, and Carr–Snoeyink–Axen
leaf-peeling contour trees (with immediate-child degree checks and tie-breaking `*By` / `*SOS`
variants) on piecewise-linear scalar fields from Sections 2.2, 3.2, and A.4.1 of Gorski, Liang,
Guo, and Wang (`arXiv:2610.12371v1`).

## Main declarations

- `Papers.arxiv_2610_12371.isConnectedComplex_of_simplyConnectedSpace`: simple connectivity of
  `Realization K` implies 1-skeleton connectivity `IsConnectedComplex K`.
- `Papers.arxiv_2610_12371.IsSimplifiedSplitNode`, `IsSimplifiedSplitNodeBy`,
  `Papers.arxiv_2610_12371.IsSimplifiedSplitEdge`, `IsSimplifiedSplitEdgeBy`,
  `Papers.arxiv_2610_12371.InSimplifiedSplitRegion`, `InSimplifiedSplitRegionVBy`,
  `Papers.arxiv_2610_12371.simplifiedSplitEdge`, `simplifiedSplitEdgeVBy`: dual split-tree
  nodes, edges, and segmentation regions.
- `Papers.arxiv_2610_12371.IsSimplifiedContourTreeNode`, `IsSimplifiedContourTreeNodeBy`,
  `Papers.arxiv_2610_12371.AugMergeLe`, `AugMergeLeBy`,
  `Papers.arxiv_2610_12371.AugSplitLe`, `AugSplitLeBy`,
  `Papers.arxiv_2610_12371.contourTreeEdges`, `contourTreeEdgesBy`, `contourTreeEdgesSOS`,
  `Papers.arxiv_2610_12371.contourTreeEdges_congr`, `contourTreeEdgesBy_congr`: augmented
  merge/split tree posets and Carr–Snoeyink–Axen leaf-peeling contour tree construction.
-/

@[expose] public section

open AbstractSimplicialComplex Set

namespace Papers.arxiv_2610_12371

section SimplyConnectedHelpers

/-- Any simplicial complex with simply connected geometric realization has nonempty vertex set. -/
theorem nonempty_of_simplyConnectedSpace {V : Type*} (K : AbstractSimplicialComplex V)
    [SimplyConnectedSpace (Realization K)] : Nonempty V := by
  obtain ⟨x⟩ := (inferInstance : PathConnectedSpace (Realization K)).nonempty
  obtain ⟨v, _⟩ := (K.isRelLowerSet_faces (support_mem K x)).1
  exact ⟨v⟩

/-- Any simplicial complex with simply connected geometric realization is 1-skeleton connected. -/
theorem isConnectedComplex_of_simplyConnectedSpace {V : Type*} (K : AbstractSimplicialComplex V)
    [DecidableEq V] [SimplyConnectedSpace (Realization K)] : IsConnectedComplex K := by
  intro u v
  obtain ⟨γ⟩ := PathConnectedSpace.joined (vertex K u) (vertex K v)
  have hj : JoinedIn (sublevelSet K (fun _ ↦ 0) 0) (vertex K u) (vertex K v) :=
    ⟨γ, fun _ ↦ plExtension_le_of_forall_le K fun _ _ ↦ le_rfl⟩
  exact edgePath_mono K (fun _ _ ↦ trivial) (edgePath_of_joinedIn_sublevel K hj)

end SimplyConnectedHelpers

section SplitTreeAndContourTree

variable {V : Type*} (K : AbstractSimplicialComplex V) [DecidableEq V] [Fintype V]

/-- A local maximum `m` is a node of the `ε`-simplified split tree `M_ε(-f)` if its Elder Rule
persistence in `-f` strictly exceeds `ε`. -/
def IsSimplifiedMax [Nonempty V] (f : V → ℝ) (ε : ℝ) (m : V) : Prop :=
  IsSimplifiedMin K (fun v ↦ -f v) ε m

/-- Definitional equation for `IsSimplifiedMax`. -/
theorem isSimplifiedMax_def [Nonempty V] (f : V → ℝ) (ε : ℝ) (m : V) :
    IsSimplifiedMax K f ε m ↔ IsSimplifiedMin K (fun v ↦ -f v) ε m :=
  Iff.rfl

/-- Characterization of `IsSimplifiedMax`. -/
@[simp, grind =]
theorem isSimplifiedMax_iff [Nonempty V] {f : V → ℝ} {ε : ℝ} {m : V} :
    IsSimplifiedMax K f ε m ↔ IsSimplifiedMin K (fun v ↦ -f v) ε m :=
  Iff.rfl

/-- A vertex `s` is a split saddle of the `ε`-simplified split tree `M_ε(-f)` if at least two
distinct connected components of `f⁻¹(f(s), ∞)` meeting `Lk⁺(s)` have branch persistence
`f(compMin K (-f) s wᵢ) - f(s) > ε`. -/
def IsSimplifiedSplitSaddle (f : V → ℝ) (ε : ℝ) (s : V) : Prop :=
  IsSimplifiedJoinSaddle K (fun v ↦ -f v) ε s

/-- Definitional equation for `IsSimplifiedSplitSaddle`. -/
theorem isSimplifiedSplitSaddle_def (f : V → ℝ) (ε : ℝ) (s : V) :
    IsSimplifiedSplitSaddle K f ε s ↔ IsSimplifiedJoinSaddle K (fun v ↦ -f v) ε s :=
  Iff.rfl

/-- Characterization of `IsSimplifiedSplitSaddle`. -/
@[simp, grind =]
theorem isSimplifiedSplitSaddle_iff {f : V → ℝ} {ε : ℝ} {s : V} :
    IsSimplifiedSplitSaddle K f ε s ↔ IsSimplifiedJoinSaddle K (fun v ↦ -f v) ε s :=
  Iff.rfl

/-- Every simplified split saddle is a split saddle. -/
theorem IsSimplifiedSplitSaddle.isSplitSaddle {f : V → ℝ} {ε : ℝ} {s : V}
    (hs : IsSimplifiedSplitSaddle K f ε s) : IsSplitSaddle K f s :=
  IsSimplifiedJoinSaddle.isJoinSaddle K hs

/-- A vertex `v` is a node of the `ε`-simplified split tree `M_ε(-f)` if it is a surviving local
maximum, a surviving split saddle, or the global minimum root. -/
def IsSimplifiedSplitNode [Nonempty V] (f : V → ℝ) (ε : ℝ) (v : V) : Prop :=
  IsSimplifiedMergeNode K (fun v ↦ -f v) ε v

/-- Definitional equation for `IsSimplifiedSplitNode`. -/
theorem isSimplifiedSplitNode_def [Nonempty V] (f : V → ℝ) (ε : ℝ) (v : V) :
    IsSimplifiedSplitNode K f ε v ↔ IsSimplifiedMergeNode K (fun v ↦ -f v) ε v :=
  Iff.rfl

/-- Characterization of `IsSimplifiedSplitNode`. -/
@[simp, grind =]
theorem isSimplifiedSplitNode_iff [Nonempty V] {f : V → ℝ} {ε : ℝ} {v : V} :
    IsSimplifiedSplitNode K f ε v ↔ IsSimplifiedMergeNode K (fun v ↦ -f v) ε v :=
  Iff.rfl

/-- Directed edge `(c, d)` of `M_ε(-f)` oriented with `f c < f d` (`d` descends from `c` in
the split tree `M_ε(-f)`). -/
def IsSimplifiedSplitEdge [Nonempty V] (f : V → ℝ) (ε : ℝ) (c d : V) : Prop :=
  IsSimplifiedMergeEdge K (fun v ↦ -f v) ε d c

/-- Definitional equation for `IsSimplifiedSplitEdge`. -/
theorem isSimplifiedSplitEdge_def [Nonempty V] (f : V → ℝ) (ε : ℝ) (c d : V) :
    IsSimplifiedSplitEdge K f ε c d ↔ IsSimplifiedMergeEdge K (fun v ↦ -f v) ε d c :=
  Iff.rfl

/-- Characterization of `IsSimplifiedSplitEdge`. -/
@[simp, grind =]
theorem isSimplifiedSplitEdge_iff [Nonempty V] {f : V → ℝ} {ε : ℝ} {c d : V} :
    IsSimplifiedSplitEdge K f ε c d ↔ IsSimplifiedMergeEdge K (fun v ↦ -f v) ε d c :=
  Iff.rfl

/-- Every directed edge `(c, d)` of `M_ε(-f)` satisfies `f c < f d`. -/
theorem IsSimplifiedSplitEdge.lt [Nonempty V] {f : V → ℝ} {ε : ℝ} {c d : V}
    (he : IsSimplifiedSplitEdge K f ε c d) : f c < f d :=
  neg_lt_neg_iff.mp (IsSimplifiedMergeEdge.lt K he)

/-- Split-tree-induced segmentation region `π⁻¹_{M_ε(-f)}(c, d)` on `Realization K`. -/
def InSimplifiedSplitRegion [Nonempty V] (f : V → ℝ) (ε : ℝ) (c d : V)
    (p : Realization K) : Prop :=
  InSimplifiedMergeRegion K (fun v ↦ -f v) ε d c p

/-- Definitional equation for `InSimplifiedSplitRegion`. -/
theorem inSimplifiedSplitRegion_def [Nonempty V] (f : V → ℝ) (ε : ℝ) (c d : V)
    (p : Realization K) :
    InSimplifiedSplitRegion K f ε c d p ↔ InSimplifiedMergeRegion K (fun v ↦ -f v) ε d c p :=
  Iff.rfl

/-- Every point in `InSimplifiedSplitRegion K f ε c d` satisfies `f c < plExtension K f p`. -/
theorem InSimplifiedSplitRegion.gt_lower [Nonempty V] {f : V → ℝ} {ε : ℝ} {c d : V}
    {p : Realization K} (hp : InSimplifiedSplitRegion K f ε c d p) :
    f c < plExtension K f p := by
  have h := InSimplifiedMergeRegion.lt_upper K hp
  rw [plExtension_neg] at h
  linarith

/-- Every vertex in `InSimplifiedSplitRegion K f ε c d` descends from `c` in the split tree
ancestor order `MergeTreeLe K (fun v ↦ -f v)`. -/
theorem InSimplifiedSplitRegion.splitTreeLe [Nonempty V] {f : V → ℝ} {ε : ℝ} {c d x : V}
    (hx : InSimplifiedSplitRegion K f ε c d (vertex K x)) :
    MergeTreeLe K (fun v ↦ -f v) x c :=
  InSimplifiedMergeRegion.mergeTreeLe K hx

/-- Canonical simplified split-tree edge `(c, d)` (`f c < f d`) containing `p : Realization K`. -/
noncomputable def simplifiedSplitEdge [Nonempty V] (f : V → ℝ) (ε : ℝ)
    (p : Realization K) : V × V :=
  let e := simplifiedMergeEdge K (fun v ↦ -f v) ε p
  (e.2, e.1)

/-- For every split-tree edge `(c, d)`, `vertex K d` lies in `InSimplifiedSplitRegion K f ε c d`. -/
theorem inSimplifiedSplitRegion_of_edge [Nonempty V] {f : V → ℝ}
    (hinj : Function.Injective f) {ε : ℝ} {c d : V}
    (he : IsSimplifiedSplitEdge K f ε c d) :
    InSimplifiedSplitRegion K f ε c d (vertex K d) :=
  inSimplifiedMergeRegion_of_edge K (fun _ _ h ↦ hinj (neg_inj.mp h)) he

/-- For every split-tree edge `(c, d)`, `simplifiedSplitEdge K f ε (vertex K d) = (c, d)`. -/
theorem simplifiedSplitEdge_of_edge [Nonempty V] {f : V → ℝ}
    (hinj : Function.Injective f) {ε : ℝ} {c d : V}
    (he : IsSimplifiedSplitEdge K f ε c d) :
    simplifiedSplitEdge K f ε (vertex K d) = (c, d) := by
  dsimp [simplifiedSplitEdge]
  rw [simplifiedMergeEdge_of_edge K (fun _ _ h ↦ hinj (neg_inj.mp h)) he]

/-- A vertex `v` is a node of the `ε`-simplified contour tree `T_ε(f)` if it is a node of either
`M_ε(f)` or `M_ε(-f)`. -/
def IsSimplifiedContourTreeNode [Nonempty V] (f : V → ℝ) (ε : ℝ) (v : V) : Prop :=
  IsSimplifiedMergeNode K f ε v ∨ IsSimplifiedSplitNode K f ε v

/-- Definitional equation for `IsSimplifiedContourTreeNode`. -/
theorem isSimplifiedContourTreeNode_def [Nonempty V] (f : V → ℝ) (ε : ℝ) (v : V) :
    IsSimplifiedContourTreeNode K f ε v ↔
      IsSimplifiedMergeNode K f ε v ∨ IsSimplifiedSplitNode K f ε v :=
  Iff.rfl

/-- Characterization of `IsSimplifiedContourTreeNode`. -/
@[simp, grind =]
theorem isSimplifiedContourTreeNode_iff [Nonempty V] {f : V → ℝ} {ε : ℝ} {v : V} :
    IsSimplifiedContourTreeNode K f ε v ↔
      IsSimplifiedMergeNode K f ε v ∨ IsSimplifiedSplitNode K f ε v :=
  Iff.rfl

/-- Finite set of nodes of the `ε`-simplified contour tree `T_ε(f)`. -/
noncomputable def simplifiedContourTreeNodes [Nonempty V] (f : V → ℝ) (ε : ℝ) : Finset V := by
  classical
  exact Finset.univ.filter (IsSimplifiedContourTreeNode K f ε)

/-- Membership in `simplifiedContourTreeNodes`. -/
@[simp, grind =]
theorem mem_simplifiedContourTreeNodes_iff [Nonempty V] {f : V → ℝ} {ε : ℝ} {v : V} :
    v ∈ simplifiedContourTreeNodes K f ε ↔ IsSimplifiedContourTreeNode K f ε v := by
  classical
  simp [simplifiedContourTreeNodes]

/-- Lower endpoint of `x` in the augmented merge tree `M_ε(f)`. -/
noncomputable def augMergeLower [Nonempty V] (f : V → ℝ) (ε : ℝ) (x : V) : V := by
  classical
  exact if IsSimplifiedMergeNode K f ε x then x else (simplifiedMergeEdge K f ε (vertex K x)).1

/-- Upper endpoint of `x` in the augmented merge tree `M_ε(f)`. -/
noncomputable def augMergeUpper [Nonempty V] (f : V → ℝ) (ε : ℝ) (x : V) : V := by
  classical
  exact if IsSimplifiedMergeNode K f ε x then x else (simplifiedMergeEdge K f ε (vertex K x)).2

/-- Ancestor partial order on the augmented merge tree `M_ε(f)` obtained by subdividing edges of
`M_ε(f)` with nodes of `M_ε(-f)`. -/
def AugMergeLe [Nonempty V] (f : V → ℝ) (ε : ℝ) (u v : V) : Prop :=
  u = v ∨
    (¬ IsSimplifiedMergeNode K f ε u ∧ ¬ IsSimplifiedMergeNode K f ε v ∧
      simplifiedMergeEdge K f ε (vertex K u) = simplifiedMergeEdge K f ε (vertex K v) ∧
      f u < f v) ∨
    MergeTreeLe K f (augMergeUpper K f ε u) (augMergeLower K f ε v)

/-- Lower endpoint (in `-f` orientation) of `x` in the augmented split tree `M_ε(-f)`. -/
noncomputable def augSplitLower [Nonempty V] (f : V → ℝ) (ε : ℝ) (x : V) : V := by
  classical
  exact if IsSimplifiedSplitNode K f ε x then x else (simplifiedSplitEdge K f ε (vertex K x)).2

/-- Upper endpoint (in `-f` orientation) of `x` in the augmented split tree `M_ε(-f)`. -/
noncomputable def augSplitUpper [Nonempty V] (f : V → ℝ) (ε : ℝ) (x : V) : V := by
  classical
  exact if IsSimplifiedSplitNode K f ε x then x else (simplifiedSplitEdge K f ε (vertex K x)).1

/-- Ancestor partial order on the augmented split tree `M_ε(-f)`. -/
def AugSplitLe [Nonempty V] (f : V → ℝ) (ε : ℝ) (u v : V) : Prop :=
  u = v ∨
    (¬ IsSimplifiedSplitNode K f ε u ∧ ¬ IsSimplifiedSplitNode K f ε v ∧
      simplifiedSplitEdge K f ε (vertex K u) = simplifiedSplitEdge K f ε (vertex K v) ∧
      f v < f u) ∨
    MergeTreeLe K (fun z ↦ -f z) (augSplitUpper K f ε u) (augSplitLower K f ε v)

/-- Definitional equation for `AugMergeLe`. -/
theorem augMergeLe_def [Nonempty V] (f : V → ℝ) (ε : ℝ) (u v : V) :
    AugMergeLe K f ε u v ↔
      u = v ∨
        (¬ IsSimplifiedMergeNode K f ε u ∧ ¬ IsSimplifiedMergeNode K f ε v ∧
          simplifiedMergeEdge K f ε (vertex K u) = simplifiedMergeEdge K f ε (vertex K v) ∧
          f u < f v) ∨
        MergeTreeLe K f (augMergeUpper K f ε u) (augMergeLower K f ε v) :=
  Iff.rfl

/-- Definitional equation for `AugSplitLe`. -/
theorem augSplitLe_def [Nonempty V] (f : V → ℝ) (ε : ℝ) (u v : V) :
    AugSplitLe K f ε u v ↔
      u = v ∨
        (¬ IsSimplifiedSplitNode K f ε u ∧ ¬ IsSimplifiedSplitNode K f ε v ∧
          simplifiedSplitEdge K f ε (vertex K u) = simplifiedSplitEdge K f ε (vertex K v) ∧
          f v < f u) ∨
        MergeTreeLe K (fun z ↦ -f z) (augSplitUpper K f ε u) (augSplitLower K f ε v) :=
  Iff.rfl

/-- At a merge-tree node `x`, `augMergeLower K f ε x = x`. -/
theorem augMergeLower_of_node [Nonempty V] {f : V → ℝ} {ε : ℝ} {x : V}
    (hx : IsSimplifiedMergeNode K f ε x) : augMergeLower K f ε x = x := by
  classical exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Outside merge nodes, `augMergeLower` equals `(simplifiedMergeEdge K f ε (vertex K x)).1`. -/
theorem augMergeLower_of_not_node [Nonempty V] {f : V → ℝ} {ε : ℝ} {x : V}
    (hx : ¬ IsSimplifiedMergeNode K f ε x) :
    augMergeLower K f ε x = (simplifiedMergeEdge K f ε (vertex K x)).1 := by
  classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- At a merge-tree node `x`, `augMergeUpper K f ε x = x`. -/
theorem augMergeUpper_of_node [Nonempty V] {f : V → ℝ} {ε : ℝ} {x : V}
    (hx : IsSimplifiedMergeNode K f ε x) : augMergeUpper K f ε x = x := by
  classical exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Outside merge nodes, `augMergeUpper` equals `(simplifiedMergeEdge K f ε (vertex K x)).2`. -/
theorem augMergeUpper_of_not_node [Nonempty V] {f : V → ℝ} {ε : ℝ} {x : V}
    (hx : ¬ IsSimplifiedMergeNode K f ε x) :
    augMergeUpper K f ε x = (simplifiedMergeEdge K f ε (vertex K x)).2 := by
  classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- At a split-tree node `x`, `augSplitLower K f ε x = x`. -/
theorem augSplitLower_of_node [Nonempty V] {f : V → ℝ} {ε : ℝ} {x : V}
    (hx : IsSimplifiedSplitNode K f ε x) : augSplitLower K f ε x = x := by
  classical exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Outside split nodes, `augSplitLower` equals `(simplifiedSplitEdge K f ε (vertex K x)).2`. -/
theorem augSplitLower_of_not_node [Nonempty V] {f : V → ℝ} {ε : ℝ} {x : V}
    (hx : ¬ IsSimplifiedSplitNode K f ε x) :
    augSplitLower K f ε x = (simplifiedSplitEdge K f ε (vertex K x)).2 := by
  classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- At a split-tree node `x`, `augSplitUpper K f ε x = x`. -/
theorem augSplitUpper_of_node [Nonempty V] {f : V → ℝ} {ε : ℝ} {x : V}
    (hx : IsSimplifiedSplitNode K f ε x) : augSplitUpper K f ε x = x := by
  classical exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Outside split nodes, `augSplitUpper` equals `(simplifiedSplitEdge K f ε (vertex K x)).1`. -/
theorem augSplitUpper_of_not_node [Nonempty V] {f : V → ℝ} {ε : ℝ} {x : V}
    (hx : ¬ IsSimplifiedSplitNode K f ε x) :
    augSplitUpper K f ε x = (simplifiedSplitEdge K f ε (vertex K x)).1 := by
  classical exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- A local maximum `m` is a node of `M_ε(-f)` under `lt` if its persistence in `(-f, flip lt)`
strictly exceeds `ε`. -/
def IsSimplifiedMaxBy [Nonempty V] (f : V → ℝ) (lt : V → V → Prop) [IsStrictTotalOrder V lt]
    (ε : ℝ) (m : V) : Prop :=
  IsSimplifiedMinBy K (fun v ↦ -f v) (fun u v ↦ lt v u) ε m

/-- Characterization of `IsSimplifiedMaxBy`. -/
@[simp, grind =]
theorem isSimplifiedMaxBy_iff [Nonempty V] {f : V → ℝ} {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] {ε : ℝ} {m : V} :
    IsSimplifiedMaxBy K f lt ε m ↔
      IsSimplifiedMinBy K (fun v ↦ -f v) (fun u v ↦ lt v u) ε m :=
  Iff.rfl

/-- A vertex `s` is a split saddle of `M_ε(-f)` under `lt`. -/
def IsSimplifiedSplitSaddleBy (f : V → ℝ) (lt : V → V → Prop) [IsStrictTotalOrder V lt]
    (ε : ℝ) (s : V) : Prop :=
  IsSimplifiedJoinSaddleBy K (fun v ↦ -f v) (fun u v ↦ lt v u) ε s

/-- Characterization of `IsSimplifiedSplitSaddleBy`. -/
@[simp, grind =]
theorem isSimplifiedSplitSaddleBy_iff {f : V → ℝ} {lt : V → V → Prop} [IsStrictTotalOrder V lt]
    {ε : ℝ} {s : V} :
    IsSimplifiedSplitSaddleBy K f lt ε s ↔
      IsSimplifiedJoinSaddleBy K (fun v ↦ -f v) (fun u v ↦ lt v u) ε s :=
  Iff.rfl

/-- A vertex `v` is a node of the `ε`-simplified split tree `M_ε(-f)` under `lt`. -/
def IsSimplifiedSplitNodeBy [Nonempty V] (f : V → ℝ) (lt : V → V → Prop)
    [IsStrictTotalOrder V lt] (ε : ℝ) (v : V) : Prop :=
  IsSimplifiedMergeNodeBy K (fun v ↦ -f v) (fun u v ↦ lt v u) ε v

/-- Characterization of `IsSimplifiedSplitNodeBy`. -/
@[simp, grind =]
theorem isSimplifiedSplitNodeBy_iff [Nonempty V] {f : V → ℝ} {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] {ε : ℝ} {v : V} :
    IsSimplifiedSplitNodeBy K f lt ε v ↔
      IsSimplifiedMergeNodeBy K (fun v ↦ -f v) (fun u v ↦ lt v u) ε v :=
  Iff.rfl

/-- Directed edge `(c, d)` of `M_ε(-f)` oriented with `lt c d` (`d` descends from `c`). -/
def IsSimplifiedSplitEdgeBy [Nonempty V] (f : V → ℝ) (lt : V → V → Prop)
    [IsStrictTotalOrder V lt] (ε : ℝ) (c d : V) : Prop :=
  IsSimplifiedMergeEdgeBy K (fun v ↦ -f v) (fun u v ↦ lt v u) ε d c

/-- Every directed edge `(c, d)` of `M_ε(-f)` under `lt` satisfies `lt c d`. -/
theorem IsSimplifiedSplitEdgeBy.lt [Nonempty V] {f : V → ℝ} {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] {ε : ℝ} {c d : V}
    (he : IsSimplifiedSplitEdgeBy K f lt ε c d) : lt c d :=
  IsSimplifiedMergeEdgeBy.lt K (f := fun v ↦ -f v) (lt := fun u v ↦ lt v u) he

/-- Combinatorial split-tree segmentation region containing vertex `x` under `lt`. -/
def InSimplifiedSplitRegionVBy [Nonempty V] (f : V → ℝ) (lt : V → V → Prop)
    [IsStrictTotalOrder V lt] (ε : ℝ) (c d x : V) : Prop :=
  InSimplifiedMergeRegionVBy K (fun v ↦ -f v) (fun u v ↦ lt v u) ε d c x

/-- Canonical simplified split-tree edge `(c, d)` (`lt c d`) containing vertex `x` under `lt`. -/
noncomputable def simplifiedSplitEdgeVBy [Nonempty V] (f : V → ℝ) (lt : V → V → Prop)
    [IsStrictTotalOrder V lt] (ε : ℝ) (x : V) : V × V :=
  let e := simplifiedMergeEdgeVBy K (fun v ↦ -f v) (fun u v ↦ lt v u) ε x
  (e.2, e.1)

/-- A vertex `v` is a node of `T_ε(f)` under strict total order `lt`. -/
def IsSimplifiedContourTreeNodeBy [Nonempty V] (f : V → ℝ) (lt : V → V → Prop)
    [IsStrictTotalOrder V lt] (ε : ℝ) (v : V) : Prop :=
  IsSimplifiedMergeNodeBy K f lt ε v ∨ IsSimplifiedSplitNodeBy K f lt ε v

/-- Characterization of `IsSimplifiedContourTreeNodeBy`. -/
@[simp, grind =]
theorem isSimplifiedContourTreeNodeBy_iff [Nonempty V] {f : V → ℝ} {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] {ε : ℝ} {v : V} :
    IsSimplifiedContourTreeNodeBy K f lt ε v ↔
      IsSimplifiedMergeNodeBy K f lt ε v ∨ IsSimplifiedSplitNodeBy K f lt ε v :=
  Iff.rfl

/-- SOS-tie-broken `ε`-simplified contour tree node predicate. -/
def IsSimplifiedContourTreeNodeSOS [Nonempty V] (e : V ≃ Fin (Fintype.card V)) (f : V → ℝ)
    (ε : ℝ) (v : V) : Prop :=
  IsSimplifiedContourTreeNodeBy K f (sosRel e f) ε v

/-- Finite set of nodes of `T_ε(f)` under strict total order `lt`. -/
noncomputable def simplifiedContourTreeNodesBy [Nonempty V] (f : V → ℝ) (lt : V → V → Prop)
    [IsStrictTotalOrder V lt] (ε : ℝ) : Finset V := by
  classical
  exact Finset.univ.filter (IsSimplifiedContourTreeNodeBy K f lt ε)

/-- Membership in `simplifiedContourTreeNodesBy`. -/
@[simp, grind =]
theorem mem_simplifiedContourTreeNodesBy_iff [Nonempty V] {f : V → ℝ} {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] {ε : ℝ} {v : V} :
    v ∈ simplifiedContourTreeNodesBy K f lt ε ↔ IsSimplifiedContourTreeNodeBy K f lt ε v := by
  classical
  simp [simplifiedContourTreeNodesBy]

/-- Lower endpoint of `x` in the augmented merge tree under `lt`. -/
noncomputable def augMergeLowerBy [Nonempty V] (f : V → ℝ) (lt : V → V → Prop)
    [IsStrictTotalOrder V lt] (ε : ℝ) (x : V) : V := by
  classical
  exact if IsSimplifiedMergeNodeBy K f lt ε x then x else (simplifiedMergeEdgeVBy K f lt ε x).1

/-- Upper endpoint of `x` in the augmented merge tree under `lt`. -/
noncomputable def augMergeUpperBy [Nonempty V] (f : V → ℝ) (lt : V → V → Prop)
    [IsStrictTotalOrder V lt] (ε : ℝ) (x : V) : V := by
  classical
  exact if IsSimplifiedMergeNodeBy K f lt ε x then x else (simplifiedMergeEdgeVBy K f lt ε x).2

/-- Ancestor partial order on the augmented merge tree under `lt`. -/
def AugMergeLeBy [Nonempty V] (f : V → ℝ) (lt : V → V → Prop)
    [IsStrictTotalOrder V lt] (ε : ℝ) (u v : V) : Prop :=
  u = v ∨
    (¬ IsSimplifiedMergeNodeBy K f lt ε u ∧ ¬ IsSimplifiedMergeNodeBy K f lt ε v ∧
      simplifiedMergeEdgeVBy K f lt ε u = simplifiedMergeEdgeVBy K f lt ε v ∧ lt u v) ∨
    MergeTreeLeBy K lt (augMergeUpperBy K f lt ε u) (augMergeLowerBy K f lt ε v)

/-- Lower endpoint (in `-f` orientation) of `x` in the augmented split tree under `lt`. -/
noncomputable def augSplitLowerBy [Nonempty V] (f : V → ℝ) (lt : V → V → Prop)
    [IsStrictTotalOrder V lt] (ε : ℝ) (x : V) : V := by
  classical
  exact if IsSimplifiedSplitNodeBy K f lt ε x then x else (simplifiedSplitEdgeVBy K f lt ε x).2

/-- Upper endpoint (in `-f` orientation) of `x` in the augmented split tree under `lt`. -/
noncomputable def augSplitUpperBy [Nonempty V] (f : V → ℝ) (lt : V → V → Prop)
    [IsStrictTotalOrder V lt] (ε : ℝ) (x : V) : V := by
  classical
  exact if IsSimplifiedSplitNodeBy K f lt ε x then x else (simplifiedSplitEdgeVBy K f lt ε x).1

/-- Ancestor partial order on the augmented split tree under `lt`. -/
def AugSplitLeBy [Nonempty V] (f : V → ℝ) (lt : V → V → Prop)
    [IsStrictTotalOrder V lt] (ε : ℝ) (u v : V) : Prop :=
  u = v ∨
    (¬ IsSimplifiedSplitNodeBy K f lt ε u ∧ ¬ IsSimplifiedSplitNodeBy K f lt ε v ∧
      simplifiedSplitEdgeVBy K f lt ε u = simplifiedSplitEdgeVBy K f lt ε v ∧ lt v u) ∨
    MergeTreeLeBy K (fun z w ↦ lt w z) (augSplitUpperBy K f lt ε u) (augSplitLowerBy K f lt ε v)

private lemma isSimplifiedMinBy_congr_rel [Nonempty V] (f : V → ℝ) {r₁ r₂ : V → V → Prop}
    [IsStrictTotalOrder V r₁] [IsStrictTotalOrder V r₂] (hr : r₁ = r₂) (ε : ℝ) (m : V) :
    IsSimplifiedMinBy K f r₁ ε m ↔ IsSimplifiedMinBy K f r₂ ε m := by
  subst hr; rfl

private lemma isSimplifiedJoinSaddleBy_congr_rel (f : V → ℝ) {r₁ r₂ : V → V → Prop}
    [IsStrictTotalOrder V r₁] [IsStrictTotalOrder V r₂] (hr : r₁ = r₂) (ε : ℝ) (s : V) :
    IsSimplifiedJoinSaddleBy K f r₁ ε s ↔ IsSimplifiedJoinSaddleBy K f r₂ ε s := by
  subst hr; rfl

private lemma isSimplifiedMergeNodeBy_congr_rel [Nonempty V] (f : V → ℝ) {r₁ r₂ : V → V → Prop}
    [IsStrictTotalOrder V r₁] [IsStrictTotalOrder V r₂] (hr : r₁ = r₂) (ε : ℝ) (v : V) :
    IsSimplifiedMergeNodeBy K f r₁ ε v ↔ IsSimplifiedMergeNodeBy K f r₂ ε v := by
  subst hr; rfl

private lemma simplifiedMergeEdgeVBy_congr_rel [Nonempty V] (f : V → ℝ) {r₁ r₂ : V → V → Prop}
    [IsStrictTotalOrder V r₁] [IsStrictTotalOrder V r₂] (hr : r₁ = r₂) (ε : ℝ) (x : V) :
    simplifiedMergeEdgeVBy K f r₁ ε x = simplifiedMergeEdgeVBy K f r₂ ε x := by
  subst hr; rfl

omit [DecidableEq V] [Fintype V] in
private lemma neg_lt_rel_eq (f : V → ℝ) :
    (fun u v : V ↦ f v < f u) = (fun u v : V ↦ (-f u) < (-f v)) :=
  funext₂ fun _ _ ↦ propext neg_lt_neg_iff.symm

/-- When `f` is vertex-injective, `IsSimplifiedMaxBy` for `<` coincides with `IsSimplifiedMax`. -/
theorem isSimplifiedMaxBy_eq_isSimplifiedMax [Nonempty V] {f : V → ℝ}
    (hinj : Function.Injective f) (ε : ℝ) (m : V) :
    @IsSimplifiedMaxBy V K _ _ _ f (fun u v ↦ f u < f v)
      (isStrictTotalOrder_lt_of_injective hinj) ε m ↔ IsSimplifiedMax K f ε m := by
  have := isStrictTotalOrder_lt_of_injective hinj
  have hinj_neg : Function.Injective (fun v ↦ -f v) := fun _ _ h ↦ hinj (neg_inj.mp h)
  have := isStrictTotalOrder_lt_of_injective hinj_neg
  exact (isSimplifiedMinBy_congr_rel K (fun v ↦ -f v) (neg_lt_rel_eq f) ε m).trans
    (isSimplifiedMinBy_eq_isSimplifiedMin K hinj_neg ε m)

/-- When `f` is vertex-injective, `IsSimplifiedSplitSaddleBy` for `<` coincides with
`IsSimplifiedSplitSaddle`. -/
theorem isSimplifiedSplitSaddleBy_eq_isSimplifiedSplitSaddle {f : V → ℝ}
    (hinj : Function.Injective f) (ε : ℝ) (s : V) :
    @IsSimplifiedSplitSaddleBy V K _ _ f (fun u v ↦ f u < f v)
      (isStrictTotalOrder_lt_of_injective hinj) ε s ↔ IsSimplifiedSplitSaddle K f ε s := by
  have := isStrictTotalOrder_lt_of_injective hinj
  have hinj_neg : Function.Injective (fun v ↦ -f v) := fun _ _ h ↦ hinj (neg_inj.mp h)
  have := isStrictTotalOrder_lt_of_injective hinj_neg
  exact (isSimplifiedJoinSaddleBy_congr_rel K (fun v ↦ -f v) (neg_lt_rel_eq f) ε s).trans
    (isSimplifiedJoinSaddleBy_eq_isSimplifiedJoinSaddle K hinj_neg ε s)

/-- When `f` is vertex-injective, `IsSimplifiedSplitNodeBy` for `<` coincides with
`IsSimplifiedSplitNode`. -/
theorem isSimplifiedSplitNodeBy_eq_isSimplifiedSplitNode [Nonempty V] {f : V → ℝ}
    (hinj : Function.Injective f) (ε : ℝ) (v : V) :
    @IsSimplifiedSplitNodeBy V K _ _ _ f (fun u v ↦ f u < f v)
      (isStrictTotalOrder_lt_of_injective hinj) ε v ↔ IsSimplifiedSplitNode K f ε v := by
  have := isStrictTotalOrder_lt_of_injective hinj
  have hinj_neg : Function.Injective (fun v ↦ -f v) := fun _ _ h ↦ hinj (neg_inj.mp h)
  have := isStrictTotalOrder_lt_of_injective hinj_neg
  exact (isSimplifiedMergeNodeBy_congr_rel K (fun v ↦ -f v) (neg_lt_rel_eq f) ε v).trans
    (isSimplifiedMergeNodeBy_eq_isSimplifiedMergeNode K hinj_neg ε v)

/-- When `f` is vertex-injective, `IsSimplifiedContourTreeNodeBy` for `<` coincides with
`IsSimplifiedContourTreeNode`. -/
theorem isSimplifiedContourTreeNodeBy_eq_isSimplifiedContourTreeNode [Nonempty V] {f : V → ℝ}
    (hinj : Function.Injective f) (ε : ℝ) (v : V) :
    @IsSimplifiedContourTreeNodeBy V K _ _ _ f (fun u v ↦ f u < f v)
      (isStrictTotalOrder_lt_of_injective hinj) ε v ↔ IsSimplifiedContourTreeNode K f ε v := by
  have := isStrictTotalOrder_lt_of_injective hinj
  exact or_congr (isSimplifiedMergeNodeBy_eq_isSimplifiedMergeNode K hinj ε v)
    (isSimplifiedSplitNodeBy_eq_isSimplifiedSplitNode K hinj ε v)

/-- When `f` is injective, `IsSimplifiedContourTreeNodeSOS` coincides with
`IsSimplifiedContourTreeNode`. -/
theorem isSimplifiedContourTreeNodeSOS_iff [Nonempty V] (e : V ≃ Fin (Fintype.card V))
    {f : V → ℝ} (hinj : Function.Injective f) (ε : ℝ) (v : V) :
    IsSimplifiedContourTreeNodeSOS K e f ε v ↔ IsSimplifiedContourTreeNode K f ε v := by
  have := isStrictTotalOrder_lt_of_injective hinj
  have hrel := sosRel_eq_lt e hinj
  have h1 : @IsSimplifiedContourTreeNodeBy V K _ _ _ f (sosRel e f) inferInstance ε v ↔
      @IsSimplifiedContourTreeNodeBy V K _ _ _ f (fun u v ↦ f u < f v)
        (isStrictTotalOrder_lt_of_injective hinj) ε v := by
    refine or_congr ?_ ?_
    · exact isSimplifiedMergeNodeBy_congr_rel K f hrel ε v
    · exact isSimplifiedMergeNodeBy_congr_rel K (fun z ↦ -f z)
        (congrArg (fun r u v ↦ r v u) hrel) ε v
  exact h1.trans (isSimplifiedContourTreeNodeBy_eq_isSimplifiedContourTreeNode K hinj ε v)

/-- When `f` is vertex-injective, `simplifiedSplitEdgeVBy` for `<` coincides with
`simplifiedSplitEdge K f ε (vertex K x)`. -/
theorem simplifiedSplitEdgeVBy_lt_eq_simplifiedSplitEdge [Nonempty V] {f : V → ℝ}
    (hinj : Function.Injective f) (ε : ℝ) (x : V) :
    @simplifiedSplitEdgeVBy V K _ _ _ f (fun u v ↦ f u < f v)
      (isStrictTotalOrder_lt_of_injective hinj) ε x = simplifiedSplitEdge K f ε (vertex K x) := by
  have := isStrictTotalOrder_lt_of_injective hinj
  have hinj_neg : Function.Injective (fun v ↦ -f v) := fun _ _ h ↦ hinj (neg_inj.mp h)
  have := isStrictTotalOrder_lt_of_injective hinj_neg
  have hme := (simplifiedMergeEdgeVBy_congr_rel K (fun v ↦ -f v) (neg_lt_rel_eq f) ε x).trans
    (simplifiedMergeEdgeVBy_lt_eq_simplifiedMergeEdge K hinj_neg ε x)
  dsimp only [simplifiedSplitEdgeVBy, simplifiedSplitEdge]
  exact Prod.ext (congrArg Prod.snd hme) (congrArg Prod.fst hme)

/-- When `f` is vertex-injective, `simplifiedSplitEdgeVBy K f (sosRel e f) ε x` coincides with
`simplifiedSplitEdge K f ε (vertex K x)`. -/
theorem simplifiedSplitEdgeSOS_eq_simplifiedSplitEdge [Nonempty V]
    (e : V ≃ Fin (Fintype.card V)) {f : V → ℝ} (hinj : Function.Injective f) (ε : ℝ) (x : V) :
    simplifiedSplitEdgeVBy K f (sosRel e f) ε x = simplifiedSplitEdge K f ε (vertex K x) := by
  have := isStrictTotalOrder_lt_of_injective hinj
  have hme : simplifiedMergeEdgeVBy K (fun v ↦ -f v) (fun u v ↦ sosRel e f v u) ε x =
      simplifiedMergeEdgeVBy K (fun v ↦ -f v) (fun u v ↦ f v < f u) ε x :=
    simplifiedMergeEdgeVBy_congr_rel K (fun v ↦ -f v)
      (congrArg (fun r u v ↦ r v u) (sosRel_eq_lt e hinj)) ε x
  calc
    simplifiedSplitEdgeVBy K f (sosRel e f) ε x =
        ((simplifiedMergeEdgeVBy K (fun v ↦ -f v) (fun u v ↦ f v < f u) ε x).2,
         (simplifiedMergeEdgeVBy K (fun v ↦ -f v) (fun u v ↦ f v < f u) ε x).1) :=
      Prod.ext (congrArg Prod.snd hme) (congrArg Prod.fst hme)
    _ = simplifiedSplitEdge K f ε (vertex K x) :=
      simplifiedSplitEdgeVBy_lt_eq_simplifiedSplitEdge K hinj ε x

end SplitTreeAndContourTree

section PeelContourTree

variable {V : Type*} [DecidableEq V]

/-- Strict candidate ancestors of `u` inside active node set `A` under poset relation `R`. -/
noncomputable def activeAncestors (A : Finset V) (R : V → V → Prop) (u : V) :
    Finset V := by
  classical
  exact (A.erase u).filter fun v ↦ R u v

/-- Strict candidate descendants of `u` inside active node set `A` under poset relation `R`. -/
noncomputable def activeDescendants (A : Finset V) (R : V → V → Prop) (u : V) :
    Finset V := by
  classical
  exact (A.erase u).filter fun v ↦ R v u

/-- Immediate `Q`-children of `u` inside active node set `A` (`Q`-maximal elements of
`activeDescendants A Q u`). -/
noncomputable def activeChildren (A : Finset V) (Q : V → V → Prop) (u : V) : Finset V := by
  classical
  exact (activeDescendants A Q u).filter fun v ↦ ∀ w ∈ activeDescendants A Q u, Q v w → w = v

/-- Predicate asserting that `u` is a peelable leaf of `(A, R)` with degree at most `2` in
`(A, Q)` (Carr–Snoeyink–Axen 2003), counting immediate `Q`-children `activeChildren A Q u`. -/
def IsPeelableLeaf (A : Finset V) (R Q : V → V → Prop) (u : V) : Prop :=
  u ∈ A ∧ activeDescendants A R u = ∅ ∧ (activeAncestors A R u).Nonempty ∧
    (activeChildren A Q u).card ≤ 1

/-- Immediate parent of `u` in `(A, R)` (`R`-minimal strict ancestor of `u` in `A`). -/
noncomputable def activeParent (A : Finset V) (R : V → V → Prop) (u : V) : V := by
  classical
  exact if h : ∃ v ∈ activeAncestors A R u, ∀ w ∈ activeAncestors A R u, R w v → w = v then
    Classical.choose h
  else
    u

/-- Carr–Snoeyink–Axen (2003) iterative leaf-peeling construction of undirected contour tree edges
from active node set `A` and augmented merge/split partial orders `(M_le, S_le)`. -/
noncomputable def peelContourTree (A : Finset V) (M_le S_le : V → V → Prop) :
    Finset (Sym2 V) := by
  classical
  exact if hle : A.card ≤ 1 then
    ∅
  else if hj : ∃ u : V, IsPeelableLeaf A M_le S_le u then
    let u := Classical.choose hj
    let v := activeParent A M_le u
    insert s(u, v) (peelContourTree (A.erase u) M_le S_le)
  else if hs : ∃ u : V, IsPeelableLeaf A S_le M_le u then
    let u := Classical.choose hs
    let v := activeParent A S_le u
    insert s(u, v) (peelContourTree (A.erase u) M_le S_le)
  else
    ∅
termination_by A.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem (Classical.choose_spec hj).1
  · exact Finset.card_erase_lt_of_mem (Classical.choose_spec hs).1

private lemma activeAncestors_congr {A : Finset V}
    {R₁ R₂ : V → V → Prop} (hR : ∀ u ∈ A, ∀ v ∈ A, R₁ u v ↔ R₂ u v) {u : V} (hu : u ∈ A) :
    activeAncestors A R₁ u = activeAncestors A R₂ u := by
  classical
  ext v
  simp only [activeAncestors, Finset.mem_filter, Finset.mem_erase]
  exact and_congr_right fun ⟨_, hv⟩ ↦ hR u hu v hv

private lemma activeDescendants_congr {A : Finset V}
    {R₁ R₂ : V → V → Prop} (hR : ∀ u ∈ A, ∀ v ∈ A, R₁ u v ↔ R₂ u v) {u : V} (hu : u ∈ A) :
    activeDescendants A R₁ u = activeDescendants A R₂ u := by
  classical
  ext v
  simp only [activeDescendants, Finset.mem_filter, Finset.mem_erase]
  exact and_congr_right fun ⟨_, hv⟩ ↦ hR v hv u hu

private lemma activeChildren_congr {A : Finset V}
    {Q₁ Q₂ : V → V → Prop} (hQ : ∀ u ∈ A, ∀ v ∈ A, Q₁ u v ↔ Q₂ u v) {u : V} (hu : u ∈ A) :
    activeChildren A Q₁ u = activeChildren A Q₂ u := by
  classical
  have hdesc : activeDescendants A Q₁ u = activeDescendants A Q₂ u :=
    activeDescendants_congr hQ hu
  have hsub : ∀ v ∈ activeDescendants A Q₁ u, v ∈ A := fun v hv ↦ by
    simp only [activeDescendants, Finset.mem_filter, Finset.mem_erase] at hv
    exact hv.1.2
  ext v
  by_cases hv : v ∈ activeDescendants A Q₁ u
  · have hvA : v ∈ A := hsub v hv
    have hv2 : v ∈ activeDescendants A Q₂ u := hdesc ▸ hv
    simp only [activeChildren, Finset.mem_filter, hv, hv2, true_and]
    rw [hdesc]
    refine forall₂_congr fun w hw ↦ ?_
    have hwA : w ∈ A := hsub w (hdesc ▸ hw)
    rw [hQ v hvA w hwA]
  · have hv2 : v ∉ activeDescendants A Q₂ u := hdesc ▸ hv
    simp only [activeChildren, Finset.mem_filter, hv, hv2, false_and]

private lemma isPeelableLeaf_congr {A : Finset V}
    {R₁ R₂ Q₁ Q₂ : V → V → Prop}
    (hR : ∀ u ∈ A, ∀ v ∈ A, R₁ u v ↔ R₂ u v)
    (hQ : ∀ u ∈ A, ∀ v ∈ A, Q₁ u v ↔ Q₂ u v) (u : V) :
    IsPeelableLeaf A R₁ Q₁ u ↔ IsPeelableLeaf A R₂ Q₂ u := by
  by_cases hu : u ∈ A
  · simp only [IsPeelableLeaf, activeDescendants_congr hR hu, activeAncestors_congr hR hu,
      activeChildren_congr hQ hu]
  · simp [IsPeelableLeaf, hu]

private lemma activeParent_congr {A : Finset V}
    {R₁ R₂ : V → V → Prop} (hR : ∀ u ∈ A, ∀ v ∈ A, R₁ u v ↔ R₂ u v) {u : V} (hu : u ∈ A) :
    activeParent A R₁ u = activeParent A R₂ u := by
  classical
  have hanc : activeAncestors A R₁ u = activeAncestors A R₂ u := activeAncestors_congr hR hu
  have hsub : ∀ v ∈ activeAncestors A R₁ u, v ∈ A := fun v hv ↦ by
    simp only [activeAncestors, Finset.mem_filter, Finset.mem_erase] at hv
    exact hv.1.2
  have hpred : (fun v ↦ v ∈ activeAncestors A R₁ u ∧ ∀ w ∈ activeAncestors A R₁ u, R₁ w v → w = v) =
      (fun v ↦ v ∈ activeAncestors A R₂ u ∧ ∀ w ∈ activeAncestors A R₂ u, R₂ w v → w = v) := by
    ext v
    by_cases hv : v ∈ activeAncestors A R₁ u
    · have hvA : v ∈ A := hsub v hv
      have hv2 : v ∈ activeAncestors A R₂ u := hanc ▸ hv
      simp only [hv, hv2, true_and]
      rw [hanc]
      refine forall₂_congr fun w hw ↦ ?_
      have hwA : w ∈ A := hsub w (hanc ▸ hw)
      rw [hR w hwA v hvA]
    · have hv2 : v ∉ activeAncestors A R₂ u := hanc ▸ hv
      simp [hv, hv2]
  simp only [activeParent, hpred]

/-- Congruence of `peelContourTree` under agreement of the posets `M_le` and `S_le` on `A`. -/
theorem peelContourTree_congr (A : Finset V)
    {M₁ M₂ S₁ S₂ : V → V → Prop}
    (hM : ∀ u ∈ A, ∀ v ∈ A, M₁ u v ↔ M₂ u v)
    (hS : ∀ u ∈ A, ∀ v ∈ A, S₁ u v ↔ S₂ u v) :
    peelContourTree A M₁ S₁ = peelContourTree A M₂ S₂ := by
  classical
  have choose_eq : ∀ (p q : V → Prop) (hp : ∃ u, p u) (hq : ∃ u, q u),
      p = q → Classical.choose hp = Classical.choose hq := by
    rintro p q hp hq rfl
    rfl
  rw [peelContourTree.eq_1, peelContourTree.eq_1 (A := A) (M_le := M₂) (S_le := S₂)]
  by_cases hle : A.card ≤ 1
  · simp only [hle, ↓reduceDIte]
  · have hj_eq : (∃ u : V, IsPeelableLeaf A M₁ S₁ u) ↔
        (∃ u : V, IsPeelableLeaf A M₂ S₂ u) :=
      exists_congr fun u ↦ isPeelableLeaf_congr hM hS u
    by_cases hj1 : ∃ u : V, IsPeelableLeaf A M₁ S₁ u
    · have hj2 : ∃ u : V, IsPeelableLeaf A M₂ S₂ u := hj_eq.mp hj1
      simp only [hle, hj1, hj2, ↓reduceDIte]
      have hex_pred : (fun u ↦ IsPeelableLeaf A M₁ S₁ u) = (fun u ↦ IsPeelableLeaf A M₂ S₂ u) :=
        funext fun u ↦ propext (isPeelableLeaf_congr hM hS u)
      have hu_eq : Classical.choose hj1 = Classical.choose hj2 := choose_eq _ _ hj1 hj2 hex_pred
      have hu1 : Classical.choose hj1 ∈ A := (Classical.choose_spec hj1).1
      rw [hu_eq, activeParent_congr hM (hu_eq ▸ hu1)]
      congr 1
      refine peelContourTree_congr (A.erase (Classical.choose hj2)) ?_ ?_
      · intro x hx y hy
        exact hM x (Finset.erase_subset _ _ hx) y (Finset.erase_subset _ _ hy)
      · intro x hx y hy
        exact hS x (Finset.erase_subset _ _ hx) y (Finset.erase_subset _ _ hy)
    · have hj2 : ¬ ∃ u : V, IsPeelableLeaf A M₂ S₂ u := fun h ↦ hj1 (hj_eq.mpr h)
      have hs_eq : (∃ u : V, IsPeelableLeaf A S₁ M₁ u) ↔
          (∃ u : V, IsPeelableLeaf A S₂ M₂ u) :=
        exists_congr fun u ↦ isPeelableLeaf_congr hS hM u
      by_cases hs1 : ∃ u : V, IsPeelableLeaf A S₁ M₁ u
      · have hs2 : ∃ u : V, IsPeelableLeaf A S₂ M₂ u := hs_eq.mp hs1
        simp only [hle, hj1, hj2, hs1, hs2, ↓reduceDIte]
        have hex_pred : (fun u ↦ IsPeelableLeaf A S₁ M₁ u) =
            (fun u ↦ IsPeelableLeaf A S₂ M₂ u) :=
          funext fun u ↦ propext (isPeelableLeaf_congr hS hM u)
        have hu_eq : Classical.choose hs1 = Classical.choose hs2 := choose_eq _ _ hs1 hs2 hex_pred
        have hu1 : Classical.choose hs1 ∈ A := (Classical.choose_spec hs1).1
        rw [hu_eq, activeParent_congr hS (hu_eq ▸ hu1)]
        congr 1
        refine peelContourTree_congr (A.erase (Classical.choose hs2)) ?_ ?_
        · intro x hx y hy
          exact hM x (Finset.erase_subset _ _ hx) y (Finset.erase_subset _ _ hy)
        · intro x hx y hy
          exact hS x (Finset.erase_subset _ _ hx) y (Finset.erase_subset _ _ hy)
      · have hs2 : ¬ ∃ u : V, IsPeelableLeaf A S₂ M₂ u := fun h ↦ hs1 (hs_eq.mpr h)
        simp only [hle, hj1, hj2, hs1, hs2, ↓reduceDIte]
termination_by A.card
decreasing_by
  · exact Finset.card_erase_lt_of_mem (Classical.choose_spec hj2).1
  · exact Finset.card_erase_lt_of_mem (Classical.choose_spec hs2).1

/-- Membership in `activeAncestors A R u`. -/
@[simp]
theorem mem_activeAncestors_iff {A : Finset V} {R : V → V → Prop} {u v : V} :
    v ∈ activeAncestors A R u ↔ v ∈ A ∧ v ≠ u ∧ R u v := by
  classical
  simp only [activeAncestors, Finset.mem_filter, Finset.mem_erase]
  tauto

/-- Membership in `activeDescendants A R u`. -/
@[simp]
theorem mem_activeDescendants_iff {A : Finset V} {R : V → V → Prop} {u v : V} :
    v ∈ activeDescendants A R u ↔ v ∈ A ∧ v ≠ u ∧ R v u := by
  classical
  simp only [activeDescendants, Finset.mem_filter, Finset.mem_erase]
  tauto

/-- Definitional characterization of `IsPeelableLeaf`. -/
theorem isPeelableLeaf_iff {A : Finset V} {R Q : V → V → Prop} {u : V} :
    IsPeelableLeaf A R Q u ↔
      u ∈ A ∧ activeDescendants A R u = ∅ ∧ (activeAncestors A R u).Nonempty ∧
        (activeChildren A Q u).card ≤ 1 :=
  Iff.rfl

private lemma activeParent_eq_of_least {A : Finset V} {R : V → V → Prop} {u p : V}
    (hp : p ∈ activeAncestors A R u)
    (hleast : ∀ w ∈ activeAncestors A R u, w ≠ p → R p w)
    (hanti : ∀ w ∈ activeAncestors A R u, R w p → w = p) :
    activeParent A R u = p := by
  classical
  dsimp only [activeParent]
  have hex : ∃ v ∈ activeAncestors A R u, ∀ w ∈ activeAncestors A R u, R w v → w = v :=
    ⟨p, hp, hanti⟩
  rw [dite_eq_left hex]
  obtain ⟨hmem, hch_min⟩ := Classical.choose_spec hex
  by_cases heq : Classical.choose hex = p
  · exact heq
  · exact (hch_min p hp (hleast _ hmem heq)).symm

/-- `peelContourTree` on a 2-node chain `{a, b}` with `M a b ∧ ¬ M b a` and `S b a ∧ ¬ S a b`
returns `{s(a, b)}`. -/
theorem peelContourTree_pair {a b : V} (hab : a ≠ b) {M S : V → V → Prop}
    (hM : M a b ∧ ¬ M b a) (hS : S b a ∧ ¬ S a b) :
    peelContourTree ({a, b} : Finset V) M S = {s(a, b)} := by
  classical
  have hcard : ¬ ({a, b} : Finset V).card ≤ 1 := by rw [Finset.card_pair hab]; omega
  have hdesc_a : activeDescendants ({a, b} : Finset V) M a = ∅ := by
    ext x; simp only [mem_activeDescendants_iff, Finset.mem_insert, Finset.mem_singleton,
      Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl) hne hx <;> [exact hne rfl; exact hM.2 hx]
  have hanc_a : activeAncestors ({a, b} : Finset V) M a = {b} := by
    ext x; simp only [mem_activeAncestors_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl, hne, _⟩ <;> [exact absurd rfl hne; rfl]
    · rintro rfl; exact ⟨Or.inr rfl, hab.symm, hM.1⟩
  have hch_a : (activeChildren ({a, b} : Finset V) S a).card ≤ 1 := by
    have hsub : activeChildren ({a, b} : Finset V) S a ⊆ {b} := fun x hx ↦ by
      have hx' := (Finset.mem_filter.mp hx).1
      rcases (mem_activeDescendants_iff.mp hx') with ⟨hxmem, hne, _⟩
      rcases Finset.mem_insert.mp hxmem with rfl | hb
      · exact absurd rfl hne
      · exact hb
    exact (Finset.card_le_card hsub).trans (by simp)
  have hleaf_a : IsPeelableLeaf ({a, b} : Finset V) M S a :=
    ⟨Finset.mem_insert_self a {b}, hdesc_a, ⟨b, by simp [hanc_a]⟩, hch_a⟩
  have hj : ∃ u : V, IsPeelableLeaf ({a, b} : Finset V) M S u := ⟨a, hleaf_a⟩
  have hch_eq : Classical.choose hj = a := by
    obtain ⟨hmem, hdesc, _, _⟩ := Classical.choose_spec hj
    rcases Finset.mem_insert.mp hmem with h | h
    · exact h
    · rw [Finset.mem_singleton] at h
      have ha_mem : a ∈ activeDescendants ({a, b} : Finset V) M (Classical.choose hj) := by
        rw [h]; exact mem_activeDescendants_iff.mpr ⟨Finset.mem_insert_self a {b}, hab, hM.1⟩
      rw [hdesc] at ha_mem
      exact False.elim (Finset.notMem_empty a ha_mem)
  have hpar : activeParent ({a, b} : Finset V) M a = b :=
    activeParent_eq_of_least (by simp [hanc_a])
      (fun w hw hne ↦ by rw [hanc_a, Finset.mem_singleton] at hw; exact absurd hw hne)
      (fun w hw _ ↦ by rw [hanc_a, Finset.mem_singleton] at hw; exact hw)
  have herase : ({a, b} : Finset V).erase a = {b} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hne, rfl | rfl⟩ <;> [exact absurd rfl hne; rfl]
    · rintro rfl; exact ⟨hab.symm, Or.inr rfl⟩
  have hbase : peelContourTree ({b} : Finset V) M S = ∅ := by
    rw [peelContourTree.eq_1]; exact dite_eq_left (by simp)
  rw [peelContourTree.eq_1, dite_eq_right hcard, dite_eq_left hj, hch_eq]; dsimp only
  rw [hpar, herase, hbase]; simp

/-- Single merge-leaf peeling step when `u` is the unique merge leaf in `A` and `p` is the unique
least active merge ancestor of `u` in `A`. -/
theorem peelContourTree_step_merge {A : Finset V} {M S : V → V → Prop} {u p : V}
    (hcard : 1 < A.card) (huniq : ∀ v : V, IsPeelableLeaf A M S v ↔ v = u)
    (hp : p ∈ activeAncestors A M u) (hleast : ∀ w ∈ activeAncestors A M u, w ≠ p → M p w)
    (hanti : ∀ w ∈ activeAncestors A M u, M w p → w = p) :
    peelContourTree A M S = insert s(u, p) (peelContourTree (A.erase u) M S) := by
  have hj : ∃ v : V, IsPeelableLeaf A M S v := ⟨u, (huniq u).mpr rfl⟩
  have hch : Classical.choose hj = u := (huniq _).mp (Classical.choose_spec hj)
  have hpar : activeParent A M u = p := activeParent_eq_of_least hp hleast hanti
  rw [peelContourTree.eq_1, dite_eq_right (Nat.not_le_of_lt hcard), dite_eq_left hj, hch]
  dsimp only; rw [hpar]

/-- Two-step symmetric merge-leaf peeling lemma when `{u₁, u₂}` are precisely the merge leaves of
`A` and both have unique least active merge ancestor `p`. -/
theorem peelContourTree_two_merge {A : Finset V} {M S : V → V → Prop} {u₁ u₂ p : V}
    (hcard : 1 < A.card) (hne : u₁ ≠ u₂) (h1p : u₁ ≠ p) (h2p : u₂ ≠ p) (hpA : p ∈ A)
    (hM1p : M u₁ p) (hM2p : M u₂ p)
    (hleast1 : ∀ w ∈ activeAncestors A M u₁, w ≠ p → M p w)
    (hanti1 : ∀ w ∈ activeAncestors A M u₁, M w p → w = p)
    (hleast2 : ∀ w ∈ activeAncestors A M u₂, w ≠ p → M p w)
    (hanti2 : ∀ w ∈ activeAncestors A M u₂, M w p → w = p)
    (hpair : ∀ v : V, IsPeelableLeaf A M S v ↔ v = u₁ ∨ v = u₂)
    (ha1 : ∀ v : V, IsPeelableLeaf (A.erase u₁) M S v ↔ v = u₂)
    (ha2 : ∀ v : V, IsPeelableLeaf (A.erase u₂) M S v ↔ v = u₁) :
    peelContourTree A M S =
      insert s(u₁, p) (insert s(u₂, p) (peelContourTree ((A.erase u₁).erase u₂) M S)) := by
  have hj : ∃ v : V, IsPeelableLeaf A M S v := ⟨u₁, (hpair u₁).mpr (Or.inl rfl)⟩
  have hu2_e1 : u₂ ∈ A.erase u₁ := ((ha1 u₂).mpr rfl).1
  have hp_e1 : p ∈ A.erase u₁ := Finset.mem_erase.mpr ⟨h1p.symm, hpA⟩
  have hu1_e2 : u₁ ∈ A.erase u₂ := ((ha2 u₁).mpr rfl).1
  have hp_e2 : p ∈ A.erase u₂ := Finset.mem_erase.mpr ⟨h2p.symm, hpA⟩
  have hcard1 : 1 < (A.erase u₁).card := by
    have hsub : {u₂, p} ⊆ A.erase u₁ := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | h
      · exact hu2_e1
      · rw [Finset.mem_singleton] at h; exact h ▸ hp_e1
    exact lt_of_lt_of_le (by rw [Finset.card_pair h2p]; decide) (Finset.card_le_card hsub)
  have hcard2 : 1 < (A.erase u₂).card := by
    have hsub : {u₁, p} ⊆ A.erase u₂ := by
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | h
      · exact hu1_e2
      · rw [Finset.mem_singleton] at h; exact h ▸ hp_e2
    exact lt_of_lt_of_le (by rw [Finset.card_pair h1p]; decide) (Finset.card_le_card hsub)
  rw [peelContourTree.eq_1, dite_eq_right (Nat.not_le_of_lt hcard), dite_eq_left hj]
  rcases (hpair _).mp (Classical.choose_spec hj) with hch | hch
  · rw [hch]; dsimp only
    rw [activeParent_eq_of_least (mem_activeAncestors_iff.mpr ⟨hpA, h1p.symm, hM1p⟩)
        hleast1 hanti1]
    rw [peelContourTree_step_merge hcard1 ha1 (mem_activeAncestors_iff.mpr ⟨hp_e1, h2p.symm, hM2p⟩)
      (fun w hw ↦ hleast2 w (mem_activeAncestors_iff.mpr
        ⟨Finset.erase_subset _ _ (mem_activeAncestors_iff.mp hw).1,
          (mem_activeAncestors_iff.mp hw).2⟩))
      (fun w hw ↦ hanti2 w (mem_activeAncestors_iff.mpr
        ⟨Finset.erase_subset _ _ (mem_activeAncestors_iff.mp hw).1,
          (mem_activeAncestors_iff.mp hw).2⟩))]
  · rw [hch]; dsimp only
    rw [activeParent_eq_of_least (mem_activeAncestors_iff.mpr ⟨hpA, h2p.symm, hM2p⟩)
        hleast2 hanti2]
    rw [peelContourTree_step_merge hcard2 ha2 (mem_activeAncestors_iff.mpr ⟨hp_e2, h1p.symm, hM1p⟩)
      (fun w hw ↦ hleast1 w (mem_activeAncestors_iff.mpr
        ⟨Finset.erase_subset _ _ (mem_activeAncestors_iff.mp hw).1,
          (mem_activeAncestors_iff.mp hw).2⟩))
      (fun w hw ↦ hanti1 w (mem_activeAncestors_iff.mpr
        ⟨Finset.erase_subset _ _ (mem_activeAncestors_iff.mp hw).1,
          (mem_activeAncestors_iff.mp hw).2⟩))]
    rw [Finset.erase_right_comm, Finset.insert_comm]

/-- `peelContourTree` on a 3-node split-branch `{u₁, u₂, z}` with `S u₁ z, S u₂ z`, `¬ S u₁ u₂`,
`¬ S u₂ u₁`, `M z u₁, M z u₂`, and `M u₁ u₂ ∧ ¬ M u₂ u₁` returns `{s(u₁, z), s(u₂, z)}`. -/
theorem peelContourTree_three_split {u₁ u₂ z : V} (h12 : u₁ ≠ u₂) (h1z : u₁ ≠ z) (h2z : u₂ ≠ z)
    {M S : V → V → Prop}
    (hS1 : S u₁ z ∧ ¬ S z u₁) (hS2 : S u₂ z ∧ ¬ S z u₂) (hS12 : ¬ S u₁ u₂ ∧ ¬ S u₂ u₁)
    (hM1 : M z u₁ ∧ ¬ M u₁ z) (hM2 : M z u₂ ∧ ¬ M u₂ z) (hM12 : M u₁ u₂ ∧ ¬ M u₂ u₁) :
    peelContourTree ({u₁, u₂, z} : Finset V) M S = {s(u₁, z), s(u₂, z)} := by
  classical
  have hcard : ¬ ({u₁, u₂, z} : Finset V).card ≤ 1 := by
    have hmem : u₁ ∉ ({u₂, z} : Finset V) := by simp [h12, h1z]
    rw [Finset.card_insert_of_notMem hmem, Finset.card_pair h2z]; omega
  have hno_hj : ¬ ∃ u : V, IsPeelableLeaf ({u₁, u₂, z} : Finset V) M S u := by
    rintro ⟨u, hu, hdesc, _, hch⟩
    rcases Finset.mem_insert.mp hu with hu1 | hu'
    · rw [hu1] at hdesc
      have hm : z ∈ activeDescendants ({u₁, u₂, z} : Finset V) M u₁ :=
        mem_activeDescendants_iff.mpr ⟨by simp, h1z.symm, hM1.1⟩
      rw [hdesc] at hm; exact Finset.notMem_empty z hm
    · rcases Finset.mem_insert.mp hu' with hu2 | hu3
      · rw [hu2] at hdesc
        have hm : z ∈ activeDescendants ({u₁, u₂, z} : Finset V) M u₂ :=
          mem_activeDescendants_iff.mpr ⟨by simp, h2z.symm, hM2.1⟩
        rw [hdesc] at hm; exact Finset.notMem_empty z hm
      · rw [Finset.mem_singleton] at hu3; rw [hu3] at hch
        have hsub : {u₁, u₂} ⊆ activeChildren ({u₁, u₂, z} : Finset V) S z := by
          intro x hx
          have hdesc1 : u₁ ∈ activeDescendants ({u₁, u₂, z} : Finset V) S z :=
            mem_activeDescendants_iff.mpr ⟨by simp, h1z, hS1.1⟩
          have hdesc2 : u₂ ∈ activeDescendants ({u₁, u₂, z} : Finset V) S z :=
            mem_activeDescendants_iff.mpr ⟨by simp, h2z, hS2.1⟩
          rcases Finset.mem_insert.mp hx with hx1 | hx2
          · rw [hx1]; refine Finset.mem_filter.mpr ⟨hdesc1, fun w hw hSw ↦ ?_⟩
            rcases Finset.mem_insert.mp (mem_activeDescendants_iff.mp hw).1 with hw1 | hw'
            · exact hw1
            · rcases Finset.mem_insert.mp hw' with hw2 | hw3
              · rw [hw2] at hSw; exact absurd hSw hS12.1
              · rw [Finset.mem_singleton] at hw3
                exact absurd hw3 (mem_activeDescendants_iff.mp hw).2.1
          · rw [Finset.mem_singleton] at hx2; rw [hx2]
            refine Finset.mem_filter.mpr ⟨hdesc2, fun w hw hSw ↦ ?_⟩
            rcases Finset.mem_insert.mp (mem_activeDescendants_iff.mp hw).1 with hw1 | hw'
            · rw [hw1] at hSw; exact absurd hSw hS12.2
            · rcases Finset.mem_insert.mp hw' with hw2 | hw3
              · exact hw2
              · rw [Finset.mem_singleton] at hw3
                exact absurd hw3 (mem_activeDescendants_iff.mp hw).2.1
        have hle := Finset.card_le_card hsub
        rw [Finset.card_pair h12] at hle; omega
  have hanc1 : activeAncestors ({u₁, u₂, z} : Finset V) S u₁ = {z} := by
    ext x; simp only [mem_activeAncestors_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl | rfl | rfl, hne, hSx⟩ <;> [exact absurd rfl hne; exact absurd hSx hS12.1; rfl]
    · rintro rfl; exact ⟨Or.inr (Or.inr rfl), h1z.symm, hS1.1⟩
  have hleaf1 : IsPeelableLeaf ({u₁, u₂, z} : Finset V) S M u₁ := by
    have hdesc1 : activeDescendants ({u₁, u₂, z} : Finset V) S u₁ = ∅ := by
      ext x; simp only [mem_activeDescendants_iff, Finset.mem_insert, Finset.mem_singleton,
        Finset.notMem_empty, iff_false, not_and]
      rintro (rfl | rfl | rfl) hne hSx <;> [exact hne rfl; exact hS12.2 hSx; exact hS1.2 hSx]
    have hch1 : (activeChildren ({u₁, u₂, z} : Finset V) M u₁).card ≤ 1 := by
      have hsub : activeChildren ({u₁, u₂, z} : Finset V) M u₁ ⊆ {z} := fun x hx ↦ by
        rcases mem_activeDescendants_iff.mp (Finset.mem_filter.mp hx).1 with ⟨hxmem, hne, hMx⟩
        rcases Finset.mem_insert.mp hxmem with rfl | hx'
        · exact absurd rfl hne
        · rcases Finset.mem_insert.mp hx' with rfl | hx''
          · exact absurd hMx hM12.2
          · exact hx''
      exact (Finset.card_le_card hsub).trans (by simp)
    exact ⟨Finset.mem_insert_self u₁ _, hdesc1, ⟨z, by simp [hanc1]⟩, hch1⟩
  have hs : ∃ u : V, IsPeelableLeaf ({u₁, u₂, z} : Finset V) S M u := ⟨u₁, hleaf1⟩
  rw [peelContourTree.eq_1, dite_eq_right hcard, dite_eq_right hno_hj, dite_eq_left hs]
  obtain ⟨hmem, hdesc, _, _⟩ := Classical.choose_spec hs
  rcases Finset.mem_insert.mp hmem with hch | hmem'
  · have hpar1 : activeParent ({u₁, u₂, z} : Finset V) S u₁ = z :=
      activeParent_eq_of_least (by simp [hanc1])
        (fun w hw hne ↦ by rw [hanc1, Finset.mem_singleton] at hw; exact absurd hw hne)
        (fun w hw _ ↦ by rw [hanc1, Finset.mem_singleton] at hw; exact hw)
    have her1 : ({u₁, u₂, z} : Finset V).erase u₁ = {z, u₂} := by
      ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hne, rfl | rfl | rfl⟩ <;> [exact absurd rfl hne; exact Or.inr rfl; exact Or.inl rfl]
      · rintro (rfl | rfl)
        · exact ⟨h1z.symm, Or.inr (Or.inr rfl)⟩
        · exact ⟨h12.symm, Or.inr (Or.inl rfl)⟩
    rw [hch]; dsimp only
    rw [hpar1, her1, peelContourTree_pair h2z.symm hM2 hS2, Sym2.eq_swap (a := z) (b := u₂)]
  · rcases Finset.mem_insert.mp hmem' with hch | hmem''
    · have hanc2 : activeAncestors ({u₁, u₂, z} : Finset V) S u₂ = {z} := by
        ext x; simp only [mem_activeAncestors_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨rfl | rfl | rfl, hne, hSx⟩ <;>
            [exact absurd hSx hS12.2; exact absurd rfl hne; rfl]
        · rintro rfl; exact ⟨Or.inr (Or.inr rfl), h2z.symm, hS2.1⟩
      have hpar2 : activeParent ({u₁, u₂, z} : Finset V) S u₂ = z :=
        activeParent_eq_of_least (by simp [hanc2])
          (fun w hw hne ↦ by rw [hanc2, Finset.mem_singleton] at hw; exact absurd hw hne)
          (fun w hw _ ↦ by rw [hanc2, Finset.mem_singleton] at hw; exact hw)
      have her2 : ({u₁, u₂, z} : Finset V).erase u₂ = {z, u₁} := by
        ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hne, rfl | rfl | rfl⟩ <;>
            [exact Or.inr rfl; exact absurd rfl hne; exact Or.inl rfl]
        · rintro (rfl | rfl) <;> [exact ⟨h2z.symm, Or.inr (Or.inr rfl)⟩; exact ⟨h12, Or.inl rfl⟩]
      rw [hch]; dsimp only
      rw [hpar2, her2, peelContourTree_pair h1z.symm hM1 hS1, Sym2.eq_swap (a := z) (b := u₁),
        Finset.pair_comm]
    · rw [Finset.mem_singleton] at hmem''
      have hm : u₁ ∈ activeDescendants ({u₁, u₂, z} : Finset V) S (Classical.choose hs) := by
        rw [hmem'']; exact mem_activeDescendants_iff.mpr ⟨Finset.mem_insert_self u₁ _, h1z, hS1.1⟩
      rw [hdesc] at hm
      exact False.elim (Finset.notMem_empty u₁ hm)

end PeelContourTree

section ContourTreeMain

variable {V : Type*} (K : AbstractSimplicialComplex V) [DecidableEq V] [Fintype V]

/-- Undirected edge set of the `ε`-simplified contour tree under strict total order `lt`. -/
noncomputable def contourTreeEdgesBy [Nonempty V] (f : V → ℝ) (lt : V → V → Prop)
    [IsStrictTotalOrder V lt] (ε : ℝ) : Finset (Sym2 V) :=
  peelContourTree (simplifiedContourTreeNodesBy K f lt ε) (AugMergeLeBy K f lt ε)
    (AugSplitLeBy K f lt ε)

/-- SOS-tie-broken undirected edge set of the `ε`-simplified contour tree. -/
noncomputable def contourTreeEdgesSOS [Nonempty V] (e : V ≃ Fin (Fintype.card V)) (f : V → ℝ)
    (ε : ℝ) : Finset (Sym2 V) :=
  contourTreeEdgesBy K f (sosRel e f) ε

/-- Undirected edge set of the `ε`-simplified contour tree `T_ε(f)`. -/
noncomputable def contourTreeEdges [Nonempty V] (f : V → ℝ) (ε : ℝ) : Finset (Sym2 V) :=
  peelContourTree (simplifiedContourTreeNodes K f ε) (AugMergeLe K f ε) (AugSplitLe K f ε)

/-- Definitional equation for `contourTreeEdges`. -/
theorem contourTreeEdges_def [Nonempty V] (f : V → ℝ) (ε : ℝ) :
    contourTreeEdges K f ε =
      peelContourTree (simplifiedContourTreeNodes K f ε) (AugMergeLe K f ε) (AugSplitLe K f ε) :=
  rfl

private lemma augMergeLeBy_lt_iff_augMergeLe [Nonempty V] {f : V → ℝ}
    (hinj : Function.Injective f) (ε : ℝ) (u v : V) :
    @AugMergeLeBy V K _ _ _ f (fun a b ↦ f a < f b)
        (isStrictTotalOrder_lt_of_injective hinj) ε u v ↔
      AugMergeLe K f ε u v := by
  classical
  have := isStrictTotalOrder_lt_of_injective hinj
  have hlow : ∀ x, @augMergeLowerBy V K _ _ _ f (fun a b ↦ f a < f b)
      (isStrictTotalOrder_lt_of_injective hinj) ε x = augMergeLower K f ε x := fun x ↦ by
    dsimp [augMergeLowerBy, augMergeLower]
    by_cases h : IsSimplifiedMergeNode K f ε x
    · have h' : @IsSimplifiedMergeNodeBy V K _ _ _ f (fun a b ↦ f a < f b)
          (isStrictTotalOrder_lt_of_injective hinj) ε x :=
        (isSimplifiedMergeNodeBy_eq_isSimplifiedMergeNode K hinj ε x).mpr h
      rw [ite_eq_left_iff.mpr fun hm ↦ absurd h' hm, ite_eq_left_iff.mpr fun hm ↦ absurd h hm]
    · have h' : ¬ @IsSimplifiedMergeNodeBy V K _ _ _ f (fun a b ↦ f a < f b)
          (isStrictTotalOrder_lt_of_injective hinj) ε x :=
        fun hx ↦ h ((isSimplifiedMergeNodeBy_eq_isSimplifiedMergeNode K hinj ε x).mp hx)
      rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm h', ite_eq_right_iff.mpr fun hm ↦ absurd hm h,
        simplifiedMergeEdgeVBy_lt_eq_simplifiedMergeEdge K hinj]
  have hupp : ∀ x, @augMergeUpperBy V K _ _ _ f (fun a b ↦ f a < f b)
      (isStrictTotalOrder_lt_of_injective hinj) ε x = augMergeUpper K f ε x := fun x ↦ by
    dsimp [augMergeUpperBy, augMergeUpper]
    by_cases h : IsSimplifiedMergeNode K f ε x
    · have h' : @IsSimplifiedMergeNodeBy V K _ _ _ f (fun a b ↦ f a < f b)
          (isStrictTotalOrder_lt_of_injective hinj) ε x :=
        (isSimplifiedMergeNodeBy_eq_isSimplifiedMergeNode K hinj ε x).mpr h
      rw [ite_eq_left_iff.mpr fun hm ↦ absurd h' hm, ite_eq_left_iff.mpr fun hm ↦ absurd h hm]
    · have h' : ¬ @IsSimplifiedMergeNodeBy V K _ _ _ f (fun a b ↦ f a < f b)
          (isStrictTotalOrder_lt_of_injective hinj) ε x :=
        fun hx ↦ h ((isSimplifiedMergeNodeBy_eq_isSimplifiedMergeNode K hinj ε x).mp hx)
      rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm h', ite_eq_right_iff.mpr fun hm ↦ absurd hm h,
        simplifiedMergeEdgeVBy_lt_eq_simplifiedMergeEdge K hinj]
  have hmt : ∀ a b, MergeTreeLeBy K (fun a' b' ↦ f a' < f b') a b ↔ MergeTreeLe K f a b :=
    fun _ _ ↦ Iff.rfl
  simp only [AugMergeLeBy, AugMergeLe, isSimplifiedMergeNodeBy_eq_isSimplifiedMergeNode K hinj,
    simplifiedMergeEdgeVBy_lt_eq_simplifiedMergeEdge K hinj, hlow, hupp, hmt]

private lemma augSplitLeBy_lt_iff_augSplitLe [Nonempty V] {f : V → ℝ}
    (hinj : Function.Injective f) (ε : ℝ) (u v : V) :
    @AugSplitLeBy V K _ _ _ f (fun a b ↦ f a < f b)
        (isStrictTotalOrder_lt_of_injective hinj) ε u v ↔
      AugSplitLe K f ε u v := by
  classical
  have := isStrictTotalOrder_lt_of_injective hinj
  have hlow : ∀ x, @augSplitLowerBy V K _ _ _ f (fun a b ↦ f a < f b)
      (isStrictTotalOrder_lt_of_injective hinj) ε x = augSplitLower K f ε x := fun x ↦ by
    dsimp [augSplitLowerBy, augSplitLower]
    by_cases h : IsSimplifiedSplitNode K f ε x
    · have h' : @IsSimplifiedSplitNodeBy V K _ _ _ f (fun a b ↦ f a < f b)
          (isStrictTotalOrder_lt_of_injective hinj) ε x :=
        (isSimplifiedSplitNodeBy_eq_isSimplifiedSplitNode K hinj ε x).mpr h
      rw [ite_eq_left_iff.mpr fun hm ↦ absurd h' hm, ite_eq_left_iff.mpr fun hm ↦ absurd h hm]
    · have h' : ¬ @IsSimplifiedSplitNodeBy V K _ _ _ f (fun a b ↦ f a < f b)
          (isStrictTotalOrder_lt_of_injective hinj) ε x :=
        fun hx ↦ h ((isSimplifiedSplitNodeBy_eq_isSimplifiedSplitNode K hinj ε x).mp hx)
      rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm h', ite_eq_right_iff.mpr fun hm ↦ absurd hm h,
        simplifiedSplitEdgeVBy_lt_eq_simplifiedSplitEdge K hinj]
  have hupp : ∀ x, @augSplitUpperBy V K _ _ _ f (fun a b ↦ f a < f b)
      (isStrictTotalOrder_lt_of_injective hinj) ε x = augSplitUpper K f ε x := fun x ↦ by
    dsimp [augSplitUpperBy, augSplitUpper]
    by_cases h : IsSimplifiedSplitNode K f ε x
    · have h' : @IsSimplifiedSplitNodeBy V K _ _ _ f (fun a b ↦ f a < f b)
          (isStrictTotalOrder_lt_of_injective hinj) ε x :=
        (isSimplifiedSplitNodeBy_eq_isSimplifiedSplitNode K hinj ε x).mpr h
      rw [ite_eq_left_iff.mpr fun hm ↦ absurd h' hm, ite_eq_left_iff.mpr fun hm ↦ absurd h hm]
    · have h' : ¬ @IsSimplifiedSplitNodeBy V K _ _ _ f (fun a b ↦ f a < f b)
          (isStrictTotalOrder_lt_of_injective hinj) ε x :=
        fun hx ↦ h ((isSimplifiedSplitNodeBy_eq_isSimplifiedSplitNode K hinj ε x).mp hx)
      rw [ite_eq_right_iff.mpr fun hm ↦ absurd hm h', ite_eq_right_iff.mpr fun hm ↦ absurd hm h,
        simplifiedSplitEdgeVBy_lt_eq_simplifiedSplitEdge K hinj]
  have hmt : ∀ a b, MergeTreeLeBy K (fun z w ↦ f w < f z) a b ↔
      MergeTreeLe K (fun z ↦ -f z) a b := fun a b ↦ by
    rw [neg_lt_rel_eq f]
    rfl
  simp only [AugSplitLeBy, AugSplitLe, isSimplifiedSplitNodeBy_eq_isSimplifiedSplitNode K hinj,
    simplifiedSplitEdgeVBy_lt_eq_simplifiedSplitEdge K hinj, hlow, hupp, hmt]

/-- When `f` is vertex-injective, `contourTreeEdgesBy` for `<` coincides with `contourTreeEdges`.
-/
theorem contourTreeEdgesBy_lt_eq_contourTreeEdges [Nonempty V] {f : V → ℝ}
    (hinj : Function.Injective f) (ε : ℝ) :
    @contourTreeEdgesBy V K _ _ _ f (fun u v ↦ f u < f v)
      (isStrictTotalOrder_lt_of_injective hinj) ε = contourTreeEdges K f ε := by
  have := isStrictTotalOrder_lt_of_injective hinj
  have hnodes : @simplifiedContourTreeNodesBy V K _ _ _ f (fun u v ↦ f u < f v)
      (isStrictTotalOrder_lt_of_injective hinj) ε = simplifiedContourTreeNodes K f ε := by
    ext x
    simp only [mem_simplifiedContourTreeNodesBy_iff, mem_simplifiedContourTreeNodes_iff,
      isSimplifiedContourTreeNodeBy_eq_isSimplifiedContourTreeNode K hinj]
  rw [contourTreeEdgesBy, contourTreeEdges, hnodes]
  exact peelContourTree_congr (simplifiedContourTreeNodes K f ε)
    (fun u _ v _ ↦ augMergeLeBy_lt_iff_augMergeLe K hinj ε u v)
    (fun u _ v _ ↦ augSplitLeBy_lt_iff_augSplitLe K hinj ε u v)

private lemma contourTreeEdgesBy_congr_rel [Nonempty V] (f : V → ℝ) {r₁ r₂ : V → V → Prop}
    [IsStrictTotalOrder V r₁] [IsStrictTotalOrder V r₂] (hr : r₁ = r₂) (ε : ℝ) :
    contourTreeEdgesBy K f r₁ ε = contourTreeEdgesBy K f r₂ ε := by
  subst hr; rfl

/-- When `f` is vertex-injective, `contourTreeEdgesSOS` coincides with `contourTreeEdges`. -/
theorem contourTreeEdgesSOS_eq_contourTreeEdges [Nonempty V] (e : V ≃ Fin (Fintype.card V))
    {f : V → ℝ} (hinj : Function.Injective f) (ε : ℝ) :
    contourTreeEdgesSOS K e f ε = contourTreeEdges K f ε := by
  have := isStrictTotalOrder_lt_of_injective hinj
  exact (contourTreeEdgesBy_congr_rel K f (sosRel_eq_lt e hinj) ε).trans
    (contourTreeEdgesBy_lt_eq_contourTreeEdges K hinj ε)

omit [DecidableEq V] [Fintype V] in
private lemma lt_extend_iff_of_ne (g : V → ℝ) (r : V → V → Prop) [IsStrictTotalOrder V r]
    (hr : ∀ {u v : V}, g u < g v → r u v) {u v : V} (hne : g u ≠ g v) :
    r u v ↔ g u < g v :=
  ⟨fun huv ↦ (lt_or_gt_of_ne hne).resolve_right fun hgt ↦ asymm_of r huv (hr hgt), hr⟩

/-- For `x ≠ globalMaxBy lt` on a connected complex with `lt` extending `<` on `f` and
`ε < f (globalMaxBy lt) - f (globalMinBy lt)`, `simplifiedMergeEdgeVBy` yields a valid edge of
`M_ε`. -/
theorem isSimplifiedMergeEdgeBy_simplifiedMergeEdgeVBy_vertex [Nonempty V]
    (hconn : IsConnectedComplex K) {f : V → ℝ} {lt : V → V → Prop} [IsStrictTotalOrder V lt]
    (hlt : ∀ {u v : V}, f u < f v → lt u v) {ε : ℝ}
    (hε : ε < f (globalMaxBy lt) - f (globalMinBy lt)) {x : V} (hx : x ≠ globalMaxBy lt) :
    IsSimplifiedMergeEdgeBy K f lt ε (simplifiedMergeEdgeVBy K f lt ε x).1
      (simplifiedMergeEdgeVBy K f lt ε x).2 := by
  have hlt_x : lt x (globalMaxBy lt) :=
    (trichotomous_of lt x (globalMaxBy lt)).resolve_right
      (Or.rec hx (isGlobalMaxBy_globalMaxBy lt x))
  exact isSimplifiedMergeEdgeBy_simplifiedMergeEdgeVBy K hconn hlt hε hlt_x

/-- For `x ≠ globalMinBy lt` on a connected complex with `lt` extending `<` on `f` and
`ε < f (globalMaxBy lt) - f (globalMinBy lt)`, `simplifiedSplitEdgeVBy` yields a valid edge of
`M_ε(-f)`. -/
theorem isSimplifiedSplitEdgeBy_simplifiedSplitEdgeVBy_vertex [Nonempty V]
    (hconn : IsConnectedComplex K) {f : V → ℝ} {lt : V → V → Prop} [IsStrictTotalOrder V lt]
    (hlt : ∀ {u v : V}, f u < f v → lt u v) {ε : ℝ}
    (hε : ε < f (globalMaxBy lt) - f (globalMinBy lt)) {x : V} (hx : x ≠ globalMinBy lt) :
    IsSimplifiedSplitEdgeBy K f lt ε (simplifiedSplitEdgeVBy K f lt ε x).1
      (simplifiedSplitEdgeVBy K f lt ε x).2 := by
  have hlt_flip : ∀ {u v : V}, (-f) u < (-f) v → lt v u := fun h ↦ hlt (neg_lt_neg_iff.mp h)
  have hlt_x : lt (globalMinBy lt) x :=
    (trichotomous_of lt (globalMinBy lt) x).resolve_right
      (Or.rec hx.symm (isGlobalMinBy_globalMinBy lt x))
  have hmax_flip : @globalMaxBy V _ _ (fun u v ↦ lt v u) inferInstance = globalMinBy lt := rfl
  have hmin_flip : @globalMinBy V _ _ (fun u v ↦ lt v u) inferInstance = globalMaxBy lt := by
    rw [globalMinBy_eq_iff]
    exact fun v ↦ isGlobalMaxBy_globalMaxBy lt v
  have hε_neg : ε < (-f) (@globalMaxBy V _ _ (fun u v ↦ lt v u) inferInstance) -
      (-f) (@globalMinBy V _ _ (fun u v ↦ lt v u) inferInstance) := by
    rw [hmax_flip, hmin_flip]
    change ε < -f (globalMinBy lt) - -f (globalMaxBy lt)
    linarith
  exact isSimplifiedMergeEdgeBy_simplifiedMergeEdgeVBy K hconn hlt_flip hε_neg hlt_x

/-- Congruence of `contourTreeEdgesBy` without assuming injectivity of `f'`. -/
theorem contourTreeEdgesBy_congr [Nonempty V] (hconn : IsConnectedComplex K)
    {f f' : V → ℝ} (hinj : Function.Injective f) {lt lt' : V → V → Prop}
    [IsStrictTotalOrder V lt] [IsStrictTotalOrder V lt']
    (hlt : ∀ {u v : V}, f u < f v → lt u v) (hlt' : ∀ {u v : V}, f' u < f' v → lt' u v)
    {ε ε' : ℝ} (hε : ε < f (globalMaxBy lt) - f (globalMinBy lt))
    (hmerge_node : ∀ x, IsSimplifiedMergeNodeBy K f' lt' ε' x ↔ IsSimplifiedMergeNodeBy K f lt ε x)
    (hsplit_node : ∀ x, IsSimplifiedSplitNodeBy K f' lt' ε' x ↔ IsSimplifiedSplitNodeBy K f lt ε x)
    (hmerge_le : ∀ a b, IsSimplifiedMergeNodeBy K f lt ε a →
      IsSimplifiedMergeNodeBy K f lt ε b → (MergeTreeLeBy K lt' a b ↔ MergeTreeLeBy K lt a b))
    (hsplit_le : ∀ a b, IsSimplifiedSplitNodeBy K f lt ε a →
      IsSimplifiedSplitNodeBy K f lt ε b →
      (MergeTreeLeBy K (fun u v ↦ lt' v u) a b ↔ MergeTreeLeBy K (fun u v ↦ lt v u) a b))
    (hmerge_edge : ∀ x, IsSimplifiedContourTreeNodeBy K f lt ε x →
      ¬ IsSimplifiedMergeNodeBy K f lt ε x →
      simplifiedMergeEdgeVBy K f' lt' ε' x = simplifiedMergeEdgeVBy K f lt ε x)
    (hsplit_edge : ∀ x, IsSimplifiedContourTreeNodeBy K f lt ε x →
      ¬ IsSimplifiedSplitNodeBy K f lt ε x →
      simplifiedSplitEdgeVBy K f' lt' ε' x = simplifiedSplitEdgeVBy K f lt ε x)
    (hval : ∀ x, IsSimplifiedContourTreeNodeBy K f lt ε x → f' x = f x) :
    contourTreeEdgesBy K f' lt' ε' = contourTreeEdgesBy K f lt ε := by
  classical
  have hnodes : simplifiedContourTreeNodesBy K f' lt' ε' =
      simplifiedContourTreeNodesBy K f lt ε := by
    ext x
    simp only [mem_simplifiedContourTreeNodesBy_iff, isSimplifiedContourTreeNodeBy_iff,
      hmerge_node x, hsplit_node x]
  have hml : ∀ u, IsSimplifiedContourTreeNodeBy K f lt ε u →
      augMergeLowerBy K f' lt' ε' u = augMergeLowerBy K f lt ε u ∧
        IsSimplifiedMergeNodeBy K f lt ε (augMergeLowerBy K f lt ε u) := by
    intro u hu
    dsimp [augMergeLowerBy]
    by_cases hum : IsSimplifiedMergeNodeBy K f lt ε u
    · have hum' : IsSimplifiedMergeNodeBy K f' lt' ε' u := (hmerge_node u).mpr hum
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hum' h, ite_eq_left_iff.mpr fun h ↦ absurd hum h]
      exact ⟨rfl, hum⟩
    · have hum' : ¬ IsSimplifiedMergeNodeBy K f' lt' ε' u := fun h ↦ hum ((hmerge_node u).mp h)
      have hne_max : u ≠ globalMaxBy lt := fun h ↦
        hum (h ▸ isSimplifiedMergeNodeBy_globalMaxBy K f lt ε)
      have hedge := isSimplifiedMergeEdgeBy_simplifiedMergeEdgeVBy_vertex K hconn hlt hε hne_max
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hum', ite_eq_right_iff.mpr fun h ↦ absurd h hum,
        hmerge_edge u hu hum]
      exact ⟨rfl, hedge.1⟩
  have hmu : ∀ u, IsSimplifiedContourTreeNodeBy K f lt ε u →
      augMergeUpperBy K f' lt' ε' u = augMergeUpperBy K f lt ε u ∧
        IsSimplifiedMergeNodeBy K f lt ε (augMergeUpperBy K f lt ε u) := by
    intro u hu
    dsimp [augMergeUpperBy]
    by_cases hum : IsSimplifiedMergeNodeBy K f lt ε u
    · have hum' : IsSimplifiedMergeNodeBy K f' lt' ε' u := (hmerge_node u).mpr hum
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hum' h, ite_eq_left_iff.mpr fun h ↦ absurd hum h]
      exact ⟨rfl, hum⟩
    · have hum' : ¬ IsSimplifiedMergeNodeBy K f' lt' ε' u := fun h ↦ hum ((hmerge_node u).mp h)
      have hne_max : u ≠ globalMaxBy lt := fun h ↦
        hum (h ▸ isSimplifiedMergeNodeBy_globalMaxBy K f lt ε)
      have hedge := isSimplifiedMergeEdgeBy_simplifiedMergeEdgeVBy_vertex K hconn hlt hε hne_max
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hum', ite_eq_right_iff.mpr fun h ↦ absurd h hum,
        hmerge_edge u hu hum]
      exact ⟨rfl, hedge.2.1⟩
  have hsl : ∀ u, IsSimplifiedContourTreeNodeBy K f lt ε u →
      augSplitLowerBy K f' lt' ε' u = augSplitLowerBy K f lt ε u ∧
        IsSimplifiedSplitNodeBy K f lt ε (augSplitLowerBy K f lt ε u) := by
    intro u hu
    dsimp [augSplitLowerBy]
    by_cases hus : IsSimplifiedSplitNodeBy K f lt ε u
    · have hus' : IsSimplifiedSplitNodeBy K f' lt' ε' u := (hsplit_node u).mpr hus
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hus' h, ite_eq_left_iff.mpr fun h ↦ absurd hus h]
      exact ⟨rfl, hus⟩
    · have hus' : ¬ IsSimplifiedSplitNodeBy K f' lt' ε' u := fun h ↦ hus ((hsplit_node u).mp h)
      have hne_min : u ≠ globalMinBy lt := fun h ↦
        hus (h ▸ Or.inr (Or.inr fun v ↦ isGlobalMinBy_globalMinBy lt v))
      have hedge := isSimplifiedSplitEdgeBy_simplifiedSplitEdgeVBy_vertex K hconn hlt hε hne_min
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hus', ite_eq_right_iff.mpr fun h ↦ absurd h hus,
        hsplit_edge u hu hus]
      exact ⟨rfl, hedge.1⟩
  have hsu : ∀ u, IsSimplifiedContourTreeNodeBy K f lt ε u →
      augSplitUpperBy K f' lt' ε' u = augSplitUpperBy K f lt ε u ∧
        IsSimplifiedSplitNodeBy K f lt ε (augSplitUpperBy K f lt ε u) := by
    intro u hu
    dsimp [augSplitUpperBy]
    by_cases hus : IsSimplifiedSplitNodeBy K f lt ε u
    · have hus' : IsSimplifiedSplitNodeBy K f' lt' ε' u := (hsplit_node u).mpr hus
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hus' h, ite_eq_left_iff.mpr fun h ↦ absurd hus h]
      exact ⟨rfl, hus⟩
    · have hus' : ¬ IsSimplifiedSplitNodeBy K f' lt' ε' u := fun h ↦ hus ((hsplit_node u).mp h)
      have hne_min : u ≠ globalMinBy lt := fun h ↦
        hus (h ▸ Or.inr (Or.inr fun v ↦ isGlobalMinBy_globalMinBy lt v))
      have hedge := isSimplifiedSplitEdgeBy_simplifiedSplitEdgeVBy_vertex K hconn hlt hε hne_min
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hus', ite_eq_right_iff.mpr fun h ↦ absurd h hus,
        hsplit_edge u hu hus]
      exact ⟨rfl, hedge.2.1⟩
  have hlt_congr : ∀ {u v : V}, IsSimplifiedContourTreeNodeBy K f lt ε u →
      IsSimplifiedContourTreeNodeBy K f lt ε v → (lt' u v ↔ lt u v) := fun {u v} hu hv ↦ by
    by_cases heq : u = v
    · subst heq; exact ⟨fun h ↦ absurd h (irrefl_of lt' u), fun h ↦ absurd h (irrefl_of lt u)⟩
    · have hne : f u ≠ f v := fun h ↦ heq (hinj h)
      have hne' : f' u ≠ f' v := by rw [hval u hu, hval v hv]; exact hne
      rw [lt_extend_iff_of_ne f' lt' (fun {_ _} h ↦ hlt' h) hne',
        lt_extend_iff_of_ne f lt (fun {_ _} h ↦ hlt h) hne, hval u hu, hval v hv]
  rw [contourTreeEdgesBy, contourTreeEdgesBy, hnodes]
  refine peelContourTree_congr (simplifiedContourTreeNodesBy K f lt ε) ?_ ?_
  · intro u hu v hv
    rw [mem_simplifiedContourTreeNodesBy_iff] at hu hv
    obtain ⟨hmu_eq, hmu_node⟩ := hmu u hu
    obtain ⟨hml_eq, hml_node⟩ := hml v hv
    simp only [AugMergeLeBy, hmerge_node u, hmerge_node v, hmu_eq, hml_eq,
      hmerge_le _ _ hmu_node hml_node]
    refine or_congr_right (or_congr ?_ Iff.rfl)
    refine and_congr_right fun hum ↦ and_congr_right fun hvm ↦ ?_
    rw [hmerge_edge u hu hum, hmerge_edge v hv hvm, hlt_congr hu hv]
  · intro u hu v hv
    rw [mem_simplifiedContourTreeNodesBy_iff] at hu hv
    obtain ⟨hsu_eq, hsu_node⟩ := hsu u hu
    obtain ⟨hsl_eq, hsl_node⟩ := hsl v hv
    simp only [AugSplitLeBy, hsplit_node u, hsplit_node v, hsu_eq, hsl_eq,
      hsplit_le _ _ hsu_node hsl_node]
    refine or_congr_right (or_congr ?_ Iff.rfl)
    refine and_congr_right fun hus ↦ and_congr_right fun hvs ↦ ?_
    rw [hsplit_edge u hu hus, hsplit_edge v hv hvs, hlt_congr hv hu]

/-- For `x ≠ globalMax f` on a connected complex with `ε < f (globalMax f) - f (globalMin f)`,
`simplifiedMergeEdge K f ε (vertex K x)` is a valid edge of `M_ε(f)`. -/
theorem isSimplifiedMergeEdge_simplifiedMergeEdge_vertex [Nonempty V] (hconn : IsConnectedComplex K)
    {f : V → ℝ} (hinj : Function.Injective f) {ε : ℝ}
    (hε : ε < f (globalMax f) - f (globalMin f)) {x : V} (hx : x ≠ globalMax f) :
    IsSimplifiedMergeEdge K f ε (simplifiedMergeEdge K f ε (vertex K x)).1
      (simplifiedMergeEdge K f ε (vertex K x)).2 := by
  have hlt : plExtension K f (vertex K x) < f (globalMax f) := by
    rw [plExtension_vertex]
    exact lt_of_le_of_ne (isGlobalMax_globalMax f x) fun h ↦ hx (hinj h)
  exact isSimplifiedMergeEdge_simplifiedMergeEdge K hconn hinj hε hlt

/-- For `x ≠ globalMin f` on a connected complex with `ε < f (globalMax f) - f (globalMin f)`,
`simplifiedSplitEdge K f ε (vertex K x)` is a valid edge of `M_ε(-f)`. -/
theorem isSimplifiedSplitEdge_simplifiedSplitEdge_vertex [Nonempty V] (hconn : IsConnectedComplex K)
    {f : V → ℝ} (hinj : Function.Injective f) {ε : ℝ}
    (hε : ε < f (globalMax f) - f (globalMin f)) {x : V} (hx : x ≠ globalMin f) :
    IsSimplifiedSplitEdge K f ε (simplifiedSplitEdge K f ε (vertex K x)).1
      (simplifiedSplitEdge K f ε (vertex K x)).2 := by
  have hlt : plExtension K (fun z ↦ -f z) (vertex K x) < (-f) (globalMax fun z ↦ -f z) := by
    rw [plExtension_vertex]
    have hle : -f (globalMin f) ≤ -f (globalMax fun z ↦ -f z) :=
      isGlobalMax_globalMax (fun z ↦ -f z) (globalMin f)
    have hlt_min : f (globalMin f) < f x :=
      lt_of_le_of_ne (isGlobalMin_globalMin f x) fun h ↦ hx (hinj h.symm)
    change -f x < -f (globalMax fun z ↦ -f z)
    linarith
  have hε_neg : ε < (-f) (globalMax fun z ↦ -f z) - (-f) (globalMin fun z ↦ -f z) := by
    have h1 : -f (globalMin f) ≤ -f (globalMax fun z ↦ -f z) :=
      isGlobalMax_globalMax (fun z ↦ -f z) (globalMin f)
    have h2 : -f (globalMin fun z ↦ -f z) ≤ -f (globalMax f) :=
      isGlobalMin_globalMin (fun z ↦ -f z) (globalMax f)
    change ε < -f (globalMax fun z ↦ -f z) - -f (globalMin fun z ↦ -f z)
    linarith
  exact isSimplifiedMergeEdge_simplifiedMergeEdge K hconn
    (fun _ _ h ↦ hinj (neg_inj.mp h)) hε_neg hlt

/-- Congruence of `contourTreeEdges` when `f` and `f'` induce the same simplified merge and
split trees and edge subdivisions. -/
theorem contourTreeEdges_congr [Nonempty V] (hconn : IsConnectedComplex K) {f f' : V → ℝ}
    (hinj : Function.Injective f) {ε ε' : ℝ}
    (hε : ε < f (globalMax f) - f (globalMin f))
    (hmerge_node : ∀ x, IsSimplifiedMergeNode K f' ε' x ↔ IsSimplifiedMergeNode K f ε x)
    (hsplit_node : ∀ x, IsSimplifiedSplitNode K f' ε' x ↔ IsSimplifiedSplitNode K f ε x)
    (hmerge_le : ∀ a b, IsSimplifiedMergeNode K f ε a → IsSimplifiedMergeNode K f ε b →
      (MergeTreeLe K f' a b ↔ MergeTreeLe K f a b))
    (hsplit_le : ∀ a b, IsSimplifiedSplitNode K f ε a → IsSimplifiedSplitNode K f ε b →
      (MergeTreeLe K (fun z ↦ -f' z) a b ↔ MergeTreeLe K (fun z ↦ -f z) a b))
    (hmerge_edge : ∀ x, IsSimplifiedContourTreeNode K f ε x → ¬ IsSimplifiedMergeNode K f ε x →
      simplifiedMergeEdge K f' ε' (vertex K x) = simplifiedMergeEdge K f ε (vertex K x))
    (hsplit_edge : ∀ x, IsSimplifiedContourTreeNode K f ε x → ¬ IsSimplifiedSplitNode K f ε x →
      simplifiedSplitEdge K f' ε' (vertex K x) = simplifiedSplitEdge K f ε (vertex K x))
    (hval : ∀ x, IsSimplifiedContourTreeNode K f ε x → f' x = f x) :
    contourTreeEdges K f' ε' = contourTreeEdges K f ε := by
  classical
  have hnodes : simplifiedContourTreeNodes K f' ε' = simplifiedContourTreeNodes K f ε := by
    ext x
    simp only [mem_simplifiedContourTreeNodes_iff, isSimplifiedContourTreeNode_iff,
      hmerge_node x, hsplit_node x]
  have hml : ∀ u, IsSimplifiedContourTreeNode K f ε u →
      augMergeLower K f' ε' u = augMergeLower K f ε u ∧
        IsSimplifiedMergeNode K f ε (augMergeLower K f ε u) := by
    intro u hu
    dsimp [augMergeLower]
    by_cases hum : IsSimplifiedMergeNode K f ε u
    · have hum' : IsSimplifiedMergeNode K f' ε' u := (hmerge_node u).mpr hum
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hum' h, ite_eq_left_iff.mpr fun h ↦ absurd hum h]
      exact ⟨rfl, hum⟩
    · have hum' : ¬ IsSimplifiedMergeNode K f' ε' u := fun h ↦ hum ((hmerge_node u).mp h)
      have hne_max : u ≠ globalMax f := fun h ↦ hum (h ▸ isSimplifiedMergeNode_globalMax K f ε)
      have hedge := isSimplifiedMergeEdge_simplifiedMergeEdge_vertex K hconn hinj hε hne_max
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hum', ite_eq_right_iff.mpr fun h ↦ absurd h hum,
        hmerge_edge u hu hum]
      exact ⟨rfl, hedge.1⟩
  have hmu : ∀ u, IsSimplifiedContourTreeNode K f ε u →
      augMergeUpper K f' ε' u = augMergeUpper K f ε u ∧
        IsSimplifiedMergeNode K f ε (augMergeUpper K f ε u) := by
    intro u hu
    dsimp [augMergeUpper]
    by_cases hum : IsSimplifiedMergeNode K f ε u
    · have hum' : IsSimplifiedMergeNode K f' ε' u := (hmerge_node u).mpr hum
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hum' h, ite_eq_left_iff.mpr fun h ↦ absurd hum h]
      exact ⟨rfl, hum⟩
    · have hum' : ¬ IsSimplifiedMergeNode K f' ε' u := fun h ↦ hum ((hmerge_node u).mp h)
      have hne_max : u ≠ globalMax f := fun h ↦ hum (h ▸ isSimplifiedMergeNode_globalMax K f ε)
      have hedge := isSimplifiedMergeEdge_simplifiedMergeEdge_vertex K hconn hinj hε hne_max
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hum', ite_eq_right_iff.mpr fun h ↦ absurd h hum,
        hmerge_edge u hu hum]
      exact ⟨rfl, hedge.2.1⟩
  have hsl : ∀ u, IsSimplifiedContourTreeNode K f ε u →
      augSplitLower K f' ε' u = augSplitLower K f ε u ∧
        IsSimplifiedSplitNode K f ε (augSplitLower K f ε u) := by
    intro u hu
    dsimp [augSplitLower]
    by_cases hus : IsSimplifiedSplitNode K f ε u
    · have hus' : IsSimplifiedSplitNode K f' ε' u := (hsplit_node u).mpr hus
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hus' h, ite_eq_left_iff.mpr fun h ↦ absurd hus h]
      exact ⟨rfl, hus⟩
    · have hus' : ¬ IsSimplifiedSplitNode K f' ε' u := fun h ↦ hus ((hsplit_node u).mp h)
      have hne_min : u ≠ globalMin f := fun h ↦
        hus (h ▸ Or.inr (Or.inr fun v ↦ neg_le_neg (isGlobalMin_globalMin f v)))
      have hedge := isSimplifiedSplitEdge_simplifiedSplitEdge_vertex K hconn hinj hε hne_min
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hus', ite_eq_right_iff.mpr fun h ↦ absurd h hus,
        hsplit_edge u hu hus]
      exact ⟨rfl, hedge.1⟩
  have hsu : ∀ u, IsSimplifiedContourTreeNode K f ε u →
      augSplitUpper K f' ε' u = augSplitUpper K f ε u ∧
        IsSimplifiedSplitNode K f ε (augSplitUpper K f ε u) := by
    intro u hu
    dsimp [augSplitUpper]
    by_cases hus : IsSimplifiedSplitNode K f ε u
    · have hus' : IsSimplifiedSplitNode K f' ε' u := (hsplit_node u).mpr hus
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hus' h, ite_eq_left_iff.mpr fun h ↦ absurd hus h]
      exact ⟨rfl, hus⟩
    · have hus' : ¬ IsSimplifiedSplitNode K f' ε' u := fun h ↦ hus ((hsplit_node u).mp h)
      have hne_min : u ≠ globalMin f := fun h ↦
        hus (h ▸ Or.inr (Or.inr fun v ↦ neg_le_neg (isGlobalMin_globalMin f v)))
      have hedge := isSimplifiedSplitEdge_simplifiedSplitEdge_vertex K hconn hinj hε hne_min
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hus', ite_eq_right_iff.mpr fun h ↦ absurd h hus,
        hsplit_edge u hu hus]
      exact ⟨rfl, hedge.2.1⟩
  rw [contourTreeEdges, contourTreeEdges, hnodes]
  refine peelContourTree_congr (simplifiedContourTreeNodes K f ε) ?_ ?_
  · intro u hu v hv
    rw [mem_simplifiedContourTreeNodes_iff] at hu hv
    obtain ⟨hmu_eq, hmu_node⟩ := hmu u hu
    obtain ⟨hml_eq, hml_node⟩ := hml v hv
    simp only [AugMergeLe, hmerge_node u, hmerge_node v, hmu_eq, hml_eq,
      hmerge_le _ _ hmu_node hml_node]
    refine or_congr_right (or_congr ?_ Iff.rfl)
    refine and_congr_right fun hum ↦ and_congr_right fun hvm ↦ ?_
    rw [hmerge_edge u hu hum, hmerge_edge v hv hvm, hval u hu, hval v hv]
  · intro u hu v hv
    rw [mem_simplifiedContourTreeNodes_iff] at hu hv
    obtain ⟨hsu_eq, hsu_node⟩ := hsu u hu
    obtain ⟨hsl_eq, hsl_node⟩ := hsl v hv
    simp only [AugSplitLe, hsplit_node u, hsplit_node v, hsu_eq, hsl_eq,
      hsplit_le _ _ hsu_node hsl_node]
    refine or_congr_right (or_congr ?_ Iff.rfl)
    refine and_congr_right fun hus ↦ and_congr_right fun hvs ↦ ?_
    rw [hsplit_edge u hu hus, hsplit_edge v hv hvs, hval u hu, hval v hv]

end ContourTreeMain

end Papers.arxiv_2610_12371
