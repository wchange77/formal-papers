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
public import Papers.arxiv_2610_12371.MergeTree
public import Papers.arxiv_2610_12371.SimulationOfSimplicity

import Mathlib.Tactic.Linarith

/-!
# Simplified Merge Trees and Merge-Tree Segmentation Regions

Formalizes persistence-simplified merge trees `M_ε(f)` and their induced segmentation regions
`π⁻¹_{M_ε(f)}(a, b)` from Sections 2.2, 3.2, and Appendix A.4.2 of Gorski, Liang, Guo, and Wang
(`arXiv:2610.12371v1`), both topologically on `Realization K` for injective fields and
combinatorially on vertices for arbitrary strict total tie-breaking orders (`*By` / Simulation of
Simplicity `*SOS`).

## Main declarations

- `Papers.arxiv_2610_12371.IsSimplifiedMin`, `Papers.arxiv_2610_12371.IsSimplifiedMinBy`,
  `Papers.arxiv_2610_12371.IsSimplifiedJoinSaddle`,
  `Papers.arxiv_2610_12371.IsSimplifiedJoinSaddleBy`,
  `Papers.arxiv_2610_12371.IsSimplifiedMergeNode`,
  `Papers.arxiv_2610_12371.IsSimplifiedMergeNodeBy`,
  `Papers.arxiv_2610_12371.IsSimplifiedMergeEdge`,
  `Papers.arxiv_2610_12371.IsSimplifiedMergeEdgeBy`, and `*SOS` counterparts: nodes and directed
  edges of `M_ε(f)`.
- `Papers.arxiv_2610_12371.InSimplifiedMergeRegion`,
  `Papers.arxiv_2610_12371.inSimplifiedMergeRegion_unique`,
  `Papers.arxiv_2610_12371.exists_inSimplifiedMergeRegion`,
  `Papers.arxiv_2610_12371.simplifiedMergeEdge`: topological segmentation regions on
  `Realization K` for injective scalar fields.
- `Papers.arxiv_2610_12371.InSimplifiedMergeRegionVBy`,
  `Papers.arxiv_2610_12371.inSimplifiedMergeRegionVBy_unique`,
  `Papers.arxiv_2610_12371.exists_inSimplifiedMergeRegionVBy`,
  `Papers.arxiv_2610_12371.simplifiedMergeEdgeVBy`: tie-breaking vertex-level merge-tree
  segmentation under any strict total order extending `<`.
-/

@[expose] public section

open AbstractSimplicialComplex Set

namespace Papers.arxiv_2610_12371

section SimplifiedMergeTree

variable {V : Type*} (K : AbstractSimplicialComplex V) [DecidableEq V] [Fintype V]

/-- A local minimum `m` is a node of the `ε`-simplified merge tree under strict total order `lt`
if its persistence `minPersistenceBy K f lt m` strictly exceeds `ε`. -/
def IsSimplifiedMinBy [Nonempty V] (f : V → ℝ) (lt : V → V → Prop) [IsStrictTotalOrder V lt]
    (ε : ℝ) (m : V) : Prop :=
  IsLocalMinBy K lt m ∧ ε < minPersistenceBy K f lt m

/-- Definitional equation for `IsSimplifiedMinBy`. -/
theorem isSimplifiedMinBy_def [Nonempty V] (f : V → ℝ) (lt : V → V → Prop)
    [IsStrictTotalOrder V lt] (ε : ℝ) (m : V) :
    IsSimplifiedMinBy K f lt ε m ↔ IsLocalMinBy K lt m ∧ ε < minPersistenceBy K f lt m :=
  Iff.rfl

/-- Characterization of `IsSimplifiedMinBy`. -/
@[simp, grind =]
theorem isSimplifiedMinBy_iff [Nonempty V] {f : V → ℝ} {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] {ε : ℝ} {m : V} :
    IsSimplifiedMinBy K f lt ε m ↔ IsLocalMinBy K lt m ∧ ε < minPersistenceBy K f lt m :=
  Iff.rfl

/-- A local minimum `m` is a node of the `ε`-simplified merge tree `M_ε(f)` if its Elder Rule
persistence strictly exceeds `ε` (`minPersistence K f m > ε`). -/
def IsSimplifiedMin [Nonempty V] (f : V → ℝ) (ε : ℝ) (m : V) : Prop :=
  IsLocalMin K f m ∧ ε < minPersistence K f m

/-- Definitional equation for `IsSimplifiedMin`. -/
theorem isSimplifiedMin_def [Nonempty V] (f : V → ℝ) (ε : ℝ) (m : V) :
    IsSimplifiedMin K f ε m ↔ IsLocalMin K f m ∧ ε < minPersistence K f m :=
  Iff.rfl

/-- Characterization of `IsSimplifiedMin`. -/
@[simp, grind =]
theorem isSimplifiedMin_iff [Nonempty V] {f : V → ℝ} {ε : ℝ} {m : V} :
    IsSimplifiedMin K f ε m ↔ IsLocalMin K f m ∧ ε < minPersistence K f m :=
  Iff.rfl

/-- When `f` is vertex-injective, `IsSimplifiedMinBy` for `<` coincides with `IsSimplifiedMin`. -/
theorem isSimplifiedMinBy_eq_isSimplifiedMin [Nonempty V] {f : V → ℝ}
    (hinj : Function.Injective f) (ε : ℝ) (m : V) :
    @IsSimplifiedMinBy V K _ _ _ f (fun u v ↦ f u < f v)
      (isStrictTotalOrder_lt_of_injective hinj) ε m ↔ IsSimplifiedMin K f ε m := by
  have := isStrictTotalOrder_lt_of_injective hinj
  simp only [IsSimplifiedMinBy, IsSimplifiedMin, isLocalMinBy_iff, isLocalMin_iff,
    minPersistenceBy_eq_minPersistence K hinj]

/-- At threshold `ε = 0` on a connected complex with at least two vertices, `IsSimplifiedMin`
coincides with `IsLocalMin`. -/
theorem isSimplifiedMin_zero_iff [Nonempty V] (hconn : IsConnectedComplex K) {f : V → ℝ}
    (hinj : Function.Injective f) {m : V} (hne : ∃ v : V, v ≠ m) :
    IsSimplifiedMin K f 0 m ↔ IsLocalMin K f m := by
  simp only [isSimplifiedMin_iff, minPersistence_def, sub_pos]
  exact ⟨fun h ↦ h.1, fun hm ↦ ⟨hm, elderDeath_gt_of_ne K hconn hinj hm hne⟩⟩

/-- A vertex `s` is a join saddle of `M_ε` under `lt` if two distinct components of `{z | lt z s}`
meeting `belowLinkVerticesBy K lt s` have branch persistence `f s - f (compMinBy K lt s wᵢ) > ε`.
-/
def IsSimplifiedJoinSaddleBy (f : V → ℝ) (lt : V → V → Prop) [IsStrictTotalOrder V lt]
    (ε : ℝ) (s : V) : Prop :=
  ∃ w₁ ∈ belowLinkVerticesBy K lt s, ∃ w₂ ∈ belowLinkVerticesBy K lt s,
    ¬ EdgePathIn K (fun z ↦ lt z s) w₁ w₂ ∧
    ε < f s - f (compMinBy K lt s w₁) ∧ ε < f s - f (compMinBy K lt s w₂)

/-- Characterization of `IsSimplifiedJoinSaddleBy`. -/
@[simp, grind =]
theorem isSimplifiedJoinSaddleBy_iff {f : V → ℝ} {lt : V → V → Prop} [IsStrictTotalOrder V lt]
    {ε : ℝ} {s : V} :
    IsSimplifiedJoinSaddleBy K f lt ε s ↔
      ∃ w₁ ∈ belowLinkVerticesBy K lt s, ∃ w₂ ∈ belowLinkVerticesBy K lt s,
        ¬ EdgePathIn K (fun z ↦ lt z s) w₁ w₂ ∧
        ε < f s - f (compMinBy K lt s w₁) ∧ ε < f s - f (compMinBy K lt s w₂) :=
  Iff.rfl

/-- Every simplified join saddle under `lt` is a join saddle under `lt`. -/
theorem IsSimplifiedJoinSaddleBy.isJoinSaddleBy {f : V → ℝ} {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] {ε : ℝ} {s : V} (hs : IsSimplifiedJoinSaddleBy K f lt ε s) :
    IsJoinSaddleBy K lt s := by
  obtain ⟨w₁, hw₁, w₂, hw₂, hnot, _⟩ := hs
  exact ⟨w₁, hw₁, w₂, hw₂, hnot⟩

/-- A vertex `s` is a join saddle of the `ε`-simplified merge tree `M_ε(f)` if at least two
distinct connected components of `f⁻¹(-∞, f(s))` meeting `Lk⁻(s)` have branch persistence
`f(s) - f(compMin K f s wᵢ) > ε`. -/
def IsSimplifiedJoinSaddle (f : V → ℝ) (ε : ℝ) (s : V) : Prop :=
  ∃ w₁ ∈ belowLinkVertices K f s, ∃ w₂ ∈ belowLinkVertices K f s,
    ¬ EdgePathIn K (fun z ↦ f z < f s) w₁ w₂ ∧
    ε < f s - f (compMin K f s w₁) ∧ ε < f s - f (compMin K f s w₂)

/-- Definitional equation for `IsSimplifiedJoinSaddle`. -/
theorem isSimplifiedJoinSaddle_def (f : V → ℝ) (ε : ℝ) (s : V) :
    IsSimplifiedJoinSaddle K f ε s ↔
      ∃ w₁ ∈ belowLinkVertices K f s, ∃ w₂ ∈ belowLinkVertices K f s,
        ¬ EdgePathIn K (fun z ↦ f z < f s) w₁ w₂ ∧
        ε < f s - f (compMin K f s w₁) ∧ ε < f s - f (compMin K f s w₂) :=
  Iff.rfl

/-- Characterization of `IsSimplifiedJoinSaddle`. -/
@[simp, grind =]
theorem isSimplifiedJoinSaddle_iff {f : V → ℝ} {ε : ℝ} {s : V} :
    IsSimplifiedJoinSaddle K f ε s ↔
      ∃ w₁ ∈ belowLinkVertices K f s, ∃ w₂ ∈ belowLinkVertices K f s,
        ¬ EdgePathIn K (fun z ↦ f z < f s) w₁ w₂ ∧
        ε < f s - f (compMin K f s w₁) ∧ ε < f s - f (compMin K f s w₂) :=
  Iff.rfl

/-- When `f` is vertex-injective, `IsSimplifiedJoinSaddleBy` for `<` coincides with
`IsSimplifiedJoinSaddle`. -/
theorem isSimplifiedJoinSaddleBy_eq_isSimplifiedJoinSaddle {f : V → ℝ}
    (hinj : Function.Injective f) (ε : ℝ) (s : V) :
    @IsSimplifiedJoinSaddleBy V K _ _ f (fun u v ↦ f u < f v)
      (isStrictTotalOrder_lt_of_injective hinj) ε s ↔ IsSimplifiedJoinSaddle K f ε s := by
  have := isStrictTotalOrder_lt_of_injective hinj
  simp only [IsSimplifiedJoinSaddleBy, IsSimplifiedJoinSaddle, belowLinkVertices_def,
    compMinBy_eq_compMin K hinj]

/-- Every simplified join saddle is a join saddle. -/
theorem IsSimplifiedJoinSaddle.isJoinSaddle {f : V → ℝ} {ε : ℝ} {s : V}
    (hs : IsSimplifiedJoinSaddle K f ε s) : IsJoinSaddle K f s := by
  obtain ⟨w₁, hw₁, w₂, hw₂, hnot, _⟩ := hs
  exact ⟨w₁, hw₁, w₂, hw₂, hnot⟩

/-- At threshold `ε = 0`, `IsSimplifiedJoinSaddle` coincides with `IsJoinSaddle`. -/
theorem isSimplifiedJoinSaddle_zero_iff {f : V → ℝ} {s : V} :
    IsSimplifiedJoinSaddle K f 0 s ↔ IsJoinSaddle K f s := by
  constructor
  · exact IsSimplifiedJoinSaddle.isJoinSaddle K
  · rintro ⟨w₁, hw₁, w₂, hw₂, hnot⟩
    have h1 : f (compMin K f s w₁) < f s :=
      lt_of_le_of_lt (compMin_le K f s w₁ (self_mem_sublevelComp K f s w₁))
        ((mem_belowLinkVertices_iff K).mp hw₁).2
    have h2 : f (compMin K f s w₂) < f s :=
      lt_of_le_of_lt (compMin_le K f s w₂ (self_mem_sublevelComp K f s w₂))
        ((mem_belowLinkVertices_iff K).mp hw₂).2
    exact ⟨w₁, hw₁, w₂, hw₂, hnot, sub_pos.mpr h1, sub_pos.mpr h2⟩

/-- A vertex `v` is a node of `M_ε` under `lt` if it is a surviving local minimum, a surviving
join saddle, or the global maximum under `lt`. -/
def IsSimplifiedMergeNodeBy [Nonempty V] (f : V → ℝ) (lt : V → V → Prop)
    [IsStrictTotalOrder V lt] (ε : ℝ) (v : V) : Prop :=
  IsSimplifiedMinBy K f lt ε v ∨ IsSimplifiedJoinSaddleBy K f lt ε v ∨ IsGlobalMaxBy lt v

/-- Characterization of `IsSimplifiedMergeNodeBy`. -/
@[simp, grind =]
theorem isSimplifiedMergeNodeBy_iff [Nonempty V] {f : V → ℝ} {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] {ε : ℝ} {v : V} :
    IsSimplifiedMergeNodeBy K f lt ε v ↔
      IsSimplifiedMinBy K f lt ε v ∨ IsSimplifiedJoinSaddleBy K f lt ε v ∨ IsGlobalMaxBy lt v :=
  Iff.rfl

/-- `globalMaxBy lt` is always a node of `M_ε` under `lt`. -/
theorem isSimplifiedMergeNodeBy_globalMaxBy [Nonempty V] (f : V → ℝ) (lt : V → V → Prop)
    [IsStrictTotalOrder V lt] (ε : ℝ) :
    IsSimplifiedMergeNodeBy K f lt ε (globalMaxBy lt) :=
  Or.inr (Or.inr (isGlobalMaxBy_globalMaxBy lt))

/-- A vertex `v` is a node of the `ε`-simplified merge tree `M_ε(f)` if it is a surviving local
minimum, a surviving join saddle, or the global maximum root. -/
def IsSimplifiedMergeNode [Nonempty V] (f : V → ℝ) (ε : ℝ) (v : V) : Prop :=
  IsSimplifiedMin K f ε v ∨ IsSimplifiedJoinSaddle K f ε v ∨ IsGlobalMax f v

/-- Definitional equation for `IsSimplifiedMergeNode`. -/
theorem isSimplifiedMergeNode_def [Nonempty V] (f : V → ℝ) (ε : ℝ) (v : V) :
    IsSimplifiedMergeNode K f ε v ↔
      IsSimplifiedMin K f ε v ∨ IsSimplifiedJoinSaddle K f ε v ∨ IsGlobalMax f v :=
  Iff.rfl

/-- Characterization of `IsSimplifiedMergeNode`. -/
@[simp, grind =]
theorem isSimplifiedMergeNode_iff [Nonempty V] {f : V → ℝ} {ε : ℝ} {v : V} :
    IsSimplifiedMergeNode K f ε v ↔
      IsSimplifiedMin K f ε v ∨ IsSimplifiedJoinSaddle K f ε v ∨ IsGlobalMax f v :=
  Iff.rfl

/-- When `f` is vertex-injective, `IsSimplifiedMergeNodeBy` for `<` coincides with
`IsSimplifiedMergeNode`. -/
theorem isSimplifiedMergeNodeBy_eq_isSimplifiedMergeNode [Nonempty V] {f : V → ℝ}
    (hinj : Function.Injective f) (ε : ℝ) (v : V) :
    @IsSimplifiedMergeNodeBy V K _ _ _ f (fun u v ↦ f u < f v)
      (isStrictTotalOrder_lt_of_injective hinj) ε v ↔ IsSimplifiedMergeNode K f ε v := by
  have := isStrictTotalOrder_lt_of_injective hinj
  simp only [IsSimplifiedMergeNodeBy, IsSimplifiedMergeNode,
    isSimplifiedMinBy_eq_isSimplifiedMin K hinj,
    isSimplifiedJoinSaddleBy_eq_isSimplifiedJoinSaddle K hinj, isGlobalMax_iff_isGlobalMaxBy]

/-- The global maximum is always a node of `M_ε(f)`. -/
theorem isSimplifiedMergeNode_globalMax [Nonempty V] (f : V → ℝ) (ε : ℝ) :
    IsSimplifiedMergeNode K f ε (globalMax f) :=
  Or.inr (Or.inr (isGlobalMax_globalMax f))

/-- Directed edge `(a, b)` of `M_ε` under `lt`. -/
def IsSimplifiedMergeEdgeBy [Nonempty V] (f : V → ℝ) (lt : V → V → Prop)
    [IsStrictTotalOrder V lt] (ε : ℝ) (a b : V) : Prop :=
  IsSimplifiedMergeNodeBy K f lt ε a ∧ IsSimplifiedMergeNodeBy K f lt ε b ∧
    MergeTreeLeBy K lt a b ∧ a ≠ b ∧
    ∀ c : V, IsSimplifiedMergeNodeBy K f lt ε c →
      MergeTreeLeBy K lt a c → MergeTreeLeBy K lt c b → c = a ∨ c = b

/-- Characterization of `IsSimplifiedMergeEdgeBy`. -/
@[simp, grind =]
theorem isSimplifiedMergeEdgeBy_iff [Nonempty V] {f : V → ℝ} {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] {ε : ℝ} {a b : V} :
    IsSimplifiedMergeEdgeBy K f lt ε a b ↔
      IsSimplifiedMergeNodeBy K f lt ε a ∧ IsSimplifiedMergeNodeBy K f lt ε b ∧
        MergeTreeLeBy K lt a b ∧ a ≠ b ∧
        ∀ c : V, IsSimplifiedMergeNodeBy K f lt ε c →
          MergeTreeLeBy K lt a c → MergeTreeLeBy K lt c b → c = a ∨ c = b :=
  Iff.rfl

/-- Every directed edge `(a, b)` of `M_ε` under `lt` satisfies `lt a b`. -/
theorem IsSimplifiedMergeEdgeBy.lt [Nonempty V] {f : V → ℝ} {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] {ε : ℝ} {a b : V} (he : IsSimplifiedMergeEdgeBy K f lt ε a b) :
    lt a b :=
  mergeTreeLeBy_lt_of_ne K he.2.2.1 he.2.2.2.1

/-- Directed edge `(a, b)` of the `ε`-simplified merge tree `M_ε(f)` (`f a < f b` with no
intermediate node of `M_ε(f)` strictly between `a` and `b`). -/
def IsSimplifiedMergeEdge [Nonempty V] (f : V → ℝ) (ε : ℝ) (a b : V) : Prop :=
  IsSimplifiedMergeNode K f ε a ∧ IsSimplifiedMergeNode K f ε b ∧
    MergeTreeLe K f a b ∧ a ≠ b ∧
    ∀ c : V, IsSimplifiedMergeNode K f ε c → MergeTreeLe K f a c → MergeTreeLe K f c b →
      c = a ∨ c = b

/-- Definitional equation for `IsSimplifiedMergeEdge`. -/
theorem isSimplifiedMergeEdge_def [Nonempty V] (f : V → ℝ) (ε : ℝ) (a b : V) :
    IsSimplifiedMergeEdge K f ε a b ↔
      IsSimplifiedMergeNode K f ε a ∧ IsSimplifiedMergeNode K f ε b ∧
        MergeTreeLe K f a b ∧ a ≠ b ∧
        ∀ c : V, IsSimplifiedMergeNode K f ε c → MergeTreeLe K f a c → MergeTreeLe K f c b →
          c = a ∨ c = b :=
  Iff.rfl

/-- Characterization of `IsSimplifiedMergeEdge`. -/
@[simp, grind =]
theorem isSimplifiedMergeEdge_iff [Nonempty V] {f : V → ℝ} {ε : ℝ} {a b : V} :
    IsSimplifiedMergeEdge K f ε a b ↔
      IsSimplifiedMergeNode K f ε a ∧ IsSimplifiedMergeNode K f ε b ∧
        MergeTreeLe K f a b ∧ a ≠ b ∧
        ∀ c : V, IsSimplifiedMergeNode K f ε c → MergeTreeLe K f a c → MergeTreeLe K f c b →
          c = a ∨ c = b :=
  Iff.rfl

/-- When `f` is vertex-injective, `IsSimplifiedMergeEdgeBy` for `<` coincides with
`IsSimplifiedMergeEdge`. -/
theorem isSimplifiedMergeEdgeBy_eq_isSimplifiedMergeEdge [Nonempty V] {f : V → ℝ}
    (hinj : Function.Injective f) (ε : ℝ) (a b : V) :
    @IsSimplifiedMergeEdgeBy V K _ _ _ f (fun u v ↦ f u < f v)
      (isStrictTotalOrder_lt_of_injective hinj) ε a b ↔ IsSimplifiedMergeEdge K f ε a b := by
  have := isStrictTotalOrder_lt_of_injective hinj
  simp only [IsSimplifiedMergeEdgeBy, IsSimplifiedMergeEdge,
    isSimplifiedMergeNodeBy_eq_isSimplifiedMergeNode K hinj, mergeTreeLe_def, mergeTreeLeBy_def]

/-- Every directed edge `(a, b)` of `M_ε(f)` satisfies `f a < f b`. -/
theorem IsSimplifiedMergeEdge.lt [Nonempty V] {f : V → ℝ} {ε : ℝ} {a b : V}
    (he : IsSimplifiedMergeEdge K f ε a b) : f a < f b :=
  mergeTreeLe_lt_of_ne K he.2.2.1 he.2.2.2.1

/-- SOS-tie-broken merge tree ancestor order `MergeTreeLeBy K (sosRel e f)`. -/
def MergeTreeLeSOS (e : V ≃ Fin (Fintype.card V)) (f : V → ℝ) (u s : V) : Prop :=
  MergeTreeLeBy K (sosRel e f) u s

/-- SOS-tie-broken `ε`-simplified merge tree node predicate. -/
def IsSimplifiedMergeNodeSOS [Nonempty V] (e : V ≃ Fin (Fintype.card V)) (f : V → ℝ)
    (ε : ℝ) (v : V) : Prop :=
  IsSimplifiedMergeNodeBy K f (sosRel e f) ε v

/-- SOS-tie-broken `ε`-simplified merge tree edge predicate. -/
def IsSimplifiedMergeEdgeSOS [Nonempty V] (e : V ≃ Fin (Fintype.card V)) (f : V → ℝ)
    (ε : ℝ) (a b : V) : Prop :=
  IsSimplifiedMergeEdgeBy K f (sosRel e f) ε a b

private lemma isSimplifiedMergeNodeBy_congr_rel [Nonempty V] (f : V → ℝ) {r₁ r₂ : V → V → Prop}
    [IsStrictTotalOrder V r₁] [IsStrictTotalOrder V r₂] (hr : r₁ = r₂) (ε : ℝ) (v : V) :
    IsSimplifiedMergeNodeBy K f r₁ ε v ↔ IsSimplifiedMergeNodeBy K f r₂ ε v := by
  subst hr; rfl

private lemma isSimplifiedMergeEdgeBy_congr_rel [Nonempty V] (f : V → ℝ) {r₁ r₂ : V → V → Prop}
    [IsStrictTotalOrder V r₁] [IsStrictTotalOrder V r₂] (hr : r₁ = r₂) (ε : ℝ) (a b : V) :
    IsSimplifiedMergeEdgeBy K f r₁ ε a b ↔ IsSimplifiedMergeEdgeBy K f r₂ ε a b := by
  subst hr; rfl

/-- When `f` is injective, `MergeTreeLeSOS` coincides with `MergeTreeLe`. -/
theorem mergeTreeLeSOS_iff (e : V ≃ Fin (Fintype.card V)) {f : V → ℝ}
    (hinj : Function.Injective f) (u s : V) :
    MergeTreeLeSOS K e f u s ↔ MergeTreeLe K f u s := by
  simp only [MergeTreeLeSOS, mergeTreeLe_def, mergeTreeLeBy_def, sosRel_eq_lt e hinj]

/-- When `f` is injective, `IsSimplifiedMergeNodeSOS` coincides with `IsSimplifiedMergeNode`. -/
theorem isSimplifiedMergeNodeSOS_iff [Nonempty V] (e : V ≃ Fin (Fintype.card V)) {f : V → ℝ}
    (hinj : Function.Injective f) (ε : ℝ) (v : V) :
    IsSimplifiedMergeNodeSOS K e f ε v ↔ IsSimplifiedMergeNode K f ε v := by
  have := isStrictTotalOrder_lt_of_injective hinj
  exact (isSimplifiedMergeNodeBy_congr_rel K f (sosRel_eq_lt e hinj) ε v).trans
    (isSimplifiedMergeNodeBy_eq_isSimplifiedMergeNode K hinj ε v)

/-- When `f` is injective, `IsSimplifiedMergeEdgeSOS` coincides with `IsSimplifiedMergeEdge`. -/
theorem isSimplifiedMergeEdgeSOS_iff [Nonempty V] (e : V ≃ Fin (Fintype.card V)) {f : V → ℝ}
    (hinj : Function.Injective f) (ε : ℝ) (a b : V) :
    IsSimplifiedMergeEdgeSOS K e f ε a b ↔ IsSimplifiedMergeEdge K f ε a b := by
  have := isStrictTotalOrder_lt_of_injective hinj
  exact (isSimplifiedMergeEdgeBy_congr_rel K f (sosRel_eq_lt e hinj) ε a b).trans
    (isSimplifiedMergeEdgeBy_eq_isSimplifiedMergeEdge K hinj ε a b)

/-- Candidate ancestor nodes of `M_ε(f)` above a point `p : Realization K`. -/
noncomputable def mergeNodeAncestors [Nonempty V] (f : V → ℝ) (ε : ℝ) (p : Realization K) :
    Finset V := by
  classical
  exact Finset.univ.filter fun c ↦
    IsSimplifiedMergeNode K f ε c ∧ plExtension K f p < f c ∧
      ∃ w ∈ belowLinkVertices K f c, JoinedIn (strictSublevelSet K f (f c)) p (vertex K w)

/-- Membership in `mergeNodeAncestors`. -/
@[simp, grind =]
theorem mem_mergeNodeAncestors_iff [Nonempty V] {f : V → ℝ} {ε : ℝ} {p : Realization K} {c : V} :
    c ∈ mergeNodeAncestors K f ε p ↔
      IsSimplifiedMergeNode K f ε c ∧ plExtension K f p < f c ∧
        ∃ w ∈ belowLinkVertices K f c, JoinedIn (strictSublevelSet K f (f c)) p (vertex K w) := by
  classical
  simp [mergeNodeAncestors]

/-- Merge-tree-induced segmentation region `π⁻¹_{M_ε(f)}(a, b)` on `Realization K`. -/
def InSimplifiedMergeRegion [Nonempty V] (f : V → ℝ) (ε : ℝ) (a b : V)
    (p : Realization K) : Prop :=
  IsSimplifiedMergeEdge K f ε a b ∧
    b ∈ mergeNodeAncestors K f ε p ∧
    (∀ c ∈ mergeNodeAncestors K f ε p, f b ≤ f c) ∧
    ((∃ w ∈ belowLinkVertices K f b,
        JoinedIn (strictSublevelSet K f (f b)) p (vertex K w) ∧
        JoinedIn (strictSublevelSet K f (f b)) (vertex K a) (vertex K w)) ∨
      ((∀ a' : V, IsSimplifiedMergeEdge K f ε a' b →
          ¬ ∃ w ∈ belowLinkVertices K f b,
            JoinedIn (strictSublevelSet K f (f b)) p (vertex K w) ∧
            JoinedIn (strictSublevelSet K f (f b)) (vertex K a') (vertex K w)) ∧
        ∀ a' : V, IsSimplifiedMergeEdge K f ε a' b → f a ≤ f a'))

/-- Definitional equation for `InSimplifiedMergeRegion`. -/
theorem inSimplifiedMergeRegion_def [Nonempty V] (f : V → ℝ) (ε : ℝ) (a b : V)
    (p : Realization K) :
    InSimplifiedMergeRegion K f ε a b p ↔
      IsSimplifiedMergeEdge K f ε a b ∧
        b ∈ mergeNodeAncestors K f ε p ∧
        (∀ c ∈ mergeNodeAncestors K f ε p, f b ≤ f c) ∧
        ((∃ w ∈ belowLinkVertices K f b,
            JoinedIn (strictSublevelSet K f (f b)) p (vertex K w) ∧
            JoinedIn (strictSublevelSet K f (f b)) (vertex K a) (vertex K w)) ∨
          ((∀ a' : V, IsSimplifiedMergeEdge K f ε a' b →
              ¬ ∃ w ∈ belowLinkVertices K f b,
                JoinedIn (strictSublevelSet K f (f b)) p (vertex K w) ∧
                JoinedIn (strictSublevelSet K f (f b)) (vertex K a') (vertex K w)) ∧
            ∀ a' : V, IsSimplifiedMergeEdge K f ε a' b → f a ≤ f a')) :=
  Iff.rfl

/-- Every point in `InSimplifiedMergeRegion K f ε a b` satisfies `plExtension K f p < f b`. -/
theorem InSimplifiedMergeRegion.lt_upper [Nonempty V] {f : V → ℝ} {ε : ℝ} {a b : V}
    {p : Realization K} (hp : InSimplifiedMergeRegion K f ε a b p) :
    plExtension K f p < f b :=
  ((mem_mergeNodeAncestors_iff K).mp hp.2.1).2.1

/-- Every vertex in `InSimplifiedMergeRegion K f ε a b` descends from `b` in `MergeTreeLe`. -/
theorem InSimplifiedMergeRegion.mergeTreeLe [Nonempty V] {f : V → ℝ} {ε : ℝ} {a b x : V}
    (hx : InSimplifiedMergeRegion K f ε a b (vertex K x)) :
    MergeTreeLe K f x b := by
  obtain ⟨_, hlt, w, hw, hjoin⟩ := (mem_mergeNodeAncestors_iff K).mp hx.2.1
  rw [plExtension_vertex] at hlt
  rw [mem_belowLinkVertices_iff] at hw
  exact Or.inr ⟨hlt, w, hw.1, hw.2, edgePath_of_joinedIn_strictSublevel K hjoin⟩

omit [DecidableEq V] [Fintype V] in
/-- A point `p` with `plExtension K f p < t` is joined in `strictSublevelSet K f t` to any
carrier vertex `v` with `f v ≤ plExtension K f p`. -/
theorem joinedIn_strictSublevel_vertex_of_le {f : V → ℝ} {t : ℝ} {p : Realization K}
    {v : V} (hv : v ∈ p.1.support) (hfv : f v ≤ plExtension K f p)
    (hp : plExtension K f p < t) :
    JoinedIn (strictSublevelSet K f t) p (vertex K v) := by
  classical
  have hσ : p.1.support ∈ K := support_mem K p
  have hvsupp : (vertex K v).1.support ⊆ p.1.support := by simp [hv]
  refine ⟨{ toFun := simplexSegment K hσ p (vertex K v) Finset.Subset.rfl hvsupp
            continuous_toFun :=
              continuous_simplexSegment K hσ p (vertex K v) Finset.Subset.rfl hvsupp
            source' := simplexSegment_zero K hσ _ _ Finset.Subset.rfl hvsupp
            target' := simplexSegment_one K hσ _ _ Finset.Subset.rfl hvsupp }, fun s ↦ ?_⟩
  dsimp
  rw [mem_strictSublevelSet_iff, plExtension_simplexSegment, plExtension_vertex]
  have hs0 : 0 ≤ (s : ℝ) := s.2.1
  have hs1 : (s : ℝ) ≤ 1 := s.2.2
  nlinarith

end SimplifiedMergeTree

section MergeRegionPartition

variable {V : Type*} (K : AbstractSimplicialComplex V) [DecidableEq V] [Fintype V]

/-- Ancestors of a point `p` in `M_ε(f)` form a chain ordered by `f` in `MergeTreeLe`. -/
theorem mergeNodeAncestors_chain_of_le [Nonempty V] {f : V → ℝ} (hinj : Function.Injective f)
    {ε : ℝ} {p : Realization K} {c₁ c₂ : V}
    (h1 : c₁ ∈ mergeNodeAncestors K f ε p) (h2 : c₂ ∈ mergeNodeAncestors K f ε p)
    (hle : f c₁ ≤ f c₂) :
    MergeTreeLe K f c₁ c₂ := by
  by_cases heq : c₁ = c₂
  · exact heq ▸ mergeTreeLe_refl K f c₁
  · have hlt : f c₁ < f c₂ := lt_of_le_of_ne hle fun h ↦ heq (hinj h)
    obtain ⟨_, _, w₁, hw₁, hj₁⟩ := (mem_mergeNodeAncestors_iff K).mp h1
    obtain ⟨_, _, w₂, hw₂, hj₂⟩ := (mem_mergeNodeAncestors_iff K).mp h2
    have hj₁' : JoinedIn (strictSublevelSet K f (f c₂)) p (vertex K w₁) :=
      hj₁.mono fun _ hx ↦ lt_trans hx hlt
    have hpath : EdgePathIn K (fun z ↦ f z < f c₂) w₁ w₂ :=
      edgePath_of_joinedIn_strictSublevel K (hj₁'.symm.trans hj₂)
    rw [mem_belowLinkVertices_iff] at hw₁ hw₂
    have hc₁w₁ : EdgePathIn K (fun z ↦ f z < f c₂) c₁ w₁ :=
      EdgePathIn.single K hlt (lt_trans hw₁.2 hlt) ((mem_linkVertices_iff K).mp hw₁.1).2
    exact Or.inr ⟨hlt, w₂, hw₂.1, hw₂.2, hc₁w₁.trans hpath⟩

/-- Every point `p` with `plExtension K f p < f (globalMax f)` has `globalMax f` in
`mergeNodeAncestors K f ε p`. -/
theorem globalMax_mem_mergeNodeAncestors [Nonempty V] (hconn : IsConnectedComplex K)
    {f : V → ℝ} (hinj : Function.Injective f) (ε : ℝ) {p : Realization K}
    (hp : plExtension K f p < f (globalMax f)) :
    globalMax f ∈ mergeNodeAncestors K f ε p := by
  rw [mem_mergeNodeAncestors_iff]
  refine ⟨isSimplifiedMergeNode_globalMax K f ε, hp, ?_⟩
  obtain ⟨v, _, hvt, hjv⟩ := exists_vertex_joinedIn_strictSublevel K hp
  have hv_ne : v ≠ globalMax f := fun h ↦ absurd (h ▸ hvt) (lt_irrefl _)
  have hpath : EdgePathIn K (fun z ↦ f z ≤ f (globalMax f)) v (globalMax f) :=
    edgePath_mono K (fun z _ ↦ isGlobalMax_globalMax f z) (hconn v (globalMax f))
  rcases edgePath_le_split K hinj hv_ne (isGlobalMax_globalMax f v) hpath with
    ⟨hne, _⟩ | ⟨w, hw, hvw, _⟩
  · exact absurd rfl hne
  · exact ⟨w, hw, hjv.trans (joinedIn_strictSublevel_of_edgePath K hvt hvw)⟩

/-- Every node `b` of `M_ε(f)` with nonempty `belowLinkVertices K f b` has at least one incoming
edge `(a, b)` in `M_ε(f)` provided `ε < f (globalMax f) - f (globalMin f)`. -/
theorem exists_incoming_edge_of_belowLink [Nonempty V] (hconn : IsConnectedComplex K)
    {f : V → ℝ} (hinj : Function.Injective f) {ε : ℝ}
    (hε : ε < f (globalMax f) - f (globalMin f)) {b : V}
    (hb : IsSimplifiedMergeNode K f ε b) (hbl : (belowLinkVertices K f b).Nonempty) :
    ∃ a : V, IsSimplifiedMergeEdge K f ε a b := by
  classical
  let S : Finset V := Finset.univ.filter fun c ↦
    IsSimplifiedMergeNode K f ε c ∧ MergeTreeLe K f c b ∧ c ≠ b
  have hS : S.Nonempty := by
    rcases hb with hb_min | hb_sad | hb_max
    · obtain ⟨w, hw⟩ := hbl
      rw [mem_belowLinkVertices_iff] at hw
      exact absurd hw.2 (not_lt_of_gt (hb_min.1 w hw.1))
    · obtain ⟨w₁, hw₁, _, _, _, hpers1, _⟩ := hb_sad
      set m := compMin K f b w₁
      have hw₁_lt : f w₁ < f b := ((mem_belowLinkVertices_iff K).mp hw₁).2
      have hm_mem : m ∈ sublevelComp K f b w₁ := compMin_mem K f b w₁
      have hm_lt : f m < f b :=
        lt_of_le_of_lt (compMin_le K f b w₁ (self_mem_sublevelComp K f b w₁)) hw₁_lt
      have hm_min : IsLocalMin K f m := isLocalMin_compMin K hinj hw₁_lt
      have hm_pers : ε < minPersistence K f m := by
        rw [minPersistence_def]
        linarith [le_elderDeath_compMin K hinj b w₁]
      have hm_le : MergeTreeLe K f m b :=
        Or.inr ⟨hm_lt, w₁, ((mem_belowLinkVertices_iff K).mp hw₁).1, hw₁_lt,
          ((mem_sublevelComp_iff K).mp hm_mem).symm⟩
      exact ⟨m, Finset.mem_filter.mpr
        ⟨Finset.mem_univ m, Or.inl ⟨hm_min, hm_pers⟩, hm_le,
          fun h ↦ absurd (h ▸ hm_lt) (lt_irrefl _)⟩⟩
    · have hb_eq : b = globalMax f := ((globalMax_eq_iff hinj b).mpr hb_max).symm
      subst hb_eq
      set m₀ := globalMin f
      have hm₀_min : IsLocalMin K f m₀ :=
        isLocalMin_of_isGlobalMin K hinj (isGlobalMin_globalMin f)
      have hm₀_pers : ε < minPersistence K f m₀ := by
        rw [minPersistence_def, elderDeath_globalMin K hinj]
        exact hε
      obtain ⟨w, hw⟩ := hbl
      have hw_lt : f w < f (globalMax f) := ((mem_belowLinkVertices_iff K).mp hw).2
      have hm₀_lt : f m₀ < f (globalMax f) := lt_of_le_of_lt (isGlobalMin_globalMin f w) hw_lt
      have hm₀_le : MergeTreeLe K f m₀ (globalMax f) :=
        mergeTreeLe_globalMax K hconn hinj (isGlobalMax_globalMax f) m₀
      exact ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, Or.inl ⟨hm₀_min, hm₀_pers⟩,
        hm₀_le, fun h ↦ absurd (h ▸ hm₀_lt) (lt_irrefl _)⟩⟩
  obtain ⟨a, ha_mem, ha_max⟩ := S.exists_max_image f hS
  rw [Finset.mem_filter] at ha_mem
  refine ⟨a, ha_mem.2.1, hb, ha_mem.2.2.1, ha_mem.2.2.2, fun c hc hac hcb ↦ ?_⟩
  by_cases hcb_eq : c = b
  · exact Or.inr hcb_eq
  · have hc_mem : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc, hcb, hcb_eq⟩
    exact Or.inl (hinj (le_antisymm (ha_max c hc_mem) (mergeTreeLe_le K hac)))

private lemma elderDeath_le_of_closedSublevel [Nonempty V] {f : V → ℝ}
    {a m s : V} (has : f a ≤ f s) (hma : f m < f a)
    (hpath : EdgePathIn K (fun z ↦ f z ≤ f s) a m) :
    f (elderDeath K f a) ≤ f s := by
  classical
  have hm_mem : m ∈ closedSublevelComp K f s a := (mem_closedSublevelComp_iff K).mpr hpath
  have hne : closedCompMin K f s a ≠ a := fun heq ↦
    absurd (lt_of_le_of_lt (closedCompMin_le K f s a hm_mem) hma)
      (by rw [heq]; exact lt_irrefl _)
  have hcand : (deathCandidates K f a).Nonempty :=
    ⟨s, (mem_deathCandidates_iff K).mpr ⟨has, hne⟩⟩
  exact (elderDeath_spec_of_nonempty K hcand).2 s
    ((mem_deathCandidates_iff K).mpr ⟨has, hne⟩)

private lemma eq_of_isSimplifiedMergeEdge_joinedIn_aux [Nonempty V] {f : V → ℝ}
    (hinj : Function.Injective f) {ε : ℝ} {a₁ a₂ b : V}
    (h1 : IsSimplifiedMergeEdge K f ε a₁ b) (h2 : IsSimplifiedMergeEdge K f ε a₂ b)
    (hlt12 : f a₁ < f a₂)
    (hjoin : JoinedIn (strictSublevelSet K f (f b)) (vertex K a₁) (vertex K a₂)) : False := by
  classical
  have hpath0 : EdgePathIn K (fun z ↦ f z < f b) a₁ a₂ :=
    edgePath_of_joinedIn_strictSublevel K hjoin
  let S : Finset V := Finset.univ.filter fun s ↦
    f a₁ ≤ f s ∧ f a₂ ≤ f s ∧ f s < f b ∧ EdgePathIn K (fun z ↦ f z ≤ f s) a₁ a₂
  obtain ⟨s₀, hs₀_lt, ha1s₀, ha2s₀, hpaths₀⟩ := exists_max_on_edgePath K f h1.lt hpath0
  have hS : S.Nonempty := ⟨s₀, Finset.mem_filter.mpr
    ⟨Finset.mem_univ s₀, ha1s₀, ha2s₀, hs₀_lt, hpaths₀⟩⟩
  obtain ⟨s, hs_mem, hs_min⟩ := S.exists_min_image f hS
  rw [Finset.mem_filter] at hs_mem
  obtain ⟨ha1les, ha2les, hsltb, hpaths⟩ := hs_mem.2
  by_cases hsa2 : s = a₂
  · subst hsa2
    have hmt : MergeTreeLe K f a₁ s := (mergeTreeLe_iff_edgePath K hinj a₁ s).mpr ⟨ha1les, hpaths⟩
    rcases h1.2.2.2.2 s h2.1 hmt h2.2.2.1 with h | h
    · exact absurd (h ▸ hlt12) (lt_irrefl _)
    · exact h2.2.2.2.1 h
  · have ha2lts : f a₂ < f s := lt_of_le_of_ne ha2les fun h ↦ hsa2 (hinj h.symm)
    have ha1lts : f a₁ < f s := lt_trans hlt12 ha2lts
    have ha1nes : a₁ ≠ s := fun h ↦ absurd (h ▸ ha1lts) (lt_irrefl _)
    rcases edgePath_le_split K hinj ha1nes ha1les hpaths with
      ⟨_, hstrict⟩ | ⟨w₁, hw₁, ha1w1, rfl | ⟨w₂, hw₂, ha2w2⟩⟩
    · obtain ⟨s', hs'_lt, ha1s', ha2s', hpaths'⟩ :=
        exists_max_on_edgePath K f ha1lts hstrict
      have hs'_mem : s' ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_univ s', ha1s', ha2s', lt_trans hs'_lt hsltb, hpaths'⟩
      exact absurd (hs_min s' hs'_mem) (not_le_of_gt hs'_lt)
    · exact absurd rfl hsa2
    · have hnotw12 : ¬ EdgePathIn K (fun z ↦ f z < f s) w₁ w₂ := by
        intro hw12
        have hstrict : EdgePathIn K (fun z ↦ f z < f s) a₁ a₂ :=
          (ha1w1.trans hw12).trans ha2w2.symm
        obtain ⟨s', hs'_lt, ha1s', ha2s', hpaths'⟩ :=
          exists_max_on_edgePath K f ha1lts hstrict
        have hs'_mem : s' ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_univ s', ha1s', ha2s', lt_trans hs'_lt hsltb, hpaths'⟩
        exact absurd (hs_min s' hs'_mem) (not_le_of_gt hs'_lt)
      set m₁ := compMin K f s w₁
      set m₂ := compMin K f s w₂
      have hw1_lk := (mem_belowLinkVertices_iff K).mp hw₁
      have hw2_lk := (mem_belowLinkVertices_iff K).mp hw₂
      have hm1_mem : m₁ ∈ sublevelComp K f s w₁ := compMin_mem K f s w₁
      have hm2_mem : m₂ ∈ sublevelComp K f s w₂ := compMin_mem K f s w₂
      have hm1_le_a1 : f m₁ ≤ f a₁ :=
        compMin_le K f s w₁ ((mem_sublevelComp_iff K).mpr ha1w1.symm)
      have hm2_le_a2 : f m₂ ≤ f a₂ :=
        compMin_le K f s w₂ ((mem_sublevelComp_iff K).mpr ha2w2.symm)
      have hw1s : EdgePathIn K (fun z ↦ f z ≤ f s) w₁ s :=
        EdgePathIn.single K hw1_lk.2.le le_rfl
          (Finset.pair_comm s w₁ ▸ ((mem_linkVertices_iff K).mp hw1_lk.1).2)
      have hsw2 : EdgePathIn K (fun z ↦ f z ≤ f s) s w₂ :=
        EdgePathIn.single K le_rfl hw2_lk.2.le ((mem_linkVertices_iff K).mp hw2_lk.1).2
      have hpath_a2m1 : EdgePathIn K (fun z ↦ f z ≤ f s) a₂ m₁ :=
        (edgePath_mono K (fun _ hz ↦ le_of_lt hz) ha2w2).trans
          ((hsw2.symm.trans hw1s.symm).trans
            (edgePath_mono K (fun _ hz ↦ le_of_lt hz) ((mem_sublevelComp_iff K).mp hm1_mem)))
      have hpath_a1m2 : EdgePathIn K (fun z ↦ f z ≤ f s) a₁ m₂ :=
        (edgePath_mono K (fun _ hz ↦ le_of_lt hz) ha1w1).trans
          ((hw1s.trans hsw2).trans
            (edgePath_mono K (fun _ hz ↦ le_of_lt hz) ((mem_sublevelComp_iff K).mp hm2_mem)))
      have hpers2 : ε < f s - f m₂ := by
        rcases h2.1 with h2_min | h2_sad | h2_max
        · have hdeath := elderDeath_le_of_closedSublevel K ha2les
            (lt_of_le_of_lt hm1_le_a1 hlt12) hpath_a2m1
          have hmp := h2_min.2
          rw [minPersistence_def] at hmp
          linarith
        · obtain ⟨u₂, hu₂, _, _, _, hpu₂, _⟩ := h2_sad
          have hu₂_lk := (mem_belowLinkVertices_iff K).mp hu₂
          have hu₂_mem : compMin K f a₂ u₂ ∈ sublevelComp K f s w₂ := by
            rw [mem_sublevelComp_iff]
            have ha2u2 : EdgePathIn K (fun z ↦ f z < f s) a₂ u₂ :=
              EdgePathIn.single K ha2lts (lt_trans hu₂_lk.2 ha2lts)
                ((mem_linkVertices_iff K).mp hu₂_lk.1).2
            exact (ha2w2.symm.trans ha2u2).trans
              (edgePath_mono K (fun _ hz ↦ lt_trans hz ha2lts)
                ((mem_sublevelComp_iff K).mp (compMin_mem K f a₂ u₂)))
          have hm2_le : f m₂ ≤ f (compMin K f a₂ u₂) := compMin_le K f s w₂ hu₂_mem
          linarith
        · exact absurd (lt_of_lt_of_le ha2lts (h2_max s)) (lt_irrefl _)
      have hpers1 : ε < f s - f m₁ := by
        rcases le_total (f m₁) (f m₂) with hm12 | hm21
        · linarith
        · have hm2_ne_a1 : m₂ ≠ a₁ := fun heq ↦
            hnotw12 (ha1w1.symm.trans (heq ▸ ((mem_sublevelComp_iff K).mp hm2_mem).symm))
          have hm2_lt_a1 : f m₂ < f a₁ :=
            lt_of_le_of_ne (le_trans hm21 hm1_le_a1) fun h ↦ hm2_ne_a1 (hinj h)
          rcases h1.1 with h1_min | h1_sad | h1_max
          · have hdeath := elderDeath_le_of_closedSublevel K ha1les hm2_lt_a1 hpath_a1m2
            have hmp := h1_min.2
            rw [minPersistence_def] at hmp
            linarith
          · obtain ⟨u₁, hu₁, _, _, _, hpu₁, _⟩ := h1_sad
            have hu₁_lk := (mem_belowLinkVertices_iff K).mp hu₁
            have hu₁_mem : compMin K f a₁ u₁ ∈ sublevelComp K f s w₁ := by
              rw [mem_sublevelComp_iff]
              have ha1u1 : EdgePathIn K (fun z ↦ f z < f s) a₁ u₁ :=
                EdgePathIn.single K ha1lts (lt_trans hu₁_lk.2 ha1lts)
                  ((mem_linkVertices_iff K).mp hu₁_lk.1).2
              exact (ha1w1.symm.trans ha1u1).trans
                (edgePath_mono K (fun _ hz ↦ lt_trans hz ha1lts)
                  ((mem_sublevelComp_iff K).mp (compMin_mem K f a₁ u₁)))
            have hm1_le : f m₁ ≤ f (compMin K f a₁ u₁) := compMin_le K f s w₁ hu₁_mem
            linarith
          · exact absurd (lt_of_lt_of_le ha1lts (h1_max s)) (lt_irrefl _)
      have hs_node : IsSimplifiedMergeNode K f ε s :=
        Or.inr (Or.inl ⟨w₁, hw₁, w₂, hw₂, hnotw12, hpers1, hpers2⟩)
      have ha1s_mt : MergeTreeLe K f a₁ s :=
        Or.inr ⟨ha1lts, w₁, hw1_lk.1, hw1_lk.2, ha1w1⟩
      have hsw₂_strict : EdgePathIn K (fun z ↦ f z < f b) s w₂ :=
        EdgePathIn.single K hsltb (lt_trans hw2_lk.2 hsltb)
          ((mem_linkVertices_iff K).mp hw2_lk.1).2
      have hsa2_path : EdgePathIn K (fun z ↦ f z < f b) s a₂ :=
        hsw₂_strict.trans (edgePath_mono K (fun _ hz ↦ lt_trans hz hsltb) ha2w2.symm)
      have hsb_mt : MergeTreeLe K f s b :=
        mergeTreeLe_of_edgePath_strict K hsa2_path h2.2.2.1
      rcases h1.2.2.2.2 s hs_node ha1s_mt hsb_mt with h | h
      · exact absurd (h ▸ ha1lts) (lt_irrefl _)
      · exact absurd (h ▸ hsltb) (lt_irrefl _)

/-- Two incoming edges `(a₁, b)` and `(a₂, b)` of `M_ε(f)` whose lower endpoints lie in the same
connected component of `f⁻¹(-∞, f(b))` must coincide (`a₁ = a₂`). -/
theorem eq_of_isSimplifiedMergeEdge_joinedIn [Nonempty V] {f : V → ℝ}
    (hinj : Function.Injective f) {ε : ℝ} {a₁ a₂ b : V}
    (h1 : IsSimplifiedMergeEdge K f ε a₁ b) (h2 : IsSimplifiedMergeEdge K f ε a₂ b)
    (hjoin : JoinedIn (strictSublevelSet K f (f b)) (vertex K a₁) (vertex K a₂)) :
    a₁ = a₂ := by
  by_contra hne
  rcases lt_trichotomy (f a₁) (f a₂) with hlt | heq | hgt
  · exact eq_of_isSimplifiedMergeEdge_joinedIn_aux K hinj h1 h2 hlt hjoin
  · exact hne (hinj heq)
  · exact eq_of_isSimplifiedMergeEdge_joinedIn_aux K hinj h2 h1 hgt hjoin.symm

/-- **Uniqueness of simplified merge-tree regions**: a point `p : Realization K` belongs to at
most one simplified merge-tree segmentation region `InSimplifiedMergeRegion K f ε a b p`. -/
theorem inSimplifiedMergeRegion_unique [Nonempty V] {f : V → ℝ}
    (hinj : Function.Injective f) {ε : ℝ} {a₁ b₁ a₂ b₂ : V} {p : Realization K}
    (h1 : InSimplifiedMergeRegion K f ε a₁ b₁ p)
    (h2 : InSimplifiedMergeRegion K f ε a₂ b₂ p) :
    (a₁, b₁) = (a₂, b₂) := by
  have hb_eq : b₁ = b₂ := hinj (le_antisymm (h1.2.2.1 b₂ h2.2.1) (h2.2.2.1 b₁ h1.2.1))
  subst hb_eq
  rcases h1.2.2.2 with ⟨w₁, hw₁, hpw₁, ha₁w₁⟩ | ⟨hno₁, hmin₁⟩
  · rcases h2.2.2.2 with ⟨w₂, hw₂, hpw₂, ha₂w₂⟩ | ⟨hno₂, _⟩
    · have ha12 : JoinedIn (strictSublevelSet K f (f b₁)) (vertex K a₁) (vertex K a₂) :=
        ha₁w₁.trans (hpw₁.symm.trans (hpw₂.trans ha₂w₂.symm))
      rw [eq_of_isSimplifiedMergeEdge_joinedIn K hinj h1.1 h2.1 ha12]
    · exact False.elim (hno₂ a₁ h1.1 ⟨w₁, hw₁, hpw₁, ha₁w₁⟩)
  · rcases h2.2.2.2 with ⟨w₂, hw₂, hpw₂, ha₂w₂⟩ | ⟨_, hmin₂⟩
    · exact False.elim (hno₁ a₂ h2.1 ⟨w₂, hw₂, hpw₂, ha₂w₂⟩)
    · rw [hinj (le_antisymm (hmin₁ a₂ h2.1) (hmin₂ a₁ h1.1))]

/-- **Existence of simplified merge-tree regions**: every point `p : Realization K` with
`plExtension K f p < f (globalMax f)` belongs to some `InSimplifiedMergeRegion K f ε a b p`. -/
theorem exists_inSimplifiedMergeRegion [Nonempty V] (hconn : IsConnectedComplex K)
    {f : V → ℝ} (hinj : Function.Injective f) {ε : ℝ}
    (hε : ε < f (globalMax f) - f (globalMin f)) {p : Realization K}
    (hp : plExtension K f p < f (globalMax f)) :
    ∃ a b : V, InSimplifiedMergeRegion K f ε a b p := by
  classical
  have hanc : (mergeNodeAncestors K f ε p).Nonempty :=
    ⟨globalMax f, globalMax_mem_mergeNodeAncestors K hconn hinj ε hp⟩
  obtain ⟨b, hb_mem, hb_min⟩ := (mergeNodeAncestors K f ε p).exists_min_image f hanc
  obtain ⟨hb_node, _, w₀, hw₀, _⟩ := (mem_mergeNodeAncestors_iff K).mp hb_mem
  let S_comp : Finset V := Finset.univ.filter fun a' ↦
    IsSimplifiedMergeEdge K f ε a' b ∧
      ∃ w ∈ belowLinkVertices K f b,
        JoinedIn (strictSublevelSet K f (f b)) p (vertex K w) ∧
        JoinedIn (strictSublevelSet K f (f b)) (vertex K a') (vertex K w)
  by_cases hcomp : S_comp.Nonempty
  · obtain ⟨a, ha⟩ := hcomp
    rw [Finset.mem_filter] at ha
    exact ⟨a, b, ha.2.1, hb_mem, hb_min, Or.inl ha.2.2⟩
  · let S_in : Finset V := Finset.univ.filter fun a' ↦ IsSimplifiedMergeEdge K f ε a' b
    obtain ⟨a₀, ha₀⟩ := exists_incoming_edge_of_belowLink K hconn hinj hε hb_node ⟨w₀, hw₀⟩
    obtain ⟨a, ha_mem, ha_min⟩ := S_in.exists_min_image f
      ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ha₀⟩⟩
    rw [Finset.mem_filter] at ha_mem
    refine ⟨a, b, ha_mem.2, hb_mem, hb_min, Or.inr ⟨fun a' ha' hpair ↦ ?_, fun a' ha' ↦ ?_⟩⟩
    · exact hcomp ⟨a', Finset.mem_filter.mpr ⟨Finset.mem_univ a', ha', hpair⟩⟩
    · exact ha_min a' (Finset.mem_filter.mpr ⟨Finset.mem_univ a', ha'⟩)

/-- For every edge `(a, b)` of `M_ε(f)`, the lower endpoint `vertex K a` lies in
`InSimplifiedMergeRegion K f ε a b`. -/
theorem inSimplifiedMergeRegion_of_edge [Nonempty V] {f : V → ℝ}
    (hinj : Function.Injective f) {ε : ℝ} {a b : V}
    (he : IsSimplifiedMergeEdge K f ε a b) :
    InSimplifiedMergeRegion K f ε a b (vertex K a) := by
  obtain ⟨ha_node, hb_node, hab_mt, hab_ne, hadm⟩ := he
  have hab_mt' := hab_mt
  rcases hab_mt' with rfl | ⟨halt, w, hw_lk, hw_lt, hpath⟩
  · exact absurd rfl hab_ne
  · have hw_bl : w ∈ belowLinkVertices K f b := (mem_belowLinkVertices_iff K).mpr ⟨hw_lk, hw_lt⟩
    have hj : JoinedIn (strictSublevelSet K f (f b)) (vertex K a) (vertex K w) :=
      joinedIn_strictSublevel_of_edgePath K halt hpath
    have hb_anc : b ∈ mergeNodeAncestors K f ε (vertex K a) :=
      (mem_mergeNodeAncestors_iff K).mpr ⟨hb_node, by simpa using halt, w, hw_bl, hj⟩
    refine ⟨⟨ha_node, hb_node, hab_mt, hab_ne, hadm⟩, hb_anc, fun c hc ↦ ?_,
      Or.inl ⟨w, hw_bl, hj, hj⟩⟩
    obtain ⟨hc_node, hlt_c, w_c, hw_c, hj_c⟩ := (mem_mergeNodeAncestors_iff K).mp hc
    rw [plExtension_vertex] at hlt_c
    rw [mem_belowLinkVertices_iff] at hw_c
    have hac_mt : MergeTreeLe K f a c :=
      Or.inr ⟨hlt_c, w_c, hw_c.1, hw_c.2, edgePath_of_joinedIn_strictSublevel K hj_c⟩
    rcases mergeTreeLe_total_ancestors K hinj hac_mt hab_mt with hcb | hbc
    · rcases hadm c hc_node hac_mt hcb with rfl | rfl
      · exact absurd hlt_c (lt_irrefl _)
      · exact le_rfl
    · exact mergeTreeLe_le K hbc

/-- Canonical simplified merge-tree edge `(a, b)` containing `p : Realization K`. -/
noncomputable def simplifiedMergeEdge [Nonempty V] (f : V → ℝ) (ε : ℝ)
    (p : Realization K) : V × V := by
  classical
  exact if h : ∃ e : V × V, InSimplifiedMergeRegion K f ε e.1 e.2 p then
    Classical.choose h
  else
    (globalMin f, globalMax f)

/-- Whenever `p` lies in `InSimplifiedMergeRegion K f ε a b`, `simplifiedMergeEdge K f ε p` equals
`(a, b)`. -/
theorem simplifiedMergeEdge_eq_of_inRegion [Nonempty V] {f : V → ℝ}
    (hinj : Function.Injective f) {ε : ℝ} {a b : V} {p : Realization K}
    (hp : InSimplifiedMergeRegion K f ε a b p) :
    simplifiedMergeEdge K f ε p = (a, b) := by
  classical
  have hex : ∃ e : V × V, InSimplifiedMergeRegion K f ε e.1 e.2 p := ⟨(a, b), hp⟩
  have hdef : simplifiedMergeEdge K f ε p = Classical.choose hex := by
    simp [simplifiedMergeEdge, hex]
  rw [hdef]
  exact inSimplifiedMergeRegion_unique K hinj (Classical.choose_spec hex) hp

/-- For `plExtension K f p < f (globalMax f)`, `simplifiedMergeEdge K f ε p` witnesses
`InSimplifiedMergeRegion`. -/
theorem inSimplifiedMergeRegion_simplifiedMergeEdge [Nonempty V] (hconn : IsConnectedComplex K)
    {f : V → ℝ} (hinj : Function.Injective f) {ε : ℝ}
    (hε : ε < f (globalMax f) - f (globalMin f)) {p : Realization K}
    (hp : plExtension K f p < f (globalMax f)) :
    InSimplifiedMergeRegion K f ε (simplifiedMergeEdge K f ε p).1
      (simplifiedMergeEdge K f ε p).2 p := by
  obtain ⟨a, b, hab⟩ := exists_inSimplifiedMergeRegion K hconn hinj hε hp
  rw [simplifiedMergeEdge_eq_of_inRegion K hinj hab]
  exact hab

/-- For `plExtension K f p < f (globalMax f)`, `simplifiedMergeEdge K f ε p` is an edge of
`M_ε(f)`. -/
theorem isSimplifiedMergeEdge_simplifiedMergeEdge [Nonempty V] (hconn : IsConnectedComplex K)
    {f : V → ℝ} (hinj : Function.Injective f) {ε : ℝ}
    (hε : ε < f (globalMax f) - f (globalMin f)) {p : Realization K}
    (hp : plExtension K f p < f (globalMax f)) :
    IsSimplifiedMergeEdge K f ε (simplifiedMergeEdge K f ε p).1
      (simplifiedMergeEdge K f ε p).2 :=
  (inSimplifiedMergeRegion_simplifiedMergeEdge K hconn hinj hε hp).1

/-- For every edge `(a, b)` of `M_ε(f)`, `simplifiedMergeEdge K f ε (vertex K a) = (a, b)`. -/
theorem simplifiedMergeEdge_of_edge [Nonempty V] {f : V → ℝ}
    (hinj : Function.Injective f) {ε : ℝ} {a b : V}
    (he : IsSimplifiedMergeEdge K f ε a b) :
    simplifiedMergeEdge K f ε (vertex K a) = (a, b) :=
  simplifiedMergeEdge_eq_of_inRegion K hinj (inSimplifiedMergeRegion_of_edge K hinj he)

end MergeRegionPartition

section MergeRegionPartitionVBy

variable {V : Type*} (K : AbstractSimplicialComplex V) [DecidableEq V] [Fintype V]

/-- Candidate ancestor nodes of `M_ε` above vertex `x` under strict total order `lt`. -/
noncomputable def mergeNodeAncestorsVBy [Nonempty V] (f : V → ℝ) (lt : V → V → Prop)
    [IsStrictTotalOrder V lt] (ε : ℝ) (x : V) : Finset V := by
  classical
  exact Finset.univ.filter fun c ↦
    IsSimplifiedMergeNodeBy K f lt ε c ∧ lt x c ∧
      ∃ w ∈ belowLinkVerticesBy K lt c, EdgePathIn K (fun z ↦ lt z c) x w

/-- Membership characterization for `mergeNodeAncestorsVBy`. -/
@[simp, grind =]
theorem mem_mergeNodeAncestorsVBy_iff [Nonempty V] {f : V → ℝ} {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] {ε : ℝ} {x c : V} :
    c ∈ mergeNodeAncestorsVBy K f lt ε x ↔
      IsSimplifiedMergeNodeBy K f lt ε c ∧ lt x c ∧
        ∃ w ∈ belowLinkVerticesBy K lt c, EdgePathIn K (fun z ↦ lt z c) x w := by
  classical
  simp [mergeNodeAncestorsVBy]

/-- Combinatorial merge-tree segmentation region containing vertex `x` under strict total order
`lt`. -/
def InSimplifiedMergeRegionVBy [Nonempty V] (f : V → ℝ) (lt : V → V → Prop)
    [IsStrictTotalOrder V lt] (ε : ℝ) (a b x : V) : Prop :=
  IsSimplifiedMergeEdgeBy K f lt ε a b ∧
    b ∈ mergeNodeAncestorsVBy K f lt ε x ∧
    (∀ c ∈ mergeNodeAncestorsVBy K f lt ε x, ¬ lt c b) ∧
    ((∃ w ∈ belowLinkVerticesBy K lt b,
        EdgePathIn K (fun z ↦ lt z b) x w ∧ EdgePathIn K (fun z ↦ lt z b) a w) ∨
      ((∀ a' : V, IsSimplifiedMergeEdgeBy K f lt ε a' b →
          ¬ ∃ w ∈ belowLinkVerticesBy K lt b,
            EdgePathIn K (fun z ↦ lt z b) x w ∧ EdgePathIn K (fun z ↦ lt z b) a' w) ∧
        ∀ a' : V, IsSimplifiedMergeEdgeBy K f lt ε a' b → ¬ lt a' a))

/-- Every vertex in `InSimplifiedMergeRegionVBy K f lt ε a b x` satisfies `lt x b`. -/
theorem InSimplifiedMergeRegionVBy.lt_upper [Nonempty V] {f : V → ℝ} {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] {ε : ℝ} {a b x : V}
    (hx : InSimplifiedMergeRegionVBy K f lt ε a b x) : lt x b :=
  ((mem_mergeNodeAncestorsVBy_iff K).mp hx.2.1).2.1

/-- Every vertex in `InSimplifiedMergeRegionVBy K f lt ε a b x` descends from `b` in
`MergeTreeLeBy K lt`. -/
theorem InSimplifiedMergeRegionVBy.mergeTreeLeBy [Nonempty V] {f : V → ℝ} {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] {ε : ℝ} {a b x : V}
    (hx : InSimplifiedMergeRegionVBy K f lt ε a b x) : MergeTreeLeBy K lt x b := by
  obtain ⟨_, hlt, w, hw, hpath⟩ := (mem_mergeNodeAncestorsVBy_iff K).mp hx.2.1
  rw [mem_belowLinkVerticesBy_iff] at hw
  exact Or.inr ⟨hlt, w, hw.1, hw.2, hpath⟩

/-- Every vertex `x ≠ globalMaxBy lt` on a connected complex has `globalMaxBy lt` in
`mergeNodeAncestorsVBy K f lt ε x`. -/
theorem globalMaxBy_mem_mergeNodeAncestorsVBy [Nonempty V] (hconn : IsConnectedComplex K)
    (f : V → ℝ) (lt : V → V → Prop) [IsStrictTotalOrder V lt] (ε : ℝ) {x : V}
    (hx : lt x (globalMaxBy lt)) :
    globalMaxBy lt ∈ mergeNodeAncestorsVBy K f lt ε x := by
  rw [mem_mergeNodeAncestorsVBy_iff]
  refine ⟨isSimplifiedMergeNodeBy_globalMaxBy K f lt ε, hx, ?_⟩
  have hpath : EdgePathIn K (fun z ↦ ¬ lt (globalMaxBy lt) z) x (globalMaxBy lt) :=
    edgePath_mono K (fun z _ ↦ isGlobalMaxBy_globalMaxBy lt z) (hconn x (globalMaxBy lt))
  rcases edgePathBy_le_split K (fun h ↦ irrefl_of lt _ (h ▸ hx))
      (isGlobalMaxBy_globalMaxBy lt x) hpath with ⟨hne, _⟩ | ⟨w, hw, hxw, _⟩
  · exact absurd rfl hne
  · exact ⟨w, hw, hxw⟩

/-- Every node `b` of `M_ε` under `lt` with nonempty `belowLinkVerticesBy K lt b` has an incoming
edge `(a, b)` when `lt` extends `<` on `f` and `ε < f (globalMaxBy lt) - f (globalMinBy lt)`. -/
theorem exists_incoming_edgeBy_of_belowLink [Nonempty V] (hconn : IsConnectedComplex K)
    {f : V → ℝ} {lt : V → V → Prop} [IsStrictTotalOrder V lt]
    (hlt : ∀ {u v : V}, f u < f v → lt u v) {ε : ℝ}
    (hε : ε < f (globalMaxBy lt) - f (globalMinBy lt)) {b : V}
    (hb : IsSimplifiedMergeNodeBy K f lt ε b) (hbl : (belowLinkVerticesBy K lt b).Nonempty) :
    ∃ a : V, IsSimplifiedMergeEdgeBy K f lt ε a b := by
  classical
  let S : Finset V := Finset.univ.filter fun c ↦
    IsSimplifiedMergeNodeBy K f lt ε c ∧ MergeTreeLeBy K lt c b ∧ c ≠ b
  have hS : S.Nonempty := by
    rcases hb with hb_min | hb_sad | hb_max
    · obtain ⟨w, hw⟩ := hbl
      rw [mem_belowLinkVerticesBy_iff] at hw
      exact absurd hw.2 (asymm_of lt (hb_min.1 w hw.1))
    · obtain ⟨w₁, hw₁, _, _, _, hpers1, _⟩ := hb_sad
      set m := compMinBy K lt b w₁
      have hw₁_lt : lt w₁ b := ((mem_belowLinkVerticesBy_iff K).mp hw₁).2
      have hm_lt : lt m b := by
        rcases trichotomous_of lt m w₁ with hmw | heq | hwm
        · exact trans_of lt hmw hw₁_lt
        · exact heq ▸ hw₁_lt
        · exact absurd (self_mem_sublevelCompBy K lt b w₁) fun h ↦
            compMinBy_not_lt K lt b w₁ h hwm
      have hm_min : IsLocalMinBy K lt m := isLocalMinBy_compMinBy K lt hw₁_lt
      have hm_pers : ε < minPersistenceBy K f lt m := by
        rw [minPersistenceBy_def]
        have hle : f b ≤ f (elderDeathBy K lt m) :=
          le_of_not_lt_extend (f := f) hlt (le_elderDeathBy_compMinBy K lt b w₁)
        have hmw : f m ≤ f w₁ := compMinBy_le_f K hlt b w₁ (self_mem_sublevelCompBy K lt b w₁)
        linarith
      have hm_le : MergeTreeLeBy K lt m b :=
        Or.inr ⟨hm_lt, w₁, ((mem_belowLinkVerticesBy_iff K).mp hw₁).1, hw₁_lt,
          (compMinBy_edgePath K (lt := lt) b w₁).symm⟩
      exact ⟨m, Finset.mem_filter.mpr
        ⟨Finset.mem_univ m, Or.inl ⟨hm_min, hm_pers⟩, hm_le,
          fun h ↦ irrefl_of lt b (h ▸ hm_lt)⟩⟩
    · have hb_eq : b = globalMaxBy lt := ((globalMaxBy_eq_iff lt b).mpr hb_max).symm
      subst hb_eq
      set m₀ := globalMinBy lt
      have hm₀_min : IsLocalMinBy K lt m₀ :=
        isLocalMinBy_of_isGlobalMinBy K (isGlobalMinBy_globalMinBy lt)
      have hm₀_pers : ε < minPersistenceBy K f lt m₀ := by
        rw [minPersistenceBy_def, elderDeathBy_globalMinBy K lt]
        exact hε
      obtain ⟨w, hw⟩ := hbl
      have hw_lt : lt w (globalMaxBy lt) := ((mem_belowLinkVerticesBy_iff K).mp hw).2
      have hm₀_lt : lt m₀ (globalMaxBy lt) := by
        rcases trichotomous_of lt m₀ w with hmw | heq | hwm
        · exact trans_of lt hmw hw_lt
        · exact heq ▸ hw_lt
        · exact absurd hwm (isGlobalMinBy_globalMinBy lt w)
      have hm₀_le : MergeTreeLeBy K lt m₀ (globalMaxBy lt) :=
        mergeTreeLeBy_globalMax K hconn (isGlobalMaxBy_globalMaxBy lt) m₀
      exact ⟨m₀, Finset.mem_filter.mpr ⟨Finset.mem_univ m₀, Or.inl ⟨hm₀_min, hm₀_pers⟩,
        hm₀_le, fun h ↦ irrefl_of lt _ (h ▸ hm₀_lt)⟩⟩
  set a := maxRel lt S hS
  have ha_mem := Finset.mem_filter.mp (maxRel_mem lt S hS)
  refine ⟨a, ha_mem.2.1, hb, ha_mem.2.2.1, ha_mem.2.2.2, fun c hc hac hcb ↦ ?_⟩
  by_cases hcb_eq : c = b
  · exact Or.inr hcb_eq
  · have hc_mem : c ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc, hcb, hcb_eq⟩
    have hnot1 : ¬ lt a c := maxRel_not_lt lt S hS hc_mem
    have hnot2 : ¬ lt c a := fun hca ↦ by
      rcases hac with rfl | ⟨hac_lt, _⟩
      · exact irrefl_of lt a hca
      · exact asymm_of lt hac_lt hca
    exact Or.inl ((trichotomous_of lt c a).resolve_left hnot2 |>.resolve_right hnot1)

private lemma elderDeathBy_le_of_closedSublevel [Nonempty V] {f : V → ℝ} {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] (hlt : ∀ {u v : V}, f u < f v → lt u v) {a m s : V}
    (has : ¬ lt s a) (hma : lt m a) (hpath : EdgePathIn K (fun z ↦ ¬ lt s z) a m) :
    f (elderDeathBy K lt a) ≤ f s := by
  classical
  have hm_mem : m ∈ closedSublevelCompBy K lt s a := (mem_closedSublevelCompBy_iff K).mpr hpath
  have hne : closedCompMinBy K lt s a ≠ a := fun heq ↦
    closedCompMinBy_not_lt K lt s a hm_mem (by rw [heq]; exact hma)
  have hcand : (deathCandidatesBy K lt a).Nonempty :=
    ⟨s, (mem_deathCandidatesBy_iff K).mpr ⟨has, hne⟩⟩
  exact le_of_not_lt_extend (f := f) hlt ((elderDeathBy_spec_of_nonempty K hcand).2 s
    ((mem_deathCandidatesBy_iff K).mpr ⟨has, hne⟩))

private lemma eq_of_isSimplifiedMergeEdgeBy_edgePath_aux [Nonempty V] {f : V → ℝ}
    {lt : V → V → Prop} [IsStrictTotalOrder V lt] (hlt : ∀ {u v : V}, f u < f v → lt u v)
    {ε : ℝ} {a₁ a₂ b : V} (h1 : IsSimplifiedMergeEdgeBy K f lt ε a₁ b)
    (h2 : IsSimplifiedMergeEdgeBy K f lt ε a₂ b) (hlt12 : lt a₁ a₂)
    (hpath0 : EdgePathIn K (fun z ↦ lt z b) a₁ a₂) : False := by
  classical
  let S : Finset V := Finset.univ.filter fun s ↦
    ¬ lt s a₁ ∧ ¬ lt s a₂ ∧ lt s b ∧ EdgePathIn K (fun z ↦ ¬ lt s z) a₁ a₂
  obtain ⟨s₀, hs₀_lt, ha1s₀, ha2s₀, hpaths₀⟩ :=
    exists_max_rel_on_edgePath K (lt := lt) (P := fun z ↦ lt z b) h1.lt hpath0
  have hS : S.Nonempty := ⟨s₀, Finset.mem_filter.mpr
    ⟨Finset.mem_univ s₀, ha1s₀, ha2s₀, hs₀_lt, hpaths₀⟩⟩
  set s := minRel lt S hS
  have hs_mem := Finset.mem_filter.mp (minRel_mem lt S hS)
  obtain ⟨ha1les, ha2les, hsltb, hpaths⟩ := hs_mem.2
  by_cases hsa2 : s = a₂
  · have hmt : MergeTreeLeBy K lt a₁ a₂ :=
      (mergeTreeLeBy_iff_edgePath K a₁ a₂).mpr ⟨hsa2 ▸ ha1les, hsa2 ▸ hpaths⟩
    rcases h1.2.2.2.2 a₂ h2.1 hmt h2.2.2.1 with h | h
    · exact irrefl_of lt _ (h ▸ hlt12)
    · exact h2.2.2.2.1 h
  · have ha2lts : lt a₂ s := (trichotomous_of lt a₂ s).resolve_right (Or.rec (Ne.symm hsa2) ha2les)
    have ha1lts : lt a₁ s := trans_of lt hlt12 ha2lts
    have ha1nes : a₁ ≠ s := fun h ↦ irrefl_of lt s (h ▸ ha1lts)
    rcases edgePathBy_le_split K ha1nes ha1les hpaths with
      ⟨_, hstrict⟩ | ⟨w₁, hw₁, ha1w1, ha2_eq_s | ⟨w₂, hw₂, ha2w2⟩⟩
    · obtain ⟨s', hs'_lt, ha1s', ha2s', hpaths'⟩ :=
        exists_max_rel_on_edgePath K (lt := lt) (P := fun z ↦ lt z s) ha1lts hstrict
      exact minRel_not_lt lt S hS (Finset.mem_filter.mpr
        ⟨Finset.mem_univ s', ha1s', ha2s', trans_of lt hs'_lt hsltb, hpaths'⟩) hs'_lt
    · exact absurd ha2_eq_s.symm hsa2
    · have hnotw12 : ¬ EdgePathIn K (fun z ↦ lt z s) w₁ w₂ := fun hw12 ↦ by
        obtain ⟨s', hs'_lt, ha1s', ha2s', hpaths'⟩ :=
          exists_max_rel_on_edgePath K (lt := lt) (P := fun z ↦ lt z s)
            ha1lts ((ha1w1.trans hw12).trans ha2w2.symm)
        exact minRel_not_lt lt S hS (Finset.mem_filter.mpr
          ⟨Finset.mem_univ s', ha1s', ha2s', trans_of lt hs'_lt hsltb, hpaths'⟩) hs'_lt
      set m₁ := compMinBy K lt s w₁
      set m₂ := compMinBy K lt s w₂
      have hw1_lk := (mem_belowLinkVerticesBy_iff K).mp hw₁
      have hw2_lk := (mem_belowLinkVerticesBy_iff K).mp hw₂
      have hm1_mem : m₁ ∈ sublevelCompBy K lt s w₁ := compMinBy_mem K lt s w₁
      have hm2_mem : m₂ ∈ sublevelCompBy K lt s w₂ := compMinBy_mem K lt s w₂
      have hm1_le_a1 : f m₁ ≤ f a₁ :=
        compMinBy_le_f K hlt s w₁ ((mem_sublevelCompBy_iff K).mpr ha1w1.symm)
      have hm1_le_lt_a1 : m₁ = a₁ ∨ lt m₁ a₁ := by
        have hnot := compMinBy_not_lt K lt s w₁ ((mem_sublevelCompBy_iff K).mpr ha1w1.symm)
        rcases trichotomous_of lt m₁ a₁ with h | h | h
        · exact Or.inr h
        · exact Or.inl h
        · exact absurd h hnot
      have hm1_lt_a2 : lt m₁ a₂ := hm1_le_lt_a1.elim (· ▸ hlt12) (fun h ↦ trans_of lt h hlt12)
      have hm2_le_a2 : f m₂ ≤ f a₂ :=
        compMinBy_le_f K hlt s w₂ ((mem_sublevelCompBy_iff K).mpr ha2w2.symm)
      have hw1s : EdgePathIn K (fun z ↦ ¬ lt s z) w₁ s :=
        EdgePathIn.single K (P := fun z ↦ ¬ lt s z) (asymm_of lt hw1_lk.2) (irrefl_of lt s)
          (Finset.pair_comm s w₁ ▸ ((mem_linkVertices_iff K).mp hw1_lk.1).2)
      have hsw2 : EdgePathIn K (fun z ↦ ¬ lt s z) s w₂ :=
        EdgePathIn.single K (P := fun z ↦ ¬ lt s z) (irrefl_of lt s) (asymm_of lt hw2_lk.2)
          ((mem_linkVertices_iff K).mp hw2_lk.1).2
      have hpath_a2m1 : EdgePathIn K (fun z ↦ ¬ lt s z) a₂ m₁ :=
        (edgePath_mono K (fun _ hz ↦ asymm_of lt hz) ha2w2).trans
          ((hsw2.symm.trans hw1s.symm).trans
            (edgePath_mono K (fun _ hz ↦ asymm_of lt hz) ((mem_sublevelCompBy_iff K).mp hm1_mem)))
      have hpath_a1m2 : EdgePathIn K (fun z ↦ ¬ lt s z) a₁ m₂ :=
        (edgePath_mono K (fun _ hz ↦ asymm_of lt hz) ha1w1).trans
          ((hw1s.trans hsw2).trans
            (edgePath_mono K (fun _ hz ↦ asymm_of lt hz) ((mem_sublevelCompBy_iff K).mp hm2_mem)))
      have hpers2 : ε < f s - f m₂ := by
        rcases h2.1 with h2_min | h2_sad | h2_max
        · have hdeath := elderDeathBy_le_of_closedSublevel K (lt := lt)
            (fun {_ _} h ↦ hlt h) ha2les hm1_lt_a2 hpath_a2m1
          have hmp := h2_min.2
          rw [minPersistenceBy_def] at hmp
          linarith
        · obtain ⟨u₂, hu₂, _, _, _, hpu₂, _⟩ := h2_sad
          have hu₂_lk := (mem_belowLinkVerticesBy_iff K).mp hu₂
          have hu₂_mem : compMinBy K lt a₂ u₂ ∈ sublevelCompBy K lt s w₂ := by
            rw [mem_sublevelCompBy_iff]
            have ha2u2 : EdgePathIn K (fun z ↦ lt z s) a₂ u₂ :=
              EdgePathIn.single K (P := fun z ↦ lt z s) ha2lts (trans_of lt hu₂_lk.2 ha2lts)
                ((mem_linkVertices_iff K).mp hu₂_lk.1).2
            exact (ha2w2.symm.trans ha2u2).trans
              (edgePath_mono K (fun _ hz ↦ trans_of lt hz ha2lts)
                (compMinBy_edgePath K (lt := lt) a₂ u₂))
          have hm2_le : f m₂ ≤ f (compMinBy K lt a₂ u₂) := compMinBy_le_f K hlt s w₂ hu₂_mem
          have ha2_le_s : f a₂ ≤ f s := le_of_lt_extend (lt := lt) (fun {_ _} h ↦ hlt h) ha2lts
          linarith
        · exact False.elim (h2_max s ha2lts)
      have hpers1 : ε < f s - f m₁ := by
        rcases le_or_gt (f m₁) (f m₂) with hm12 | hm21
        · linarith
        · have hm2_lt_m1 : lt m₂ m₁ := hlt hm21
          have hm2_lt_a1 : lt m₂ a₁ :=
            hm1_le_lt_a1.elim (· ▸ hm2_lt_m1) (fun h ↦ trans_of lt hm2_lt_m1 h)
          rcases h1.1 with h1_min | h1_sad | h1_max
          · have hdeath := elderDeathBy_le_of_closedSublevel K (lt := lt)
              (fun {_ _} h ↦ hlt h) ha1les hm2_lt_a1 hpath_a1m2
            have hmp := h1_min.2
            rw [minPersistenceBy_def] at hmp
            linarith
          · obtain ⟨u₁, hu₁, _, _, _, hpu₁, _⟩ := h1_sad
            have hu₁_lk := (mem_belowLinkVerticesBy_iff K).mp hu₁
            have hu₁_mem : compMinBy K lt a₁ u₁ ∈ sublevelCompBy K lt s w₁ := by
              rw [mem_sublevelCompBy_iff]
              have ha1u1 : EdgePathIn K (fun z ↦ lt z s) a₁ u₁ :=
                EdgePathIn.single K (P := fun z ↦ lt z s) ha1lts (trans_of lt hu₁_lk.2 ha1lts)
                  ((mem_linkVertices_iff K).mp hu₁_lk.1).2
              exact (ha1w1.symm.trans ha1u1).trans
                (edgePath_mono K (fun _ hz ↦ trans_of lt hz ha1lts)
                  (compMinBy_edgePath K (lt := lt) a₁ u₁))
            have hm1_le : f m₁ ≤ f (compMinBy K lt a₁ u₁) := compMinBy_le_f K hlt s w₁ hu₁_mem
            have ha1_le_s : f a₁ ≤ f s := le_of_lt_extend (lt := lt) (fun {_ _} h ↦ hlt h) ha1lts
            linarith
          · exact False.elim (h1_max s ha1lts)
      have hs_node : IsSimplifiedMergeNodeBy K f lt ε s :=
        Or.inr (Or.inl ⟨w₁, hw₁, w₂, hw₂, hnotw12, hpers1, hpers2⟩)
      have ha1s_mt : MergeTreeLeBy K lt a₁ s :=
        Or.inr ⟨ha1lts, w₁, hw1_lk.1, hw1_lk.2, ha1w1⟩
      have hsw₂_strict : EdgePathIn K (fun z ↦ lt z b) s w₂ :=
        EdgePathIn.single K (P := fun z ↦ lt z b) hsltb (trans_of lt hw2_lk.2 hsltb)
          ((mem_linkVertices_iff K).mp hw2_lk.1).2
      have hsa2_path : EdgePathIn K (fun z ↦ lt z b) s a₂ :=
        hsw₂_strict.trans (edgePath_mono K (fun _ hz ↦ trans_of lt hz hsltb) ha2w2.symm)
      have hsb_mt : MergeTreeLeBy K lt s b :=
        mergeTreeLeBy_of_edgePath_strict K hsa2_path h2.2.2.1
      rcases h1.2.2.2.2 s hs_node ha1s_mt hsb_mt with h | h
      · exact irrefl_of lt s (h ▸ ha1lts)
      · exact irrefl_of lt b (h ▸ hsltb)

/-- Two incoming edges `(a₁, b)` and `(a₂, b)` of `M_ε` under `lt` whose lower endpoints are
joined in `{z | lt z b}` must coincide (`a₁ = a₂`). -/
theorem eq_of_isSimplifiedMergeEdgeBy_edgePath [Nonempty V] {f : V → ℝ} {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] (hlt : ∀ {u v : V}, f u < f v → lt u v) {ε : ℝ} {a₁ a₂ b : V}
    (h1 : IsSimplifiedMergeEdgeBy K f lt ε a₁ b) (h2 : IsSimplifiedMergeEdgeBy K f lt ε a₂ b)
    (hpath : EdgePathIn K (fun z ↦ lt z b) a₁ a₂) : a₁ = a₂ := by
  rcases trichotomous_of lt a₁ a₂ with hlt12 | heq | hgt
  · exact False.elim (eq_of_isSimplifiedMergeEdgeBy_edgePath_aux K hlt h1 h2 hlt12 hpath)
  · exact heq
  · exact False.elim (eq_of_isSimplifiedMergeEdgeBy_edgePath_aux K hlt h2 h1 hgt hpath.symm)

/-- **Uniqueness of combinatorial simplified merge-tree regions**: each vertex `x` belongs to at
most one region `InSimplifiedMergeRegionVBy K f lt ε a b x`. -/
theorem inSimplifiedMergeRegionVBy_unique [Nonempty V] {f : V → ℝ} {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] (hlt : ∀ {u v : V}, f u < f v → lt u v) {ε : ℝ}
    {a₁ b₁ a₂ b₂ x : V} (h1 : InSimplifiedMergeRegionVBy K f lt ε a₁ b₁ x)
    (h2 : InSimplifiedMergeRegionVBy K f lt ε a₂ b₂ x) : (a₁, b₁) = (a₂, b₂) := by
  have hb_eq : b₁ = b₂ :=
    (trichotomous_of lt b₁ b₂).resolve_left (h2.2.2.1 b₁ h1.2.1) |>.resolve_right
      (h1.2.2.1 b₂ h2.2.1)
  subst hb_eq
  rcases h1.2.2.2 with ⟨w₁, hw₁, hxw₁, ha₁w₁⟩ | ⟨hno₁, hmin₁⟩
  · rcases h2.2.2.2 with ⟨w₂, hw₂, hxw₂, ha₂w₂⟩ | ⟨hno₂, _⟩
    · have ha12 : EdgePathIn K (fun z ↦ lt z b₁) a₁ a₂ :=
        ha₁w₁.trans (hxw₁.symm.trans (hxw₂.trans ha₂w₂.symm))
      rw [eq_of_isSimplifiedMergeEdgeBy_edgePath K hlt h1.1 h2.1 ha12]
    · exact False.elim (hno₂ a₁ h1.1 ⟨w₁, hw₁, hxw₁, ha₁w₁⟩)
  · rcases h2.2.2.2 with ⟨w₂, hw₂, hxw₂, ha₂w₂⟩ | ⟨_, hmin₂⟩
    · exact False.elim (hno₁ a₂ h2.1 ⟨w₂, hw₂, hxw₂, ha₂w₂⟩)
    · rw [(trichotomous_of lt a₁ a₂).resolve_left (hmin₂ a₁ h1.1) |>.resolve_right
        (hmin₁ a₂ h2.1)]

/-- **Existence of combinatorial simplified merge-tree regions**: every vertex `x` with
`lt x (globalMaxBy lt)` belongs to some `InSimplifiedMergeRegionVBy K f lt ε a b x`. -/
theorem exists_inSimplifiedMergeRegionVBy [Nonempty V] (hconn : IsConnectedComplex K)
    {f : V → ℝ} {lt : V → V → Prop} [IsStrictTotalOrder V lt]
    (hlt : ∀ {u v : V}, f u < f v → lt u v) {ε : ℝ}
    (hε : ε < f (globalMaxBy lt) - f (globalMinBy lt)) {x : V}
    (hx : lt x (globalMaxBy lt)) :
    ∃ a b : V, InSimplifiedMergeRegionVBy K f lt ε a b x := by
  classical
  have hanc : (mergeNodeAncestorsVBy K f lt ε x).Nonempty :=
    ⟨globalMaxBy lt, globalMaxBy_mem_mergeNodeAncestorsVBy K hconn f lt ε hx⟩
  set b := minRel lt (mergeNodeAncestorsVBy K f lt ε x) hanc
  have hb_mem : b ∈ mergeNodeAncestorsVBy K f lt ε x := minRel_mem lt _ _
  have hb_min : ∀ c ∈ mergeNodeAncestorsVBy K f lt ε x, ¬ lt c b :=
    fun _ hc ↦ minRel_not_lt lt _ _ hc
  obtain ⟨hb_node, _, w₀, hw₀, _⟩ := (mem_mergeNodeAncestorsVBy_iff K).mp hb_mem
  let S_comp : Finset V := Finset.univ.filter fun a' ↦
    IsSimplifiedMergeEdgeBy K f lt ε a' b ∧
      ∃ w ∈ belowLinkVerticesBy K lt b,
        EdgePathIn K (fun z ↦ lt z b) x w ∧ EdgePathIn K (fun z ↦ lt z b) a' w
  by_cases hcomp : S_comp.Nonempty
  · obtain ⟨a, ha⟩ := hcomp
    rw [Finset.mem_filter] at ha
    exact ⟨a, b, ha.2.1, hb_mem, hb_min, Or.inl ha.2.2⟩
  · let S_in : Finset V := Finset.univ.filter fun a' ↦ IsSimplifiedMergeEdgeBy K f lt ε a' b
    obtain ⟨a₀, ha₀⟩ := exists_incoming_edgeBy_of_belowLink K hconn hlt hε hb_node ⟨w₀, hw₀⟩
    have hSin : S_in.Nonempty := ⟨a₀, Finset.mem_filter.mpr ⟨Finset.mem_univ a₀, ha₀⟩⟩
    set a := minRel lt S_in hSin
    have ha_mem := Finset.mem_filter.mp (minRel_mem lt S_in hSin)
    refine ⟨a, b, ha_mem.2, hb_mem, hb_min, Or.inr ⟨fun a' ha' hpair ↦ ?_, fun a' ha' ↦ ?_⟩⟩
    · exact hcomp ⟨a', Finset.mem_filter.mpr ⟨Finset.mem_univ a', ha', hpair⟩⟩
    · exact minRel_not_lt lt S_in hSin (Finset.mem_filter.mpr ⟨Finset.mem_univ a', ha'⟩)

/-- For every edge `(a, b)` of `M_ε` under `lt`, `a` lies in
`InSimplifiedMergeRegionVBy K f lt ε a b a`. -/
theorem inSimplifiedMergeRegionVBy_of_edge [Nonempty V] {f : V → ℝ} {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] {ε : ℝ} {a b : V} (he : IsSimplifiedMergeEdgeBy K f lt ε a b) :
    InSimplifiedMergeRegionVBy K f lt ε a b a := by
  obtain ⟨ha_node, hb_node, hab_mt, hab_ne, hadm⟩ := he
  have hab_mt' := hab_mt
  rcases hab_mt' with rfl | ⟨halt, w, hw_lk, hw_lt, hpath⟩
  · exact absurd rfl hab_ne
  · have hw_bl : w ∈ belowLinkVerticesBy K lt b :=
      (mem_belowLinkVerticesBy_iff K).mpr ⟨hw_lk, hw_lt⟩
    have hb_anc : b ∈ mergeNodeAncestorsVBy K f lt ε a :=
      (mem_mergeNodeAncestorsVBy_iff K).mpr ⟨hb_node, halt, w, hw_bl, hpath⟩
    refine ⟨⟨ha_node, hb_node, hab_mt, hab_ne, hadm⟩, hb_anc, fun c hc ↦ ?_,
      Or.inl ⟨w, hw_bl, hpath, hpath⟩⟩
    obtain ⟨hc_node, hlt_c, w_c, hw_c, hj_c⟩ := (mem_mergeNodeAncestorsVBy_iff K).mp hc
    rw [mem_belowLinkVerticesBy_iff] at hw_c
    have hac_mt : MergeTreeLeBy K lt a c := Or.inr ⟨hlt_c, w_c, hw_c.1, hw_c.2, hj_c⟩
    rcases mergeTreeLeBy_total_ancestors K hac_mt hab_mt with hcb | hbc
    · rcases hadm c hc_node hac_mt hcb with hc_eq | hc_eq
      · exact absurd (hc_eq ▸ hlt_c) (irrefl_of lt _)
      · exact hc_eq ▸ irrefl_of lt b
    · exact fun hcb_lt ↦ asymm_of lt (mergeTreeLeBy_lt_of_ne K hbc (fun h ↦ irrefl_of lt _
        (h ▸ hcb_lt))) hcb_lt

/-- Canonical simplified merge-tree edge `(a, b)` containing vertex `x` under `lt`. -/
noncomputable def simplifiedMergeEdgeVBy [Nonempty V] (f : V → ℝ) (lt : V → V → Prop)
    [IsStrictTotalOrder V lt] (ε : ℝ) (x : V) : V × V := by
  classical
  exact if h : ∃ e : V × V, InSimplifiedMergeRegionVBy K f lt ε e.1 e.2 x then
    Classical.choose h
  else
    (globalMinBy lt, globalMaxBy lt)

/-- Whenever `x` lies in `InSimplifiedMergeRegionVBy K f lt ε a b x`,
`simplifiedMergeEdgeVBy K f lt ε x = (a, b)`. -/
theorem simplifiedMergeEdgeVBy_eq_of_inRegion [Nonempty V] {f : V → ℝ} {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] (hlt : ∀ {u v : V}, f u < f v → lt u v) {ε : ℝ} {a b x : V}
    (hx : InSimplifiedMergeRegionVBy K f lt ε a b x) :
    simplifiedMergeEdgeVBy K f lt ε x = (a, b) := by
  classical
  have hex : ∃ e : V × V, InSimplifiedMergeRegionVBy K f lt ε e.1 e.2 x := ⟨(a, b), hx⟩
  have hdef : simplifiedMergeEdgeVBy K f lt ε x = Classical.choose hex := by
    simp [simplifiedMergeEdgeVBy, hex]
  rw [hdef]
  exact inSimplifiedMergeRegionVBy_unique K hlt (Classical.choose_spec hex) hx

/-- For `lt x (globalMaxBy lt)`, `simplifiedMergeEdgeVBy K f lt ε x` witnesses
`InSimplifiedMergeRegionVBy`. -/
theorem inSimplifiedMergeRegionVBy_simplifiedMergeEdgeVBy [Nonempty V]
    (hconn : IsConnectedComplex K) {f : V → ℝ} {lt : V → V → Prop} [IsStrictTotalOrder V lt]
    (hlt : ∀ {u v : V}, f u < f v → lt u v) {ε : ℝ}
    (hε : ε < f (globalMaxBy lt) - f (globalMinBy lt)) {x : V}
    (hx : lt x (globalMaxBy lt)) :
    InSimplifiedMergeRegionVBy K f lt ε (simplifiedMergeEdgeVBy K f lt ε x).1
      (simplifiedMergeEdgeVBy K f lt ε x).2 x := by
  obtain ⟨a, b, hab⟩ := exists_inSimplifiedMergeRegionVBy K hconn (f := f) hlt hε hx
  rw [simplifiedMergeEdgeVBy_eq_of_inRegion K hlt hab]
  exact hab

/-- For `lt x (globalMaxBy lt)`, `simplifiedMergeEdgeVBy K f lt ε x` is an edge of `M_ε` under `lt`.
-/
theorem isSimplifiedMergeEdgeBy_simplifiedMergeEdgeVBy [Nonempty V]
    (hconn : IsConnectedComplex K) {f : V → ℝ} {lt : V → V → Prop} [IsStrictTotalOrder V lt]
    (hlt : ∀ {u v : V}, f u < f v → lt u v) {ε : ℝ}
    (hε : ε < f (globalMaxBy lt) - f (globalMinBy lt)) {x : V}
    (hx : lt x (globalMaxBy lt)) :
    IsSimplifiedMergeEdgeBy K f lt ε (simplifiedMergeEdgeVBy K f lt ε x).1
      (simplifiedMergeEdgeVBy K f lt ε x).2 :=
  (inSimplifiedMergeRegionVBy_simplifiedMergeEdgeVBy K hconn hlt hε hx).1

/-- For every edge `(a, b)` of `M_ε` under `lt`, `simplifiedMergeEdgeVBy K f lt ε a = (a, b)`. -/
theorem simplifiedMergeEdgeVBy_of_edge [Nonempty V] {f : V → ℝ} {lt : V → V → Prop}
    [IsStrictTotalOrder V lt] (hlt : ∀ {u v : V}, f u < f v → lt u v) {ε : ℝ} {a b : V}
    (he : IsSimplifiedMergeEdgeBy K f lt ε a b) :
    simplifiedMergeEdgeVBy K f lt ε a = (a, b) :=
  simplifiedMergeEdgeVBy_eq_of_inRegion K hlt (inSimplifiedMergeRegionVBy_of_edge K he)

private lemma mem_mergeNodeAncestorsVBy_lt_iff [Nonempty V] {f : V → ℝ}
    (hinj : Function.Injective f) (ε : ℝ) (x c : V) :
    c ∈ @mergeNodeAncestorsVBy V K _ _ _ f (fun u v ↦ f u < f v)
        (isStrictTotalOrder_lt_of_injective hinj) ε x ↔
      c ∈ mergeNodeAncestors K f ε (vertex K x) := by
  have := isStrictTotalOrder_lt_of_injective hinj
  rw [mem_mergeNodeAncestorsVBy_iff, mem_mergeNodeAncestors_iff,
    isSimplifiedMergeNodeBy_eq_isSimplifiedMergeNode K hinj, plExtension_vertex]
  refine and_congr Iff.rfl (and_congr_right fun hxc ↦ exists_congr fun w ↦
    and_congr Iff.rfl ?_)
  exact ⟨fun hp ↦ joinedIn_strictSublevel_of_edgePath K hxc hp,
    fun hj ↦ edgePath_of_joinedIn_strictSublevel K hj⟩

/-- For a vertex-injective field `f`, `InSimplifiedMergeRegionVBy` for `<` coincides with
`InSimplifiedMergeRegion` at `vertex K x`. -/
theorem inSimplifiedMergeRegionVBy_lt_iff_inSimplifiedMergeRegion [Nonempty V] {f : V → ℝ}
    (hinj : Function.Injective f) (ε : ℝ) (a b x : V) :
    @InSimplifiedMergeRegionVBy V K _ _ _ f (fun u v ↦ f u < f v)
        (isStrictTotalOrder_lt_of_injective hinj) ε a b x ↔
      InSimplifiedMergeRegion K f ε a b (vertex K x) := by
  have := isStrictTotalOrder_lt_of_injective hinj
  have hedges : ∀ a' b', @IsSimplifiedMergeEdgeBy V K _ _ _ f (fun u v ↦ f u < f v)
      (isStrictTotalOrder_lt_of_injective hinj) ε a' b' ↔ IsSimplifiedMergeEdge K f ε a' b' :=
    fun a' b' ↦ isSimplifiedMergeEdgeBy_eq_isSimplifiedMergeEdge K hinj ε a' b'
  have hanc : ∀ c, c ∈ @mergeNodeAncestorsVBy V K _ _ _ f (fun u v ↦ f u < f v)
      (isStrictTotalOrder_lt_of_injective hinj) ε x ↔
      c ∈ mergeNodeAncestors K f ε (vertex K x) :=
    mem_mergeNodeAncestorsVBy_lt_iff K hinj ε x
  constructor
  · rintro ⟨he, hbm, hmin, htail⟩
    have hxb : f x < f b := ((mem_mergeNodeAncestorsVBy_iff K).mp hbm).2.1
    refine ⟨(hedges a b).mp he, (hanc b).mp hbm, fun c hc ↦ not_lt.mp (hmin c ((hanc c).mpr hc)),
      ?_⟩
    rcases htail with ⟨w, hw, hxw, haw⟩ | ⟨hno, hmin_a⟩
    · have hab := ((hedges a b).mp he).lt
      exact Or.inl ⟨w, hw, joinedIn_strictSublevel_of_edgePath K hxb hxw,
        joinedIn_strictSublevel_of_edgePath K hab haw⟩
    · refine Or.inr ⟨fun a' ha' ⟨w, hw, hxw, ha'w⟩ ↦ hno a' ((hedges a' b).mpr ha')
        ⟨w, hw, edgePath_of_joinedIn_strictSublevel K hxw,
          edgePath_of_joinedIn_strictSublevel K ha'w⟩, fun a' ha' ↦ ?_⟩
      exact not_lt.mp (hmin_a a' ((hedges a' b).mpr ha'))
  · rintro ⟨he, hbm, hmin, htail⟩
    have hxb : f x < f b := by
      have h := ((mem_mergeNodeAncestors_iff K).mp hbm).2.1
      rwa [plExtension_vertex] at h
    refine ⟨(hedges a b).mpr he, (hanc b).mpr hbm, fun c hc ↦ not_lt.mpr (hmin c ((hanc c).mp hc)),
      ?_⟩
    rcases htail with ⟨w, hw, hxw, haw⟩ | ⟨hno, hmin_a⟩
    · exact Or.inl ⟨w, hw, edgePath_of_joinedIn_strictSublevel K hxw,
        edgePath_of_joinedIn_strictSublevel K haw⟩
    · refine Or.inr ⟨fun a' ha' ⟨w, hw, hxw, ha'w⟩ ↦ hno a' ((hedges a' b).mp ha')
        ⟨w, hw, joinedIn_strictSublevel_of_edgePath K hxb hxw,
          joinedIn_strictSublevel_of_edgePath K ((hedges a' b).mp ha').lt ha'w⟩, fun a' ha' ↦ ?_⟩
      exact not_lt.mpr (hmin_a a' ((hedges a' b).mp ha'))

/-- For a vertex-injective field `f`, `simplifiedMergeEdgeVBy` for `<` coincides with
`simplifiedMergeEdge K f ε (vertex K x)`. -/
theorem simplifiedMergeEdgeVBy_lt_eq_simplifiedMergeEdge [Nonempty V] {f : V → ℝ}
    (hinj : Function.Injective f) (ε : ℝ) (x : V) :
    @simplifiedMergeEdgeVBy V K _ _ _ f (fun u v ↦ f u < f v)
      (isStrictTotalOrder_lt_of_injective hinj) ε x = simplifiedMergeEdge K f ε (vertex K x) := by
  classical
  have := isStrictTotalOrder_lt_of_injective hinj
  have hiff : ∀ a b, @InSimplifiedMergeRegionVBy V K _ _ _ f (fun u v ↦ f u < f v) _ ε a b x ↔
      InSimplifiedMergeRegion K f ε a b (vertex K x) :=
    fun a b ↦ inSimplifiedMergeRegionVBy_lt_iff_inSimplifiedMergeRegion K hinj ε a b x
  by_cases h : ∃ e : V × V, InSimplifiedMergeRegion K f ε e.1 e.2 (vertex K x)
  · obtain ⟨⟨a, b⟩, hab⟩ := h
    have hab' := (hiff a b).mpr hab
    rw [simplifiedMergeEdgeVBy_eq_of_inRegion K (fun hlt ↦ hlt) hab',
      simplifiedMergeEdge_eq_of_inRegion K hinj hab]
  · have h' : ¬ ∃ e : V × V,
        @InSimplifiedMergeRegionVBy V K _ _ _ f (fun u v ↦ f u < f v) _ ε e.1 e.2 x :=
      fun ⟨⟨a, b⟩, hab⟩ ↦ h ⟨(a, b), (hiff a b).mp hab⟩
    dsimp only [simplifiedMergeEdgeVBy, simplifiedMergeEdge]
    rw [dite_eq_right h', dite_eq_right h, globalMinBy_eq_globalMin hinj,
      globalMaxBy_eq_globalMax hinj]

private lemma simplifiedMergeEdgeVBy_congr_rel [Nonempty V] (f : V → ℝ) {r₁ r₂ : V → V → Prop}
    [IsStrictTotalOrder V r₁] [IsStrictTotalOrder V r₂] (hr : r₁ = r₂) (ε : ℝ) (x : V) :
    simplifiedMergeEdgeVBy K f r₁ ε x = simplifiedMergeEdgeVBy K f r₂ ε x := by
  subst hr; rfl

/-- When `f` is vertex-injective, `simplifiedMergeEdgeVBy K f (sosRel e f) ε x` coincides with
`simplifiedMergeEdge K f ε (vertex K x)`. -/
theorem simplifiedMergeEdgeSOS_eq_simplifiedMergeEdge [Nonempty V]
    (e : V ≃ Fin (Fintype.card V)) {f : V → ℝ} (hinj : Function.Injective f) (ε : ℝ) (x : V) :
    simplifiedMergeEdgeVBy K f (sosRel e f) ε x = simplifiedMergeEdge K f ε (vertex K x) := by
  have := isStrictTotalOrder_lt_of_injective hinj
  exact (simplifiedMergeEdgeVBy_congr_rel K f (sosRel_eq_lt e hinj) ε x).trans
    (simplifiedMergeEdgeVBy_lt_eq_simplifiedMergeEdge K hinj ε x)

end MergeRegionPartitionVBy

end Papers.arxiv_2610_12371
