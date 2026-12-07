module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yashar Talebirad, Ali Parsaee, Csongor Y.
   Szepesvari, Amirhossein Nadiri, Osmar Zaiane, "Toward a Theory of Hierarchical Memory for
   Language Agents", arXiv:2603.21564 (v1), https://arxiv.org/abs/2603.21564v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Acyclic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Logic.Relation
public import Mathlib.MeasureTheory.MeasurableSpace.Defs
public import Mathlib.Order.Basic

/-!
# Core Definitions for Hierarchical Memory

Formalizes the core definitions of the $(\alpha, C, \tau)$ hierarchical memory framework,
pairwise affinity and $W$-coherent partitions, and task-agent DAG routing.

## Main declarations

- `InfoUnit`: information unit in a product feature space with a distinguished token-list content
  factor $\mathcal{F}_c = \Sigma^*$.
- `UnitGraph`: finite unit graph $G = (U, E)$ with vertices in `Finset U` and directed edge set
  $E \subseteq U \times U$, together with its `Digraph U` projection.
- `Extraction`: extraction map $\alpha : \mathcal{D} \to \mathrm{UnitGraph}\ U$ from raw inputs.
- `Coarsening`: coarsening operator $C = (\pi, \rho)$ on a unit graph with surjective grouping
  $\pi : U \twoheadrightarrow [m]$, injective representative map $\rho$, and $m < |U|$.
- `MemoryHierarchy`: multi-level hierarchy $\mathcal{H} = (G_0, C_1, \ldots, C_L)$ built by
  iterated coarsening, together with layer vertex sets, children, and base-atom leaves.
- `Affinity` and `IsWCoherent`: symmetric nonnegative affinity $W$ and within-vs-between
  group affinity coherence.
- `IsAncestor` and `IsMonotoneRouting`: task dependency reachability and capability-monotone
  assignment of tasks to ordered agent tiers on `Digraph.IsAcyclic` task DAGs.

## Source correspondence

- `workshop_paper.tex` Section 2.1 (Core Definitions, lines 63–78)
- `workshop_paper.tex` Appendix C (Affinity and Coherence, lines 194–234)
- `workshop_paper.tex` Appendix E (Task and Agent Hierarchies, lines 253–261)

## Formalization Notes

- `IsWCoherent` includes explicit `(withinPairs V π).Nonempty` and `(betweenPairs V π).Nonempty`
  guards (automatically satisfied by any surjective partition into $m \ge 2$ groups, see
  `isWCoherent_of_surj`) so that the uniform conditional expectations `withinAffinityMean` and
  `betweenAffinityMean` avoid totalized `0 / 0` division.
-/

public section

namespace Papers.arxiv_2603_21564

section CoreDefinitions

universe u v w

/-- An information unit in a product of feature spaces $\prod_{i \in \iota} \mathcal{F}_i$
equipped with a distinguished text content factor $\mathcal{F}_c = \Sigma^*$. -/
@[ext]
structure InfoUnit (ι : Type u) (F : ι → Type v) (Tok : Type w) where
  /-- Feature projections $\phi_i(u)$ across auxiliary attributes. -/
  phi : ∀ i : ι, F i
  /-- Distinguished text content factor $\phi_c(u) \in \Sigma^*$. -/
  phiC : List Tok

/-- Decidable equality for `InfoUnit` induced by decidable equality on feature projections and
content tokens. -/
scoped instance instDecidableEqInfoUnit {ι : Type u} {F : ι → Type v} {Tok : Type w}
    [Fintype ι] [∀ i, DecidableEq (F i)] [DecidableEq Tok] :
    DecidableEq (InfoUnit ι F Tok) := fun a b ↦
  if h : a.phi = b.phi ∧ a.phiC = b.phiC then
    isTrue (InfoUnit.ext h.1 h.2)
  else
    isFalse fun hab ↦ h ⟨congrArg InfoUnit.phi hab, congrArg InfoUnit.phiC hab⟩

/-- Token length $|\phi_c(u)|$ of the distinguished content sequence of an information unit. -/
@[expose] def InfoUnit.tokenLen {ι : Type u} {F : ι → Type v} {Tok : Type w}
    (u : InfoUnit ι F Tok) : ℕ :=
  u.phiC.length

/-- Definitional unfolding of `InfoUnit.tokenLen`. -/
lemma InfoUnit.tokenLen_def {ι : Type u} {F : ι → Type v} {Tok : Type w}
    (u : InfoUnit ι F Tok) : u.tokenLen = u.phiC.length := rfl

/-- Evaluation of `InfoUnit.tokenLen` on a concrete unit. -/
@[simp]
theorem InfoUnit.tokenLen_mk {ι : Type u} {F : ι → Type v} {Tok : Type w}
    (phi : ∀ i : ι, F i) (phiC : List Tok) :
    (InfoUnit.mk phi phiC).tokenLen = phiC.length := rfl

/-- A unit graph $G = (U, E)$ consisting of a finite set of units `vertices` and a directed edge
set `edges` supported on `vertices`. -/
@[ext]
structure UnitGraph (U : Type u) where
  /-- Finite set of units $U$ in the graph. -/
  vertices : Finset U
  /-- Directed edge set $E \subseteq U \times U$. -/
  edges : Finset (U × U)
  /-- Every edge has both endpoints in `vertices`. -/
  edges_subset : edges ⊆ vertices ×ˢ vertices

/-- View a `UnitGraph U` as a Mathlib `Digraph U`. -/
@[expose] def UnitGraph.toDigraph {U : Type u} (G : UnitGraph U) : Digraph U where
  Adj u v := (u, v) ∈ G.edges

/-- Definitional unfolding of `UnitGraph.toDigraph`. -/
lemma UnitGraph.toDigraph_def {U : Type u} (G : UnitGraph U) :
    G.toDigraph = ⟨fun u v ↦ (u, v) ∈ G.edges⟩ := rfl

/-- Adjacency characterization for `UnitGraph.toDigraph`. -/
@[simp]
theorem UnitGraph.toDigraph_adj_iff {U : Type u} (G : UnitGraph U) (u v : U) :
    G.toDigraph.Adj u v ↔ (u, v) ∈ G.edges := by
  rw [G.toDigraph_def]

/-- Equivalence between `UnitGraph U` and vertex-edge pairs satisfying $E \subseteq U \times U$. -/
@[expose] def UnitGraph.equivSubtype (U : Type u) :
    UnitGraph U ≃ { p : Finset U × Finset (U × U) // p.2 ⊆ p.1 ×ˢ p.1 } where
  toFun G := ⟨(G.vertices, G.edges), G.edges_subset⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Forward projection of `UnitGraph.equivSubtype`. -/
@[simp]
theorem UnitGraph.equivSubtype_apply {U : Type u} (G : UnitGraph U) :
    (UnitGraph.equivSubtype U G).1 = (G.vertices, G.edges) := rfl

/-- Inverse projection of `UnitGraph.equivSubtype`. -/
@[simp]
theorem UnitGraph.equivSubtype_symm_apply {U : Type u}
    (p : { p : Finset U × Finset (U × U) // p.2 ⊆ p.1 ×ˢ p.1 }) :
    (UnitGraph.equivSubtype U).symm p = ⟨p.1.1, p.1.2, p.2⟩ := rfl

/-- Fintype instance for `UnitGraph U` transferred via `UnitGraph.equivSubtype`. -/
noncomputable scoped instance instFintypeUnitGraph {U : Type u} [Fintype U] [DecidableEq U] :
    Fintype (UnitGraph U) := by
  classical
  exact Fintype.ofEquiv _ (UnitGraph.equivSubtype U).symm

/-- Discrete measurable space structure on `UnitGraph U`. -/
scoped instance instMeasurableSpaceUnitGraph {U : Type u} : MeasurableSpace (UnitGraph U) := ⊤

scoped instance instMeasurableSingletonClassUnitGraph {U : Type u} :
    MeasurableSingletonClass (UnitGraph U) where
  measurableSet_singleton _ := trivial

/-- An extraction operator $\alpha : \mathcal{D} \to \mathcal{G}$ mapping raw data inputs
into unit graphs. -/
abbrev Extraction (D : Type u) (U : Type v) := D → UnitGraph U

/-- A coarsening operator $C = (\pi, \rho)$ on a unit graph $G = (U, E)$ with surjective
grouping $\pi : U \twoheadrightarrow [m]$, injective representative assignment $\rho$ on the
induced partition blocks, and strict size reduction $m < |U|$. -/
structure Coarsening {U : Type u} (G : UnitGraph U) where
  /-- Number of groups $m$ in the coarsened layer. -/
  numGroups : ℕ
  /-- Grouping assignment $\pi : U \to [m]$. -/
  group : U → Fin numGroups
  /-- Surjectivity of $\pi$ onto $[m]$ restricted to `G.vertices`. -/
  group_surj : ∀ j : Fin numGroups, ∃ u ∈ G.vertices, group u = j
  /-- Representative map $\rho : 2^U \to \mathcal{F}$ assigning a summary unit to a subset. -/
  rep : Finset U → U
  /-- Distinct groups map to distinct representatives ($|U'| = m$). -/
  rep_inj : ∀ j₁ j₂ : Fin numGroups,
    rep (G.vertices.filter fun u ↦ group u = j₁) =
      rep (G.vertices.filter fun u ↦ group u = j₂) → j₁ = j₂
  /-- Strict coarsening condition $m < |U|$. -/
  strict_coarsening : numGroups < G.vertices.card

/-- The partition block $G_j = \{u \in U \mid \pi(u) = j\}$ induced by a coarsening. -/
@[expose] def Coarsening.groupFiber {U : Type u} {G : UnitGraph U} (C : Coarsening G)
    (j : Fin C.numGroups) : Finset U :=
  G.vertices.filter fun u ↦ C.group u = j

/-- Definitional unfolding of `Coarsening.groupFiber`. -/
lemma Coarsening.groupFiber_def {U : Type u} {G : UnitGraph U} (C : Coarsening G)
    (j : Fin C.numGroups) :
    C.groupFiber j = G.vertices.filter fun u ↦ C.group u = j := rfl

/-- Membership characterization for `Coarsening.groupFiber`. -/
@[simp]
theorem Coarsening.mem_groupFiber_iff {U : Type u} {G : UnitGraph U} (C : Coarsening G)
    (j : Fin C.numGroups) (u : U) :
    u ∈ C.groupFiber j ↔ u ∈ G.vertices ∧ C.group u = j := by
  rw [C.groupFiber_def, Finset.mem_filter]

/-- Every unit `u ∈ G.vertices` belongs to its own group fiber `C.groupFiber (C.group u)`. -/
theorem Coarsening.mem_groupFiber_self {U : Type u} {G : UnitGraph U} (C : Coarsening G)
    {u : U} (hu : u ∈ G.vertices) :
    u ∈ C.groupFiber (C.group u) :=
  (C.mem_groupFiber_iff (C.group u) u).2 ⟨hu, rfl⟩

/-- Distinct group fibers of a coarsening are disjoint. -/
theorem Coarsening.groupFiber_disjoint {U : Type u} {G : UnitGraph U} (C : Coarsening G)
    {j₁ j₂ : Fin C.numGroups} (hne : j₁ ≠ j₂) :
    Disjoint (C.groupFiber j₁) (C.groupFiber j₂) :=
  Finset.disjoint_left.2 fun u h₁ h₂ ↦
    hne (((C.mem_groupFiber_iff j₁ u).1 h₁).2.symm.trans ((C.mem_groupFiber_iff j₂ u).1 h₂).2)

/-- Group fibers partition the vertex set `G.vertices`. -/
theorem Coarsening.biUnion_groupFiber {U : Type u} [DecidableEq U] {G : UnitGraph U}
    (C : Coarsening G) :
    Finset.univ.biUnion C.groupFiber = G.vertices := by
  ext u
  rw [Finset.mem_biUnion]
  exact ⟨fun ⟨j, _, hu⟩ ↦ ((C.mem_groupFiber_iff j u).1 hu).1,
    fun hu ↦ ⟨C.group u, Finset.mem_univ _, C.mem_groupFiber_self hu⟩⟩

/-- Every group fiber of a coarsening is nonempty. -/
theorem Coarsening.groupFiber_nonempty {U : Type u} {G : UnitGraph U} (C : Coarsening G)
    (j : Fin C.numGroups) : (C.groupFiber j).Nonempty := by
  obtain ⟨u, hu, hju⟩ := C.group_surj j
  exact ⟨u, (C.mem_groupFiber_iff j u).2 ⟨hu, hju⟩⟩

/-- The coarsened vertex set $U' = \{\rho(G_j) : j \in [m]\}$. -/
@[expose] def Coarsening.coarsenedVertices {U : Type u} [DecidableEq U] {G : UnitGraph U}
    (C : Coarsening G) : Finset U :=
  Finset.univ.image fun j : Fin C.numGroups ↦ C.rep (C.groupFiber j)

/-- Definitional unfolding of `Coarsening.coarsenedVertices`. -/
lemma Coarsening.coarsenedVertices_def {U : Type u} [DecidableEq U] {G : UnitGraph U}
    (C : Coarsening G) :
    C.coarsenedVertices =
      Finset.univ.image fun j : Fin C.numGroups ↦ C.rep (C.groupFiber j) := rfl

/-- Membership characterization for `Coarsening.coarsenedVertices`. -/
@[simp]
theorem Coarsening.mem_coarsenedVertices_iff {U : Type u} [DecidableEq U] {G : UnitGraph U}
    (C : Coarsening G) (v : U) :
    v ∈ C.coarsenedVertices ↔ ∃ j : Fin C.numGroups, C.rep (C.groupFiber j) = v := by
  simp [C.coarsenedVertices_def]

/-- The coarsened vertex set has cardinality equal to `C.numGroups`. -/
@[simp]
theorem Coarsening.card_coarsenedVertices {U : Type u} [DecidableEq U] {G : UnitGraph U}
    (C : Coarsening G) : C.coarsenedVertices.card = C.numGroups := by
  rw [coarsenedVertices_def, Finset.card_image_of_injOn]
  · simp
  · intro j₁ _ j₂ _ h
    exact C.rep_inj j₁ j₂ h

/-- Coarsening strictly reduces the vertex count: $|U'| < |U|$. -/
theorem Coarsening.card_coarsenedVertices_lt {U : Type u} [DecidableEq U] {G : UnitGraph U}
    (C : Coarsening G) : C.coarsenedVertices.card < G.vertices.card := by
  rw [C.card_coarsenedVertices]
  exact C.strict_coarsening

/-- Induced directed edges between group representatives in $U'$. -/
@[expose] noncomputable def Coarsening.coarsenedEdges {U : Type u} [DecidableEq U]
    {G : UnitGraph U} (C : Coarsening G) : Finset (U × U) := by
  classical
  exact ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin C.numGroups × Fin C.numGroups ↦
    ∃ u ∈ C.groupFiber p.1, ∃ v ∈ C.groupFiber p.2, (u, v) ∈ G.edges).image
    fun p ↦ (C.rep (C.groupFiber p.1), C.rep (C.groupFiber p.2))

/-- Membership characterization for `Coarsening.coarsenedEdges`. -/
@[simp]
theorem Coarsening.mem_coarsenedEdges_iff {U : Type u} [DecidableEq U] {G : UnitGraph U}
    (C : Coarsening G) (e : U × U) :
    e ∈ C.coarsenedEdges ↔
      ∃ j₁ j₂ : Fin C.numGroups,
        (∃ u ∈ C.groupFiber j₁, ∃ v ∈ C.groupFiber j₂, (u, v) ∈ G.edges) ∧
          e = (C.rep (C.groupFiber j₁), C.rep (C.groupFiber j₂)) := by
  classical
  rw [Coarsening.coarsenedEdges, Finset.mem_image]
  constructor
  · rintro ⟨⟨j₁, j₂⟩, hp, rfl⟩
    rw [Finset.mem_filter] at hp
    exact ⟨j₁, j₂, hp.2, rfl⟩
  · rintro ⟨j₁, j₂, hedge, rfl⟩
    exact ⟨(j₁, j₂), Finset.mem_filter.2 ⟨Finset.mem_product.2
      ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hedge⟩, rfl⟩

/-- Application of a coarsening operator $C = (\pi, \rho)$ to $G$, yielding $C(G) = (U', E')$. -/
@[expose] noncomputable def Coarsening.apply {U : Type u} [DecidableEq U] {G : UnitGraph U}
    (C : Coarsening G) : UnitGraph U where
  vertices := C.coarsenedVertices
  edges := C.coarsenedEdges
  edges_subset := by
    intro e he
    rw [Coarsening.coarsenedEdges, Finset.mem_image] at he
    obtain ⟨p, _, rfl⟩ := he
    exact Finset.mem_product.2
      ⟨(C.mem_coarsenedVertices_iff _).2 ⟨p.1, rfl⟩,
       (C.mem_coarsenedVertices_iff _).2 ⟨p.2, rfl⟩⟩

/-- The edge set of $C(G)$ is `C.coarsenedEdges`. -/
@[simp]
theorem Coarsening.apply_edges {U : Type u} [DecidableEq U] {G : UnitGraph U}
    (C : Coarsening G) : C.apply.edges = C.coarsenedEdges := rfl

/-- The vertex set of $C(G)$ is `C.coarsenedVertices`. -/
@[simp]
theorem Coarsening.apply_vertices {U : Type u} [DecidableEq U] {G : UnitGraph U}
    (C : Coarsening G) : C.apply.vertices = C.coarsenedVertices := rfl

/-- A multi-level memory hierarchy $\mathcal{H} = (G_0, C_1, \ldots, C_L)$ with base unit graph
$G_0$, coarsening operators $C_1, \ldots, C_L$, and derived graphs $G_\ell = C_\ell(G_{\ell-1})$
for $\ell = 1, \ldots, L$. -/
structure MemoryHierarchy (U : Type u) [DecidableEq U] (L : ℕ) where
  /-- Graphs $G_0, G_1, \ldots, G_L$ at each resolution level. -/
  layers : Fin (L + 1) → UnitGraph U
  /-- Coarsening operator $C_{\ell+1}$ mapping $G_\ell$ to $G_{\ell+1}$. -/
  coarsenings : ∀ ℓ : Fin L, Coarsening (layers ℓ.castSucc)
  /-- Each higher layer is the image of the preceding layer under its coarsening operator. -/
  layer_succ : ∀ ℓ : Fin L, layers ℓ.succ = (coarsenings ℓ).apply

/-- The node set $V_\ell$ of $G_\ell$ at level $\ell \in \mathrm{Fin}(L + 1)$. -/
@[expose] def MemoryHierarchy.layerVertices {U : Type u} [DecidableEq U] {L : ℕ}
    (H : MemoryHierarchy U L) (ℓ : Fin (L + 1)) : Finset U :=
  (H.layers ℓ).vertices

/-- Definitional unfolding of `MemoryHierarchy.layerVertices`. -/
lemma MemoryHierarchy.layerVertices_def {U : Type u} [DecidableEq U] {L : ℕ}
    (H : MemoryHierarchy U L) (ℓ : Fin (L + 1)) :
    H.layerVertices ℓ = (H.layers ℓ).vertices := rfl

/-- Layer cardinalities strictly decrease at each coarsening step: $|V_{\ell+1}| < |V_\ell|$. -/
theorem MemoryHierarchy.card_layerVertices_succ_lt {U : Type u} [DecidableEq U] {L : ℕ}
    (H : MemoryHierarchy U L) (ℓ : Fin L) :
    (H.layerVertices ℓ.succ).card < (H.layerVertices ℓ.castSucc).card := by
  rw [layerVertices_def, layerVertices_def, H.layer_succ ℓ, Coarsening.apply_vertices]
  exact (H.coarsenings ℓ).card_coarsenedVertices_lt

/-- Layer cardinalities are strictly antitone across levels $0, \ldots, L$. -/
theorem MemoryHierarchy.card_layerVertices_strictAnti {U : Type u} [DecidableEq U] {L : ℕ}
    (H : MemoryHierarchy U L) :
    StrictAnti fun ℓ : Fin (L + 1) ↦ (H.layerVertices ℓ).card := by
  refine Fin.strictAnti_iff_succ_lt.mpr fun ℓ ↦ ?_
  simpa using H.card_layerVertices_succ_lt ℓ

/-- The children in $V_\ell$ assigned to a parent representative $v \in V_{\ell+1}$ under
coarsening $C_{\ell+1}$. -/
@[expose] def MemoryHierarchy.children {U : Type u} [DecidableEq U] {L : ℕ}
    (H : MemoryHierarchy U L) (ℓ : Fin L) (v : U) : Finset U :=
  let C := H.coarsenings ℓ
  (H.layerVertices ℓ.castSucc).filter fun u ↦ C.rep (C.groupFiber (C.group u)) = v

/-- Definitional unfolding of `MemoryHierarchy.children`. -/
lemma MemoryHierarchy.children_def {U : Type u} [DecidableEq U] {L : ℕ}
    (H : MemoryHierarchy U L) (ℓ : Fin L) (v : U) :
    H.children ℓ v =
      (H.layerVertices ℓ.castSucc).filter fun u ↦
        (H.coarsenings ℓ).rep ((H.coarsenings ℓ).groupFiber ((H.coarsenings ℓ).group u)) = v :=
  rfl

/-- Every child of a node at level $\ell + 1$ belongs to $V_\ell$. -/
theorem MemoryHierarchy.children_subset {U : Type u} [DecidableEq U] {L : ℕ}
    (H : MemoryHierarchy U L) (ℓ : Fin L) (v : U) :
    H.children ℓ v ⊆ H.layerVertices ℓ.castSucc := by
  rw [H.children_def]
  exact Finset.filter_subset _ _

/-- Children of a group representative `C.rep (C.groupFiber j)` coincide with `C.groupFiber j`. -/
theorem MemoryHierarchy.mem_children_rep_iff {U : Type u} [DecidableEq U] {L : ℕ}
    (H : MemoryHierarchy U L) (ℓ : Fin L) (j : Fin (H.coarsenings ℓ).numGroups) (u : U) :
    u ∈ H.children ℓ ((H.coarsenings ℓ).rep ((H.coarsenings ℓ).groupFiber j)) ↔
      u ∈ (H.coarsenings ℓ).groupFiber j := by
  rw [children_def, layerVertices_def, Finset.mem_filter, (H.coarsenings ℓ).mem_groupFiber_iff]
  refine ⟨fun ⟨hu, hrep⟩ ↦ ⟨hu, (H.coarsenings ℓ).rep_inj ((H.coarsenings ℓ).group u) j hrep⟩,
    fun ⟨hu, hju⟩ ↦ ⟨hu, ?_⟩⟩
  rw [hju]

/-- Every vertex at level `ℓ + 1` has at least one child at level `ℓ`. -/
theorem MemoryHierarchy.children_nonempty {U : Type u} [DecidableEq U] {L : ℕ}
    (H : MemoryHierarchy U L) (ℓ : Fin L) {v : U} (hv : v ∈ H.layerVertices ℓ.succ) :
    (H.children ℓ v).Nonempty := by
  rw [layerVertices_def, H.layer_succ ℓ, Coarsening.apply_vertices,
    Coarsening.mem_coarsenedVertices_iff] at hv
  obtain ⟨j, rfl⟩ := hv
  obtain ⟨u, hu⟩ := (H.coarsenings ℓ).groupFiber_nonempty j
  exact ⟨u, (H.mem_children_rep_iff ℓ j u).2 hu⟩

/-- Distinct vertices at level `ℓ + 1` have disjoint child sets at level `ℓ`. -/
theorem MemoryHierarchy.children_disjoint {U : Type u} [DecidableEq U] {L : ℕ}
    (H : MemoryHierarchy U L) (ℓ : Fin L) {v₁ v₂ : U} (hne : v₁ ≠ v₂) :
    Disjoint (H.children ℓ v₁) (H.children ℓ v₂) := by
  refine Finset.disjoint_left.2 fun u h₁ h₂ ↦ ?_
  rw [H.children_def, Finset.mem_filter] at h₁ h₂
  exact hne (h₁.2.symm.trans h₂.2)

/-- The children of all vertices in $V_{\ell+1}$ partition $V_\ell$. -/
theorem MemoryHierarchy.biUnion_children {U : Type u} [DecidableEq U] {L : ℕ}
    (H : MemoryHierarchy U L) (ℓ : Fin L) :
    (H.layerVertices ℓ.succ).biUnion (H.children ℓ) = H.layerVertices ℓ.castSucc := by
  ext u
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨v, _, huv⟩
    exact H.children_subset ℓ v huv
  · intro hu
    set C := H.coarsenings ℓ
    refine ⟨C.rep (C.groupFiber (C.group u)), ?_, ?_⟩
    · rw [layerVertices_def, H.layer_succ ℓ, Coarsening.apply_vertices,
        Coarsening.mem_coarsenedVertices_iff]
      exact ⟨C.group u, rfl⟩
    · rw [H.mem_children_rep_iff]
      exact C.mem_groupFiber_self (by simpa [layerVertices_def] using hu)

/-- The set of base atoms in $V_0$ spanned by a node $v \in V_\ell$ via recursive expansion. -/
@[expose] def MemoryHierarchy.leafAtoms {U : Type u} [DecidableEq U] {L : ℕ}
    (H : MemoryHierarchy U L) : (ℓ : ℕ) → ℓ ≤ L → U → Finset U
  | 0, _, v => if v ∈ H.layerVertices 0 then {v} else ∅
  | ℓ + 1, hℓ, v =>
      (H.children ⟨ℓ, hℓ⟩ v).biUnion (H.leafAtoms ℓ (Nat.le_of_succ_le hℓ))

/-- Evaluation of `MemoryHierarchy.leafAtoms` at level `0`. -/
@[simp]
theorem MemoryHierarchy.leafAtoms_zero {U : Type u} [DecidableEq U] {L : ℕ}
    (H : MemoryHierarchy U L) (h0 : 0 ≤ L) (v : U) :
    H.leafAtoms 0 h0 v = if v ∈ H.layerVertices 0 then {v} else ∅ := rfl

/-- Evaluation of `MemoryHierarchy.leafAtoms` at successor level `ℓ + 1`. -/
@[simp]
theorem MemoryHierarchy.leafAtoms_succ {U : Type u} [DecidableEq U] {L : ℕ}
    (H : MemoryHierarchy U L) (ℓ : ℕ) (hℓ : ℓ + 1 ≤ L) (v : U) :
    H.leafAtoms (ℓ + 1) hℓ v =
      (H.children ⟨ℓ, hℓ⟩ v).biUnion (H.leafAtoms ℓ (Nat.le_of_succ_le hℓ)) := rfl

/-- Recursive expansion of any node at any level yields a subset of base atoms $V_0$. -/
theorem MemoryHierarchy.leafAtoms_subset_base {U : Type u} [DecidableEq U] {L : ℕ}
    (H : MemoryHierarchy U L) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ L) (v : U), H.leafAtoms ℓ hℓ v ⊆ H.layerVertices 0
  | 0, h0, v => by
      rw [H.leafAtoms_zero h0 v]
      split_ifs with hv
      · exact Finset.singleton_subset_iff.2 hv
      · exact Finset.empty_subset _
  | ℓ + 1, hℓ, v => by
      rw [H.leafAtoms_succ ℓ hℓ v]
      intro u hu
      rw [Finset.mem_biUnion] at hu
      obtain ⟨w, _, huw⟩ := hu
      exact H.leafAtoms_subset_base ℓ (Nat.le_of_succ_le hℓ) w huw

/-- Every vertex in layer `ℓ` spans a nonempty set of base atoms in $V_0$. -/
theorem MemoryHierarchy.leafAtoms_nonempty {U : Type u} [DecidableEq U] {L : ℕ}
    (H : MemoryHierarchy U L) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ L) {v : U}, v ∈ H.layerVertices ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ →
      (H.leafAtoms ℓ hℓ v).Nonempty
  | 0, h0, v, hv => by
      have h0_eq : (⟨0, Nat.lt_succ_of_le h0⟩ : Fin (L + 1)) = 0 := rfl
      rw [h0_eq] at hv
      rw [H.leafAtoms_zero h0 v, ite_eq_left hv]
      exact Finset.singleton_nonempty v
  | ℓ + 1, hℓ, v, hv => by
      rw [H.leafAtoms_succ ℓ hℓ v]
      have hs_eq : (⟨ℓ + 1, Nat.lt_succ_of_le hℓ⟩ : Fin (L + 1)) = (⟨ℓ, hℓ⟩ : Fin L).succ := rfl
      rw [hs_eq] at hv
      obtain ⟨w, hw⟩ := H.children_nonempty ⟨ℓ, hℓ⟩ hv
      have hc_eq : (⟨ℓ, hℓ⟩ : Fin L).castSucc =
          ⟨ℓ, Nat.lt_succ_of_le (Nat.le_of_succ_le hℓ)⟩ := rfl
      have hw_mem : w ∈ H.layerVertices ⟨ℓ, Nat.lt_succ_of_le (Nat.le_of_succ_le hℓ)⟩ := by
        rw [← hc_eq]
        exact H.children_subset ⟨ℓ, hℓ⟩ v hw
      obtain ⟨a, ha⟩ := H.leafAtoms_nonempty ℓ (Nat.le_of_succ_le hℓ) hw_mem
      exact ⟨a, Finset.mem_biUnion.2 ⟨w, hw, ha⟩⟩

/-- Base-atom leaf sets of distinct nodes at the same level `ℓ` are disjoint. -/
theorem MemoryHierarchy.leafAtoms_disjoint {U : Type u} [DecidableEq U] {L : ℕ}
    (H : MemoryHierarchy U L) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ L) {v₁ v₂ : U}, v₁ ≠ v₂ →
      Disjoint (H.leafAtoms ℓ hℓ v₁) (H.leafAtoms ℓ hℓ v₂)
  | 0, h0, v₁, v₂, hne => by
      rw [H.leafAtoms_zero h0 v₁, H.leafAtoms_zero h0 v₂]
      split_ifs with h₁ h₂
      · exact Finset.disjoint_singleton.2 hne
      · exact Finset.disjoint_empty_right _
      · exact Finset.disjoint_empty_left _
      · exact Finset.disjoint_empty_left _
  | ℓ + 1, hℓ, v₁, v₂, hne => by
      rw [H.leafAtoms_succ ℓ hℓ v₁, H.leafAtoms_succ ℓ hℓ v₂, Finset.disjoint_biUnion_left]
      intro w₁ hw₁
      rw [Finset.disjoint_biUnion_right]
      intro w₂ hw₂
      have hw_ne : w₁ ≠ w₂ := fun hweq ↦ by
        subst hweq
        exact (Finset.disjoint_left.1 (H.children_disjoint ⟨ℓ, hℓ⟩ hne) hw₁ hw₂)
      exact H.leafAtoms_disjoint ℓ (Nat.le_of_succ_le hℓ) hw_ne

/-- Base-atom leaf sets of all vertices at level `ℓ` cover the entire base layer $V_0$. -/
theorem MemoryHierarchy.biUnion_leafAtoms {U : Type u} [DecidableEq U] {L : ℕ}
    (H : MemoryHierarchy U L) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ L),
      (H.layerVertices ⟨ℓ, Nat.lt_succ_of_le hℓ⟩).biUnion (H.leafAtoms ℓ hℓ) =
        H.layerVertices 0
  | 0, h0 => by
      have h0_eq : (⟨0, Nat.lt_succ_of_le h0⟩ : Fin (L + 1)) = 0 := rfl
      rw [h0_eq]
      ext u
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨v, hv, huv⟩
        rw [H.leafAtoms_zero h0 v, ite_eq_left hv, Finset.mem_singleton] at huv
        rwa [huv]
      · intro hu
        refine ⟨u, hu, ?_⟩
        rw [H.leafAtoms_zero h0 u, ite_eq_left hu, Finset.mem_singleton]
  | ℓ + 1, hℓ => by
      ext u
      rw [Finset.mem_biUnion]
      constructor
      · rintro ⟨v, _, huv⟩
        exact H.leafAtoms_subset_base (ℓ + 1) hℓ v huv
      · intro hu
        have hih := H.biUnion_leafAtoms ℓ (Nat.le_of_succ_le hℓ)
        have hu' : u ∈ (H.layerVertices ⟨ℓ, Nat.lt_succ_of_le (Nat.le_of_succ_le hℓ)⟩).biUnion
            (H.leafAtoms ℓ (Nat.le_of_succ_le hℓ)) := by
          rwa [hih]
        rw [Finset.mem_biUnion] at hu'
        obtain ⟨w, hw, huw⟩ := hu'
        have hc_eq : (⟨ℓ, hℓ⟩ : Fin L).castSucc =
            ⟨ℓ, Nat.lt_succ_of_le (Nat.le_of_succ_le hℓ)⟩ := rfl
        have hs_eq : (⟨ℓ + 1, Nat.lt_succ_of_le hℓ⟩ : Fin (L + 1)) = (⟨ℓ, hℓ⟩ : Fin L).succ := rfl
        have hw' : w ∈ (H.layerVertices (⟨ℓ, hℓ⟩ : Fin L).succ).biUnion
            (H.children ⟨ℓ, hℓ⟩) := by
          rw [H.biUnion_children ⟨ℓ, hℓ⟩, hc_eq]
          exact hw
        rw [Finset.mem_biUnion] at hw'
        obtain ⟨v, hv, hwv⟩ := hw'
        refine ⟨v, hs_eq.symm ▸ hv, ?_⟩
        rw [H.leafAtoms_succ ℓ hℓ v, Finset.mem_biUnion]
        exact ⟨w, hwv, huw⟩

end CoreDefinitions

section AffinityAndCoherence

universe u

/-- A pairwise affinity $W : U \times U \to \mathbb{R}_{\ge 0}$ on a unit graph $G = (U, E)$,
assumed symmetric and nonnegative. -/
@[ext]
structure Affinity {U : Type u} (G : UnitGraph U) where
  /-- Pairwise affinity score $W(u, v)$. -/
  weight : U → U → ℝ
  /-- Symmetry $W(u, v) = W(v, u)$. -/
  symm : ∀ u v : U, weight u v = weight v u
  /-- Nonnegativity $W(u, v) \ge 0$. -/
  nonneg : ∀ u v : U, 0 ≤ weight u v

/-- Within-group pairs $\{(u, v) \in V \times V \mid \pi(u) = \pi(v)\}$. -/
@[expose] def withinPairs {U : Type u} {m : ℕ} (V : Finset U) (π : U → Fin m) : Finset (U × U) :=
  (V ×ˢ V).filter fun p ↦ π p.1 = π p.2

/-- Between-group pairs $\{(u, v) \in V \times V \mid \pi(u) \neq \pi(v)\}$. -/
@[expose] def betweenPairs {U : Type u} {m : ℕ} (V : Finset U) (π : U → Fin m) :
    Finset (U × U) :=
  (V ×ˢ V).filter fun p ↦ π p.1 ≠ π p.2

/-- Definitional unfolding of `withinPairs`. -/
lemma withinPairs_def {U : Type u} {m : ℕ} (V : Finset U) (π : U → Fin m) :
    withinPairs V π = (V ×ˢ V).filter fun p ↦ π p.1 = π p.2 := rfl

/-- Definitional unfolding of `betweenPairs`. -/
lemma betweenPairs_def {U : Type u} {m : ℕ} (V : Finset U) (π : U → Fin m) :
    betweenPairs V π = (V ×ˢ V).filter fun p ↦ π p.1 ≠ π p.2 := rfl

/-- Average within-group affinity $\mathbb{E}_{u,v : \pi(u)=\pi(v)}[W(u, v)]$. -/
@[expose] noncomputable def withinAffinityMean {U : Type u} {m : ℕ} {G : UnitGraph U}
    (V : Finset U) (π : U → Fin m) (W : Affinity G) : ℝ :=
  (∑ p ∈ withinPairs V π, W.weight p.1 p.2) / ((withinPairs V π).card : ℝ)

/-- Definitional unfolding of `withinAffinityMean`. -/
lemma withinAffinityMean_def {U : Type u} {m : ℕ} {G : UnitGraph U}
    (V : Finset U) (π : U → Fin m) (W : Affinity G) :
    withinAffinityMean V π W =
      (∑ p ∈ withinPairs V π, W.weight p.1 p.2) / ((withinPairs V π).card : ℝ) := rfl

/-- Average between-group affinity $\mathbb{E}_{u,v : \pi(u)\neq\pi(v)}[W(u, v)]$. -/
@[expose] noncomputable def betweenAffinityMean {U : Type u} {m : ℕ} {G : UnitGraph U}
    (V : Finset U) (π : U → Fin m) (W : Affinity G) : ℝ :=
  (∑ p ∈ betweenPairs V π, W.weight p.1 p.2) / ((betweenPairs V π).card : ℝ)

/-- Definitional unfolding of `betweenAffinityMean`. -/
lemma betweenAffinityMean_def {U : Type u} {m : ℕ} {G : UnitGraph U}
    (V : Finset U) (π : U → Fin m) (W : Affinity G) :
    betweenAffinityMean V π W =
      (∑ p ∈ betweenPairs V π, W.weight p.1 p.2) / ((betweenPairs V π).card : ℝ) := rfl

/-- The coherence gap
$\gamma = \mathbb{E}[W_{\mathrm{within}}] - \mathbb{E}[W_{\mathrm{between}}]$. -/
@[expose] noncomputable def coherenceGap {U : Type u} {m : ℕ} {G : UnitGraph U}
    (V : Finset U) (π : U → Fin m) (W : Affinity G) : ℝ :=
  withinAffinityMean V π W - betweenAffinityMean V π W

/-- Definitional unfolding of `coherenceGap`. -/
lemma coherenceGap_def {U : Type u} {m : ℕ} {G : UnitGraph U}
    (V : Finset U) (π : U → Fin m) (W : Affinity G) :
    coherenceGap V π W = withinAffinityMean V π W - betweenAffinityMean V π W := rfl

/-- A partition $\pi : U \to [m]$ is $W$-coherent on $V$ when both within-group and
between-group pair sets are nonempty and within-group affinity exceeds between-group affinity. -/
@[expose] def IsWCoherent {U : Type u} {m : ℕ} {G : UnitGraph U}
    (V : Finset U) (π : U → Fin m) (W : Affinity G) : Prop :=
  (withinPairs V π).Nonempty ∧ (betweenPairs V π).Nonempty ∧ 0 < coherenceGap V π W

/-- Definitional unfolding of `IsWCoherent`. -/
lemma isWCoherent_def {U : Type u} {m : ℕ} {G : UnitGraph U}
    (V : Finset U) (π : U → Fin m) (W : Affinity G) :
    IsWCoherent V π W ↔
      (withinPairs V π).Nonempty ∧ (betweenPairs V π).Nonempty ∧ 0 < coherenceGap V π W := by
  rw [show IsWCoherent V π W ↔
      (withinPairs V π).Nonempty ∧ (betweenPairs V π).Nonempty ∧ 0 < coherenceGap V π W
    from Iff.rfl]

/-- Characterization of `IsWCoherent` as strict inequality between within-group and
between-group mean affinities. -/
theorem isWCoherent_iff {U : Type u} {m : ℕ} {G : UnitGraph U}
    (V : Finset U) (π : U → Fin m) (W : Affinity G) :
    IsWCoherent V π W ↔
      (withinPairs V π).Nonempty ∧ (betweenPairs V π).Nonempty ∧
        betweenAffinityMean V π W < withinAffinityMean V π W := by
  simp [IsWCoherent, coherenceGap_def V π W, sub_pos]

/-- Whenever `V` is nonempty, `withinPairs V π` is nonempty (via diagonal pairs `(u, u)`). -/
theorem withinPairs_nonempty_of_nonempty {U : Type u} {m : ℕ} {V : Finset U}
    (hV : V.Nonempty) (π : U → Fin m) : (withinPairs V π).Nonempty := by
  obtain ⟨u, hu⟩ := hV
  exact ⟨(u, u), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, hu⟩, rfl⟩⟩

/-- Whenever `2 ≤ m` and `π` maps `V` surjectively onto `Fin m`, `betweenPairs V π` is nonempty. -/
theorem betweenPairs_nonempty_of_surj {U : Type u} {m : ℕ} (hm : 2 ≤ m)
    {V : Finset U} (π : U → Fin m) (hsurj : ∀ j : Fin m, ∃ u ∈ V, π u = j) :
    (betweenPairs V π).Nonempty := by
  obtain ⟨u, hu, hju⟩ := hsurj ⟨0, by omega⟩
  obtain ⟨v, hv, hjv⟩ := hsurj ⟨1, by omega⟩
  refine ⟨(u, v), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hu, hv⟩, ?_⟩⟩
  rw [hju, hjv]
  simp [Fin.ext_iff]

/-- Any surjective partition $\pi : V \twoheadrightarrow [m]$ into $m \ge 2$ groups whose
within-group mean affinity exceeds its between-group mean affinity is $W$-coherent (all
nonemptiness guards are discharged automatically). -/
theorem isWCoherent_of_surj {U : Type u} {m : ℕ} {G : UnitGraph U} (hm : 2 ≤ m)
    {V : Finset U} (π : U → Fin m) (W : Affinity G)
    (hsurj : ∀ j : Fin m, ∃ u ∈ V, π u = j)
    (hlt : betweenAffinityMean V π W < withinAffinityMean V π W) :
    IsWCoherent V π W := by
  obtain ⟨u, hu, _⟩ := hsurj ⟨0, by omega⟩
  exact (isWCoherent_iff V π W).2
    ⟨withinPairs_nonempty_of_nonempty ⟨u, hu⟩ π,
      betweenPairs_nonempty_of_surj hm π hsurj, hlt⟩

end AffinityAndCoherence

section TaskAndAgentHierarchies

universe u v

/-- Vertex $t$ is an ancestor of $t'$ in a task dependency DAG $\mathcal{G}_{\mathrm{task}}$
when $t'$ is reachable from $t$ along directed dependency edges. -/
@[expose] def IsAncestor {V : Type u} (G : Digraph V) (t t' : V) : Prop :=
  Relation.ReflTransGen G.Adj t t'

/-- Definitional unfolding of `IsAncestor`. -/
lemma isAncestor_def {V : Type u} (G : Digraph V) (t t' : V) :
    IsAncestor G t t' ↔ Relation.ReflTransGen G.Adj t t' := Iff.rfl

/-- Every vertex is an ancestor of itself. -/
@[simp]
theorem isAncestor_refl {V : Type u} (G : Digraph V) (t : V) :
    IsAncestor G t t :=
  Relation.ReflTransGen.refl

/-- Every direct edge `G.Adj t t'` makes `t` an ancestor of `t'`. -/
theorem isAncestor_single {V : Type u} (G : Digraph V) {t t' : V} (hadj : G.Adj t t') :
    IsAncestor G t t' :=
  Relation.ReflTransGen.single hadj

/-- Transitivity of `IsAncestor`. -/
theorem isAncestor_trans {V : Type u} (G : Digraph V) {t₁ t₂ t₃ : V}
    (h12 : IsAncestor G t₁ t₂) (h23 : IsAncestor G t₂ t₃) :
    IsAncestor G t₁ t₃ :=
  Relation.ReflTransGen.trans h12 h23

/-- A routing map $R : V_{\mathrm{task}} \to A$ into capability-ordered agent tiers $(A, \le_A)$
is monotone when any ancestor task $t$ of $t'$ is assigned a tier $R(t) \ge_A R(t')$. -/
@[expose] def IsMonotoneRouting {V : Type u} {A : Type v} [Preorder A]
    (G : Digraph V) (R : V → A) : Prop :=
  ∀ ⦃t t' : V⦄, IsAncestor G t t' → R t' ≤ R t

/-- Definitional unfolding of `IsMonotoneRouting`. -/
lemma isMonotoneRouting_def {V : Type u} {A : Type v} [Preorder A]
    (G : Digraph V) (R : V → A) :
    IsMonotoneRouting G R ↔ ∀ ⦃t t' : V⦄, IsAncestor G t t' → R t' ≤ R t := Iff.rfl

end TaskAndAgentHierarchies

end Papers.arxiv_2603_21564
