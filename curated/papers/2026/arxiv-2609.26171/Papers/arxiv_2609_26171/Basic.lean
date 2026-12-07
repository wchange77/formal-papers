module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Bingham, "When Concealed Links
   Cannot Be Recovered: A Structural Identifiability Bound and Evaluation Pitfalls in Offshore
   Leak Networks", arXiv:2609.26171 (v1), https://arxiv.org/abs/2609.26171v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Typed Observed Graphs, Stabilizer Orbits, and Structural Recovery Rules

Foundational structures and symmetry definitions for the structural identifiability framework
of Bingham (arXiv:2609.26171v1).

## Main declarations
- `TypedGraph`: a simple graph equipped with a vertex type map $\tau : V \to \mathcal{T}$,
  together with `TypedGraph.withoutTarget` removing concealed target edges $R$ and
  `TypedGraph.coarsenType` coarsening a refined attribute/type assignment.
- `TypedIso` and `TypedAut`: type- and adjacency-preserving graph isomorphisms and the typed
  automorphism group $\mathrm{Aut}(G, \tau)$ acting on vertices.
- `entityStab` and `indistClass`: the target-entity stabilizer subgroup
  $\mathrm{Stab}(e) = \{\pi \in \mathrm{Aut}(G, \tau) : \pi(e) = e\}$ and the structural
  indistinguishability class $C = \mathrm{Stab}(e) \cdot o$, with orbit-shrinking under type
  refinement.
- `IsStructuralRule` and `IsAutInvariant`: isomorphism-invariant and automorphism-invariant
  link-prediction scoring rules.
- `IsIsolated`, `footprintDeg`, `isolatedClass`, and `ReachableWithin`: degree-$0$ vertices in
  the observed graph, equivalence with zero footprint degree, bounded-length path reachability,
  and separation between isolation and graph disconnection.

## Source correspondence
- `main.tex`, Section 2.1 (`Preliminaries`, lines 146–155): typed graph $G = (V, E, \tau)$ and
  link-prediction scores $s(u, v; G)$.
- `main.tex`, Section 3.4 (`Recovery rules and channels`, lines 259–266): target-edge removal
  $R \cap E = \emptyset$ and structural (isomorphism-invariant) recovery rules.
- `main.tex`, Section 4.1 (`Setup`, lines 271–286): footprint degree $d_{\mathrm{obs}}(v)$,
  isolated officers vs. disconnected pairs, $\mathrm{Aut}(G)$, $\mathrm{Stab}(e)$, and
  $H \cdot o$.
- `main.tex`, Section 4.2 & Section 10 (`Attributes and positional encodings`, lines 324–330,
  775–778): schema/attribute type refinement shrinking $\mathrm{Aut}(G)$ and orbits.
- `main.tex`, Section 6.2 (`Per-leak replication and a natural experiment`, lines 447–448):
  observed path reachability within radius $L$.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_26171

universe u u₁ u₂ v v'

/-- A simple graph $G = (V, E, \tau)$ whose vertices carry types in $\mathcal{T}$. -/
@[ext]
structure TypedGraph (V : Type u) (T : Type v) where
  /-- The underlying simple graph of observed edges. -/
  graph : SimpleGraph V
  /-- The vertex type assignment $\tau : V \to \mathcal{T}$. -/
  nodeType : V → T

namespace TypedGraph

/-- Removing a concealed target edge relation $R$ from a full typed graph produces the observed
typed graph $G_{\mathrm{obs}} = (V, E_{\mathrm{full}} \setminus R, \tau)$. -/
@[expose] def withoutTarget {V : Type u} {T : Type v}
    (Gfull : TypedGraph V T) (R : SimpleGraph V) : TypedGraph V T where
  graph := Gfull.graph \ R
  nodeType := Gfull.nodeType

@[simp]
theorem withoutTarget_graph {V : Type u} {T : Type v} (Gfull : TypedGraph V T)
    (R : SimpleGraph V) : (Gfull.withoutTarget R).graph = Gfull.graph \ R :=
  rfl

@[simp]
theorem withoutTarget_nodeType {V : Type u} {T : Type v} (Gfull : TypedGraph V T)
    (R : SimpleGraph V) : (Gfull.withoutTarget R).nodeType = Gfull.nodeType :=
  rfl

/-- After removing target edges $R$, the observed graph is disjoint from $R$. -/
theorem disjoint_withoutTarget {V : Type u} {T : Type v} (Gfull : TypedGraph V T)
    (R : SimpleGraph V) : Disjoint (Gfull.withoutTarget R).graph R :=
  disjoint_sdiff_self_left (x := R) (y := Gfull.graph)

/-- Coarsening a refined vertex-type assignment $\tau' : V \to \mathcal{T}'$ along a projection
$\pi : \mathcal{T}' \to \mathcal{T}$ forgets fine-grained attributes while preserving edges. -/
@[expose] def coarsenType {V : Type u} {T : Type v} {T' : Type v'}
    (G' : TypedGraph V T') (proj : T' → T) : TypedGraph V T where
  graph := G'.graph
  nodeType w := proj (G'.nodeType w)

@[simp]
theorem coarsenType_graph {V : Type u} {T : Type v} {T' : Type v'}
    (G' : TypedGraph V T') (proj : T' → T) : (G'.coarsenType proj).graph = G'.graph :=
  rfl

@[simp]
theorem coarsenType_nodeType {V : Type u} {T : Type v} {T' : Type v'}
    (G' : TypedGraph V T') (proj : T' → T) (w : V) :
    (G'.coarsenType proj).nodeType w = proj (G'.nodeType w) :=
  rfl

end TypedGraph

/-- A type- and adjacency-preserving isomorphism $\varphi : (G_1, \tau_1) \xrightarrow{\sim}
(G_2, \tau_2)$ between typed simple graphs. -/
@[ext]
structure TypedIso {V₁ : Type u₁} {V₂ : Type u₂} {T : Type v}
    (G₁ : TypedGraph V₁ T) (G₂ : TypedGraph V₂ T) where
  /-- The underlying simple-graph isomorphism. -/
  toIso : G₁.graph ≃g G₂.graph
  /-- Preservation of vertex types under the bijection. -/
  type_eq : ∀ w : V₁, G₂.nodeType (toIso w) = G₁.nodeType w

namespace TypedIso

instance {V₁ : Type u₁} {V₂ : Type u₂} {T : Type v}
    {G₁ : TypedGraph V₁ T} {G₂ : TypedGraph V₂ T} :
    CoeFun (TypedIso G₁ G₂) (fun _ ↦ V₁ → V₂) where
  coe φ w := φ.toIso w

theorem coe_toIso {V₁ : Type u₁} {V₂ : Type u₂} {T : Type v}
    {G₁ : TypedGraph V₁ T} {G₂ : TypedGraph V₂ T}
    (φ : TypedIso G₁ G₂) (w : V₁) : φ.toIso w = φ w :=
  rfl

/-- The identity typed isomorphism on a typed graph. -/
@[expose] def refl {V : Type u} {T : Type v}
    (G : TypedGraph V T) : TypedIso G G where
  toIso := SimpleGraph.Iso.refl
  type_eq _ := rfl

@[simp]
theorem refl_apply {V : Type u} {T : Type v} (G : TypedGraph V T) (w : V) :
    refl G w = w :=
  rfl

/-- The inverse of a typed graph isomorphism. -/
@[expose] def symm {V₁ : Type u₁} {V₂ : Type u₂} {T : Type v}
    {G₁ : TypedGraph V₁ T} {G₂ : TypedGraph V₂ T}
    (φ : TypedIso G₁ G₂) : TypedIso G₂ G₁ where
  toIso := φ.toIso.symm
  type_eq w := by
    have h := φ.type_eq (φ.toIso.symm w)
    simpa using h.symm

@[simp]
theorem symm_apply_apply {V₁ : Type u₁} {V₂ : Type u₂} {T : Type v}
    {G₁ : TypedGraph V₁ T} {G₂ : TypedGraph V₂ T}
    (φ : TypedIso G₁ G₂) (w : V₁) : φ.symm (φ w) = w :=
  φ.toIso.symm_apply_apply w

@[simp]
theorem apply_symm_apply {V₁ : Type u₁} {V₂ : Type u₂} {T : Type v}
    {G₁ : TypedGraph V₁ T} {G₂ : TypedGraph V₂ T}
    (φ : TypedIso G₁ G₂) (w : V₂) : φ (φ.symm w) = w :=
  φ.toIso.apply_symm_apply w

/-- Composition of two typed graph isomorphisms. -/
@[expose] def trans {V₁ : Type u₁} {V₂ : Type u₂} {V₃ : Type*}
    {T : Type v} {G₁ : TypedGraph V₁ T} {G₂ : TypedGraph V₂ T} {G₃ : TypedGraph V₃ T}
    (φ : TypedIso G₁ G₂) (ψ : TypedIso G₂ G₃) : TypedIso G₁ G₃ where
  toIso := φ.toIso.trans ψ.toIso
  type_eq w := by
    change G₃.nodeType (ψ (φ w)) = G₁.nodeType w
    rw [ψ.type_eq, φ.type_eq]

@[simp]
theorem trans_apply {V₁ : Type u₁} {V₂ : Type u₂} {V₃ : Type*} {T : Type v}
    {G₁ : TypedGraph V₁ T} {G₂ : TypedGraph V₂ T} {G₃ : TypedGraph V₃ T}
    (φ : TypedIso G₁ G₂) (ψ : TypedIso G₂ G₃) (w : V₁) :
    (φ.trans ψ) w = ψ (φ w) :=
  rfl

theorem map_adj_iff {V₁ : Type u₁} {V₂ : Type u₂} {T : Type v}
    {G₁ : TypedGraph V₁ T} {G₂ : TypedGraph V₂ T}
    (φ : TypedIso G₁ G₂) {a b : V₁} :
    G₂.graph.Adj (φ a) (φ b) ↔ G₁.graph.Adj a b :=
  φ.toIso.map_adj_iff

theorem bijective {V₁ : Type u₁} {V₂ : Type u₂} {T : Type v}
    {G₁ : TypedGraph V₁ T} {G₂ : TypedGraph V₂ T}
    (φ : TypedIso G₁ G₂) : Function.Bijective φ :=
  φ.toIso.bijective

end TypedIso

/-- The group $\mathrm{Aut}(G, \tau)$ of type- and adjacency-preserving automorphisms of a typed
simple graph. -/
abbrev TypedAut {V : Type u} {T : Type v} (G : TypedGraph V T) :=
  TypedIso G G

namespace TypedAut

instance {V : Type u} {T : Type v} (G : TypedGraph V T) : Group (TypedAut G) where
  one := TypedIso.refl G
  mul φ ψ := TypedIso.trans ψ φ
  inv := TypedIso.symm
  mul_assoc _ _ _ := by
    ext
    rfl
  one_mul _ := by
    ext
    rfl
  mul_one _ := by
    ext
    rfl
  inv_mul_cancel φ := by
    ext w
    exact φ.symm_apply_apply w

@[simp]
theorem one_apply {V : Type u} {T : Type v} {G : TypedGraph V T} (w : V) :
    (1 : TypedAut G) w = w :=
  rfl

@[simp]
theorem mul_apply {V : Type u} {T : Type v} {G : TypedGraph V T}
    (φ ψ : TypedAut G) (w : V) : (φ * ψ) w = φ (ψ w) :=
  rfl

@[simp]
theorem inv_apply {V : Type u} {T : Type v} {G : TypedGraph V T}
    (φ : TypedAut G) (w : V) : (φ⁻¹) w = φ.symm w :=
  rfl

instance {V : Type u} {T : Type v} (G : TypedGraph V T) :
    MulAction (TypedAut G) V where
  smul φ w := φ w
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp]
theorem smul_def {V : Type u} {T : Type v} {G : TypedGraph V T}
    (φ : TypedAut G) (w : V) : (φ • w) = φ w :=
  rfl

/-- Forgetful group monomorphism
$\mathrm{Aut}(G, \tau') \hookrightarrow \mathrm{Aut}(G, \pi \circ \tau')$ induced by coarsening
vertex types. -/
@[expose] def ofCoarsen {V : Type u} {T : Type v} {T' : Type v'}
    (G' : TypedGraph V T') (proj : T' → T) :
    TypedAut G' →* TypedAut (G'.coarsenType proj) where
  toFun φ :=
    { toIso := φ.toIso
      type_eq := fun w ↦ congrArg proj (φ.type_eq w) }
  map_one' := by
    ext
    rfl
  map_mul' _ _ := by
    ext
    rfl

theorem ofCoarsen_injective {V : Type u} {T : Type v} {T' : Type v'}
    (G' : TypedGraph V T') (proj : T' → T) :
    Function.Injective (ofCoarsen G' proj) := by
  intro φ ψ h
  ext w
  exact congrArg (fun χ : TypedAut (G'.coarsenType proj) ↦ χ.toIso w) h

end TypedAut

/-- The stabilizer subgroup $\mathrm{Stab}(e) = \{\pi \in \mathrm{Aut}(G, \tau) : \pi(e) = e\}$
of automorphisms fixing the target entity $e$. -/
@[expose] def entityStab {V : Type u} {T : Type v}
    (G : TypedGraph V T) (e : V) :
    Subgroup (TypedAut G) where
  carrier := {φ : TypedAut G | φ e = e}
  one_mem' := rfl
  mul_mem' {φ ψ} hφ hψ := by
    change φ (ψ e) = e
    rw [hψ, hφ]
  inv_mem' {φ} hφ := by
    change φ.symm e = e
    conv_lhs => rw [← hφ]
    exact φ.symm_apply_apply e

@[simp]
theorem mem_entityStab_iff {V : Type u} {T : Type v} {G : TypedGraph V T}
    {e : V} {φ : TypedAut G} :
    φ ∈ entityStab G e ↔ φ e = e :=
  Iff.rfl

/-- The structural indistinguishability class $C = \mathrm{Stab}(e) \cdot o$ of a vertex $o$
relative to a fixed target entity $e$. -/
@[expose] def indistClass {V : Type u} {T : Type v}
    (G : TypedGraph V T) (e o : V) : Set V :=
  MulAction.orbit (entityStab G e) o

@[simp]
theorem mem_indistClass_iff {V : Type u} {T : Type v} {G : TypedGraph V T}
    {e o w : V} :
    w ∈ indistClass G e o ↔ ∃ φ ∈ entityStab G e, φ o = w :=
  MulAction.mem_orbit_iff.trans
    ⟨fun ⟨φ, hφ⟩ ↦ ⟨φ.1, φ.2, hφ⟩, fun ⟨φ, hφ, hw⟩ ↦ ⟨⟨φ, hφ⟩, hw⟩⟩

theorem self_mem_indistClass {V : Type u} {T : Type v} (G : TypedGraph V T) (e o : V) :
    o ∈ indistClass G e o :=
  show o ∈ MulAction.orbit (entityStab G e) o from MulAction.mem_orbit_self o

theorem indistClass_eq_of_mem {V : Type u} {T : Type v} {G : TypedGraph V T}
    {e o w : V} (hw : w ∈ indistClass G e o) :
    indistClass G e w = indistClass G e o :=
  MulAction.orbit_eq_iff.mpr hw

/-- Every $\mathrm{Stab}(e)$-orbit is contained in the global $\mathrm{Aut}(G, \tau)$-orbit. -/
theorem indistClass_subset_autOrbit {V : Type u} {T : Type v}
    (G : TypedGraph V T) (e o : V) :
    indistClass G e o ⊆ MulAction.orbit (TypedAut G) o := by
  rintro w ⟨φ, rfl⟩
  exact ⟨φ.1, rfl⟩

/-- Refining vertex types shrinks every $\mathrm{Stab}(e)$-indistinguishability class:
$C_{\tau'} \subseteq C_{\tau}$ whenever $\tau = \pi \circ \tau'$. -/
theorem indistClass_subset_coarsenType {V : Type u} {T : Type v} {T' : Type v'}
    (G' : TypedGraph V T') (proj : T' → T) (e o : V) :
    indistClass G' e o ⊆ indistClass (G'.coarsenType proj) e o := by
  rintro w ⟨φ, rfl⟩
  exact ⟨⟨TypedAut.ofCoarsen G' proj φ.1, φ.2⟩, rfl⟩

/-- A link-prediction scoring rule $s(o, e; G)$ is structural (isomorphism-invariant) when
$s(\varphi(o), \varphi(e); G_2) = s(o, e; G_1)$ for every typed graph isomorphism
$\varphi : G_1 \xrightarrow{\sim} G_2$. -/
@[expose] def IsStructuralRule {T : Type v}
    (s : ∀ {V : Type u}, TypedGraph V T → V → V → ℝ) : Prop :=
  ∀ {V₁ V₂ : Type u} (G₁ : TypedGraph V₁ T) (G₂ : TypedGraph V₂ T)
    (φ : TypedIso G₁ G₂) (o e : V₁), s G₂ (φ o) (φ e) = s G₁ o e

/-- Single-graph automorphism invariance $s(\pi(o), \pi(e)) = s(o, e)$ for all
$\pi \in \mathrm{Aut}(G, \tau)$. -/
@[expose] def IsAutInvariant {V : Type u} {T : Type v}
    (G : TypedGraph V T) (s : V → V → ℝ) : Prop :=
  ∀ (φ : TypedAut G) (o e : V), s (φ o) (φ e) = s o e

theorem IsStructuralRule.isAutInvariant {T : Type v}
    {s : ∀ {V : Type u}, TypedGraph V T → V → V → ℝ}
    (hs : IsStructuralRule s) {V : Type u} (G : TypedGraph V T) :
    IsAutInvariant G (s G) :=
  fun φ o e ↦ hs G G φ o e

/-- A vertex $v$ is isolated in the observed graph when it has no incident observed edges. -/
@[expose] def IsIsolated {V : Type u} {T : Type v}
    (G : TypedGraph V T) (w : V) : Prop :=
  ∀ z : V, ¬ G.graph.Adj w z

@[simp]
theorem isIsolated_iff {V : Type u} {T : Type v} {G : TypedGraph V T} {w : V} :
    IsIsolated G w ↔ ∀ z : V, ¬ G.graph.Adj w z :=
  Iff.rfl

/-- The observed footprint degree $d_{\mathrm{obs}}(v)$ of a vertex in $G$. -/
@[expose] def footprintDeg {V : Type u} {T : Type v}
    (G : TypedGraph V T) (w : V)
    [Fintype (G.graph.neighborSet w)] : ℕ :=
  G.graph.degree w

theorem footprintDeg_def {V : Type u} {T : Type v} (G : TypedGraph V T) (w : V)
    [Fintype (G.graph.neighborSet w)] :
    footprintDeg G w = G.graph.degree w :=
  rfl

/-- Having footprint degree $0$ in the observed graph is equivalent to being isolated. -/
theorem footprintDeg_eq_zero_iff_isIsolated {V : Type u} {T : Type v}
    (G : TypedGraph V T) (w : V) [Fintype (G.graph.neighborSet w)] :
    footprintDeg G w = 0 ↔ IsIsolated G w := by
  rw [footprintDeg_def G w, SimpleGraph.degree, Finset.card_eq_zero,
    Finset.eq_empty_iff_forall_notMem]
  simp [SimpleGraph.mem_neighborFinset, isIsolated_iff]

/-- Any vertex with an incident observed edge is non-isolated. -/
theorem not_isIsolated_of_adj {V : Type u} {T : Type v}
    {G : TypedGraph V T} {w z : V} (hadj : G.graph.Adj w z) :
    ¬ IsIsolated G w :=
  fun hiso ↦ hiso z hadj

/-- An isolated vertex lies in a different connected component from every distinct vertex $e$. -/
theorem not_reachable_of_isIsolated {V : Type u} {T : Type v}
    {G : TypedGraph V T} {w e : V} (hiso : IsIsolated G w) (hne : w ≠ e) :
    ¬ G.graph.Reachable w e := by
  rintro ⟨p⟩
  cases p with
  | nil => exact hne rfl
  | @cons _ z _ hadj _ => exact hiso z hadj

/-- Reachability within radius $L$: $u$ and $v$ are joined by an observed walk of length $\le L$. -/
@[expose] def ReachableWithin {V : Type u} {T : Type v}
    (G : TypedGraph V T) (L : ℕ) (a b : V) : Prop :=
  ∃ p : G.graph.Walk a b, p.length ≤ L

theorem reachableWithin_mono {V : Type u} {T : Type v} {G : TypedGraph V T}
    {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) {a b : V} (h : ReachableWithin G L₁ a b) :
    ReachableWithin G L₂ a b :=
  let ⟨p, hp⟩ := h
  ⟨p, hp.trans hL⟩

theorem reachableWithin_reachable {V : Type u} {T : Type v} {G : TypedGraph V T}
    {L : ℕ} {a b : V} (h : ReachableWithin G L a b) :
    G.graph.Reachable a b :=
  let ⟨p, _⟩ := h
  ⟨p⟩

theorem not_reachableWithin_of_isIsolated {V : Type u} {T : Type v}
    {G : TypedGraph V T} {L : ℕ} {w e : V} (hiso : IsIsolated G w) (hne : w ≠ e) :
    ¬ ReachableWithin G L w e :=
  fun h ↦ not_reachable_of_isIsolated hiso hne (reachableWithin_reachable h)

/-- The set $I_t(G)$ of all isolated (degree-$0$) vertices of type $t \in \mathcal{T}$. -/
@[expose] def isolatedClass {V : Type u} {T : Type v}
    (G : TypedGraph V T) (t : T) : Set V :=
  {w : V | G.nodeType w = t ∧ IsIsolated G w}

@[simp]
theorem mem_isolatedClass_iff {V : Type u} {T : Type v}
    {G : TypedGraph V T} {t : T} {w : V} :
    w ∈ isolatedClass G t ↔ G.nodeType w = t ∧ IsIsolated G w :=
  Iff.rfl

end Papers.arxiv_2609_26171
