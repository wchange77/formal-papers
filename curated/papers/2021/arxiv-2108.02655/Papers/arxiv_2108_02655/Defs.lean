module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alkida Balliu, Janne H. Korhonen, Fabian
   Kuhn, Henrik Lievonen, Dennis Olivetti, Shreyas Pai, Ami Paz, Joel Rybicki, Stefan Schmid,
   Jan Studený, Jukka Suomela, Jara Uitto, "Sinkless Orientation Made Simple", arXiv:2108.02655,
   https://arxiv.org/abs/2108.02655. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Sym.Sym2

/-!
# Core Definitions for Sinkless Orientation in LOCAL, Supported LOCAL, and SLOCAL

This module defines the sinkless orientation problem and the deterministic `LOCAL`, supported
`LOCAL`, bipartite supported `LOCAL`, and `SLOCAL` distributed graph models following
Alkida Balliu et al., *Sinkless Orientation Made Simple* (`arXiv:2108.02655`, §§1–3).

## Main definitions

- `Papers.arxiv_2108_02655.EdgeDir`: orientation label (`out` or `in`) of an incident edge.
- `Papers.arxiv_2108_02655.IsOrientationOf`, `IsSinklessOrientation`, `IsLocalOrientation`,
  `IsLocalSinklessOrientation`, `localOrientationToDigraph`: global digraph and local
  ID-keyed formulations of sinkless orientation.
- `Papers.arxiv_2108_02655.ballFinset`, `incBallEdges`, `ballEdgesFinset`: finite radius-`t`
  vertex balls and incident/induced ball edge sets.
- `Papers.arxiv_2108_02655.LocalView`, `mkLocalView`, `LocalAlgorithm`, `HasValidIds`,
  `SolvesSinklessLocal`: the deterministic `LOCAL` model.
- `Papers.arxiv_2108_02655.AgreeOnBallEdges`, `SupportedLocalAlgorithm`,
  `SolvesSinklessSupported`, `BipartiteSupportedAlgorithm`, `SolvesBipartiteSinkless`: the
  supported and bipartite supported `LOCAL` models.
- `Papers.arxiv_2108_02655.SlocalView`, `mkSlocalView`, `SlocalAlgorithm`,
  `SlocalAlgorithm.memAt`, `SlocalAlgorithm.finalState`, `SlocalAlgorithm.run`,
  `SolvesSinklessSlocal`: the deterministic `SLOCAL` model.

## Main results

- `Papers.arxiv_2108_02655.isLocalSinklessOrientation_iff_toDigraph`: equivalence between
  consistent local edge orientations and digraph sinkless orientations.
- `Papers.arxiv_2108_02655.mkLocalView_eq_of_agreeOnBallEdges`, `LocalAlgorithm.toSupported`,
  `SupportedLocalAlgorithm.toBipartite`: zero-overhead model simulations from `LOCAL` to
  supported `LOCAL` to bipartite supported `LOCAL`.
- `Papers.arxiv_2108_02655.mkSlocalView_toGraph_edist_le_iff`: exact preservation of
  graph distances inside an `SLOCAL` view ball.
-/

public section

namespace Papers.arxiv_2108_02655

open SimpleGraph

/-! ### Edge orientations and sinkless orientation -/

/-- Orientation label assigned by a node `v` to an incident edge `{v, w}`: `out` denotes `v → w`
(outgoing from `v`) and `in` denotes `w → v` (incoming to `v`). -/
inductive EdgeDir : Type
  /-- Edge oriented away from the node (`O`). -/
  | out
  /-- Edge oriented towards the node (`I`). -/
  | in
  deriving DecidableEq, Repr

namespace EdgeDir

/-- Reverse an edge orientation label. -/
@[expose] def flip : EdgeDir → EdgeDir
  | .out => .in
  | .in => .out

@[simp] theorem flip_out : EdgeDir.out.flip = .in := rfl

@[simp] theorem flip_in : EdgeDir.in.flip = .out := rfl

@[simp] theorem flip_flip (d : EdgeDir) : d.flip.flip = d := by
  cases d <;> rfl

theorem flip_ne_self (d : EdgeDir) : d.flip ≠ d := by
  cases d <;> decide

theorem eq_out_or_eq_in (d : EdgeDir) : d = .out ∨ d = .in := by
  cases d <;> simp

theorem eq_flip_iff (a b : EdgeDir) : a = b.flip ↔ (a = .out ↔ b ≠ .out) := by
  cases a <;> cases b <;> decide

end EdgeDir

/-- A digraph `D` is an orientation of a simple graph `G` when every arc of `D` underlies an edge
of `G` and every edge of `G` is oriented in exactly one direction. -/
def IsOrientationOf {V : Type*} (G : SimpleGraph V) (D : Digraph V) : Prop :=
  (∀ u v : V, D.Adj u v → G.Adj u v) ∧
    ∀ u v : V, G.Adj u v → (D.Adj u v ↔ ¬ D.Adj v u)

theorem isOrientationOf_iff {V : Type*} (G : SimpleGraph V) (D : Digraph V) :
    IsOrientationOf G D ↔
      (∀ u v : V, D.Adj u v → G.Adj u v) ∧
        ∀ u v : V, G.Adj u v → (D.Adj u v ↔ ¬ D.Adj v u) :=
  Iff.rfl

/-- Independence of `SimpleGraph.degree` from the choice of `Fintype (G.neighborSet v)`. -/
theorem degree_congr_fintype {V : Type*} (G : SimpleGraph V) (v : V)
    (h₁ h₂ : Fintype (G.neighborSet v)) :
    @SimpleGraph.degree V G v h₁ = @SimpleGraph.degree V G v h₂ := by
  have heq : h₁ = h₂ := Subsingleton.elim h₁ h₂
  subst heq
  rfl

/-- A digraph `D` is a sinkless orientation of a finite simple graph `G` if `D` is an orientation
of `G` and every vertex of degree at least `3` has at least one outgoing arc. -/
def IsSinklessOrientation {V : Type*} [Fintype V] (G : SimpleGraph V) (D : Digraph V) : Prop :=
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  IsOrientationOf G D ∧ ∀ v : V, 3 ≤ G.degree v → ∃ w : V, D.Adj v w

theorem isSinklessOrientation_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (D : Digraph V) :
    IsSinklessOrientation G D ↔
      IsOrientationOf G D ∧ ∀ v : V, 3 ≤ G.degree v → ∃ w : V, D.Adj v w := by
  simp only [IsSinklessOrientation]
  refine and_congr_right fun _ => forall_congr' fun v => ?_
  rw [degree_congr_fintype G v]

/-- Local node outputs `out : V → ℕ → EdgeDir` (keyed by neighbor IDs) form a consistent
orientation of `G` when adjacent vertices assign opposite directions to their shared edge. -/
def IsLocalOrientation {V : Type*} (G : SimpleGraph V) (id : V → ℕ)
    (out : V → ℕ → EdgeDir) : Prop :=
  ∀ u v : V, G.Adj u v → out u (id v) = (out v (id u)).flip

theorem isLocalOrientation_iff {V : Type*} (G : SimpleGraph V) (id : V → ℕ)
    (out : V → ℕ → EdgeDir) :
    IsLocalOrientation G id out ↔
      ∀ u v : V, G.Adj u v → out u (id v) = (out v (id u)).flip :=
  Iff.rfl

/-- Local node outputs `out : V → ℕ → EdgeDir` form a valid sinkless orientation of `G` when they
are consistent on every edge and every vertex of degree at least `3` has an outgoing incident edge.
-/
def IsLocalSinklessOrientation {V : Type*} [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
    (out : V → ℕ → EdgeDir) : Prop :=
  let _ : DecidableRel G.Adj := Classical.decRel G.Adj
  IsLocalOrientation G id out ∧
    ∀ v : V, 3 ≤ G.degree v → ∃ w : V, G.Adj v w ∧ out v (id w) = .out

theorem isLocalSinklessOrientation_iff {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (id : V → ℕ) (out : V → ℕ → EdgeDir) :
    IsLocalSinklessOrientation G id out ↔
      IsLocalOrientation G id out ∧
        ∀ v : V, 3 ≤ G.degree v → ∃ w : V, G.Adj v w ∧ out v (id w) = .out := by
  simp only [IsLocalSinklessOrientation]
  refine and_congr_right fun _ => forall_congr' fun v => ?_
  rw [degree_congr_fintype G v]

/-- Digraph induced by local edge-orientation outputs `out : V → ℕ → EdgeDir`. -/
def localOrientationToDigraph {V : Type*} (G : SimpleGraph V) (id : V → ℕ)
    (out : V → ℕ → EdgeDir) : Digraph V where
  Adj u v := G.Adj u v ∧ out u (id v) = .out

@[simp] theorem localOrientationToDigraph_adj {V : Type*} (G : SimpleGraph V) (id : V → ℕ)
    (out : V → ℕ → EdgeDir) (u v : V) :
    (localOrientationToDigraph G id out).Adj u v ↔ G.Adj u v ∧ out u (id v) = .out :=
  Iff.rfl

/-- Local orientation consistency is equivalent to the induced digraph being an orientation of `G`.
-/
theorem isLocalOrientation_iff_toDigraph {V : Type*} (G : SimpleGraph V) (id : V → ℕ)
    (out : V → ℕ → EdgeDir) :
    IsLocalOrientation G id out ↔ IsOrientationOf G (localOrientationToDigraph G id out) := by
  constructor
  · intro h
    refine ⟨fun u v huv => huv.1, fun u v huv => ?_⟩
    simp only [localOrientationToDigraph_adj, huv, huv.symm, true_and]
    exact (EdgeDir.eq_flip_iff (out u (id v)) (out v (id u))).1 (h u v huv)
  · rintro ⟨_, hsym⟩ u v huv
    have h := hsym u v huv
    simp only [localOrientationToDigraph_adj, huv, huv.symm, true_and] at h
    exact (EdgeDir.eq_flip_iff (out u (id v)) (out v (id u))).2 h

/-- Local sinkless orientation validity is equivalent to the induced digraph being a sinkless
orientation of `G`. -/
theorem isLocalSinklessOrientation_iff_toDigraph {V : Type*} [Fintype V] (G : SimpleGraph V)
    (id : V → ℕ) (out : V → ℕ → EdgeDir) :
    IsLocalSinklessOrientation G id out ↔
      IsSinklessOrientation G (localOrientationToDigraph G id out) := by
  classical
  constructor
  · rintro ⟨hloc, hsink⟩
    exact ⟨(isLocalOrientation_iff_toDigraph G id out).1 hloc, hsink⟩
  · rintro ⟨hor, hsink⟩
    exact ⟨(isLocalOrientation_iff_toDigraph G id out).2 hor, hsink⟩

/-! ### Graph metric balls and ball edge sets -/

/-- Closed radius-`t` vertex ball `B_G(v, t) = {u : V | G.edist v u ≤ t}` as a `Finset`. -/
noncomputable def ballFinset {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (t : ℕ) :
    Finset V := by
  classical
  exact Finset.univ.filter fun u => G.edist v u ≤ t

@[simp] theorem mem_ballFinset {V : Type*} [Fintype V] {G : SimpleGraph V} {v u : V} {t : ℕ} :
    u ∈ ballFinset G v t ↔ G.edist v u ≤ t := by
  classical
  simp [ballFinset]

theorem self_mem_ballFinset {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (t : ℕ) :
    v ∈ ballFinset G v t := by
  simp [mem_ballFinset]

theorem ballFinset_mono {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) {t₁ t₂ : ℕ}
    (h : t₁ ≤ t₂) : ballFinset G v t₁ ⊆ ballFinset G v t₂ := by
  intro u hu
  rw [mem_ballFinset] at hu ⊢
  exact hu.trans (Nat.cast_le.mpr h)

/-- Edges of `G` with at least one endpoint in `B_G(v, t)`. -/
noncomputable def incBallEdges {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (t : ℕ) :
    Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e => ∃ w ∈ ballFinset G v t, w ∈ e

theorem mem_incBallEdges_mk {V : Type*} [Fintype V] {G : SimpleGraph V} {v x y : V} {t : ℕ} :
    s(x, y) ∈ incBallEdges G v t ↔ G.Adj x y ∧ (G.edist v x ≤ t ∨ G.edist v y ≤ t) := by
  classical
  simp only [incBallEdges, Finset.mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
    mem_ballFinset, Sym2.mem_iff]
  constructor
  · rintro ⟨hadj, w, hw, rfl | rfl⟩
    · exact ⟨hadj, Or.inl hw⟩
    · exact ⟨hadj, Or.inr hw⟩
  · rintro ⟨hadj, hx | hy⟩
    · exact ⟨hadj, x, hx, Or.inl rfl⟩
    · exact ⟨hadj, y, hy, Or.inr rfl⟩

/-- Edges of `G` with both endpoints in `B_G(v, t)`. -/
noncomputable def ballEdgesFinset {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) (t : ℕ) :
    Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e => ∀ w ∈ e, w ∈ ballFinset G v t

theorem mem_ballEdgesFinset_mk {V : Type*} [Fintype V] {G : SimpleGraph V} {v x y : V} {t : ℕ} :
    s(x, y) ∈ ballEdgesFinset G v t ↔ G.Adj x y ∧ G.edist v x ≤ t ∧ G.edist v y ≤ t := by
  classical
  simp only [ballEdgesFinset, Finset.mem_filter, SimpleGraph.mem_edgeFinset,
    SimpleGraph.mem_edgeSet, mem_ballFinset, Sym2.mem_iff]
  constructor
  · rintro ⟨hadj, h⟩
    exact ⟨hadj, h x (Or.inl rfl), h y (Or.inr rfl)⟩
  · rintro ⟨hadj, hx, hy⟩
    refine ⟨hadj, fun w hw => ?_⟩
    rcases hw with rfl | rfl <;> assumption

/-! ### Deterministic LOCAL model -/

/-- The radius-`t` ID-labeled neighborhood view of a node in the deterministic `LOCAL` model:
graph size `n`, the node's own identifier, identifiers of vertices within distance `t`, and all
edges incident to `B_G(v, t)` represented as unordered pairs of identifiers. -/
@[ext] structure LocalView : Type where
  /-- Total number of vertices `n` in the graph. -/
  graphOrder : ℕ
  /-- Unique identifier of the center node. -/
  centerId : ℕ
  /-- Identifiers of vertices in the radius-`t` ball around the center node. -/
  ballIds : Finset ℕ
  /-- Edges incident to the radius-`t` ball, labeled by endpoint identifiers. -/
  incEdges : Finset (Sym2 ℕ)

/-- Construct the radius-`t` `LocalView` of vertex `v` in `(G, id)`. -/
noncomputable def mkLocalView {V : Type*} [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
    (t : ℕ) (v : V) : LocalView where
  graphOrder := Fintype.card V
  centerId := id v
  ballIds := (ballFinset G v t).image id
  incEdges := (incBallEdges G v t).image (Sym2.map id)

theorem mkLocalView_graphOrder {V : Type*} [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
    (t : ℕ) (v : V) : (mkLocalView G id t v).graphOrder = Fintype.card V := by
  simp [mkLocalView]

theorem mkLocalView_centerId {V : Type*} [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
    (t : ℕ) (v : V) : (mkLocalView G id t v).centerId = id v := by
  simp [mkLocalView]

theorem mkLocalView_ballIds {V : Type*} [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
    (t : ℕ) (v : V) : (mkLocalView G id t v).ballIds = (ballFinset G v t).image id := by
  simp [mkLocalView]

theorem mkLocalView_incEdges {V : Type*} [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
    (t : ℕ) (v : V) :
    (mkLocalView G id t v).incEdges = (incBallEdges G v t).image (Sym2.map id) := by
  simp [mkLocalView]

/-- A deterministic `LOCAL` algorithm with locality function `locality : ℕ → ℕ` and output type `O`.
-/
@[ext] structure LocalAlgorithm (O : Type*) where
  /-- Locality radius `T(n)` as a function of the number of vertices `n`. -/
  locality : ℕ → ℕ
  /-- Local decision function mapping a node's radius-`T(n)` view to its output. -/
  decide : LocalView → O

namespace LocalAlgorithm

/-- Execute a `LocalAlgorithm` simultaneously at every node of `(G, id)`. -/
noncomputable def run {V O : Type*} [Fintype V] (A : LocalAlgorithm O) (G : SimpleGraph V)
    (id : V → ℕ) (v : V) : O :=
  A.decide (mkLocalView G id (A.locality (Fintype.card V)) v)

theorem run_eq {V O : Type*} [Fintype V] (A : LocalAlgorithm O) (G : SimpleGraph V)
    (id : V → ℕ) (v : V) :
    A.run G id v = A.decide (mkLocalView G id (A.locality (Fintype.card V)) v) := by
  simp [run]

end LocalAlgorithm

/-- Unique identifiers from `{1, ..., bound}` on `V`. -/
def HasValidIds {V : Type*} (id : V → ℕ) (bound : ℕ) : Prop :=
  Function.Injective id ∧ ∀ v : V, 1 ≤ id v ∧ id v ≤ bound

theorem hasValidIds_iff {V : Type*} (id : V → ℕ) (bound : ℕ) :
    HasValidIds id bound ↔ Function.Injective id ∧ ∀ v : V, 1 ≤ id v ∧ id v ≤ bound :=
  Iff.rfl

/-- A deterministic `LOCAL` algorithm solves sinkless orientation with ID range `idBound` when its
output on every `n`-vertex graph and valid ID assignment is a valid sinkless orientation. -/
def SolvesSinklessLocal (A : LocalAlgorithm (ℕ → EdgeDir)) (idBound : ℕ → ℕ) : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (id : Fin n → ℕ),
    HasValidIds id (idBound n) → IsLocalSinklessOrientation G id (A.run G id)

theorem solvesSinklessLocal_iff (A : LocalAlgorithm (ℕ → EdgeDir)) (idBound : ℕ → ℕ) :
    SolvesSinklessLocal A idBound ↔
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (id : Fin n → ℕ),
        HasValidIds id (idBound n) → IsLocalSinklessOrientation G id (A.run G id) :=
  Iff.rfl

/-! ### Supported LOCAL and bipartite supported LOCAL models -/

/-- Two subgraphs `H₁, H₂` of a support graph `G` agree on the radius-`t` edge neighborhood of `v`
in `G` when they contain the same edges among those incident to `B_G(v, t)`. -/
def AgreeOnBallEdges {V : Type*} (G : SimpleGraph V) (v : V) (t : ℕ)
    (H₁ H₂ : SimpleGraph V) : Prop :=
  ∀ x y : V, (G.edist v x ≤ t ∨ G.edist v y ≤ t) → (H₁.Adj x y ↔ H₂.Adj x y)

theorem agreeOnBallEdges_iff {V : Type*} (G : SimpleGraph V) (v : V) (t : ℕ)
    (H₁ H₂ : SimpleGraph V) :
    AgreeOnBallEdges G v t H₁ H₂ ↔
      ∀ x y : V, (G.edist v x ≤ t ∨ G.edist v y ≤ t) → (H₁.Adj x y ↔ H₂.Adj x y) :=
  Iff.rfl

theorem AgreeOnBallEdges.refl {V : Type*} (G : SimpleGraph V) (v : V) (t : ℕ)
    (H : SimpleGraph V) : AgreeOnBallEdges G v t H H :=
  fun _ _ _ => Iff.rfl

theorem AgreeOnBallEdges.symm {V : Type*} {G : SimpleGraph V} {v : V} {t : ℕ}
    {H₁ H₂ : SimpleGraph V} (h : AgreeOnBallEdges G v t H₁ H₂) :
    AgreeOnBallEdges G v t H₂ H₁ :=
  fun x y hxy => (h x y hxy).symm

theorem AgreeOnBallEdges.mono {V : Type*} {G : SimpleGraph V} {v : V} {t₁ t₂ : ℕ}
    {H₁ H₂ : SimpleGraph V} (ht : t₁ ≤ t₂) (h : AgreeOnBallEdges G v t₂ H₁ H₂) :
    AgreeOnBallEdges G v t₁ H₁ H₂ := by
  intro x y hxy
  apply h x y
  rcases hxy with hx | hy
  · exact Or.inl (hx.trans (Nat.cast_le.mpr ht))
  · exact Or.inr (hy.trans (Nat.cast_le.mpr ht))

/-- A deterministic supported `LOCAL` algorithm on fixed support graph `G` with locality `locality`.
Each node's output on any input subgraph `H ≤ G` depends only on the restriction of `H` to edges
incident to `B_G(v, locality)`. -/
structure SupportedLocalAlgorithm {V : Type*} (G : SimpleGraph V) (O : Type*) where
  /-- Locality radius on the support graph `G`. -/
  locality : ℕ
  /-- Output produced at each vertex for an input subgraph `H ≤ G`. -/
  run : (H : SimpleGraph V) → H ≤ G → V → O
  /-- Locality constraint: output at `v` depends only on edges of `H` incident to `B_G(v, T)`. -/
  local_dep : ∀ (H₁ H₂ : SimpleGraph V) (h₁ : H₁ ≤ G) (h₂ : H₂ ≤ G) (v : V),
    AgreeOnBallEdges G v locality H₁ H₂ → run H₁ h₁ v = run H₂ h₂ v

/-- A supported `LOCAL` algorithm on `(G, id)` solves sinkless orientation when it outputs a valid
sinkless orientation for every input subgraph `H ≤ G`. -/
def SolvesSinklessSupported {V : Type*} [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
    (A : SupportedLocalAlgorithm G (ℕ → EdgeDir)) : Prop :=
  ∀ (H : SimpleGraph V) (hH : H ≤ G), IsLocalSinklessOrientation H id (A.run H hH)

theorem solvesSinklessSupported_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
    (A : SupportedLocalAlgorithm G (ℕ → EdgeDir)) :
    SolvesSinklessSupported G id A ↔
      ∀ (H : SimpleGraph V) (hH : H ≤ G), IsLocalSinklessOrientation H id (A.run H hH) :=
  Iff.rfl

/-- A proper `Bool`-valued 2-coloring of a bipartite graph `G`. -/
def IsProperTwoColoring {V : Type*} (G : SimpleGraph V) (c : V → Bool) : Prop :=
  ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v

theorem isProperTwoColoring_iff {V : Type*} (G : SimpleGraph V) (c : V → Bool) :
    IsProperTwoColoring G c ↔ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v :=
  Iff.rfl

/-- A deterministic bipartite supported `LOCAL` algorithm on a fixed support graph `G` with active
color class `active` and locality `locality`. Active nodes assign an orientation label in
`EdgeDir` to each incident edge. -/
structure BipartiteSupportedAlgorithm {V : Type*} (G : SimpleGraph V) where
  /-- Locality radius on the support graph `G`. -/
  locality : ℕ
  /-- Color class of active nodes (`true` or `false`). -/
  active : Bool
  /-- Edge labels output by active nodes for an input subgraph `H ≤ G`. -/
  run : (H : SimpleGraph V) → H ≤ G → V → V → EdgeDir
  /-- Locality constraint: output of `v` depends only on edges of `H` incident to `B_G(v, T)`. -/
  local_dep : ∀ (H₁ H₂ : SimpleGraph V) (h₁ : H₁ ≤ G) (h₂ : H₂ ≤ G) (v : V),
    AgreeOnBallEdges G v locality H₁ H₂ → run H₁ h₁ v = run H₂ h₂ v

/-- A bipartite supported `LOCAL` algorithm on `(G, c)` solves sinkless orientation when, on every
subgraph `H ≤ G`, every active node of degree `≥ 3` outputs `out` on some incident edge of `H`,
and every passive node of degree `≥ 3` has some incident edge of `H` labeled `in` by its active
neighbor. -/
def SolvesBipartiteSinkless {V : Type*} [Fintype V] (G : SimpleGraph V) (c : V → Bool)
    (A : BipartiteSupportedAlgorithm G) : Prop :=
  ∀ (H : SimpleGraph V) (hH : H ≤ G),
    let _ : DecidableRel H.Adj := Classical.decRel H.Adj
    (∀ v : V, c v = A.active → 3 ≤ H.degree v → ∃ w : V, H.Adj v w ∧ A.run H hH v w = .out) ∧
    (∀ u : V, c u ≠ A.active → 3 ≤ H.degree u → ∃ v : V, H.Adj v u ∧ A.run H hH v u = .in)

theorem solvesBipartiteSinkless_iff {V : Type*} [Fintype V] (G : SimpleGraph V) (c : V → Bool)
    (A : BipartiteSupportedAlgorithm G) :
    SolvesBipartiteSinkless G c A ↔
      ∀ (H : SimpleGraph V) [DecidableRel H.Adj] (hH : H ≤ G),
        (∀ v : V, c v = A.active → 3 ≤ H.degree v → ∃ w : V, H.Adj v w ∧ A.run H hH v w = .out) ∧
        (∀ u : V, c u ≠ A.active → 3 ≤ H.degree u → ∃ v : V, H.Adj v u ∧ A.run H hH v u = .in) := by
  constructor
  · intro h H _ hH
    obtain ⟨h1, h2⟩ := h H hH
    exact ⟨fun v hv hdeg => h1 v hv (by rwa [degree_congr_fintype H v]),
      fun u hu hdeg => h2 u hu (by rwa [degree_congr_fintype H u])⟩
  · intro h H hH
    exact @h H (Classical.decRel H.Adj) hH

private lemma edist_le_of_le {V : Type*} {H G : SimpleGraph V} (hHG : H ≤ G) (u v : V) :
    G.edist u v ≤ H.edist u v := by
  by_cases htop : H.edist u v = ⊤
  · simp [htop]
  · obtain ⟨p, hp⟩ := H.exists_walk_of_edist_ne_top htop
    have hmap := G.edist_le (p.mapLe hHG)
    simpa [hp] using hmap

private lemma edist_le_iff_of_agreeOnBallEdges {V : Type*} {G H₁ H₂ : SimpleGraph V}
    (h₁ : H₁ ≤ G) (h₂ : H₂ ≤ G) {v : V} {t : ℕ}
    (hagree : AgreeOnBallEdges G v t H₁ H₂) :
    ∀ k : ℕ, k ≤ t → ∀ w : V, H₁.edist v w ≤ k ↔ H₂.edist v w ≤ k := by
  intro k
  induction k with
  | zero =>
    intro _ w
    simp [SimpleGraph.edist_eq_zero_iff]
  | succ k ih =>
    intro hk w
    have hdir : ∀ (A B : SimpleGraph V), A ≤ G → AgreeOnBallEdges G v t A B →
        (∀ z, A.edist v z ≤ k → B.edist v z ≤ k) →
        A.edist v w ≤ ((k + 1 : ℕ) : ℕ∞) → B.edist v w ≤ ((k + 1 : ℕ) : ℕ∞) := by
      intro A B hAG hab hih hle
      have hne : A.edist v w ≠ ⊤ := (hle.trans_lt (ENat.natCast_lt_top (k + 1))).ne
      obtain ⟨p, hp⟩ := A.exists_walk_of_edist_ne_top hne
      have hplen : p.length ≤ k + 1 := Nat.cast_le.mp (hp.symm ▸ hle)
      cases hrev : p.reverse with
      | nil => simp
      | @cons _ u _ hadj q =>
        have hqlen : q.length ≤ k := by
          have := congrArg Walk.length hrev
          simp only [Walk.length_reverse, Walk.length_cons] at this
          omega
        have hAu : A.edist v u ≤ (k : ℕ∞) := by
          refine (A.edist_le q.reverse).trans ?_
          rw [Walk.length_reverse]
          exact Nat.cast_le.mpr hqlen
        have hBu : B.edist v u ≤ (k : ℕ∞) := hih u hAu
        have hGu : G.edist v u ≤ (t : ℕ∞) :=
          (edist_le_of_le hAG v u).trans (hAu.trans (Nat.cast_le.mpr (by omega)))
        have hBadj : B.Adj u w := (hab u w (Or.inl hGu)).1 hadj.symm
        calc B.edist v w
            ≤ B.edist v u + B.edist u w := B.edist_triangle
          _ ≤ (k : ℕ∞) + 1 := add_le_add hBu (by rw [B.edist_eq_one_iff_adj.2 hBadj])
          _ = ((k + 1 : ℕ) : ℕ∞) := by norm_cast
    exact ⟨hdir H₁ H₂ h₁ hagree (fun z hz => (ih (by omega) z).1 hz),
      hdir H₂ H₁ h₂ hagree.symm (fun z hz => (ih (by omega) z).2 hz)⟩

/-- If two subgraphs `H₁, H₂ ≤ G` agree on the radius-`t` edge neighborhood of `v` in `G`, then `v`
sees the exact same `LocalView` of radius `t` in `H₁` and `H₂`. -/
theorem mkLocalView_eq_of_agreeOnBallEdges {V : Type*} [Fintype V] {G H₁ H₂ : SimpleGraph V}
    (h₁ : H₁ ≤ G) (h₂ : H₂ ≤ G) (id : V → ℕ) {v : V} {t : ℕ}
    (hagree : AgreeOnBallEdges G v t H₁ H₂) :
    mkLocalView H₁ id t v = mkLocalView H₂ id t v := by
  have hball : ballFinset H₁ v t = ballFinset H₂ v t := by
    ext w
    simp only [mem_ballFinset]
    exact edist_le_iff_of_agreeOnBallEdges h₁ h₂ hagree t le_rfl w
  have hedges : incBallEdges H₁ v t = incBallEdges H₂ v t := by
    ext e
    induction e using Sym2.ind with
    | _ x y =>
      simp only [mem_incBallEdges_mk]
      constructor
      · rintro ⟨hadj, hx | hy⟩
        · have hGx : G.edist v x ≤ t := (edist_le_of_le h₁ v x).trans hx
          exact ⟨(hagree x y (Or.inl hGx)).1 hadj,
            Or.inl ((edist_le_iff_of_agreeOnBallEdges h₁ h₂ hagree t le_rfl x).1 hx)⟩
        · have hGy : G.edist v y ≤ t := (edist_le_of_le h₁ v y).trans hy
          exact ⟨(hagree x y (Or.inr hGy)).1 hadj,
            Or.inr ((edist_le_iff_of_agreeOnBallEdges h₁ h₂ hagree t le_rfl y).1 hy)⟩
      · rintro ⟨hadj, hx | hy⟩
        · have hGx : G.edist v x ≤ t := (edist_le_of_le h₂ v x).trans hx
          exact ⟨(hagree x y (Or.inl hGx)).2 hadj,
            Or.inl ((edist_le_iff_of_agreeOnBallEdges h₁ h₂ hagree t le_rfl x).2 hx)⟩
        · have hGy : G.edist v y ≤ t := (edist_le_of_le h₂ v y).trans hy
          exact ⟨(hagree x y (Or.inr hGy)).2 hadj,
            Or.inr ((edist_le_iff_of_agreeOnBallEdges h₁ h₂ hagree t le_rfl y).2 hy)⟩
  simp only [mkLocalView, hball, hedges]

/-- Simulate any deterministic `LOCAL` algorithm in the supported `LOCAL` model on support graph
`G` with the exact same locality (`main.tex`, proof of Theorem 1). -/
noncomputable def LocalAlgorithm.toSupported {V O : Type*} [Fintype V] (A : LocalAlgorithm O)
    (G : SimpleGraph V) (id : V → ℕ) : SupportedLocalAlgorithm G O where
  locality := A.locality (Fintype.card V)
  run H _ v := A.run H id v
  local_dep H₁ H₂ h₁ h₂ v hagree := by
    simp only [LocalAlgorithm.run]
    rw [mkLocalView_eq_of_agreeOnBallEdges h₁ h₂ id hagree]

theorem LocalAlgorithm.toSupported_locality {V O : Type*} [Fintype V] (A : LocalAlgorithm O)
    (G : SimpleGraph V) (id : V → ℕ) :
    (A.toSupported G id).locality = A.locality (Fintype.card V) := by
  simp [toSupported]

theorem LocalAlgorithm.toSupported_solves {n : ℕ} {A : LocalAlgorithm (ℕ → EdgeDir)}
    {idBound : ℕ → ℕ} (hA : SolvesSinklessLocal A idBound)
    (G : SimpleGraph (Fin n)) (id : Fin n → ℕ) (hid : HasValidIds id (idBound n)) :
    SolvesSinklessSupported G id (A.toSupported G id) :=
  fun H _ => hA n H id hid

/-- Translate any supported `LOCAL` algorithm on `(G, id)` into a bipartite supported `LOCAL`
algorithm with the same locality (`main.tex`, §2.1). -/
def SupportedLocalAlgorithm.toBipartite {V : Type*} {G : SimpleGraph V} (id : V → ℕ)
    (active : Bool) (A : SupportedLocalAlgorithm G (ℕ → EdgeDir)) :
    BipartiteSupportedAlgorithm G where
  locality := A.locality
  active := active
  run H hH v w := A.run H hH v (id w)
  local_dep H₁ H₂ h₁ h₂ v hagree := by
    funext w
    exact congrFun (A.local_dep H₁ H₂ h₁ h₂ v hagree) (id w)

theorem SupportedLocalAlgorithm.toBipartite_locality {V : Type*} {G : SimpleGraph V} (id : V → ℕ)
    (active : Bool) (A : SupportedLocalAlgorithm G (ℕ → EdgeDir)) :
    (A.toBipartite id active).locality = A.locality := by
  simp [toBipartite]

theorem SupportedLocalAlgorithm.toBipartite_solves {V : Type*} [Fintype V] {G : SimpleGraph V}
    {id : V → ℕ} {c : V → Bool} {active : Bool}
    {A : SupportedLocalAlgorithm G (ℕ → EdgeDir)}
    (hA : SolvesSinklessSupported G id A) :
    SolvesBipartiteSinkless G c (A.toBipartite id active) := by
  intro H hH
  classical
  obtain ⟨hor, hsink⟩ := hA H hH
  refine ⟨fun v _ hdeg => ?_, fun u _ hdeg => ?_⟩
  · obtain ⟨w, hadj, hout⟩ := hsink v (by simpa [degree_congr_fintype] using hdeg)
    exact ⟨w, hadj, hout⟩
  · obtain ⟨v, hadj, hout⟩ := hsink u (by simpa [degree_congr_fintype] using hdeg)
    have hflip := hor v u hadj.symm
    rw [hout, EdgeDir.flip_out] at hflip
    exact ⟨v, hadj.symm, hflip⟩

/-! ### Deterministic SLOCAL model -/

/-- Radius-`t` annotated neighborhood view of a node in the deterministic `SLOCAL` model.
Contains graph size `n`, center ID, vertex IDs and induced edges of `B_G(v, t)`, local inputs,
and stored internal states of already-processed vertices in `B_G(v, t)`. -/
@[ext] structure SlocalView (I S : Type*) where
  /-- Total number of vertices `n` in the graph. -/
  graphOrder : ℕ
  /-- Identifier of the currently processed node. -/
  centerId : ℕ
  /-- Identifiers of vertices in the closed radius-`t` ball around the center node. -/
  ballIds : Finset ℕ
  /-- Undirected edges with both endpoints in `ballIds` (represented as pairs of IDs). -/
  ballEdges : Finset (Sym2 ℕ)
  /-- Per-vertex input map restricted to `ballIds` (keyed by ID). -/
  nodeInput : ℕ → Option I
  /-- Stored internal states of previously processed vertices in `ballIds` (keyed by ID). -/
  nodeState : ℕ → Option S

namespace SlocalView

/-- The simple graph on `ℕ` reconstructed from the edges of an `SlocalView`. -/
def toGraph {I S : Type*} (view : SlocalView I S) : SimpleGraph ℕ where
  Adj a b := a ≠ b ∧ s(a, b) ∈ view.ballEdges
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

@[simp] theorem toGraph_adj {I S : Type*} (view : SlocalView I S) (a b : ℕ) :
    view.toGraph.Adj a b ↔ a ≠ b ∧ s(a, b) ∈ view.ballEdges :=
  Iff.rfl

end SlocalView

/-- Construct the radius-`t` `SlocalView` of vertex `v` in `(G, id)` with local inputs `inp` and
current partial memory `mem`. -/
noncomputable def mkSlocalView {V I S : Type*} [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
    (inp : V → I) (mem : V → Option S) (t : ℕ) (v : V) : SlocalView I S := by
  classical
  exact
    { graphOrder := Fintype.card V
      centerId := id v
      ballIds := (ballFinset G v t).image id
      ballEdges := (ballEdgesFinset G v t).image (Sym2.map id)
      nodeInput := fun k =>
        if h : ∃ u ∈ ballFinset G v t, id u = k then some (inp h.choose) else none
      nodeState := fun k =>
        if h : ∃ u ∈ ballFinset G v t, id u = k then mem h.choose else none }

theorem mkSlocalView_graphOrder {V I S : Type*} [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
    (inp : V → I) (mem : V → Option S) (t : ℕ) (v : V) :
    (mkSlocalView G id inp mem t v).graphOrder = Fintype.card V := by
  simp [mkSlocalView]

theorem mkSlocalView_centerId {V I S : Type*} [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
    (inp : V → I) (mem : V → Option S) (t : ℕ) (v : V) :
    (mkSlocalView G id inp mem t v).centerId = id v := by
  simp [mkSlocalView]

theorem mkSlocalView_ballIds {V I S : Type*} [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
    (inp : V → I) (mem : V → Option S) (t : ℕ) (v : V) :
    (mkSlocalView G id inp mem t v).ballIds = (ballFinset G v t).image id := by
  simp [mkSlocalView]

theorem mkSlocalView_ballEdges {V I S : Type*} [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
    (inp : V → I) (mem : V → Option S) (t : ℕ) (v : V) :
    (mkSlocalView G id inp mem t v).ballEdges = (ballEdgesFinset G v t).image (Sym2.map id) := by
  simp [mkSlocalView]

theorem mkSlocalView_nodeInput_id {V I S : Type*} [Fintype V] {G : SimpleGraph V} {id : V → ℕ}
    (hid : Function.Injective id) (inp : V → I) (mem : V → Option S) (t : ℕ) {v u : V}
    (hu : G.edist v u ≤ t) :
    (mkSlocalView G id inp mem t v).nodeInput (id u) = some (inp u) := by
  classical
  have hex : ∃ w ∈ ballFinset G v t, id w = id u := ⟨u, mem_ballFinset.2 hu, rfl⟩
  simp only [mkSlocalView, hex, ↓reduceDIte]
  have heq : hex.choose = u := hid hex.choose_spec.2
  rw [heq]

theorem mkSlocalView_nodeInput_of_not_mem {V I S : Type*} [Fintype V] {G : SimpleGraph V}
    {id : V → ℕ} (inp : V → I) (mem : V → Option S) (t : ℕ) {v : V} {k : ℕ}
    (hk : k ∉ (mkSlocalView G id inp mem t v).ballIds) :
    (mkSlocalView G id inp mem t v).nodeInput k = none := by
  classical
  have hnex : ¬ ∃ w ∈ ballFinset G v t, id w = k := by
    rintro ⟨w, hw, rfl⟩
    exact hk (Finset.mem_image_of_mem id hw)
  simp only [mkSlocalView, hnex, ↓reduceDIte]

theorem mkSlocalView_nodeState_id {V I S : Type*} [Fintype V] {G : SimpleGraph V} {id : V → ℕ}
    (hid : Function.Injective id) (inp : V → I) (mem : V → Option S) (t : ℕ) {v u : V}
    (hu : G.edist v u ≤ t) :
    (mkSlocalView G id inp mem t v).nodeState (id u) = mem u := by
  classical
  have hex : ∃ w ∈ ballFinset G v t, id w = id u := ⟨u, mem_ballFinset.2 hu, rfl⟩
  simp only [mkSlocalView, hex, ↓reduceDIte]
  have heq : hex.choose = u := hid hex.choose_spec.2
  rw [heq]

theorem mkSlocalView_nodeState_of_not_mem {V I S : Type*} [Fintype V] {G : SimpleGraph V}
    {id : V → ℕ} (inp : V → I) (mem : V → Option S) (t : ℕ) {v : V} {k : ℕ}
    (hk : k ∉ (mkSlocalView G id inp mem t v).ballIds) :
    (mkSlocalView G id inp mem t v).nodeState k = none := by
  classical
  have hnex : ¬ ∃ w ∈ ballFinset G v t, id w = k := by
    rintro ⟨w, hw, rfl⟩
    exact hk (Finset.mem_image_of_mem id hw)
  simp only [mkSlocalView, hnex, ↓reduceDIte]

theorem mkSlocalView_toGraph_adj_iff {V I S : Type*} [Fintype V] {G : SimpleGraph V} {id : V → ℕ}
    (hid : Function.Injective id) (inp : V → I) (mem : V → Option S) (t : ℕ) (v : V) (a b : ℕ) :
    (mkSlocalView G id inp mem t v).toGraph.Adj a b ↔
      ∃ x y : V, id x = a ∧ id y = b ∧ G.Adj x y ∧ G.edist v x ≤ t ∧ G.edist v y ≤ t := by
  classical
  simp only [SlocalView.toGraph_adj, mkSlocalView, Finset.mem_image]
  constructor
  · rintro ⟨hab, e, he, hmap⟩
    induction e using Sym2.ind with
    | _ x y =>
      rw [mem_ballEdgesFinset_mk] at he
      change s(id x, id y) = s(a, b) at hmap
      rw [Sym2.eq_iff] at hmap
      rcases hmap with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨x, y, rfl, rfl, he.1, he.2.1, he.2.2⟩
      · exact ⟨y, x, rfl, rfl, he.1.symm, he.2.2, he.2.1⟩
  · rintro ⟨x, y, rfl, rfl, hadj, hx, hy⟩
    refine ⟨fun h => hadj.ne (hid h), s(x, y), mem_ballEdgesFinset_mk.2 ⟨hadj, hx, hy⟩, by simp⟩

theorem mkSlocalView_toGraph_adj_id {V I S : Type*} [Fintype V] {G : SimpleGraph V} {id : V → ℕ}
    (hid : Function.Injective id) (inp : V → I) (mem : V → Option S) (t : ℕ) {v x y : V}
    (hx : G.edist v x ≤ t) (hy : G.edist v y ≤ t) :
    (mkSlocalView G id inp mem t v).toGraph.Adj (id x) (id y) ↔ G.Adj x y := by
  rw [mkSlocalView_toGraph_adj_iff hid]
  constructor
  · rintro ⟨x', y', hx', hy', hadj, _, _⟩
    rwa [← hid hx', ← hid hy']
  · intro hadj
    exact ⟨x, y, rfl, rfl, hadj, hx, hy⟩

private lemma walk_lift_from_view {V I S : Type*} [Fintype V] {G : SimpleGraph V} {id : V → ℕ}
    (hid : Function.Injective id) {inp : V → I} {mem : V → Option S} {t : ℕ} {v : V}
    {a b : ℕ} (p : (mkSlocalView G id inp mem t v).toGraph.Walk a b) :
    ∀ u : V, id u = a → ∃ w : V, id w = b ∧ G.edist u w ≤ p.length := by
  induction p with
  | nil =>
    intro u hu
    exact ⟨u, hu, by simp⟩
  | @cons a c b hac q ih =>
    intro u hu
    obtain ⟨x, y, hx, hy, hadj, _, _⟩ :=
      (mkSlocalView_toGraph_adj_iff hid inp mem t v a c).1 hac
    have hux : u = x := hid (hu.trans hx.symm)
    subst hux
    obtain ⟨w, hw, hdw⟩ := ih y hy
    refine ⟨w, hw, ?_⟩
    calc G.edist u w
        ≤ G.edist u y + G.edist y w := G.edist_triangle
      _ ≤ 1 + q.length := add_le_add (by rw [G.edist_eq_one_iff_adj.2 hadj]) hdw
      _ = ((q.length + 1 : ℕ) : ℕ∞) := by norm_cast; omega

private lemma walk_map_to_view {V I S : Type*} [Fintype V] {G : SimpleGraph V} {id : V → ℕ}
    (hid : Function.Injective id) {inp : V → I} {mem : V → Option S} {t : ℕ} {v : V}
    {u w : V} (p : G.Walk u w) (hball : ∀ z ∈ p.support, G.edist v z ≤ t) :
    (mkSlocalView G id inp mem t v).toGraph.edist (id u) (id w) ≤ p.length := by
  induction p with
  | nil => simp
  | @cons u z w huz q ih =>
    have hu : G.edist v u ≤ t := hball u (Walk.start_mem_support _)
    have hz : G.edist v z ≤ t := hball z (by simp [Walk.support_cons])
    have hadj : (mkSlocalView G id inp mem t v).toGraph.Adj (id u) (id z) :=
      (mkSlocalView_toGraph_adj_id hid inp mem t hu hz).2 huz
    have hq : (mkSlocalView G id inp mem t v).toGraph.edist (id z) (id w) ≤ q.length :=
      ih fun x hx => hball x (by simp [Walk.support_cons, hx])
    calc (mkSlocalView G id inp mem t v).toGraph.edist (id u) (id w)
        ≤ (mkSlocalView G id inp mem t v).toGraph.edist (id u) (id z) +
            (mkSlocalView G id inp mem t v).toGraph.edist (id z) (id w) :=
          SimpleGraph.edist_triangle
      _ ≤ 1 + q.length := add_le_add (by rw [SimpleGraph.edist_eq_one_iff_adj.2 hadj]) hq
      _ = ((q.length + 1 : ℕ) : ℕ∞) := by norm_cast; omega

/-- Exact distance preservation inside an `SlocalView`: whenever `G.edist v u ≤ r₁` and
`r₁ + r₂ ≤ t`, vertices at distance `≤ r₂` from `id u` in `view.toGraph` correspond 1-to-1 with
vertices `w` of `G` at distance `≤ r₂` from `u`. -/
theorem mkSlocalView_toGraph_edist_le_iff {V I S : Type*} [Fintype V] {G : SimpleGraph V}
    {id : V → ℕ} (hid : Function.Injective id) (inp : V → I) (mem : V → Option S) {t r₁ r₂ : ℕ}
    (hr : r₁ + r₂ ≤ t) {v u : V} (hu : G.edist v u ≤ r₁) (k : ℕ) :
    (mkSlocalView G id inp mem t v).toGraph.edist (id u) k ≤ r₂ ↔
      ∃ w : V, id w = k ∧ G.edist u w ≤ r₂ := by
  classical
  constructor
  · intro hle
    have hne : (mkSlocalView G id inp mem t v).toGraph.edist (id u) k ≠ ⊤ :=
      (hle.trans_lt (ENat.natCast_lt_top r₂)).ne
    obtain ⟨p, hp⟩ := (mkSlocalView G id inp mem t v).toGraph.exists_walk_of_edist_ne_top hne
    obtain ⟨w, hw, hdw⟩ := walk_lift_from_view hid p u rfl
    exact ⟨w, hw, hdw.trans (hp.symm ▸ hle)⟩
  · rintro ⟨w, rfl, hdw⟩
    have hne : G.edist u w ≠ ⊤ := (hdw.trans_lt (ENat.natCast_lt_top r₂)).ne
    obtain ⟨p, hp⟩ := G.exists_walk_of_edist_ne_top hne
    have hplen : p.length ≤ r₂ := Nat.cast_le.mp (hp.symm ▸ hdw)
    have hball : ∀ z ∈ p.support, G.edist v z ≤ t := by
      intro z hz
      let htake := p.takeUntil z hz
      have hlen_le : htake.length ≤ p.length := p.length_takeUntil_le_length hz
      calc G.edist v z
          ≤ G.edist v u + G.edist u z := G.edist_triangle
        _ ≤ (r₁ : ℕ∞) + (r₂ : ℕ∞) :=
            add_le_add hu ((G.edist_le htake).trans (Nat.cast_le.mpr (hlen_le.trans hplen)))
        _ = ((r₁ + r₂ : ℕ) : ℕ∞) := by norm_cast
        _ ≤ (t : ℕ∞) := Nat.cast_le.mpr hr
    exact (walk_map_to_view hid p hball).trans (Nat.cast_le.mpr hplen)

/-- Exact equality of `edist` inside an `SlocalView` when `G.edist v u ≤ r₁` and `r₁ + r₂ ≤ t`. -/
theorem mkSlocalView_toGraph_edist_eq {V I S : Type*} [Fintype V] {G : SimpleGraph V}
    {id : V → ℕ} (hid : Function.Injective id) (inp : V → I) (mem : V → Option S) {t r₁ r₂ : ℕ}
    (hr : r₁ + r₂ ≤ t) {v u w : V} (hu : G.edist v u ≤ r₁) (hw : G.edist u w ≤ r₂) :
    (mkSlocalView G id inp mem t v).toGraph.edist (id u) (id w) = G.edist u w := by
  have hne : G.edist u w ≠ ⊤ := (hw.trans_lt (ENat.natCast_lt_top r₂)).ne
  set d := (G.edist u w).toNat
  have hd_eq : (d : ℕ∞) = G.edist u w := ENat.natCast_toNat hne
  have hd_le : d ≤ r₂ := Nat.cast_le.mp (hd_eq ▸ hw)
  apply le_antisymm
  · exact ((mkSlocalView_toGraph_edist_le_iff hid inp mem (r₁ := r₁) (r₂ := d) (by omega) hu
      (id w)).2 ⟨w, rfl, hd_eq ▸ le_rfl⟩).trans (by rw [hd_eq])
  · by_contra hlt
    push Not at hlt
    rw [← hd_eq] at hlt
    rcases hd : d with _ | d'
    · rw [hd] at hlt
      exact not_lt_zero hlt
    · rw [hd, Nat.cast_succ] at hlt
      have hlt' : (mkSlocalView G id inp mem t v).toGraph.edist (id u) (id w) ≤ (d' : ℕ∞) :=
        Order.le_of_lt_add_one hlt
      obtain ⟨w', hw', hdw'⟩ :=
        (mkSlocalView_toGraph_edist_le_iff hid inp mem (r₁ := r₁) (r₂ := d') (by omega) hu
          (id w)).1 hlt'
      have hww' : w' = w := hid hw'
      subst hww'
      rw [← hd_eq, hd] at hdw'
      have := Nat.cast_le.mp hdw'
      omega

/-- A deterministic `SLOCAL` algorithm with input type `I`, internal node state type `S`, output
type `O`, and locality function `locality : ℕ → ℕ`. -/
structure SlocalAlgorithm (I S O : Type*) where
  /-- Locality radius `T(n)` as a function of the number of vertices `n`. -/
  locality : ℕ → ℕ
  /-- Deterministic state-selection rule applied when a node is processed. -/
  step : SlocalView I S → S
  /-- Output extraction from a node's final state. -/
  output : S → O

namespace SlocalAlgorithm

/-- Partial memory state after processing the first `k` nodes of processing order `π`. -/
noncomputable def memAt {V I S O : Type*} [Fintype V] (A : SlocalAlgorithm I S O)
    (G : SimpleGraph V) (id : V → ℕ) (inp : V → I) (π : Fin (Fintype.card V) ≃ V) :
    ℕ → V → Option S
  | 0 => fun _ => none
  | k + 1 =>
    if hk : k < Fintype.card V then
      let m := memAt A G id inp π k
      let v := π ⟨k, hk⟩
      let s := A.step (mkSlocalView G id inp m (A.locality (Fintype.card V)) v)
      fun x => by
        classical
        exact if x = v then some s else m x
    else
      memAt A G id inp π k

theorem memAt_zero {V I S O : Type*} [Fintype V] (A : SlocalAlgorithm I S O)
    (G : SimpleGraph V) (id : V → ℕ) (inp : V → I) (π : Fin (Fintype.card V) ≃ V) (v : V) :
    A.memAt G id inp π 0 v = none := by
  simp [memAt]

theorem memAt_succ_of_lt {V I S O : Type*} [Fintype V] [DecidableEq V]
    (A : SlocalAlgorithm I S O) (G : SimpleGraph V) (id : V → ℕ) (inp : V → I)
    (π : Fin (Fintype.card V) ≃ V) {k : ℕ} (hk : k < Fintype.card V) (x : V) :
    A.memAt G id inp π (k + 1) x =
      if x = π ⟨k, hk⟩ then
        some (A.step (mkSlocalView G id inp (A.memAt G id inp π k)
          (A.locality (Fintype.card V)) (π ⟨k, hk⟩)))
      else A.memAt G id inp π k x := by
  simp only [memAt, hk, ↓reduceDIte]
  by_cases h : x = π ⟨k, hk⟩ <;> simp [h]

theorem memAt_eq_none_of_le {V I S O : Type*} [Fintype V] (A : SlocalAlgorithm I S O)
    (G : SimpleGraph V) (id : V → ℕ) (inp : V → I) (π : Fin (Fintype.card V) ≃ V)
    {k : ℕ} {v : V} (hk : k ≤ (π.symm v).val) :
    A.memAt G id inp π k v = none := by
  induction k with
  | zero => exact memAt_zero A G id inp π v
  | succ k ih =>
    simp only [memAt]
    split_ifs with hlt
    · have hne : v ≠ π ⟨k, hlt⟩ := by
        intro heq
        have := congrArg (fun x => (π.symm x).val) heq
        simp only [Equiv.symm_apply_apply] at this
        omega
      simp only [hne, ↓reduceIte]
      exact ih (by omega)
    · exact ih (by omega)

theorem memAt_step_self {V I S O : Type*} [Fintype V] (A : SlocalAlgorithm I S O)
    (G : SimpleGraph V) (id : V → ℕ) (inp : V → I) (π : Fin (Fintype.card V) ≃ V) (v : V) :
    A.memAt G id inp π ((π.symm v).val + 1) v =
      some (A.step (mkSlocalView G id inp (A.memAt G id inp π (π.symm v).val)
        (A.locality (Fintype.card V)) v)) := by
  have hlt : (π.symm v).val < Fintype.card V := (π.symm v).isLt
  simp only [memAt, hlt, ↓reduceDIte]
  have hv : π ⟨(π.symm v).val, hlt⟩ = v := by simp
  simp [hv]

theorem memAt_stable {V I S O : Type*} [Fintype V] (A : SlocalAlgorithm I S O)
    (G : SimpleGraph V) (id : V → ℕ) (inp : V → I) (π : Fin (Fintype.card V) ≃ V)
    {k : ℕ} {v : V} (hk : (π.symm v).val < k) :
    A.memAt G id inp π k v =
      some (A.step (mkSlocalView G id inp (A.memAt G id inp π (π.symm v).val)
        (A.locality (Fintype.card V)) v)) := by
  induction k with
  | zero => omega
  | succ k ih =>
    by_cases heq : (π.symm v).val = k
    · rw [← heq]
      exact memAt_step_self A G id inp π v
    · have hlt_prev : (π.symm v).val < k := by omega
      simp only [memAt]
      split_ifs with hlt
      · have hne : v ≠ π ⟨k, hlt⟩ := by
          intro h
          have := congrArg (fun x => (π.symm x).val) h
          simp only [Equiv.symm_apply_apply] at this
          omega
        simp only [hne, ↓reduceIte]
        exact ih hlt_prev
      · exact ih hlt_prev

/-- The final internal state stored at node `v` after running `A` in processing order `π`. -/
noncomputable def finalState {V I S O : Type*} [Fintype V] (A : SlocalAlgorithm I S O)
    (G : SimpleGraph V) (id : V → ℕ) (inp : V → I) (π : Fin (Fintype.card V) ≃ V) (v : V) : S :=
  A.step (mkSlocalView G id inp (A.memAt G id inp π (π.symm v).val)
    (A.locality (Fintype.card V)) v)

theorem memAt_eq_some_finalState {V I S O : Type*} [Fintype V] (A : SlocalAlgorithm I S O)
    (G : SimpleGraph V) (id : V → ℕ) (inp : V → I) (π : Fin (Fintype.card V) ≃ V)
    {k : ℕ} {v : V} (hk : (π.symm v).val < k) :
    A.memAt G id inp π k v = some (A.finalState G id inp π v) :=
  memAt_stable A G id inp π hk

theorem memAt_card_eq_some_finalState {V I S O : Type*} [Fintype V] (A : SlocalAlgorithm I S O)
    (G : SimpleGraph V) (id : V → ℕ) (inp : V → I) (π : Fin (Fintype.card V) ≃ V) (v : V) :
    A.memAt G id inp π (Fintype.card V) v = some (A.finalState G id inp π v) :=
  memAt_eq_some_finalState A G id inp π (π.symm v).isLt

/-- Final output of `SlocalAlgorithm` `A` at vertex `v` under processing order `π`. -/
noncomputable def run {V I S O : Type*} [Fintype V] (A : SlocalAlgorithm I S O)
    (G : SimpleGraph V) (id : V → ℕ) (inp : V → I) (π : Fin (Fintype.card V) ≃ V) (v : V) : O :=
  A.output (A.finalState G id inp π v)

theorem finalState_eq {V I S O : Type*} [Fintype V] (A : SlocalAlgorithm I S O)
    (G : SimpleGraph V) (id : V → ℕ) (inp : V → I) (π : Fin (Fintype.card V) ≃ V) (v : V) :
    A.finalState G id inp π v =
      A.step (mkSlocalView G id inp (A.memAt G id inp π (π.symm v).val)
        (A.locality (Fintype.card V)) v) := by
  simp [finalState]

theorem run_eq {V I S O : Type*} [Fintype V] (A : SlocalAlgorithm I S O)
    (G : SimpleGraph V) (id : V → ℕ) (inp : V → I) (π : Fin (Fintype.card V) ≃ V) (v : V) :
    A.run G id inp π v = A.output (A.finalState G id inp π v) := by
  simp [run]

end SlocalAlgorithm

/-- A deterministic `SLOCAL` algorithm solves sinkless orientation if for every finite graph `G`,
injective vertex ID assignment `id`, and adversarial processing order `π`, its output is a valid
sinkless orientation of `G`. -/
def SolvesSinklessSlocal.{uS, uV} {S : Type uS} (A : SlocalAlgorithm Unit S (ℕ → EdgeDir)) : Prop :=
  ∀ {V : Type uV} [Fintype V] (G : SimpleGraph V) (id : V → ℕ),
    Function.Injective id →
    ∀ (π : Fin (Fintype.card V) ≃ V),
      IsLocalSinklessOrientation G id (A.run G id (fun _ => ()) π)

theorem solvesSinklessSlocal_iff.{uS, uV} {S : Type uS}
    (A : SlocalAlgorithm Unit S (ℕ → EdgeDir)) :
    SolvesSinklessSlocal.{uS, uV} A ↔
      ∀ {V : Type uV} [Fintype V] (G : SimpleGraph V) (id : V → ℕ),
        Function.Injective id →
        ∀ (π : Fin (Fintype.card V) ≃ V),
          IsLocalSinklessOrientation G id (A.run G id (fun _ => ()) π) :=
  Iff.rfl

end Papers.arxiv_2108_02655
