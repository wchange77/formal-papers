module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Candelier, "Graph matching based on
   similarities in structure and attributes", arXiv:2409.20212,
   https://arxiv.org/abs/2409.20212. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.Finset.Sym
public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.Matrix.Hadamard

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Sym.Card

/-!
# Core Definitions for Graph Attributes and Structure Matching (GASM)

This module defines the canonical graph, matching, structural-quality, linear-assignment,
and attribute-distance structures from Section 2 and Section 3 of Raphaël Candelier, *Graph
matching based on similarities in
structure and attributes* (`arXiv:2409.20212`).

## Main definitions

* `UndirectedGraph`: undirected graph without multiple edges, allowing self-loops, together with
  `UndirectedGraph.ofSimpleGraph`, `UndirectedGraph.toDigraph`, `UndirectedGraph.compl`,
  `UndirectedGraph.edgeFinset`, `UndirectedGraph.edgeCount`, `UndirectedGraph.selfLoopCount`,
  `UndirectedGraph.adjMatrix`, and unoriented `UndirectedGraph.incidenceMatrix`.
* Directed graph combinatorics on Mathlib's `Digraph`: `directedEdgeFinset`,
  `directedEdgeCount`, `directedSelfLoopCount`, `directedAdjMatrix`, `sourceMatrix`, and
  `terminusMatrix`.
* Matchings and structural quality: `IsMatchingMatrix`, `embeddingMatchingMatrix`,
  `equivMatchingMatrix`, `discrepancyMatrix`, `directedStructuralQuality`,
  `undirectedStructuralQuality`, `lapScore`, `lapScoreBijection`,
  and `IsOptimalLAP`.
* Attribute distance matrices: `categoricalAttrMatrixNoError`, `categoricalAttrMatrix`,
  `measurableAttrMatrix`, `allOnesMatrix`, and `hadamardProd`.
-/

public section

namespace Papers.arxiv_2409_20212

open Matrix

/-! ### Undirected graphs with optional self-loops (Section 2) -/

/-- An undirected graph without multiple edges, allowing self-loops (Section 2, `main.tex:86`).
Every `SimpleGraph V` embeds as a loopless `UndirectedGraph V` via `ofSimpleGraph`. -/
@[ext]
structure UndirectedGraph (V : Type*) where
  /-- Symmetric adjacency relation on vertices (self-loops `Adj v v` are permitted). -/
  Adj : V → V → Prop
  /-- Symmetry of the adjacency relation. -/
  symm : Std.Symm Adj

namespace UndirectedGraph

variable {V : Type*}

/-- Embed a loopless Mathlib `SimpleGraph V` as an `UndirectedGraph V`. -/
@[expose] def ofSimpleGraph (G : SimpleGraph V) : UndirectedGraph V where
  Adj := G.Adj
  symm := G.symm

/-- View an `UndirectedGraph V` as a symmetric Mathlib `Digraph V`. -/
@[expose] def toDigraph (G : UndirectedGraph V) : Digraph V where
  Adj := G.Adj

/-- The complement of an undirected graph with optional self-loops (`main.tex:282`):
an unordered pair `{u, v}` (including self-loops `{v, v}`) is an edge of `G.compl` iff it is
not an edge of `G`. -/
@[expose] def compl (G : UndirectedGraph V) : UndirectedGraph V where
  Adj u v := ¬ G.Adj u v
  symm := ⟨fun _ _ h h' ↦ h (G.symm.symm _ _ h')⟩

theorem adj_symm (G : UndirectedGraph V) {u v : V} (h : G.Adj u v) : G.Adj v u :=
  G.symm.symm u v h

theorem adj_comm (G : UndirectedGraph V) (u v : V) : G.Adj u v ↔ G.Adj v u :=
  ⟨G.adj_symm, G.adj_symm⟩

theorem ofSimpleGraph_adj (G : SimpleGraph V) (u v : V) :
    (ofSimpleGraph G).Adj u v ↔ G.Adj u v := Iff.rfl

theorem toDigraph_adj (G : UndirectedGraph V) (u v : V) :
    G.toDigraph.Adj u v ↔ G.Adj u v := Iff.rfl

theorem compl_adj (G : UndirectedGraph V) (u v : V) :
    G.compl.Adj u v ↔ ¬ G.Adj u v := Iff.rfl

instance instDecidableRelOfSimpleGraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (ofSimpleGraph G).Adj :=
  inferInstanceAs (DecidableRel G.Adj)

instance instDecidableRelToDigraph (G : UndirectedGraph V) [DecidableRel G.Adj] :
    DecidableRel G.toDigraph.Adj :=
  inferInstanceAs (DecidableRel G.Adj)

instance instDecidableRelCompl (G : UndirectedGraph V) [DecidableRel G.Adj] :
    DecidableRel G.compl.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (¬ G.Adj u v))

/-- Membership of an unordered pair (possibly diagonal, i.e., a self-loop) in the edge set
of an undirected graph `G`. -/
def HasEdge (G : UndirectedGraph V) : Sym2 V → Prop :=
  Sym2.lift ⟨G.Adj, fun u v ↦ propext (G.adj_comm u v)⟩

theorem hasEdge_mk (G : UndirectedGraph V) (u v : V) :
    G.HasEdge s(u, v) ↔ G.Adj u v := by
  rfl

theorem compl_hasEdge (G : UndirectedGraph V) (e : Sym2 V) :
    G.compl.HasEdge e ↔ ¬ G.HasEdge e := by
  induction e using Sym2.ind with
  | _ u v => rfl

instance instDecidablePredHasEdge (G : UndirectedGraph V) [DecidableRel G.Adj] :
    DecidablePred G.HasEdge :=
  fun e ↦
    let f : Sym2 V → Bool :=
      Sym2.lift ⟨fun u v ↦ decide (G.Adj u v),
        fun u v ↦ decide_eq_decide.mpr (G.adj_comm u v)⟩
    decidable_of_iff (f e = true) (by
      induction e using Sym2.ind with
      | _ u v => exact decide_eq_true_iff)

/-- The subtype of edges of `G` as elements of `Sym2 V` (including self-loops `s(v, v)`). -/
abbrev Edge (G : UndirectedGraph V) : Type _ := { e : Sym2 V // G.HasEdge e }

/-- A vertex `u` is isolated in `G` if it has no incident edges (including self-loops),
corresponding to Section 3.6 (`main.tex:369`). -/
def IsIsolated (G : UndirectedGraph V) (u : V) : Prop :=
  ∀ v : V, ¬ G.Adj u v

theorem isIsolated_iff (G : UndirectedGraph V) (u : V) :
    G.IsIsolated u ↔ ∀ v : V, ¬ G.Adj u v := by
  rfl

theorem isIsolated_iff_forall_edge (G : UndirectedGraph V) (u : V) :
    G.IsIsolated u ↔ ∀ e : G.Edge, u ∉ e.1 := by
  constructor
  · intro h ⟨e, he⟩ hu
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact h b he
      · exact h a (G.adj_symm he)
  · intro h v huv
    exact h ⟨s(u, v), huv⟩ (Sym2.mem_mk_left u v)

/-- The finite set of edges of `G` (including self-loops). -/
def edgeFinset (G : UndirectedGraph V) [Fintype V] [DecidableRel G.Adj] :
    Finset (Sym2 V) :=
  Finset.univ.filter G.HasEdge

/-- The number of edges `m` of `G` (including self-loops), as in Section 2 (`main.tex:86`). -/
def edgeCount (G : UndirectedGraph V) [Fintype V] [DecidableRel G.Adj] : ℕ :=
  (G.edgeFinset).card

/-- The number of self-loops `μ` of `G`, as in Section 2 (`main.tex:86`). -/
def selfLoopCount (G : UndirectedGraph V) [Fintype V] [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun v : V ↦ G.Adj v v).card

/-- The set `C(u)` of edges incident to vertex `u` (`main.tex:242`). -/
def incidentEdges (G : UndirectedGraph V) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (u : V) : Finset G.Edge :=
  Finset.univ.filter fun e : G.Edge ↦ u ∈ e.1

/-- The set `D(e)` of vertices incident to edge `e` (`main.tex:242`). -/
def edgeVertices (G : UndirectedGraph V) [Fintype V] [DecidableEq V] (e : G.Edge) : Finset V :=
  Finset.univ.filter fun u : V ↦ u ∈ e.1

/-- The adjacency matrix `Λ` of `G` over `ℝ` (`main.tex:86`). -/
def adjMatrix (G : UndirectedGraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun u v ↦ if G.Adj u v then 1 else 0

/-- The unoriented incidence matrix `R` of `G` over `ℝ` (`\label{eq:def_u_incidence}`,
`main.tex:266-271`): `[R]_{u, e} = 1` if `u ∈ e` and `0` otherwise. -/
def incidenceMatrix (G : UndirectedGraph V) [DecidableEq V] : Matrix V G.Edge ℝ :=
  Matrix.of fun u e ↦ if u ∈ e.1 then 1 else 0

theorem mem_edgeFinset_iff (G : UndirectedGraph V) [Fintype V]
    [DecidableRel G.Adj] (e : Sym2 V) : e ∈ G.edgeFinset ↔ G.HasEdge e := by
  simp [edgeFinset]

theorem edgeCount_eq_card_edgeFinset (G : UndirectedGraph V) [Fintype V]
    [DecidableRel G.Adj] : G.edgeCount = G.edgeFinset.card := by
  rfl

theorem selfLoopCount_eq_card (G : UndirectedGraph V) [Fintype V] [DecidableRel G.Adj] :
    G.selfLoopCount = (Finset.univ.filter fun v : V ↦ G.Adj v v).card := by
  rfl

theorem card_edge_eq_edgeCount (G : UndirectedGraph V) [Fintype V]
    [DecidableRel G.Adj] : Fintype.card G.Edge = G.edgeCount := by
  rw [edgeCount, edgeFinset, Fintype.card_subtype]

theorem mem_incidentEdges_iff (G : UndirectedGraph V) [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] (u : V) (e : G.Edge) : e ∈ G.incidentEdges u ↔ u ∈ e.1 := by
  simp [incidentEdges]

theorem mem_edgeVertices_iff (G : UndirectedGraph V) [Fintype V] [DecidableEq V]
    (e : G.Edge) (u : V) : u ∈ G.edgeVertices e ↔ u ∈ e.1 := by
  simp [edgeVertices]

theorem adjMatrix_apply (G : UndirectedGraph V) [DecidableRel G.Adj] (u v : V) :
    G.adjMatrix u v = if G.Adj u v then 1 else 0 := by
  rfl

theorem adjMatrix_transpose (G : UndirectedGraph V) [DecidableRel G.Adj] :
    G.adjMatrixᵀ = G.adjMatrix := by
  ext u v
  simp only [transpose_apply, adjMatrix_apply, G.adj_comm v u]

theorem incidenceMatrix_apply (G : UndirectedGraph V) [DecidableEq V] (u : V) (e : G.Edge) :
    G.incidenceMatrix u e = if u ∈ e.1 then 1 else 0 := by
  rfl

theorem selfLoopCount_le_edgeCount (G : UndirectedGraph V) [Fintype V]
    [DecidableRel G.Adj] : G.selfLoopCount ≤ G.edgeCount := by
  classical
  rw [selfLoopCount, edgeCount]
  calc (Finset.univ.filter fun v : V ↦ G.Adj v v).card
      = ((Finset.univ.filter fun v : V ↦ G.Adj v v).image Sym2.diag).card :=
        (Finset.card_image_of_injective _ Sym2.diag_injective).symm
    _ ≤ G.edgeFinset.card := by
        apply Finset.card_le_card
        intro e he
        rcases Finset.mem_image.mp he with ⟨v, hv, rfl⟩
        exact (G.mem_edgeFinset_iff _).mpr (Finset.mem_filter.mp hv).2

theorem selfLoopCount_ofSimpleGraph (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] :
    (ofSimpleGraph G).selfLoopCount = 0 := by
  simp [selfLoopCount, ofSimpleGraph]

end UndirectedGraph

/-! ### Directed graph combinatorics on Mathlib's `Digraph` (Sections 2 and 3.4) -/

section DirectedDefs

variable {V : Type*}

/-- The subtype of directed edges `(u, v)` of a Mathlib `Digraph V`. -/
abbrev DirectedEdge (G : Digraph V) : Type _ := { e : V × V // G.Adj e.1 e.2 }

/-- The finite set of directed edges of `G`. -/
def directedEdgeFinset (G : Digraph V) [Fintype V] [DecidableRel G.Adj] : Finset (V × V) :=
  Finset.univ.filter fun e : V × V ↦ G.Adj e.1 e.2

/-- The number of directed edges `m` of `G` (including self-loops), Section 2 (`main.tex:86`). -/
def directedEdgeCount (G : Digraph V) [Fintype V] [DecidableRel G.Adj] : ℕ :=
  (directedEdgeFinset G).card

/-- The number of directed self-loops `μ` of `G`, Section 2 (`main.tex:86`). -/
def directedSelfLoopCount (G : Digraph V) [Fintype V] [DecidableRel G.Adj] : ℕ :=
  (Finset.univ.filter fun v : V ↦ G.Adj v v).card

/-- A vertex `u` is isolated in a directed graph `G` if it has neither outgoing nor incoming
edges (`main.tex:369`). -/
def IsDirectedIsolated (G : Digraph V) (u : V) : Prop :=
  (∀ v : V, ¬ G.Adj u v) ∧ (∀ v : V, ¬ G.Adj v u)

/-- Out-degree of vertex `u` in a directed graph `G`. -/
def directedOutDegree (G : Digraph V) [Fintype V] [DecidableRel G.Adj] (u : V) : ℕ :=
  (Finset.univ.filter fun v : V ↦ G.Adj u v).card

/-- In-degree of vertex `u` in a directed graph `G`. -/
def directedInDegree (G : Digraph V) [Fintype V] [DecidableRel G.Adj] (u : V) : ℕ :=
  (Finset.univ.filter fun v : V ↦ G.Adj v u).card

/-- The adjacency matrix `Λ` of a directed graph `G` over `ℝ` (`main.tex:86`). -/
def directedAdjMatrix (G : Digraph V) [DecidableRel G.Adj] : Matrix V V ℝ :=
  Matrix.of fun u v ↦ if G.Adj u v then 1 else 0

/-- The source-edge incidence matrix `S` of a directed graph `G` (`\label{eq:def_d_ST}`,
`main.tex:322-325`): `[S]_{u, e} = 1` iff `s(e) = u`. -/
def sourceMatrix (G : Digraph V) [DecidableEq V] : Matrix V (DirectedEdge G) ℝ :=
  Matrix.of fun u e ↦ if e.1.1 = u then 1 else 0

/-- The terminus-edge incidence matrix `T` of a directed graph `G` (`\label{eq:def_d_ST}`,
`main.tex:327-331`): `[T]_{u, e} = 1` iff `t(e) = u`. -/
def terminusMatrix (G : Digraph V) [DecidableEq V] : Matrix V (DirectedEdge G) ℝ :=
  Matrix.of fun u e ↦ if e.1.2 = u then 1 else 0

theorem mem_directedEdgeFinset_iff (G : Digraph V) [Fintype V] [DecidableRel G.Adj]
    (e : V × V) : e ∈ directedEdgeFinset G ↔ G.Adj e.1 e.2 := by
  simp [directedEdgeFinset]

theorem directedEdgeCount_eq_card (G : Digraph V) [Fintype V] [DecidableRel G.Adj] :
    directedEdgeCount G = (directedEdgeFinset G).card := by
  rfl

theorem directedSelfLoopCount_eq_card (G : Digraph V) [Fintype V] [DecidableRel G.Adj] :
    directedSelfLoopCount G = (Finset.univ.filter fun v : V ↦ G.Adj v v).card := by
  rfl

theorem isDirectedIsolated_iff (G : Digraph V) (u : V) :
    IsDirectedIsolated G u ↔ (∀ v : V, ¬ G.Adj u v) ∧ (∀ v : V, ¬ G.Adj v u) := by
  rfl

theorem directedOutDegree_eq_card (G : Digraph V) [Fintype V] [DecidableRel G.Adj] (u : V) :
    directedOutDegree G u = (Finset.univ.filter fun v : V ↦ G.Adj u v).card := by
  rfl

theorem directedInDegree_eq_card (G : Digraph V) [Fintype V] [DecidableRel G.Adj] (u : V) :
    directedInDegree G u = (Finset.univ.filter fun v : V ↦ G.Adj v u).card := by
  rfl

theorem card_directedEdge_eq_directedEdgeCount (G : Digraph V) [Fintype V] [DecidableRel G.Adj] :
    Fintype.card (DirectedEdge G) = directedEdgeCount G := by
  rw [directedEdgeCount, directedEdgeFinset, Fintype.card_subtype]

theorem directedAdjMatrix_apply (G : Digraph V) [DecidableRel G.Adj] (u v : V) :
    directedAdjMatrix G u v = if G.Adj u v then 1 else 0 := by
  rfl

theorem sourceMatrix_apply (G : Digraph V) [DecidableEq V] (u : V) (e : DirectedEdge G) :
    sourceMatrix G u e = if e.1.1 = u then 1 else 0 := by
  rfl

theorem terminusMatrix_apply (G : Digraph V) [DecidableEq V] (u : V) (e : DirectedEdge G) :
    terminusMatrix G u e = if e.1.2 = u then 1 else 0 := by
  rfl

end DirectedDefs

/-! ### Matchings, Structural Quality, and LAP Scores (Section 2.3) -/

section MatchingDefs

variable {V_A V_B : Type*}

/-- A real `n_A × n_B` matrix `M` is a binary matching matrix representing a one-to-one
correspondence between a subset of `V_A` and a subset of `V_B` (`main.tex:107-113`):
every entry is `0` or `1`, and each row and column contains at most one `1`. -/
structure IsMatchingMatrix (M : Matrix V_A V_B ℝ) : Prop where
  /-- Every entry is `0` or `1`. -/
  zero_or_one : ∀ i j, M i j = 0 ∨ M i j = 1
  /-- Each vertex in `V_A` is matched to at most one vertex in `V_B`. -/
  row_unique : ∀ i j₁ j₂, M i j₁ = 1 → M i j₂ = 1 → j₁ = j₂
  /-- Each vertex in `V_B` is matched to at most one vertex in `V_A`. -/
  col_unique : ∀ i₁ i₂ j, M i₁ j = 1 → M i₂ j = 1 → i₁ = i₂

/-- Matching matrix induced by an injective matching `f : V_B ↪ V_A` (`n_A ≥ n_B`,
`main.tex:96, 108-113`). -/
def embeddingMatchingMatrix [DecidableEq V_A] (f : V_B ↪ V_A) : Matrix V_A V_B ℝ :=
  Matrix.of fun i j ↦ if f j = i then 1 else 0

/-- Matching matrix induced by a vertex bijection `e : V_A ≃ V_B` (`main.tex:108-113`). -/
def equivMatchingMatrix [DecidableEq V_B] (e : V_A ≃ V_B) : Matrix V_A V_B ℝ :=
  Matrix.of fun i j ↦ if e i = j then 1 else 0

theorem embeddingMatchingMatrix_apply [DecidableEq V_A] (f : V_B ↪ V_A) (i : V_A) (j : V_B) :
    embeddingMatchingMatrix f i j = if f j = i then 1 else 0 := by
  rfl

theorem equivMatchingMatrix_apply [DecidableEq V_B] (e : V_A ≃ V_B) (i : V_A) (j : V_B) :
    equivMatchingMatrix e i j = if e i = j then 1 else 0 := by
  rfl

theorem isMatchingMatrix_embedding [DecidableEq V_A] (f : V_B ↪ V_A) :
    IsMatchingMatrix (embeddingMatchingMatrix f) where
  zero_or_one i j := by
    by_cases h : f j = i <;> simp [embeddingMatchingMatrix_apply, h]
  row_unique i j₁ j₂ h₁ h₂ := by
    have hj₁ : f j₁ = i := by
      by_contra h
      simp [embeddingMatchingMatrix_apply, h] at h₁
    have hj₂ : f j₂ = i := by
      by_contra h
      simp [embeddingMatchingMatrix_apply, h] at h₂
    exact f.injective (hj₁.trans hj₂.symm)
  col_unique i₁ i₂ j h₁ h₂ := by
    have hi₁ : f j = i₁ := by
      by_contra h
      simp [embeddingMatchingMatrix_apply, h] at h₁
    have hi₂ : f j = i₂ := by
      by_contra h
      simp [embeddingMatchingMatrix_apply, h] at h₂
    exact hi₁.symm.trans hi₂

theorem isMatchingMatrix_equiv [DecidableEq V_B] (e : V_A ≃ V_B) :
    IsMatchingMatrix (equivMatchingMatrix e) where
  zero_or_one i j := by
    by_cases h : e i = j <;> simp [equivMatchingMatrix_apply, h]
  row_unique i j₁ j₂ h₁ h₂ := by
    have hj₁ : e i = j₁ := by
      by_contra h
      simp [equivMatchingMatrix_apply, h] at h₁
    have hj₂ : e i = j₂ := by
      by_contra h
      simp [equivMatchingMatrix_apply, h] at h₂
    exact hj₁.symm.trans hj₂
  col_unique i₁ i₂ j h₁ h₂ := by
    have hi₁ : e i₁ = j := by
      by_contra h
      simp [equivMatchingMatrix_apply, h] at h₁
    have hi₂ : e i₂ = j := by
      by_contra h
      simp [equivMatchingMatrix_apply, h] at h₂
    exact e.injective (hi₁.trans hi₂.symm)

/-- The structural discrepancy matrix `Z = Λ_A M - M Λ_B` (`\label{eq:qs_Z}`, `main.tex:118`). -/
def discrepancyMatrix [Fintype V_A] [Fintype V_B]
    (Λ_A : Matrix V_A V_A ℝ) (Λ_B : Matrix V_B V_B ℝ) (M : Matrix V_A V_B ℝ) :
    Matrix V_A V_B ℝ :=
  Λ_A * M - M * Λ_B

theorem discrepancyMatrix_eq [Fintype V_A] [Fintype V_B]
    (Λ_A : Matrix V_A V_A ℝ) (Λ_B : Matrix V_B V_B ℝ) (M : Matrix V_A V_B ℝ) :
    discrepancyMatrix Λ_A Λ_B M = Λ_A * M - M * Λ_B := by
  rfl

/-- The structural quality `q_S` for a pair of directed graphs (`\label{eq:strucural_quality}`,
`main.tex:125-127`). -/
noncomputable def directedStructuralQuality [Fintype V_A] [Fintype V_B]
    (G_A : Digraph V_A) (G_B : Digraph V_B) [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (M : Matrix V_A V_B ℝ) : ℝ :=
  let mA := directedEdgeCount G_A
  let mB := directedEdgeCount G_B
  if mA = 0 ∧ mB = 0 then 0
  else
    let Z := discrepancyMatrix (directedAdjMatrix G_A) (directedAdjMatrix G_B) M
    1 - (Zᵀ * Z).trace / ((mA + mB : ℕ) : ℝ)

theorem directedStructuralQuality_eq [Fintype V_A] [Fintype V_B]
    (G_A : Digraph V_A) (G_B : Digraph V_B) [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (M : Matrix V_A V_B ℝ) :
    directedStructuralQuality G_A G_B M =
      if directedEdgeCount G_A = 0 ∧ directedEdgeCount G_B = 0 then 0
      else
        let Z := discrepancyMatrix (directedAdjMatrix G_A) (directedAdjMatrix G_B) M
        1 - (Zᵀ * Z).trace / ((directedEdgeCount G_A + directedEdgeCount G_B : ℕ) : ℝ) := by
  rfl

/-- The structural quality `q_S` for a pair of undirected graphs with optional self-loops
(`\label{eq:strucural_quality}`, `main.tex:125-129`). -/
noncomputable def undirectedStructuralQuality [Fintype V_A] [Fintype V_B]
    (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (M : Matrix V_A V_B ℝ) : ℝ :=
  let mA := G_A.edgeCount
  let mB := G_B.edgeCount
  let μA := G_A.selfLoopCount
  let μB := G_B.selfLoopCount
  if mA = 0 ∧ mB = 0 then 0
  else
    let Z := discrepancyMatrix G_A.adjMatrix G_B.adjMatrix M
    1 - (Zᵀ * Z).trace / ((2 * (mA + mB) - μA - μB : ℕ) : ℝ)

theorem undirectedStructuralQuality_eq [Fintype V_A] [Fintype V_B]
    (G_A : UndirectedGraph V_A) (G_B : UndirectedGraph V_B)
    [DecidableRel G_A.Adj] [DecidableRel G_B.Adj]
    (M : Matrix V_A V_B ℝ) :
    undirectedStructuralQuality G_A G_B M =
      if G_A.edgeCount = 0 ∧ G_B.edgeCount = 0 then 0
      else
        let Z := discrepancyMatrix G_A.adjMatrix G_B.adjMatrix M
        1 - (Zᵀ * Z).trace /
          ((2 * (G_A.edgeCount + G_B.edgeCount) - G_A.selfLoopCount - G_B.selfLoopCount : ℕ) :
            ℝ) := by
  rfl

/-- Total linear assignment score `∑_{u,v} X_{uv} M_{uv}` of a matching matrix `M` under score
matrix `X` (`main.tex:146, 376`). -/
def lapScore [Fintype V_A] [Fintype V_B]
    (X M : Matrix V_A V_B ℝ) : ℝ :=
  ∑ u : V_A, ∑ v : V_B, X u v * M u v

theorem lapScore_eq [Fintype V_A] [Fintype V_B] (X M : Matrix V_A V_B ℝ) :
    lapScore X M = ∑ u : V_A, ∑ v : V_B, X u v * M u v := by
  rfl

/-- Total linear assignment score `∑_u X_{u, e(u)}` of a bijection `e : V_A ≃ V_B` under score
matrix `X`. -/
def lapScoreBijection [Fintype V_A] (X : Matrix V_A V_B ℝ) (e : V_A ≃ V_B) : ℝ :=
  ∑ u : V_A, X u (e u)

theorem lapScoreBijection_eq [Fintype V_A] (X : Matrix V_A V_B ℝ) (e : V_A ≃ V_B) :
    lapScoreBijection X e = ∑ u : V_A, X u (e u) := by
  rfl

theorem lapScore_equivMatchingMatrix [Fintype V_A] [Fintype V_B] [DecidableEq V_B]
    (X : Matrix V_A V_B ℝ) (e : V_A ≃ V_B) :
    lapScore X (equivMatchingMatrix e) = lapScoreBijection X e := by
  simp [lapScore, lapScoreBijection, equivMatchingMatrix_apply]

/-- A bijection `e : V_A ≃ V_B` is optimal for the linear assignment problem (LAP) on score matrix
`X` if no bijection achieves a strictly greater total score (`main.tex:146, 262, 376`). -/
def IsOptimalLAP [Fintype V_A] (X : Matrix V_A V_B ℝ) (e : V_A ≃ V_B) : Prop :=
  ∀ e' : V_A ≃ V_B, lapScoreBijection X e' ≤ lapScoreBijection X e

theorem isOptimalLAP_iff [Fintype V_A] (X : Matrix V_A V_B ℝ) (e : V_A ≃ V_B) :
    IsOptimalLAP X e ↔ ∀ e' : V_A ≃ V_B, lapScoreBijection X e' ≤ lapScoreBijection X e := by
  rfl

/-- A matching matrix `M` is optimal among all binary matching matrices for score matrix `X`. -/
def IsOptimalMatchingLAP [Fintype V_A] [Fintype V_B]
    (X M : Matrix V_A V_B ℝ) : Prop :=
  IsMatchingMatrix M ∧ ∀ M' : Matrix V_A V_B ℝ, IsMatchingMatrix M' → lapScore X M' ≤ lapScore X M

theorem isOptimalMatchingLAP_iff [Fintype V_A] [Fintype V_B] (X M : Matrix V_A V_B ℝ) :
    IsOptimalMatchingLAP X M ↔
      IsMatchingMatrix M ∧
        ∀ M' : Matrix V_A V_B ℝ, IsMatchingMatrix M' → lapScore X M' ≤ lapScore X M := by
  rfl

end MatchingDefs

/-! ### Attribute Distance Matrices and Hadamard Combination (Section 3.1) -/

section AttributeDefs

variable {α β γ : Type*}

/-- Categorical attribute distance matrix with zero error (`\label{eq:nm_attr_matrix_noerror}`,
`main.tex:193-198`): Kronecker delta `δ_{a(θ), a(θ')}`. -/
def categoricalAttrMatrixNoError [DecidableEq γ] (aA : α → γ) (aB : β → γ) :
    Matrix α β ℝ :=
  Matrix.of fun u v ↦ if aA u = aB v then 1 else 0

/-- Categorical attribute distance matrix with error parameter `ρ` (`\label{eq:nm_attr_matrix}`,
`main.tex:205-210`). -/
noncomputable def categoricalAttrMatrix [DecidableEq γ]
    (aA : α → γ) (aB : β → γ) (ρ : ℝ) : Matrix α β ℝ :=
  Matrix.of fun u v ↦ if aA u = aB v then 1 else Real.exp (-(1 / (2 * ρ ^ 2)))

/-- Measurable real-valued attribute distance matrix with error parameter `ρ`
(`\label{eq:m_attr_matrix}`, `main.tex:216-218`). -/
noncomputable def measurableAttrMatrix (aA : α → ℝ) (aB : β → ℝ) (ρ : ℝ) :
    Matrix α β ℝ :=
  Matrix.of fun u v ↦ Real.exp (-((aA u - aB v) ^ 2 / (2 * ρ ^ 2)))

/-- All-ones matrix `J` of size `α × β` (`main.tex:224-229`), identity for the Hadamard
product. -/
def allOnesMatrix (α β : Type*) : Matrix α β ℝ :=
  Matrix.of fun _ _ ↦ 1

/-- Global vertex or edge distance matrix formed by the iterated Hadamard product
`J ⊙ A_1 ⊙ ⋯ ⊙ A_r` (`\label{eq:attributes_prod}`, `main.tex:224-226`). -/
def hadamardProd (As : List (Matrix α β ℝ)) : Matrix α β ℝ :=
  As.foldl Matrix.hadamard (allOnesMatrix α β)

theorem categoricalAttrMatrixNoError_apply [DecidableEq γ] (aA : α → γ) (aB : β → γ)
    (u : α) (v : β) :
    categoricalAttrMatrixNoError aA aB u v = if aA u = aB v then 1 else 0 := by
  rfl

theorem categoricalAttrMatrix_apply [DecidableEq γ] (aA : α → γ) (aB : β → γ)
    (ρ : ℝ) (u : α) (v : β) :
    categoricalAttrMatrix aA aB ρ u v =
      if aA u = aB v then 1 else Real.exp (-(1 / (2 * ρ ^ 2))) := by
  rfl

theorem measurableAttrMatrix_apply (aA : α → ℝ) (aB : β → ℝ) (ρ : ℝ) (u : α) (v : β) :
    measurableAttrMatrix aA aB ρ u v = Real.exp (-((aA u - aB v) ^ 2 / (2 * ρ ^ 2))) := by
  rfl

theorem allOnesMatrix_apply (u : α) (v : β) : allOnesMatrix α β u v = 1 := by
  rfl

theorem hadamardProd_nil : hadamardProd ([] : List (Matrix α β ℝ)) = allOnesMatrix α β := by
  rfl

theorem hadamardProd_apply (As : List (Matrix α β ℝ)) (u : α) (v : β) :
    hadamardProd As u v = (As.map fun A ↦ A u v).prod := by
  have hgen : ∀ (init : Matrix α β ℝ) (L : List (Matrix α β ℝ)),
      (L.foldl Matrix.hadamard init) u v = init u v * (L.map fun A ↦ A u v).prod := by
    intro init L
    induction L generalizing init with
    | nil => simp
    | cons A L ih =>
      simp only [List.foldl_cons, List.map_cons, List.prod_cons, ih, Matrix.hadamard_apply,
        mul_assoc]
  simpa [hadamardProd, allOnesMatrix_apply] using hgen (allOnesMatrix α β) As

end AttributeDefs

end Papers.arxiv_2409_20212
