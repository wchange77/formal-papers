module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linus Baumgärtner, Adil Chhabra, Marcelo
   Fonseca Faraj, Christian Schulz, "BuffCut: Prioritized Buffered Streaming Graph
   Partitioning", arXiv:2602.21248, https://arxiv.org/abs/2602.21248. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Combinatorics.WeightedCut
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Graph Partitioning, Internal Edge Ratio, and Stream Locality for BuffCut (arXiv:2602.21248)

This module formalizes the foundational graph-partitioning, stream-locality, and batch-locality
concepts from Sections 2.1 and 4 of *BuffCut: Prioritized Buffered Streaming Graph Partitioning*
(`arXiv:2602.21248`), reusing `SimpleGraph` from Mathlib and `Cslib.WeightedCut.cutWeight` from
CslibFrontier.

## Main definitions

* `Papers.arxiv_2602_21248.WeightedGraph`: undirected simple graph with nonnegative node weights
  `c : V → ℝ` and symmetric positive edge weights `ω : V → V → ℝ` (§2.1, `main.tex:153`).
* `Papers.arxiv_2602_21248.blockSet`, `setNodeWeight`, `blockWeight`, `maxBlockWeight`,
  `IsBalanced`: balanced `k`-way graph partitioning (§2.1, `main.tex:154`).
* `Papers.arxiv_2602_21248.cutEdgeFinset`, `edgeCutWeight`, `totalEdgeWeight`, `edgeCutRatio`:
  edge cut objective and edge cut ratio (§2.1, `main.tex:154`; §4, `main.tex:534`).
* `Papers.arxiv_2602_21248.weightedDegree`, `inducedEdgeFinset`, `internalEdgeWeight`,
  `internalEdgeRatio`: Internal Edge Ratio `IER(B)` (§4, Eq. `eq:internal_edge_ratio`,
  `main.tex:535-540`).
* `Papers.arxiv_2602_21248.adjAbsDiffSum`, `sortedNeighborPos`, `aidVertex`, `aidGraph`:
  Neighbor-to-Neighbor Average ID Distance `AID_v` and graph-level `AID` (§2.1, Eq. `aid`,
  `main.tex:167-172`).
* `Papers.arxiv_2602_21248.partialBlock`, `assignedSet`: partial block assignments during
  streaming execution (§2.2, §3.1–3.4).

## Main results

* `Papers.arxiv_2602_21248.two_mul_edgeCutWeight_eq_sum_cutWeight`: exact bridge between `k`-way
  edge cut weight and `Cslib.WeightedCut.cutWeight`.
* `Papers.arxiv_2602_21248.sum_weightedDegree_eq_two_mul_internal_add_cutWeight`: batch
  cut-volume identity `∑_{v ∈ B} d_ω(v) = 2 ω(E(B)) + cutWeight ω B`.
* `Papers.arxiv_2602_21248.internalEdgeRatio_nonneg`, `internalEdgeRatio_le_one`,
  `internalEdgeRatio_add_boundary_eq_one`, `internalEdgeRatio_eq_one_iff`: range and complement
  laws for `IER(B)`.
* `Papers.arxiv_2602_21248.aidVertex_eq_span_div_degree`,
  `aidVertex_ge_of_degree_pos`, `aidVertex_le_span_bound`: telescoping span identity and exact
  locality bounds for `AID_v`.
-/

public section

namespace Papers.arxiv_2602_21248

/-! ### Section 2.1: Weighted Undirected Graphs -/

/-- An undirected weighted simple graph `G = (V, E)` with nonnegative node weights
`c(v) ∈ ℝ≥0` and positive symmetric edge weights `ω(e) ∈ ℝ>0` (represented as a symmetric
weight matrix vanishing on non-edges, matching `Cslib.WeightedCut.cutWeight`).
Formalizes Section 2.1 (`main.tex:153`). -/
@[ext]
structure WeightedGraph (V : Type*) where
  /-- The underlying simple undirected graph `G = (V, E)`. -/
  graph : SimpleGraph V
  /-- Node weight function `c : V → ℝ` with `c(v) ≥ 0`. -/
  nodeWeight : V → ℝ
  /-- Symmetric edge weight matrix `ω : V → V → ℝ`, positive on edges and `0` elsewhere. -/
  edgeWeight : V → V → ℝ
  /-- Every node weight is nonnegative (`c(v) ≥ 0`). -/
  nodeWeight_nonneg : ∀ v, 0 ≤ nodeWeight v
  /-- Edge weights are symmetric (`ω(u, v) = ω(v, u)`). -/
  edgeWeight_symm : ∀ u v, edgeWeight u v = edgeWeight v u
  /-- Edge weights are strictly positive on adjacent pairs (`ω(u, v) > 0` for `{u, v} ∈ E`). -/
  edgeWeight_pos_of_adj : ∀ {u v}, graph.Adj u v → 0 < edgeWeight u v
  /-- Edge weights vanish on non-adjacent pairs. -/
  edgeWeight_eq_zero_of_not_adj : ∀ {u v}, ¬ graph.Adj u v → edgeWeight u v = 0

namespace WeightedGraph

variable {V : Type*} (WG : WeightedGraph V)

/-- Edge weights are nonnegative everywhere. -/
theorem edgeWeight_nonneg (u v : V) : 0 ≤ WG.edgeWeight u v := by
  by_cases h : WG.graph.Adj u v
  · exact le_of_lt (WG.edgeWeight_pos_of_adj h)
  · rw [WG.edgeWeight_eq_zero_of_not_adj h]

/-- Self-pair edge weights vanish because `SimpleGraph` is loopless. -/
@[simp]
theorem edgeWeight_self (v : V) : WG.edgeWeight v v = 0 :=
  WG.edgeWeight_eq_zero_of_not_adj (WG.graph.loopless.irrefl v)

/-- Edge weight is strictly positive if and only if the endpoints are adjacent. -/
theorem edgeWeight_pos_iff (u v : V) : 0 < WG.edgeWeight u v ↔ WG.graph.Adj u v := by
  constructor
  · intro hpos
    by_contra hna
    rw [WG.edgeWeight_eq_zero_of_not_adj hna] at hpos
    exact lt_irrefl 0 hpos
  · exact WG.edgeWeight_pos_of_adj

/-- Undirected edge weight lifted to unordered vertex pairs `Sym2 V`. -/
def sym2Weight : Sym2 V → ℝ :=
  Sym2.lift ⟨WG.edgeWeight, WG.edgeWeight_symm⟩

@[simp]
theorem sym2Weight_mk (u v : V) : WG.sym2Weight s(u, v) = WG.edgeWeight u v := by
  simp only [sym2Weight, Sym2.lift_mk]

/-- Undirected edge weights are nonnegative on every `e : Sym2 V`. -/
theorem sym2Weight_nonneg (e : Sym2 V) : 0 ≤ WG.sym2Weight e := by
  induction e using Sym2.ind with
  | _ u v => exact WG.edgeWeight_nonneg u v

/-- Undirected edge weights are strictly positive on graph edges. -/
theorem sym2Weight_pos_of_mem_edgeSet {e : Sym2 V} (he : e ∈ WG.graph.edgeSet) :
    0 < WG.sym2Weight e := by
  induction e using Sym2.ind with
  | _ u v => exact WG.edgeWeight_pos_of_adj he

/-- Unit-weighted graph (`c(v) = 1`, `ω(e) = 1`), matching the METIS conversion in Section 4
(`main.tex:519`). -/
def unitWeighted (G : SimpleGraph V) [DecidableRel G.Adj] : WeightedGraph V where
  graph := G
  nodeWeight := fun _ ↦ 1
  edgeWeight := fun u v ↦ if G.Adj u v then 1 else 0
  nodeWeight_nonneg := fun _ ↦ zero_le_one
  edgeWeight_symm := fun u v ↦ by
    simp only [G.adj_comm u v]
  edgeWeight_pos_of_adj := fun h ↦ by
    simp only [h, ↓reduceIte, zero_lt_one]
  edgeWeight_eq_zero_of_not_adj := fun h ↦ by
    simp only [h, ↓reduceIte]

@[simp]
theorem unitWeighted_graph (G : SimpleGraph V) [DecidableRel G.Adj] :
    (unitWeighted G).graph = G := by
  simp only [unitWeighted]

@[simp]
theorem unitWeighted_nodeWeight (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (unitWeighted G).nodeWeight v = 1 := by
  simp only [unitWeighted]

@[simp]
theorem unitWeighted_edgeWeight (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    (unitWeighted G).edgeWeight u v = if G.Adj u v then 1 else 0 := by
  simp only [unitWeighted]

/-- Decidable adjacency for a unit-weighted graph transfers from `G`. -/
instance instDecidableRelUnitWeightedAdj (G : SimpleGraph V) [DecidableRel G.Adj] :
    DecidableRel (unitWeighted G).graph.Adj := fun u v ↦ by
  rw [unitWeighted_graph]
  exact inferInstanceAs (Decidable (G.Adj u v))

end WeightedGraph

/-! ### Additive Node Weights and Cut-Edge Predicates -/

section BasicSetDefs

variable {V : Type*}

/-- Additive node weight `c(S) = ∑_{v ∈ S} c(v)` of a vertex subset `S ⊆ V` (§2.1,
`main.tex:153`). -/
def setNodeWeight (WG : WeightedGraph V) (S : Finset V) : ℝ :=
  ∑ v ∈ S, WG.nodeWeight v

theorem setNodeWeight_nonneg (WG : WeightedGraph V) (S : Finset V) :
    0 ≤ setNodeWeight WG S :=
  Finset.sum_nonneg fun v _ ↦ WG.nodeWeight_nonneg v

@[simp]
theorem setNodeWeight_empty (WG : WeightedGraph V) : setNodeWeight WG ∅ = 0 := by
  simp only [setNodeWeight, Finset.sum_empty (f := WG.nodeWeight)]

theorem setNodeWeight_union_of_disjoint [DecidableEq V] (WG : WeightedGraph V) {S T : Finset V}
    (h : Disjoint S T) :
    setNodeWeight WG (S ∪ T) = setNodeWeight WG S + setNodeWeight WG T := by
  simp only [setNodeWeight, Finset.sum_union (f := WG.nodeWeight) h]

/-- Predicate testing whether an unordered edge `e : Sym2 V` crosses distinct blocks of `block`. -/
def isCutEdge {k : ℕ} (block : V → Fin k) : Sym2 V → Prop :=
  Sym2.lift ⟨fun u v ↦ block u ≠ block v, fun _ _ ↦ propext ne_comm⟩

instance instDecidablePredIsCutEdge {k : ℕ} (block : V → Fin k) :
    DecidablePred (isCutEdge block) := fun e ↦
  decidable_of_iff
    (Sym2.lift ⟨fun u v ↦ decide (block u ≠ block v),
      fun u v ↦ by simp only [ne_comm]⟩ e = true)
    (by
      induction e using Sym2.ind with
      | _ u v => simp only [isCutEdge, Sym2.lift_mk, decide_eq_true_eq])

@[simp]
theorem isCutEdge_mk {k : ℕ} (block : V → Fin k) (u v : V) :
    isCutEdge block s(u, v) ↔ block u ≠ block v := by
  simp only [isCutEdge, Sym2.lift_mk]

/-- Predicate testing whether both endpoints of an unordered edge `e : Sym2 V` belong to `B`. -/
def isInternalEdge (B : Finset V) : Sym2 V → Prop :=
  Sym2.lift ⟨fun u v ↦ u ∈ B ∧ v ∈ B, fun _ _ ↦ propext and_comm⟩

instance instDecidablePredIsInternalEdge [DecidableEq V] (B : Finset V) :
    DecidablePred (isInternalEdge B) := fun e ↦
  decidable_of_iff
    (Sym2.lift ⟨fun u v ↦ decide (u ∈ B ∧ v ∈ B),
      fun u v ↦ by simp only [and_comm]⟩ e = true)
    (by
      induction e using Sym2.ind with
      | _ u v => simp only [isInternalEdge, Sym2.lift_mk, decide_eq_true_eq])

@[simp]
theorem isInternalEdge_mk (B : Finset V) (u v : V) :
    isInternalEdge B s(u, v) ↔ u ∈ B ∧ v ∈ B := by
  simp only [isInternalEdge, Sym2.lift_mk]

end BasicSetDefs

/-! ### Balanced `k`-Partitions, Edge Cut, and Internal Edge Ratio -/

section FinitePartitionDefs

variable {V : Type*} [Fintype V]

/-- The `i`-th block `V_i = {v ∈ V | block v = i}` of a total `k`-partition `block : V → Fin k`
(Section 2.1, `main.tex:154`). -/
def blockSet {k : ℕ} (block : V → Fin k) (i : Fin k) : Finset V :=
  Finset.univ.filter fun v ↦ block v = i

@[simp]
theorem mem_blockSet {k : ℕ} {block : V → Fin k} {i : Fin k} {v : V} :
    v ∈ blockSet block i ↔ block v = i := by
  simp only [blockSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Distinct blocks of a `k`-partition are disjoint (`main.tex:154`). -/
theorem pairwiseDisjoint_blockSet {k : ℕ} (block : V → Fin k) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin k)) (blockSet block) := by
  intro i _ j _ hij
  change Disjoint (blockSet block i) (blockSet block j)
  rw [Finset.disjoint_left]
  intro v hvi hvj
  exact hij ((mem_blockSet.mp hvi).symm.trans (mem_blockSet.mp hvj))

/-- The blocks of a `k`-partition cover `V` (`⋃_i V_i = V`, `main.tex:154`). -/
theorem biUnion_blockSet [DecidableEq V] {k : ℕ} (block : V → Fin k) :
    Finset.univ.biUnion (blockSet block) = Finset.univ := by
  ext v
  simp only [Finset.mem_biUnion, Finset.mem_univ, mem_blockSet, true_and, exists_eq']

/-- Weight `c(V_i)` of block `i` under `block` (§2.1, `main.tex:154`). -/
def blockWeight (WG : WeightedGraph V) {k : ℕ} (block : V → Fin k) (i : Fin k) : ℝ :=
  setNodeWeight WG (blockSet block i)

/-- The sum of block weights equals the total node weight `c(V)`. -/
theorem sum_blockWeight (WG : WeightedGraph V) {k : ℕ} (block : V → Fin k) :
    ∑ i : Fin k, blockWeight WG block i = setNodeWeight WG Finset.univ := by
  classical
  unfold blockWeight setNodeWeight
  rw [← Finset.sum_biUnion (f := WG.nodeWeight)
      (fun i _ j _ hij ↦ pairwiseDisjoint_blockSet block trivial trivial hij),
    biUnion_blockSet]

/-- Upper bound `L_max := ⌈(1 + ε) · c(V) / k⌉` on block weight in the balance constraint
(Section 2.1, `main.tex:154`). -/
noncomputable def maxBlockWeight (WG : WeightedGraph V) (k : ℕ) (ε : ℝ) : ℤ :=
  ⌈(1 + ε) * (setNodeWeight WG Finset.univ / (k : ℝ))⌉

/-- A `k`-partition `block` is `ε`-balanced when every block satisfies `c(V_i) ≤ L_max`
(Section 2.1, `main.tex:154`). -/
def IsBalanced (WG : WeightedGraph V) {k : ℕ} (ε : ℝ) (block : V → Fin k) : Prop :=
  ∀ i : Fin k, blockWeight WG block i ≤ (maxBlockWeight WG k ε : ℝ)

/-- Characterization of `IsBalanced` in terms of per-block node weights. -/
theorem isBalanced_iff (WG : WeightedGraph V) {k : ℕ} (ε : ℝ) (block : V → Fin k) :
    IsBalanced WG ε block ↔
      ∀ i : Fin k, blockWeight WG block i ≤ (maxBlockWeight WG k ε : ℝ) := by rfl

omit [Fintype V] in
/-- For a unit-weighted graph, `setNodeWeight` equals subset cardinality. -/
theorem setNodeWeight_unitWeighted (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    setNodeWeight (WeightedGraph.unitWeighted G) S = (S.card : ℝ) := by
  unfold setNodeWeight
  simp only [WeightedGraph.unitWeighted_nodeWeight, Finset.sum_const, nsmul_eq_mul, mul_one]

/-- For a unit-weighted graph, `blockWeight` equals block cardinality. -/
theorem blockWeight_unitWeighted (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (block : V → Fin k) (i : Fin k) :
    blockWeight (WeightedGraph.unitWeighted G) block i = ((blockSet block i).card : ℝ) :=
  setNodeWeight_unitWeighted G (blockSet block i)

/-- For a unit-weighted graph, `maxBlockWeight` equals `⌈(1 + ε) · |V| / k⌉`. -/
theorem maxBlockWeight_unitWeighted (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (ε : ℝ) :
    maxBlockWeight (WeightedGraph.unitWeighted G) k ε =
      ⌈(1 + ε) * ((Fintype.card V : ℝ) / (k : ℝ))⌉ := by
  unfold maxBlockWeight
  rw [setNodeWeight_unitWeighted, Finset.card_univ]

/-- Weighted degree `d_ω(v) = ∑_{u ∈ V} ω(v, u)` of vertex `v` (§4, `main.tex:539`). -/
def weightedDegree (WG : WeightedGraph V) (v : V) : ℝ :=
  ∑ u : V, WG.edgeWeight v u

theorem weightedDegree_nonneg (WG : WeightedGraph V) (v : V) : 0 ≤ weightedDegree WG v :=
  Finset.sum_nonneg fun u _ ↦ WG.edgeWeight_nonneg v u

/-- For a unit-weighted graph, weighted degree equals ordinary combinatorial degree. -/
theorem weightedDegree_unitWeighted (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    weightedDegree (WeightedGraph.unitWeighted G) v = (G.degree v : ℝ) := by
  unfold weightedDegree
  simp only [WeightedGraph.unitWeighted_edgeWeight, Finset.sum_boole,
    SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]

/-- Total undirected edge weight `ω(E) = ∑_{e ∈ E} ω(e)` (§2.1, `main.tex:153`). -/
def totalEdgeWeight (WG : WeightedGraph V) [DecidableRel WG.graph.Adj] : ℝ :=
  ∑ e ∈ WG.graph.edgeFinset, WG.sym2Weight e

theorem totalEdgeWeight_nonneg (WG : WeightedGraph V) [DecidableRel WG.graph.Adj] :
    0 ≤ totalEdgeWeight WG :=
  Finset.sum_nonneg fun e _ ↦ WG.sym2Weight_nonneg e

/-- The set of cut edges `E_cut := {(u, v) ∈ E | block u ≠ block v}` (§2.1, `main.tex:154`). -/
def cutEdgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (block : V → Fin k) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter (isCutEdge block)

/-- Weighted edge cut `ω(E_cut)` of a `k`-partition (§2.1, `main.tex:154`). -/
def edgeCutWeight (WG : WeightedGraph V) [DecidableRel WG.graph.Adj] {k : ℕ}
    (block : V → Fin k) : ℝ :=
  ∑ e ∈ cutEdgeFinset WG.graph block, WG.sym2Weight e

theorem edgeCutWeight_nonneg (WG : WeightedGraph V) [DecidableRel WG.graph.Adj] {k : ℕ}
    (block : V → Fin k) : 0 ≤ edgeCutWeight WG block :=
  Finset.sum_nonneg fun e _ ↦ WG.sym2Weight_nonneg e

theorem edgeCutWeight_le_totalEdgeWeight (WG : WeightedGraph V) [DecidableRel WG.graph.Adj]
    {k : ℕ} (block : V → Fin k) : edgeCutWeight WG block ≤ totalEdgeWeight WG := by
  unfold edgeCutWeight totalEdgeWeight cutEdgeFinset
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun e _ _ ↦
    WG.sym2Weight_nonneg e

/-- Edge cut ratio `ω(E_cut) / ω(E)` used to evaluate solution quality (§4, `main.tex:534`). -/
noncomputable def edgeCutRatio (WG : WeightedGraph V) [DecidableRel WG.graph.Adj] {k : ℕ}
    (block : V → Fin k) : ℝ :=
  edgeCutWeight WG block / totalEdgeWeight WG

/-- The edge cut ratio is always nonnegative. -/
theorem edgeCutRatio_nonneg (WG : WeightedGraph V) [DecidableRel WG.graph.Adj] {k : ℕ}
    (block : V → Fin k) : 0 ≤ edgeCutRatio WG block :=
  div_nonneg (edgeCutWeight_nonneg WG block) (totalEdgeWeight_nonneg WG)

/-- The edge cut ratio is always at most `1`. -/
theorem edgeCutRatio_le_one (WG : WeightedGraph V) [DecidableRel WG.graph.Adj] {k : ℕ}
    (block : V → Fin k) : edgeCutRatio WG block ≤ 1 := by
  unfold edgeCutRatio
  by_cases h0 : totalEdgeWeight WG = 0
  · simp only [h0, div_zero, zero_le_one]
  · have hpos : 0 < totalEdgeWeight WG :=
      lt_of_le_of_ne (totalEdgeWeight_nonneg WG) (Ne.symm h0)
    exact (div_le_one hpos).mpr (edgeCutWeight_le_totalEdgeWeight WG block)

/-- Helper relating sums over `edgeFinset` to ordered-pair sums over `V × V` with factor `2`. -/
theorem two_mul_sum_edgeFinset (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → V → ℝ)
    (hsym : ∀ u v, f u v = f v u) (hzero : ∀ {u v}, ¬ G.Adj u v → f u v = 0) :
    2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hsym⟩ e = ∑ u : V, ∑ v : V, f u v := by
  classical
  have hdart :
      ∑ d : G.Dart, f d.fst d.snd = 2 * ∑ e ∈ G.edgeFinset, Sym2.lift ⟨f, hsym⟩ e := by
    have hfiber :
        ∑ d : G.Dart, f d.fst d.snd =
          ∑ e ∈ G.edgeFinset, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.edge = e),
            f d.fst d.snd :=
      (Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.edge)
        (fun d _ ↦ G.mem_edgeFinset.mpr d.edge_mem) _).symm
    rw [hfiber, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeFinset.mp he
      let d₀ : G.Dart := ⟨(u, v), huv⟩
      have hset :
          Finset.univ.filter (fun d : G.Dart ↦ d.edge = s(u, v)) = {d₀, d₀.symm} := by
        ext d
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · intro h
          have hmem : d ∈ ({d' : G.Dart | d'.edge = d₀.edge} : Finset _) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            exact h
          rw [d₀.edge_fiber] at hmem
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hmem
        · rintro (rfl | rfl)
          · rfl
          · exact d₀.edge_symm
      have hne : d₀ ≠ d₀.symm := fun h ↦ by
        have hfst : u = v := congrArg (fun d : G.Dart ↦ d.fst) h
        exact G.ne_of_adj huv hfst
      rw [hset, Finset.sum_pair hne]
      change f u v + f v u = 2 * f u v
      rw [hsym v u, two_mul]
  rw [← hdart]
  have hsum :
      ∑ d : G.Dart, f d.fst d.snd =
        ∑ u : V, ∑ d ∈ Finset.univ.filter (fun d : G.Dart ↦ d.fst = u), f d.fst d.snd :=
    (Finset.sum_fiberwise_of_maps_to (g := fun d : G.Dart ↦ d.fst)
      (fun _ _ ↦ Finset.mem_univ _) _).symm
  rw [hsum]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [G.dart_fst_fiber u]
  rw [Finset.sum_image (fun x _ y _ hxy ↦ by
    have := congrArg (fun d : G.Dart ↦ d.snd) hxy
    exact Subtype.ext this)]
  have hsplit :
      ∑ v : V, f u v =
        ∑ v ∈ G.neighborFinset u, f u v + ∑ v ∈ Finset.univ \ G.neighborFinset u, f u v := by
    have hsub := Finset.sum_sdiff (s₁ := G.neighborFinset u) (s₂ := Finset.univ)
      (f := fun v ↦ f u v) (Finset.subset_univ _)
    linarith
  rw [hsplit]
  have hzero_rest : ∑ v ∈ Finset.univ \ G.neighborFinset u, f u v = 0 := by
    refine Finset.sum_eq_zero fun v hv ↦ ?_
    have hna : ¬ G.Adj u v := by
      intro hadj
      exact (Finset.mem_sdiff.mp hv).2 ((G.mem_neighborFinset u v).mpr hadj)
    exact hzero hna
  rw [hzero_rest, add_zero]
  refine Finset.sum_bij (fun x _ ↦ x.1)
    (fun x _ ↦ (G.mem_neighborFinset u x.1).mpr x.2)
    (fun x _ y _ h ↦ Subtype.ext h)
    (fun y hy ↦ ⟨⟨y, (G.mem_neighborFinset u y).mp hy⟩, Finset.mem_univ _, rfl⟩)
    (fun _ _ ↦ rfl)

/-- Double total edge weight equals the sum of weighted degrees (weighted handshaking lemma). -/
theorem two_mul_totalEdgeWeight (WG : WeightedGraph V) [DecidableRel WG.graph.Adj] :
    2 * totalEdgeWeight WG = ∑ v : V, weightedDegree WG v :=
  two_mul_sum_edgeFinset WG.graph WG.edgeWeight WG.edgeWeight_symm
    WG.edgeWeight_eq_zero_of_not_adj

/-- Double the `k`-way edge cut weight equals the sum of `Cslib.WeightedCut.cutWeight` over all
`k` blocks. Bridges Section 2.1 (`main.tex:154`) to `Cslib.WeightedCut.cutWeight`. -/
theorem two_mul_edgeCutWeight_eq_sum_cutWeight [DecidableEq V] (WG : WeightedGraph V)
    [DecidableRel WG.graph.Adj] {k : ℕ} (block : V → Fin k) :
    2 * edgeCutWeight WG block =
      ∑ i : Fin k, Cslib.WeightedCut.cutWeight WG.edgeWeight (blockSet block i) := by
  let f : V → V → ℝ := fun u v ↦ if block u ≠ block v then WG.edgeWeight u v else 0
  have hsym : ∀ u v, f u v = f v u := fun u v ↦ by
    dsimp only [f]
    simp only [ne_comm, WG.edgeWeight_symm]
  have hzero : ∀ {u v}, ¬ WG.graph.Adj u v → f u v = 0 := fun hna ↦ by
    dsimp only [f]
    rw [WG.edgeWeight_eq_zero_of_not_adj hna, ite_self]
  have hcut :
      edgeCutWeight WG block = ∑ e ∈ WG.graph.edgeFinset, Sym2.lift ⟨f, hsym⟩ e := by
    unfold edgeCutWeight cutEdgeFinset
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [isCutEdge_mk, WeightedGraph.sym2Weight_mk, Sym2.lift_mk, f]
  rw [hcut, two_mul_sum_edgeFinset WG.graph f hsym hzero]
  have houter :
      ∑ u : V, ∑ v : V, f u v =
        ∑ i : Fin k, ∑ u ∈ blockSet block i, ∑ v : V, f u v := by
    rw [← Finset.sum_biUnion (fun i _ j _ hij ↦
      pairwiseDisjoint_blockSet block trivial trivial hij), biUnion_blockSet]
  rw [houter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  unfold Cslib.WeightedCut.cutWeight
  refine Finset.sum_congr rfl fun u hu ↦ ?_
  have hbu : block u = i := mem_blockSet.mp hu
  have hfilt :
      Finset.univ \ blockSet block i = Finset.univ.filter (fun v : V ↦ block u ≠ block v) := by
    ext v
    simp only [Finset.mem_sdiff, Finset.mem_univ, mem_blockSet, true_and, Finset.mem_filter,
      hbu, ne_comm]
  rw [hfilt, Finset.sum_filter]

/-- Edges induced by a batch `B ⊆ V`: `E(B) := {(u, v) ∈ E | u, v ∈ B}` (§4, `main.tex:535`). -/
def inducedEdgeFinset [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V) :
    Finset (Sym2 V) :=
  G.edgeFinset.filter (isInternalEdge B)

/-- Total weight `ω(E(B))` of edges with both endpoints in `B` (§4, `main.tex:538`). -/
def internalEdgeWeight [DecidableEq V] (WG : WeightedGraph V) [DecidableRel WG.graph.Adj]
    (B : Finset V) : ℝ :=
  ∑ e ∈ inducedEdgeFinset WG.graph B, WG.sym2Weight e

theorem internalEdgeWeight_nonneg [DecidableEq V] (WG : WeightedGraph V)
    [DecidableRel WG.graph.Adj] (B : Finset V) : 0 ≤ internalEdgeWeight WG B :=
  Finset.sum_nonneg fun e _ ↦ WG.sym2Weight_nonneg e

/-- Double internal edge weight equals the ordered sum over `B × B`. -/
theorem two_mul_internalEdgeWeight [DecidableEq V] (WG : WeightedGraph V)
    [DecidableRel WG.graph.Adj] (B : Finset V) :
    2 * internalEdgeWeight WG B = ∑ u ∈ B, ∑ v ∈ B, WG.edgeWeight u v := by
  let f : V → V → ℝ := fun u v ↦ if u ∈ B ∧ v ∈ B then WG.edgeWeight u v else 0
  have hsym : ∀ u v, f u v = f v u := fun u v ↦ by
    dsimp only [f]
    simp only [and_comm, WG.edgeWeight_symm]
  have hzero : ∀ {u v}, ¬ WG.graph.Adj u v → f u v = 0 := fun hna ↦ by
    dsimp only [f]
    rw [WG.edgeWeight_eq_zero_of_not_adj hna, ite_self]
  have hint :
      internalEdgeWeight WG B = ∑ e ∈ WG.graph.edgeFinset, Sym2.lift ⟨f, hsym⟩ e := by
    unfold internalEdgeWeight inducedEdgeFinset
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    induction e using Sym2.ind with
    | _ u v =>
      simp only [isInternalEdge_mk, WeightedGraph.sym2Weight_mk, Sym2.lift_mk, f]
  rw [hint, two_mul_sum_edgeFinset WG.graph f hsym hzero]
  have h1 : ∑ u : V, ∑ v : V, f u v =
      ∑ u ∈ Finset.univ.filter (· ∈ B), ∑ v ∈ Finset.univ.filter (· ∈ B), WG.edgeWeight u v := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases hu : u ∈ B
    · simp only [f, hu, true_and, ↓reduceIte, Finset.sum_filter]
    · simp only [f, hu, false_and, ↓reduceIte, Finset.sum_const_zero]
  simpa only [Finset.filter_mem_eq_inter, Finset.univ_inter] using h1

/-- Batch cut-volume identity: the sum of weighted degrees in a batch `B` equals twice the
internal edge weight plus the boundary cut weight `Cslib.WeightedCut.cutWeight ω B`. -/
theorem sum_weightedDegree_eq_two_mul_internal_add_cutWeight [DecidableEq V]
    (WG : WeightedGraph V) [DecidableRel WG.graph.Adj] (B : Finset V) :
    ∑ v ∈ B, weightedDegree WG v =
      2 * internalEdgeWeight WG B + Cslib.WeightedCut.cutWeight WG.edgeWeight B := by
  rw [two_mul_internalEdgeWeight]
  unfold weightedDegree Cslib.WeightedCut.cutWeight
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  have hsub := Finset.sum_sdiff (s₁ := B) (s₂ := Finset.univ)
    (f := fun v ↦ WG.edgeWeight u v) (Finset.subset_univ B)
  linarith

/-- Internal Edge Ratio `IER(B) := 2 · ω(E(B)) / ∑_{v ∈ B} d_ω(v)` (Section 4,
Eq. `eq:internal_edge_ratio`, `main.tex:538`). Equals `0` when the denominator vanishes. -/
noncomputable def internalEdgeRatio [DecidableEq V] (WG : WeightedGraph V)
    [DecidableRel WG.graph.Adj] (B : Finset V) : ℝ :=
  (2 * internalEdgeWeight WG B) / (∑ v ∈ B, weightedDegree WG v)

/-- The Internal Edge Ratio is always nonnegative (`0 ≤ IER(B)`). -/
theorem internalEdgeRatio_nonneg [DecidableEq V] (WG : WeightedGraph V)
    [DecidableRel WG.graph.Adj] (B : Finset V) : 0 ≤ internalEdgeRatio WG B := by
  unfold internalEdgeRatio
  exact div_nonneg (mul_nonneg zero_le_two (internalEdgeWeight_nonneg WG B))
    (Finset.sum_nonneg fun v _ ↦ weightedDegree_nonneg WG v)

/-- The Internal Edge Ratio is always at most `1` (`IER(B) ≤ 1`). -/
theorem internalEdgeRatio_le_one [DecidableEq V] (WG : WeightedGraph V)
    [DecidableRel WG.graph.Adj] (B : Finset V) : internalEdgeRatio WG B ≤ 1 := by
  unfold internalEdgeRatio
  have hcut : 0 ≤ Cslib.WeightedCut.cutWeight WG.edgeWeight B :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ WG.edgeWeight_nonneg _ _
  have hid := sum_weightedDegree_eq_two_mul_internal_add_cutWeight WG B
  by_cases h0 : ∑ v ∈ B, weightedDegree WG v = 0
  · simp only [h0, div_zero, zero_le_one]
  · have hpos : 0 < ∑ v ∈ B, weightedDegree WG v :=
      lt_of_le_of_ne (Finset.sum_nonneg fun v _ ↦ weightedDegree_nonneg WG v) (Ne.symm h0)
    exact (div_le_one hpos).mpr (by linarith)

/-- Complement identity: when a batch `B` has positive incident edge weight, `IER(B)` plus the
boundary-edge fraction equals `1` (justifying Section 4's interpretation of `IER` as the fraction
of incident edge weight contained entirely within `B`, `main.tex:539-540`). -/
theorem internalEdgeRatio_add_boundary_eq_one [DecidableEq V] (WG : WeightedGraph V)
    [DecidableRel WG.graph.Adj] {B : Finset V} (hpos : 0 < ∑ v ∈ B, weightedDegree WG v) :
    internalEdgeRatio WG B +
      Cslib.WeightedCut.cutWeight WG.edgeWeight B / (∑ v ∈ B, weightedDegree WG v) = 1 := by
  unfold internalEdgeRatio
  rw [← add_div, ← sum_weightedDegree_eq_two_mul_internal_add_cutWeight WG B,
    div_self (ne_of_gt hpos)]

/-- For a batch `B` with positive total weighted degree, `IER(B) = 1` if and only if no edges
cross the boundary of `B` (`cutWeight ω B = 0`). -/
theorem internalEdgeRatio_eq_one_iff [DecidableEq V] (WG : WeightedGraph V)
    [DecidableRel WG.graph.Adj] {B : Finset V} (hpos : 0 < ∑ v ∈ B, weightedDegree WG v) :
    internalEdgeRatio WG B = 1 ↔ Cslib.WeightedCut.cutWeight WG.edgeWeight B = 0 := by
  have hcomp := internalEdgeRatio_add_boundary_eq_one WG hpos
  constructor
  · intro h1
    have hdiv : Cslib.WeightedCut.cutWeight WG.edgeWeight B /
        (∑ v ∈ B, weightedDegree WG v) = 0 := by linarith
    exact (div_eq_zero_iff.mp hdiv).resolve_right (ne_of_gt hpos)
  · intro hcut
    rw [hcut, zero_div, add_zero] at hcomp
    exact hcomp

/-- If `B` is an independent set (no internal edges), then `IER(B) = 0`. -/
theorem internalEdgeRatio_eq_zero_of_indep [DecidableEq V] (WG : WeightedGraph V)
    [DecidableRel WG.graph.Adj] {B : Finset V} (hind : ∀ u ∈ B, ∀ v ∈ B, ¬ WG.graph.Adj u v) :
    internalEdgeRatio WG B = 0 := by
  unfold internalEdgeRatio
  have htwo : 2 * internalEdgeWeight WG B = 0 := by
    rw [two_mul_internalEdgeWeight]
    refine Finset.sum_eq_zero fun u hu ↦ Finset.sum_eq_zero fun v hv ↦ ?_
    exact WG.edgeWeight_eq_zero_of_not_adj (hind u hu v hv)
  rw [htwo, zero_div]

/-! ### Section 2.1: Stream Order Locality (`AID`) -/

/-- Sum of adjacent absolute differences `∑_{i=2}^{d} |u_i - u_{i-1}|` along a list of stream
positions (Eq. `aid`, `main.tex:170`). -/
def adjAbsDiffSum : List ℕ → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => |(b : ℝ) - (a : ℝ)| + adjAbsDiffSum (b :: rest)

@[simp]
theorem adjAbsDiffSum_nil : adjAbsDiffSum [] = 0 := by
  simp only [adjAbsDiffSum]

@[simp]
theorem adjAbsDiffSum_singleton (a : ℕ) : adjAbsDiffSum [a] = 0 := by
  simp only [adjAbsDiffSum]

@[simp]
theorem adjAbsDiffSum_cons_cons (a b : ℕ) (rest : List ℕ) :
    adjAbsDiffSum (a :: b :: rest) = |(b : ℝ) - (a : ℝ)| + adjAbsDiffSum (b :: rest) := by
  simp only [adjAbsDiffSum]

/-- `adjAbsDiffSum` is always nonnegative. -/
theorem adjAbsDiffSum_nonneg (l : List ℕ) : 0 ≤ adjAbsDiffSum l := by
  match l with
  | [] => simp only [adjAbsDiffSum_nil, le_refl]
  | [_] => simp only [adjAbsDiffSum_singleton, le_refl]
  | a :: b :: rest =>
    rw [adjAbsDiffSum_cons_cons]
    exact add_nonneg (abs_nonneg _) (adjAbsDiffSum_nonneg (b :: rest))

/-- Telescoping identity: on any nonempty non-decreasing list `l`, the sum of adjacent absolute
differences equals `l.getLast - l.head`. -/
theorem adjAbsDiffSum_eq_getLast_sub_head {l : List ℕ} (hl : l ≠ [])
    (hsort : l.Pairwise (· ≤ ·)) :
    adjAbsDiffSum l = (l.getLast hl : ℝ) - (l.head hl : ℝ) := by
  match l with
  | [] => exact absurd rfl hl
  | [a] =>
    simp only [adjAbsDiffSum_singleton, List.getLast_singleton, List.head_cons, sub_self]
  | a :: b :: rest =>
    rw [adjAbsDiffSum_cons_cons]
    have hab : a ≤ b := (List.pairwise_cons.mp hsort).1 b (List.mem_cons_self ..)
    have habR : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    rw [abs_of_nonneg (sub_nonneg.mpr habR)]
    have hrest : (b :: rest).Pairwise (· ≤ ·) := (List.pairwise_cons.mp hsort).2
    rw [adjAbsDiffSum_eq_getLast_sub_head (List.cons_ne_nil b rest) hrest]
    simp only [List.head_cons, List.getLast_cons (List.cons_ne_nil b rest)]
    ring

/-- On any strictly increasing list `l` of length `d`, `adjAbsDiffSum l ≥ d - 1`. -/
theorem length_sub_one_le_adjAbsDiffSum {l : List ℕ} (hl : l ≠ [])
    (hstrict : l.Pairwise (· < ·)) :
    ((l.length - 1 : ℕ) : ℝ) ≤ adjAbsDiffSum l := by
  match l with
  | [] => exact absurd rfl hl
  | [a] =>
    simp only [adjAbsDiffSum_singleton, List.length_singleton, Nat.sub_self, Nat.cast_zero, le_refl]
  | a :: b :: rest =>
    rw [adjAbsDiffSum_cons_cons]
    have hab : a < b := (List.pairwise_cons.mp hstrict).1 b (List.mem_cons_self ..)
    have h1 : (1 : ℝ) ≤ |(b : ℝ) - (a : ℝ)| := by
      have hab1 : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast hab
      rw [abs_of_nonneg (by linarith)]
      linarith
    have hrest := length_sub_one_le_adjAbsDiffSum (List.cons_ne_nil b rest)
      (List.pairwise_cons.mp hstrict).2
    have hlen : ((a :: b :: rest).length - 1 : ℕ) = 1 + ((b :: rest).length - 1) := by
      simp only [List.length_cons]
      omega
    rw [hlen, Nat.cast_add, Nat.cast_one]
    linarith

/-- Stream positions of the neighbors of `v` under stream permutation `S : V ≃ Fin |V|`, sorted
in ascending order (`main.tex:167`). -/
def sortedNeighborPos (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V ≃ Fin (Fintype.card V)) (v : V) : List ℕ :=
  ((G.neighborFinset v).image fun u ↦ (S u).val).sort (· ≤ ·)

/-- `sortedNeighborPos G S v` is strictly increasing. -/
theorem pairwise_lt_sortedNeighborPos (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V ≃ Fin (Fintype.card V)) (v : V) :
    (sortedNeighborPos G S v).Pairwise (· < ·) := by
  unfold sortedNeighborPos
  have hle := Finset.pairwise_sort ((G.neighborFinset v).image fun u ↦ (S u).val) (· ≤ ·)
  have hnd := Finset.sort_nodup ((G.neighborFinset v).image fun u ↦ (S u).val) (· ≤ ·)
  exact (hle.and hnd).imp fun ⟨hle', hne⟩ ↦ lt_of_le_of_ne hle' hne

/-- The length of `sortedNeighborPos G S v` equals the degree `d(v)`. -/
theorem length_sortedNeighborPos (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V ≃ Fin (Fintype.card V)) (v : V) :
    (sortedNeighborPos G S v).length = G.degree v := by
  unfold sortedNeighborPos
  rw [Finset.length_sort, Finset.card_image_of_injective _ (fun _ _ h ↦ S.injective (Fin.ext h))]
  exact G.card_neighborFinset_eq_degree v

/-- Every entry of `sortedNeighborPos G S v` is strictly less than `|V|`. -/
theorem mem_sortedNeighborPos_lt (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V ≃ Fin (Fintype.card V)) (v : V) {p : ℕ} (hp : p ∈ sortedNeighborPos G S v) :
    p < Fintype.card V := by
  unfold sortedNeighborPos at hp
  rw [Finset.mem_sort, Finset.mem_image] at hp
  rcases hp with ⟨u, _, rfl⟩
  exact (S u).isLt

/-- Neighbor-to-Neighbor Average ID Distance `AID_v` of vertex `v` under stream order `S`
(Section 2.1, Eq. `aid`, `main.tex:168-171`). -/
noncomputable def aidVertex (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V ≃ Fin (Fintype.card V)) (v : V) : ℝ :=
  adjAbsDiffSum (sortedNeighborPos G S v) / (G.degree v : ℝ)

/-- Graph-level stream locality `AID(G, S) = (1 / |V|) ∑_{v ∈ V} AID_v` (Section 2.1,
`main.tex:172`). -/
noncomputable def aidGraph (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V ≃ Fin (Fintype.card V)) : ℝ :=
  (∑ v : V, aidVertex G S v) / (Fintype.card V : ℝ)

/-- `AID_v` is always nonnegative. -/
theorem aidVertex_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V ≃ Fin (Fintype.card V)) (v : V) : 0 ≤ aidVertex G S v :=
  div_nonneg (adjAbsDiffSum_nonneg _) (Nat.cast_nonneg _)

/-- Graph-level `AID` is always nonnegative. -/
theorem aidGraph_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V ≃ Fin (Fintype.card V)) : 0 ≤ aidGraph G S :=
  div_nonneg (Finset.sum_nonneg fun v _ ↦ aidVertex_nonneg G S v) (Nat.cast_nonneg _)

/-- Telescoping span identity for `AID_v`: when `d(v) ≥ 1`, `AID_v` equals the stream-position
span `(max_{u ∈ N(v)} S(u) - min_{u ∈ N(v)} S(u)) / d(v)`. -/
theorem aidVertex_eq_span_div_degree (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V ≃ Fin (Fintype.card V)) {v : V} (hd : 0 < G.degree v) :
    let l := sortedNeighborPos G S v
    have hl : l ≠ [] := List.ne_nil_of_length_pos (by rwa [length_sortedNeighborPos])
    aidVertex G S v = ((l.getLast hl : ℝ) - (l.head hl : ℝ)) / (G.degree v : ℝ) := by
  intro l hl
  unfold aidVertex
  have hle : l.Pairwise (· ≤ ·) := (pairwise_lt_sortedNeighborPos G S v).imp le_of_lt
  rw [adjAbsDiffSum_eq_getLast_sub_head hl hle]

/-- Locality lower bound: every node with `d(v) ≥ 1` has `AID_v ≥ (d(v) - 1) / d(v)`
(achieved when all neighbors appear in a contiguous block of the stream). -/
theorem aidVertex_ge_of_degree_pos (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V ≃ Fin (Fintype.card V)) {v : V} (hd : 0 < G.degree v) :
    ((G.degree v - 1 : ℕ) : ℝ) / (G.degree v : ℝ) ≤ aidVertex G S v := by
  unfold aidVertex
  have hl : sortedNeighborPos G S v ≠ [] :=
    List.ne_nil_of_length_pos (by rwa [length_sortedNeighborPos])
  have h := length_sub_one_le_adjAbsDiffSum hl (pairwise_lt_sortedNeighborPos G S v)
  rw [length_sortedNeighborPos] at h
  exact div_le_div_of_nonneg_right h (Nat.cast_nonneg _)

/-- Locality upper bound: every node with `d(v) ≥ 1` has `AID_v ≤ (|V| - 1) / d(v)`. -/
theorem aidVertex_le_span_bound (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : V ≃ Fin (Fintype.card V)) {v : V} (hd : 0 < G.degree v) :
    aidVertex G S v ≤ ((Fintype.card V - 1 : ℕ) : ℝ) / (G.degree v : ℝ) := by
  have hspan := aidVertex_eq_span_div_degree G S hd
  dsimp only at hspan
  rw [hspan]
  set l := sortedNeighborPos G S v
  have hl : l ≠ [] := List.ne_nil_of_length_pos (by rwa [length_sortedNeighborPos])
  have hlast : l.getLast hl < Fintype.card V :=
    mem_sortedNeighborPos_lt G S v (List.getLast_mem hl)
  have hle : l.getLast hl ≤ Fintype.card V - 1 := Nat.le_sub_one_of_lt hlast
  have hnum : (l.getLast hl : ℝ) - (l.head hl : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by
    have h1 : (l.getLast hl : ℝ) ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := Nat.cast_le.mpr hle
    have h2 : (0 : ℝ) ≤ (l.head hl : ℝ) := Nat.cast_nonneg _
    linarith
  exact div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)

/-! ### Partial Block Assignments -/

/-- The vertices currently assigned to block `i` under a partial assignment
`assign : V → Option (Fin k)`. -/
def partialBlock {k : ℕ} (assign : V → Option (Fin k)) (i : Fin k) : Finset V :=
  Finset.univ.filter fun u ↦ assign u = some i

@[simp]
theorem mem_partialBlock {k : ℕ} {assign : V → Option (Fin k)} {i : Fin k} {u : V} :
    u ∈ partialBlock assign i ↔ assign u = some i := by
  simp only [partialBlock, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Distinct partial blocks are pairwise disjoint. -/
theorem pairwiseDisjoint_partialBlock {k : ℕ} (assign : V → Option (Fin k)) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin k)) (partialBlock assign) := by
  intro i _ j _ hij
  change Disjoint (partialBlock assign i) (partialBlock assign j)
  rw [Finset.disjoint_left]
  intro u hui huj
  have hi := mem_partialBlock.mp hui
  have hj := mem_partialBlock.mp huj
  exact hij (Option.some.inj (hi.symm.trans hj))

/-- The set of all vertices assigned to some block under `assign : V → Option (Fin k)`. -/
def assignedSet {k : ℕ} (assign : V → Option (Fin k)) : Finset V :=
  Finset.univ.filter fun u ↦ (assign u).isSome

@[simp]
theorem mem_assignedSet {k : ℕ} {assign : V → Option (Fin k)} {u : V} :
    u ∈ assignedSet assign ↔ (assign u).isSome := by
  simp only [assignedSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The assigned set equals the disjoint union of all `k` partial blocks. -/
theorem biUnion_partialBlock [DecidableEq V] {k : ℕ} (assign : V → Option (Fin k)) :
    Finset.univ.biUnion (partialBlock assign) = assignedSet assign := by
  ext u
  simp only [Finset.mem_biUnion, Finset.mem_univ, mem_partialBlock, true_and, mem_assignedSet,
    Option.isSome_iff_exists]

end FinitePartitionDefs

attribute [nolint defsWithUnderscore] WeightedGraph WeightedGraph.graph
  WeightedGraph.nodeWeight WeightedGraph.edgeWeight WeightedGraph.unitWeighted
  WeightedGraph.instDecidableRelUnitWeightedAdj WeightedGraph.sym2Weight weightedDegree
  totalEdgeWeight setNodeWeight isCutEdge instDecidablePredIsCutEdge cutEdgeFinset
  edgeCutWeight blockSet blockWeight maxBlockWeight IsBalanced edgeCutRatio isInternalEdge
  instDecidablePredIsInternalEdge inducedEdgeFinset internalEdgeWeight internalEdgeRatio
  sortedNeighborPos adjAbsDiffSum aidVertex aidGraph assignedSet partialBlock

end Papers.arxiv_2602_21248
