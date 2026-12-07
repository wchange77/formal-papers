module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Vizuete, Julien M. Hendrickx,
   "Path-Based Conditions for the Identifiability of Non-additive Nonlinear Networks with Full
   Measurements", arXiv:2510.20537, https://arxiv.org/abs/2510.20537. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Finset.Card
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic
public import TauCeti.Combinatorics.Digraph.ArrowWalk
public import TauCeti.Combinatorics.Network.Menger.SetToSet

/-!
# Core Definitions for Identifiability of Nonlinear Networks (`arXiv:2510.20537`)

Thin spine of core structures, type abbreviations, function-class predicates, graph predicates,
and definitional unfolding lemmas for `Papers.arxiv_2510_20537`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Set TauCeti

namespace Papers.arxiv_2510_20537

variable {V : Type*}

/-- Delay configuration assigning to each ordered pair `(i, j)` a maximum delay `m_{i,j}`. -/
@[ext]
structure DelayConfig (G : Digraph V) where
  /-- Maximum delay `m_{i, j} ∈ ℕ` for the influence of in-neighbor `j` on node `i`. -/
  maxDelay : V → V → ℕ

/-- Index set of delayed in-neighbor inputs `(j, ℓ)` (`G.Adj j i`, `0 ≤ ℓ ≤ m_{i,j}`). -/
abbrev NodeInputIdx (G : Digraph V) (d : DelayConfig G) (i : V) : Type _ :=
  Σ j : {j : V // G.Adj j i}, Fin (d.maxDelay i j.1 + 1)

/-- Finite-dimensional Euclidean input space `ℝ^{m_i}` of node `i`. -/
abbrev NodeInputSpace (G : Digraph V) (d : DelayConfig G) (i : V) : Type _ :=
  NodeInputIdx G d i → ℝ

/-- Collection of node functions `Φ_i : ℝ^{m_i} → ℝ` for every node `i ∈ V`. -/
abbrev NodeDynamics (G : Digraph V) (d : DelayConfig G) : Type _ :=
  ∀ i : V, NodeInputSpace G d i → ℝ

/-- Class $\mathcal{F}^A_i$ (Definition 3): `Φ_i` is real-analytic on all of `ℝ^{m_i}`. -/
def IsAnalyticNodeFn [Fintype V] {G : Digraph V} [DecidableRel G.Adj] {d : DelayConfig G}
    {i : V} (Φi : NodeInputSpace G d i → ℝ) : Prop :=
  AnalyticOnNhd ℝ Φi Set.univ

theorem isAnalyticNodeFn_def [Fintype V] {G : Digraph V} [DecidableRel G.Adj] {d : DelayConfig G}
    {i : V} (Φi : NodeInputSpace G d i → ℝ) :
    IsAnalyticNodeFn Φi = AnalyticOnNhd ℝ Φi Set.univ := rfl

/-- Class $\mathcal{F}^A = \prod_{i \in V} \mathcal{F}^A_i$: every `Φ_i` is real-analytic. -/
def IsAnalyticNodeDynamics [Fintype V] {G : Digraph V} [DecidableRel G.Adj] {d : DelayConfig G}
    (Φ : NodeDynamics G d) : Prop :=
  ∀ i : V, IsAnalyticNodeFn (Φ i)

theorem isAnalyticNodeDynamics_def [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    {d : DelayConfig G} (Φ : NodeDynamics G d) :
    IsAnalyticNodeDynamics Φ = ∀ i : V, IsAnalyticNodeFn (Φ i) := rfl

/-- Assumption 1: every directed edge `j → i` has a non-vanishing
partial derivative for some delay `0 ≤ p ≤ m_{i,j}` and input `x`. -/
def IsValidEdgeDependence [DecidableEq V] {G : Digraph V}
    {d : DelayConfig G} (Φ : NodeDynamics G d) : Prop :=
  ∀ (i j : V) (hji : G.Adj j i),
    ∃ (p : Fin (d.maxDelay i j + 1)) (x : NodeInputSpace G d i),
      fderiv ℝ (Φ i) x (Pi.single ⟨⟨j, hji⟩, p⟩ 1) ≠ 0

theorem isValidEdgeDependence_def [DecidableEq V] {G : Digraph V}
    {d : DelayConfig G} (Φ : NodeDynamics G d) :
    IsValidEdgeDependence Φ = ∀ (i j : V) (hji : G.Adj j i),
      ∃ (p : Fin (d.maxDelay i j + 1)) (x : NodeInputSpace G d i),
        fderiv ℝ (Φ i) x (Pi.single ⟨⟨j, hji⟩, p⟩ 1) ≠ 0 := rfl

/-- External excitation signal `u : V → ℤ → ℝ`. -/
abbrev ExcitationSignal (V : Type*) : Type _ := V → ℤ → ℝ

/-- Excitation signal `u` supported on `Ne` (`u i k = 0` for `i ∉ Ne`). -/
def SupportedOn (Ne : Set V) (u : ExcitationSignal V) : Prop :=
  ∀ i : V, i ∉ Ne → ∀ k : ℤ, u i k = 0

theorem supportedOn_def (Ne : Set V) (u : ExcitationSignal V) :
    SupportedOn Ne u = ∀ i : V, i ∉ Ne → ∀ k : ℤ, u i k = 0 := rfl

/-- Zeroing out non-excited nodes `i ∉ Ne` from `u`. -/
def restrictExcitation (Ne : Set V) [DecidablePred (· ∈ Ne)] (u : ExcitationSignal V) :
    ExcitationSignal V :=
  fun i k ↦ if i ∈ Ne then u i k else 0

theorem restrictExcitation_apply (Ne : Set V) [DecidablePred (· ∈ Ne)] (u : ExcitationSignal V)
    (i : V) (k : ℤ) :
    restrictExcitation Ne u i k = if i ∈ Ne then u i k else 0 := rfl

/-- Edge-level nonlinear function `f_{i, j} : ℝ^{m_{i, j} + 1} → ℝ` (Equation (4)). -/
abbrev EdgeNodeFn (G : Digraph V) (d : DelayConfig G) (i j : V) : Type _ :=
  (Fin (d.maxDelay i j + 1) → ℝ) → ℝ

/-- Family of edge functions `(f_{i, j})_{i ∈ V, j ∈ \mathcal{N}_i}` (Equation (4)). -/
abbrev AdditiveEdgeDynamics (G : Digraph V) (d : DelayConfig G) : Type _ :=
  ∀ i : V, ∀ j : {j : V // G.Adj j i}, EdgeNodeFn G d i j.1

/-- Purely nonlinear function: vanishing value and derivative at `0` (Section 5). -/
def IsPureNonlinearFn {ι : Type*} (f : (ι → ℝ) → ℝ) : Prop :=
  f 0 = 0 ∧ fderiv ℝ f 0 = 0

theorem isPureNonlinearFn_def {ι : Type*} (f : (ι → ℝ) → ℝ) :
    IsPureNonlinearFn f = (f 0 = 0 ∧ fderiv ℝ f 0 = 0) := rfl

/-- Purely nonlinear additive edge-function family (Section 5). -/
def IsPureNonlinearAdditiveDynamics {G : Digraph V} {d : DelayConfig G}
    (F : AdditiveEdgeDynamics G d) : Prop :=
  ∀ i j, IsPureNonlinearFn (F i j)

theorem isPureNonlinearAdditiveDynamics_def {G : Digraph V} {d : DelayConfig G}
    (F : AdditiveEdgeDynamics G d) :
    IsPureNonlinearAdditiveDynamics F = ∀ i j, IsPureNonlinearFn (F i j) := rfl

/-- Index type for delayed edge-delay triples `(i, j, ℓ)` with `G.Adj j i`. -/
abbrev EdgeDelayIdx (G : Digraph V) (d : DelayConfig G) : Type _ :=
  Σ i : V, NodeInputIdx G d i

/-- Index type for the finite-order parameter vector `P = (α_{i,j,ℓ}^{(s)})` (`1 ≤ s ≤ K`). -/
abbrev ParamIdx (G : Digraph V) (d : DelayConfig G) (K : ℕ) : Type _ :=
  EdgeDelayIdx G d × Fin K

/-- Convergent analytic tail `β(x) = x ^ (K + 1) * factor x` with `factor` real-analytic on `ℝ`. -/
@[ext]
structure AnalyticTail (K : ℕ) where
  /-- Residual analytic factor `r : ℝ → ℝ` so that the tail is `x ↦ x ^ (K + 1) * r x`. -/
  factor : ℝ → ℝ
  /-- The residual factor is real-analytic on all of `ℝ`. -/
  analytic : AnalyticOnNhd ℝ factor Set.univ

/-- Definition 4: `PropP` holds $K$-generically for `(G, d)`. -/
def IsKGeneric [Fintype V] {G : Digraph V} [DecidableRel G.Adj] (d : DelayConfig G) (K : ℕ)
    (PropP : (ParamIdx G d K → ℝ) → (EdgeDelayIdx G d → AnalyticTail K) → Prop) : Prop :=
  ∀ β : EdgeDelayIdx G d → AnalyticTail K,
    (volume : Measure (ParamIdx G d K → ℝ)) {α | ¬ PropP α β} = 0

theorem isKGeneric_def [Fintype V] {G : Digraph V} [DecidableRel G.Adj] (d : DelayConfig G) (K : ℕ)
    (PropP : (ParamIdx G d K → ℝ) → (EdgeDelayIdx G d → AnalyticTail K) → Prop) :
    IsKGeneric d K PropP = ∀ β : EdgeDelayIdx G d → AnalyticTail K,
      (volume : Measure (ParamIdx G d K → ℝ)) {α | ¬ PropP α β} = 0 := rfl

/-- Definition 5: `PropFamily` holds generically for `G`. -/
def IsGenericProperty [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (PropFamily : ∀ (d : DelayConfig G) (K : ℕ),
      (ParamIdx G d K → ℝ) → (EdgeDelayIdx G d → AnalyticTail K) → Prop) : Prop :=
  ∃ K : ℕ, 0 < K ∧ ∀ d : DelayConfig G, IsKGeneric d K (PropFamily d K)

theorem isGenericProperty_def [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (PropFamily : ∀ (d : DelayConfig G) (K : ℕ),
      (ParamIdx G d K → ℝ) → (EdgeDelayIdx G d → AnalyticTail K) → Prop) :
    IsGenericProperty G PropFamily =
      ∃ K : ℕ, 0 < K ∧ ∀ d : DelayConfig G, IsKGeneric d K (PropFamily d K) := rfl

/-- Maximum single-edge delay in `(G, d)`. -/
def maxDelayBound [Fintype V] {G : Digraph V} (d : DelayConfig G) : ℕ :=
  Finset.univ.sup fun p : V × V ↦ d.maxDelay p.1 p.2

theorem maxDelayBound_def [Fintype V] {G : Digraph V} (d : DelayConfig G) :
    maxDelayBound d = Finset.univ.sup fun p : V × V ↦ d.maxDelay p.1 p.2 := rfl

/-- Upper bound `|V| * maxDelayBound d` on the causal time lag in a finite DAG `G`. -/
def maxLagBound [Fintype V] {G : Digraph V} (d : DelayConfig G) : ℕ :=
  Fintype.card V * maxDelayBound d

theorem maxLagBound_def [Fintype V] {G : Digraph V} (d : DelayConfig G) :
    maxLagBound d = Fintype.card V * maxDelayBound d := rfl

/-- Vertex type `(i, t)` (`t ≤ maxLagBound d`) of the unfolded digraph $H_v(G)$. -/
abbrev UnfoldedVertex [Fintype V] (G : Digraph V) (d : DelayConfig G) : Type _ :=
  V × Fin (maxLagBound d + 1)

/-- A digraph `G` is weakly connected if `G.toSimpleGraphInclusive` is connected. -/
def IsWeaklyConnected (G : Digraph V) : Prop := G.toSimpleGraphInclusive.Connected

theorem isWeaklyConnected_def (G : Digraph V) :
    IsWeaklyConnected G = G.toSimpleGraphInclusive.Connected := rfl

/-- A digraph `G` is a directed tree (polytree) if it is acyclic and its underlying undirected
graph `G.toSimpleGraphInclusive` is a tree. -/
def IsDirectedTree (G : Digraph V) : Prop :=
  G.IsAcyclic ∧ G.toSimpleGraphInclusive.IsTree

theorem isDirectedTree_def (G : Digraph V) :
    IsDirectedTree G = (G.IsAcyclic ∧ G.toSimpleGraphInclusive.IsTree) := rfl

/-- Class $\mathcal{F}^{\mathrm{Pol}}_i$ (Definition 6): multivariate polynomial node function. -/
def IsPolynomialNodeFn {ι : Type*} (Φi : (ι → ℝ) → ℝ) : Prop :=
  ∃ P : MvPolynomial ι ℝ, ∀ x : ι → ℝ, Φi x = MvPolynomial.eval x P

theorem isPolynomialNodeFn_def {ι : Type*} (Φi : (ι → ℝ) → ℝ) :
    IsPolynomialNodeFn Φi =
      (∃ P : MvPolynomial ι ℝ, ∀ x : ι → ℝ, Φi x = MvPolynomial.eval x P) := rfl

/-- Class $\mathcal{F}^{\mathrm{Pol}}$: every node function `Φ_i` is polynomial. -/
def IsPolynomialNodeDynamics {V : Type*} {G : Digraph V} {d : DelayConfig G}
    (Φ : NodeDynamics G d) : Prop :=
  ∀ i : V, IsPolynomialNodeFn (Φ i)

theorem isPolynomialNodeDynamics_def {V : Type*} {G : Digraph V} {d : DelayConfig G}
    (Φ : NodeDynamics G d) :
    IsPolynomialNodeDynamics Φ = ∀ i : V, IsPolynomialNodeFn (Φ i) := rfl

/-- Definition 7: affine algebraic variety `V(S) = {a ∈ ℝⁿ | ∀ f ∈ S, f(a) = 0}`. -/
def affineAlgebraicVariety {ι : Type*} (S : Set (MvPolynomial ι ℝ)) : Set (ι → ℝ) :=
  {a : ι → ℝ | ∀ f ∈ S, MvPolynomial.eval a f = 0}

@[simp]
theorem mem_affineAlgebraicVariety_iff {ι : Type*}
    {S : Set (MvPolynomial ι ℝ)} {a : ι → ℝ} :
    a ∈ affineAlgebraicVariety S ↔ ∀ f ∈ S, MvPolynomial.eval a f = 0 := Iff.rfl

/-- Finite set of in-neighbors $\mathcal{N}_i = \{j \in V \mid G.\mathrm{Adj}\ j\ i\}$ of `i`. -/
def inNeighborFinset [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (i : V) : Finset V :=
  Finset.univ.filter fun j ↦ G.Adj j i

theorem inNeighborFinset_def [Fintype V] (G : Digraph V) [DecidableRel G.Adj] (i : V) :
    inNeighborFinset G i = Finset.univ.filter fun j ↦ G.Adj j i := rfl

@[simp]
theorem mem_inNeighborFinset [Fintype V] {G : Digraph V} [DecidableRel G.Adj] {i j : V} :
    j ∈ inNeighborFinset G i ↔ G.Adj j i := by simp [inNeighborFinset]

/-- Pairwise vertex-disjoint directed paths from `Ne` covering `inNeighborFinset G i`. -/
def HasVertexDisjointPathsToInNeighbors [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (Ne : Finset V) (i : V) : Prop :=
  ∃ (a : inNeighborFinset G i → V)
    (P : ∀ b : inNeighborFinset G i, ArrowWalk G.AdjHom (a b) b.1),
    (∀ b, a b ∈ Ne) ∧ (∀ b, (P b).IsPath) ∧
    Pairwise fun b₁ b₂ ↦ (P b₁).vertices.Disjoint (P b₂).vertices

theorem hasVertexDisjointPathsToInNeighbors_def [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (Ne : Finset V) (i : V) :
    HasVertexDisjointPathsToInNeighbors G Ne i =
      (∃ (a : inNeighborFinset G i → V)
        (P : ∀ b : inNeighborFinset G i, ArrowWalk G.AdjHom (a b) b.1),
        (∀ b, a b ∈ Ne) ∧ (∀ b, (P b).IsPath) ∧
        Pairwise fun b₁ b₂ ↦ (P b₁).vertices.Disjoint (P b₂).vertices) := rfl

/-- An `A`-`B` disconnecting set `D : Finset V` meets every directed walk from `A` to `B`. -/
def IsDisconnectingSet (G : Digraph V) (A B D : Finset V) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ¬ ReachableAvoiding G.AdjHom (D : Set V) a b

theorem isDisconnectingSet_def (G : Digraph V) (A B D : Finset V) :
    IsDisconnectingSet G A B D =
      (∀ a ∈ A, ∀ b ∈ B, ¬ ReachableAvoiding G.AdjHom (D : Set V) a b) := rfl

/-- Delay configuration obtained from `d` by extending in-neighbor delays at node `i` by `δ`. -/
def extendNodeDelay [DecidableEq V] {G : Digraph V} (d : DelayConfig G) (i : V) (δ : ℕ) :
    DelayConfig G where
  maxDelay v j := if v = i then d.maxDelay v j + δ else d.maxDelay v j

@[simp]
theorem extendNodeDelay_apply [DecidableEq V] {G : Digraph V} (d : DelayConfig G)
    (i : V) (δ : ℕ) (v j : V) :
    (extendNodeDelay d i δ).maxDelay v j =
      if v = i then d.maxDelay v j + δ else d.maxDelay v j := rfl

end Papers.arxiv_2510_20537
