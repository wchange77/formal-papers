module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Navid Noroozi, "Distributed Multi-Step Model Predictive Control for Consensus",
arXiv:2602.14714 (v1), https://arxiv.org/abs/2602.14714. Original paper copyright (c) 2026 Navid
Noroozi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.MaxMinFlooding
public import Mathlib.Analysis.Convex.Intrinsic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Centroid
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Preliminaries for Distributed Multi-Step MPC Consensus

This module establishes the foundational mathematical notions and geometric lemmas for
*Distributed Multi-Step Model Predictive Control for Consensus* (Navid Noroozi,
`arXiv:2602.14714`):

1. **Comparison function classes** (`namespace Dynamics`): class $\mathcal{KL}$ comparison
   functions (`Dynamics.IsClassKL`) built on canonical `ODE.IsClassK` and `ODE.IsClassKInf`
   (`PaperLib.Analysis.ODE.ControlBarrier`).
2. **Directed graphs and joint spanning-tree connectivity** (`namespace Digraph`): in-neighbor
   sets, finite-window and tail union digraphs, directed spanning trees, bounded-window joint
   spanning-tree connectivity, reachability cuts, the two-disjoint in-closed components
   characterization when no directed spanning tree exists, and joint connectivity of the
   complete loopless digraph `(⊤ : SimpleGraph (Fin ℓ)).toDigraph`.
3. **Multi-agent geometry and disagreement diameter** (`namespace Dynamics`): the product
   Euclidean state space `AgentState ℓ d`, consensus subspace `consensusSet`, local neighbor
   hulls via `_root_.Digraph.closedInNeighbors`, local barycenters, global hull, finite
   convex-hull intrinsic interior and intrinsic frontier geometry, and the disagreement diameter
   `disagreementDiam`.
4. **Set-Lyapunov properties and asymptotic consensus** (`namespace Dynamics`): positivity,
   global Lipschitz continuity, norm-equivalence bounds with respect to `consensusSet`, and the
   definition of asymptotic consensus.

## Main declarations

- **Comparison functions (`namespace Dynamics`)**: `IsClassKL`
  (on `ODE.IsClassK`/`ODE.IsClassKInf`).
- **Digraphs (`namespace Digraph`)**: `inNeighbors`, `unionWindow`, `unionFrom`,
  `HasDirectedSpanningTree`, `HasJointSpanningTree`, `exists_adj_of_hasDirectedSpanningTree`,
  `exists_two_disjoint_inClosed_of_not_hasDirectedSpanningTree`,
  `hasJointSpanningTree_top_toDigraph`.
- **Multi-agent hulls and intrinsic geometry (`namespace Dynamics`)**: `AgentState`,
  `consensusSet`, `constAgentState`, `localBarycenter`, `globalMean`, `localHull`, `globalHull`,
  `disagreementDiam`, `diam_convexHull_finset_image`,
  `posWeight_convexComb_mem_intrinsicInterior`, `localBarycenter_mem_intrinsicInterior_localHull`,
  `nonempty_intrinsicFrontier_of_nontrivial`, `infDist_intrinsicFrontier_pos_iff`,
  `localHull_nontrivial_iff`, `localHull_eq_singleton_of_forall_eq`.
- **Lyapunov candidate and asymptotic consensus (`namespace Dynamics`)**:
  `disagreementDiam_eq_zero_iff`, `lipschitzWith_disagreementDiam`, `infDist_consensusSet_eq`,
  `disagreementDiam_bounds`, `AchievesAsymptoticConsensus`,
  `achievesAsymptoticConsensus_iff_limsup_eq_zero`.

## Source correspondence

- Section 2 (Comparison function classes, lines 273–278): `ODE.IsClassK`,
  `ODE.IsClassKInf` (`PaperLib.Analysis.ODE.ControlBarrier`), `Dynamics.IsClassKL`.
- Section 3.1 (`\label{subsec:graph_stability}`, Assumption `\label{ass:joint_tree}`):
  `Digraph.inNeighbors`, `Digraph.unionWindow`, `Digraph.HasDirectedSpanningTree`,
  `Digraph.HasJointSpanningTree`.
- Section 3.2: `_root_.Digraph.closedInNeighbors`
  (`PaperLib.Combinatorics.Digraph.MaxMinFlooding`), `Dynamics.localBarycenter`.
- Section 3.3: `Dynamics.consensusSet`,
  `Dynamics.localHull`, `Dynamics.globalHull`, `Dynamics.disagreementDiam`.
- Lemma `\label{lem:V_props}`: `Dynamics.disagreementDiam_eq_zero_iff`,
  `Dynamics.disagreementDiam_pos_iff`, `Dynamics.lipschitzWith_disagreementDiam`,
  `Dynamics.continuous_disagreementDiam`, `Dynamics.infDist_consensusSet_eq`,
  `Dynamics.disagreementDiam_bounds`.
- Definition `\label{def:asymp_consensus}`: `Dynamics.AchievesAsymptoticConsensus`,
  `Dynamics.achievesAsymptoticConsensus_iff_limsup_eq_zero`.

## Formalization notes

None.
-/

@[expose] public section

open Filter Set Topology

namespace Papers.arxiv_2602_14714

/-! ## 1. Comparison Function Classes -/

namespace Dynamics

/-- A function `β : ℝ → ℝ → ℝ` belongs to the paper's class $\mathcal{KL}$ if `s ↦ β s t` is in
canonical `ODE.IsClassK` for every `t ≥ 0` and `t ↦ β s t` tends to `0` as `t → +∞` for every
`s ≥ 0` (note: the paper does not impose `AntitoneOn` in `t`, distinguishing this from
`ODE.IsClassKL`). -/
def IsClassKL (β : ℝ → ℝ → ℝ) : Prop :=
  (∀ t ≥ 0, ODE.IsClassK (fun s ↦ β s t)) ∧ (∀ s ≥ 0, Tendsto (fun t ↦ β s t) atTop (𝓝 0))
theorem isClassKL_def (β : ℝ → ℝ → ℝ) :
    IsClassKL β = ((∀ t ≥ 0, ODE.IsClassK (fun s ↦ β s t)) ∧
      (∀ s ≥ 0, Tendsto (fun t ↦ β s t) atTop (𝓝 0))) := rfl
@[simp] theorem isClassKL_iff {β : ℝ → ℝ → ℝ} :
    IsClassKL β ↔ (∀ t ≥ 0, ODE.IsClassK (fun s ↦ β s t)) ∧
      (∀ s ≥ 0, Tendsto (fun t ↦ β s t) atTop (𝓝 0)) := Iff.rfl

namespace IsClassKL
variable {β : ℝ → ℝ → ℝ}
theorem isClassK (h : IsClassKL β) {t : ℝ} (ht : 0 ≤ t) : ODE.IsClassK (fun s ↦ β s t) :=
  h.1 t ht
theorem continuousOn (h : IsClassKL β) {t : ℝ} (ht : 0 ≤ t) :
    ContinuousOn (fun s ↦ β s t) (Ici 0) := (h.isClassK ht).continuousOn
theorem strictMonoOn (h : IsClassKL β) {t : ℝ} (ht : 0 ≤ t) :
    StrictMonoOn (fun s ↦ β s t) (Ici 0) := (h.isClassK ht).strictMonoOn
theorem map_zero (h : IsClassKL β) {t : ℝ} (ht : 0 ≤ t) : β 0 t = 0 := (h.isClassK ht).map_zero
theorem nonneg_of_nonneg (h : IsClassKL β) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) : 0 ≤ β s t :=
  (h.isClassK ht).nonneg hs
theorem pos_of_pos (h : IsClassKL β) {s t : ℝ} (hs : 0 < s) (ht : 0 ≤ t) : 0 < β s t :=
  (h.isClassK ht).pos hs
theorem tendsto_zero (h : IsClassKL β) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun t ↦ β s t) atTop (𝓝 0) := h.2 s hs
end IsClassKL

end Dynamics

/-! ## 2. Directed Graphs and Joint Spanning-Tree Connectivity -/

namespace Digraph

/-- The finite set of in-neighbors of vertex `i` in a digraph on `Fin ℓ`. -/
noncomputable def inNeighbors {ℓ : ℕ} (G : _root_.Digraph (Fin ℓ)) (i : Fin ℓ) : Finset (Fin ℓ) :=
  @Finset.filter (Fin ℓ) (fun k ↦ G.Adj k i) (Classical.decPred _) Finset.univ
theorem inNeighbors_def {ℓ : ℕ} (G : _root_.Digraph (Fin ℓ)) (i : Fin ℓ) :
    inNeighbors G i =
      @Finset.filter (Fin ℓ) (fun k ↦ G.Adj k i) (Classical.decPred _) Finset.univ := rfl
@[simp] theorem mem_inNeighbors_iff {ℓ : ℕ} (G : _root_.Digraph (Fin ℓ)) (i k : Fin ℓ) :
    k ∈ inNeighbors G i ↔ G.Adj k i := by simp [inNeighbors]

/-- The union digraph over the bounded window `[j, j + B)`. -/
def unionWindow {ℓ : ℕ} (G : ℕ → _root_.Digraph (Fin ℓ)) (j B : ℕ) :
    _root_.Digraph (Fin ℓ) where
  Adj u v := ∃ s ∈ Finset.Ico j (j + B), (G s).Adj u v
theorem unionWindow_def {ℓ : ℕ} (G : ℕ → _root_.Digraph (Fin ℓ)) (j B : ℕ) :
    unionWindow G j B = ⟨fun u v ↦ ∃ s ∈ Finset.Ico j (j + B), (G s).Adj u v⟩ := rfl
@[simp] theorem unionWindow_adj {ℓ : ℕ} (G : ℕ → _root_.Digraph (Fin ℓ)) (j B : ℕ)
    (u v : Fin ℓ) :
    (unionWindow G j B).Adj u v ↔ ∃ s ∈ Finset.Ico j (j + B), (G s).Adj u v := Iff.rfl

/-- The union digraph over all times `s ≥ j₀`. -/
def unionFrom {ℓ : ℕ} (G : ℕ → _root_.Digraph (Fin ℓ)) (j₀ : ℕ) : _root_.Digraph (Fin ℓ) where
  Adj u v := ∃ s ≥ j₀, (G s).Adj u v
theorem unionFrom_def {ℓ : ℕ} (G : ℕ → _root_.Digraph (Fin ℓ)) (j₀ : ℕ) :
    unionFrom G j₀ = ⟨fun u v ↦ ∃ s ≥ j₀, (G s).Adj u v⟩ := rfl
@[simp] theorem unionFrom_adj {ℓ : ℕ} (G : ℕ → _root_.Digraph (Fin ℓ)) (j₀ : ℕ) (u v : Fin ℓ) :
    (unionFrom G j₀).Adj u v ↔ ∃ s ≥ j₀, (G s).Adj u v := Iff.rfl

/-- A digraph `D` has a directed spanning tree if some root vertex reaches every vertex along a
directed walk. -/
def HasDirectedSpanningTree {V : Type*} (D : _root_.Digraph V) : Prop :=
  ∃ r : V, ∀ v : V, Relation.ReflTransGen D.Adj r v
theorem hasDirectedSpanningTree_def {V : Type*} (D : _root_.Digraph V) :
    HasDirectedSpanningTree D = (∃ r : V, ∀ v : V, Relation.ReflTransGen D.Adj r v) := rfl
@[simp] theorem hasDirectedSpanningTree_iff {V : Type*} {D : _root_.Digraph V} :
    HasDirectedSpanningTree D ↔ ∃ r : V, ∀ v : V, Relation.ReflTransGen D.Adj r v := Iff.rfl

/-- A time-varying digraph sequence `G` has joint spanning-tree connectivity over window `B` if
`0 < B` and every window union graph `unionWindow G j B` contains a directed spanning tree. -/
def HasJointSpanningTree {ℓ : ℕ} (G : ℕ → _root_.Digraph (Fin ℓ)) (B : ℕ) : Prop :=
  0 < B ∧ ∀ j : ℕ, HasDirectedSpanningTree (unionWindow G j B)
theorem hasJointSpanningTree_def {ℓ : ℕ} (G : ℕ → _root_.Digraph (Fin ℓ)) (B : ℕ) :
    HasJointSpanningTree G B = (0 < B ∧ ∀ j : ℕ, HasDirectedSpanningTree (unionWindow G j B)) :=
  rfl
@[simp] theorem hasJointSpanningTree_iff {ℓ : ℕ} {G : ℕ → _root_.Digraph (Fin ℓ)} {B : ℕ} :
    HasJointSpanningTree G B ↔ 0 < B ∧ ∀ j : ℕ, HasDirectedSpanningTree (unionWindow G j B) :=
  Iff.rfl

/-- If a vertex `r` reaches every vertex in `D`, then any nonempty finite set `S` not containing
`r` has an incoming directed edge from outside `S`. -/
theorem exists_adj_of_hasDirectedSpanningTree {V : Type*} {D : _root_.Digraph V} {r : V}
    (hr : ∀ v : V, Relation.ReflTransGen D.Adj r v) {S : Finset V} (hrS : r ∉ S)
    (hS : S.Nonempty) : ∃ u ∉ S, ∃ v ∈ S, D.Adj u v := by
  classical
  obtain ⟨w, hwS⟩ := hS
  have hwalk : ∀ {a b : V}, Relation.ReflTransGen D.Adj a b → a ∉ S → b ∈ S →
      ∃ u ∉ S, ∃ v ∈ S, D.Adj u v := by
    intro a b hab ha hb
    induction hab with
    | refl => exact absurd hb ha
    | @tail x y _ hxy ih =>
      by_cases hx : x ∈ S
      · exact ih hx
      · exact ⟨x, hx, y, hb, hxy⟩
  exact hwalk (hr w) hrS hwS

private noncomputable def ancestorSet {ℓ : ℕ} (D : _root_.Digraph (Fin ℓ)) (x : Fin ℓ) :
    Finset (Fin ℓ) :=
  @Finset.filter (Fin ℓ) (fun u ↦ Relation.ReflTransGen D.Adj u x) (Classical.decPred _)
    Finset.univ

private lemma mem_ancestorSet_iff {ℓ : ℕ} (D : _root_.Digraph (Fin ℓ)) (x u : Fin ℓ) :
    u ∈ ancestorSet D x ↔ Relation.ReflTransGen D.Adj u x := by simp [ancestorSet]

private lemma ancestorSet_inClosed {ℓ : ℕ} (D : _root_.Digraph (Fin ℓ)) (x u v : Fin ℓ)
    (huv : D.Adj u v) (hv : v ∈ ancestorSet D x) : u ∈ ancestorSet D x :=
  (mem_ancestorSet_iff D x u).2 (Relation.ReflTransGen.head huv ((mem_ancestorSet_iff D x v).1 hv))

/-- If a digraph `D` on a nonempty finite vertex set `Fin ℓ` (`0 < ℓ`) does not contain a directed
spanning tree, then there exist two nonempty disjoint in-closed vertex sets `S` and `T`. -/
theorem exists_two_disjoint_inClosed_of_not_hasDirectedSpanningTree {ℓ : ℕ} (hℓ : 0 < ℓ)
    {D : _root_.Digraph (Fin ℓ)} (hno : ¬ HasDirectedSpanningTree D) :
    ∃ S T : Finset (Fin ℓ), S.Nonempty ∧ T.Nonempty ∧ Disjoint S T ∧
      (∀ u v, D.Adj u v → v ∈ S → u ∈ S) ∧ (∀ u v, D.Adj u v → v ∈ T → u ∈ T) := by
  classical
  have huniv : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
  obtain ⟨x, -, hx_min⟩ :=
    Finset.exists_min_image Finset.univ (fun v ↦ (ancestorSet D v).card) huniv
  have hnot_all : ¬ ∀ v : Fin ℓ, Relation.ReflTransGen D.Adj x v := fun hall ↦ hno ⟨x, hall⟩
  push Not at hnot_all
  obtain ⟨w, hxw⟩ := hnot_all
  -- By minimality of `ancestorSet D x`, `x` reaches every vertex in `ancestorSet D x`.
  have hS_sub_reach : ∀ u ∈ ancestorSet D x, Relation.ReflTransGen D.Adj x u := by
    intro u hu
    have hsub : ancestorSet D u ⊆ ancestorSet D x := fun z hz ↦ by
      rw [mem_ancestorSet_iff] at hu hz ⊢
      exact hz.trans hu
    have heq : ancestorSet D u = ancestorSet D x :=
      Finset.eq_of_subset_of_card_le hsub (hx_min u (Finset.mem_univ u))
    have hx_mem : x ∈ ancestorSet D x := (mem_ancestorSet_iff D x x).2 .refl
    rwa [← heq, mem_ancestorSet_iff] at hx_mem
  -- Any vertex `w` unreachable from `x` has `ancestorSet D w` disjoint from `ancestorSet D x`.
  have hdisj : Disjoint (ancestorSet D x) (ancestorSet D w) := by
    rw [Finset.disjoint_left]
    intro z hzx hzw
    exact hxw ((hS_sub_reach z hzx).trans ((mem_ancestorSet_iff D w z).1 hzw))
  exact ⟨ancestorSet D x, ancestorSet D w,
    ⟨x, (mem_ancestorSet_iff D x x).2 .refl⟩,
    ⟨w, (mem_ancestorSet_iff D w w).2 .refl⟩,
    hdisj,
    fun u v huv hv ↦ ancestorSet_inClosed D x u v huv hv,
    fun u v huv hv ↦ ancestorSet_inClosed D w u v huv hv⟩

/-- The constant sequence of canonical complete loopless digraphs
`(⊤ : SimpleGraph (Fin ℓ)).toDigraph` on `Fin ℓ` (`0 < ℓ`) satisfies joint spanning-tree
connectivity with window length `B = 1`. -/
theorem hasJointSpanningTree_top_toDigraph {ℓ : ℕ} (hℓ : 0 < ℓ) :
    HasJointSpanningTree (fun _ ↦ (⊤ : SimpleGraph (Fin ℓ)).toDigraph) 1 := by
  refine ⟨Nat.zero_lt_one, fun j ↦ ⟨⟨0, hℓ⟩, fun v ↦ ?_⟩⟩
  by_cases hv : (⟨0, hℓ⟩ : Fin ℓ) = v
  · exact hv ▸ Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single
      ⟨j, Finset.mem_Ico.2 ⟨le_rfl, Nat.lt_succ_self j⟩, (SimpleGraph.toDigraph_adj _ _ _).2 hv⟩

end Digraph

/-! ## 3. Multi-Agent State Space, Hulls, and Intrinsic Geometry -/

namespace Dynamics

/-- The joint state space of `ℓ` agents in `ℝᵈ` equipped with the product Euclidean ($\ell_2$)
norm. -/
abbrev AgentState (ℓ d : ℕ) :=
  PiLp 2 (fun _ : Fin ℓ ↦ EuclideanSpace ℝ (Fin d))

/-- The consensus subspace of `AgentState ℓ d`, where all agents hold the same state. -/
def consensusSet (ℓ d : ℕ) : Set (AgentState ℓ d) := {z | ∀ i j, z i = z j}
theorem consensusSet_def (ℓ d : ℕ) :
    consensusSet ℓ d = {z : AgentState ℓ d | ∀ i j, z i = z j} := rfl
@[simp] theorem mem_consensusSet_iff {ℓ d : ℕ} {z : AgentState ℓ d} :
    z ∈ consensusSet ℓ d ↔ ∀ i j, z i = z j := Iff.rfl

/-- The constant multi-agent configuration in which every agent occupies `x`. -/
def constAgentState {ℓ d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : AgentState ℓ d :=
  WithLp.toLp 2 (fun _ : Fin ℓ ↦ x)
@[simp] theorem constAgentState_apply {ℓ d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (i : Fin ℓ) :
    constAgentState (ℓ := ℓ) x i = x := rfl
theorem constAgentState_mem_consensusSet {ℓ d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    constAgentState (ℓ := ℓ) x ∈ consensusSet ℓ d := fun _ _ ↦ rfl
theorem nonempty_consensusSet (ℓ d : ℕ) : (consensusSet ℓ d).Nonempty :=
  ⟨constAgentState 0, constAgentState_mem_consensusSet 0⟩

theorem isClosed_consensusSet (ℓ d : ℕ) : IsClosed (consensusSet ℓ d) := by
  have heq : consensusSet ℓ d = ⋂ (i : Fin ℓ) (j : Fin ℓ), {z : AgentState ℓ d | z i = z j} := by
    ext z; simp [consensusSet]
  rw [heq]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
    isClosed_eq (PiLp.continuous_apply 2 _ i) (PiLp.continuous_apply 2 _ j)

/-- The local barycenter of agent `i`, averaged over `{i} ∪ N_i`
(`_root_.Digraph.closedInNeighbors`). -/
noncomputable def localBarycenter {ℓ d : ℕ} (G : _root_.Digraph (Fin ℓ)) (z : AgentState ℓ d)
    (i : Fin ℓ) : EuclideanSpace ℝ (Fin d) :=
  let _ := Classical.decRel G.Adj
  ((G.closedInNeighbors i).card : ℝ)⁻¹ • ∑ k ∈ G.closedInNeighbors i, z k
theorem localBarycenter_def {ℓ d : ℕ} (G : _root_.Digraph (Fin ℓ)) [inst : DecidableRel G.Adj]
    (z : AgentState ℓ d) (i : Fin ℓ) :
    localBarycenter G z i =
      ((G.closedInNeighbors i).card : ℝ)⁻¹ • ∑ k ∈ G.closedInNeighbors i, z k := by
  classical
  simp only [localBarycenter]
  congr! with _ _
theorem localBarycenter_eq_centroid {ℓ d : ℕ} (G : _root_.Digraph (Fin ℓ)) [DecidableRel G.Adj]
    (z : AgentState ℓ d) (i : Fin ℓ) :
    localBarycenter G z i = (G.closedInNeighbors i).centroid ℝ (fun k ↦ z k) := by
  rw [localBarycenter_def, Finset.centroid_def, Finset.affineCombination_eq_linear_combination _ _ _
    (Finset.sum_centroidWeights_eq_one_of_nonempty ℝ _ (G.closedInNeighbors_nonempty i))]
  simp [Finset.centroidWeights, Finset.smul_sum]

/-- The global average (mean) of all agent states. -/
noncomputable def globalMean {ℓ d : ℕ} (z : AgentState ℓ d) : EuclideanSpace ℝ (Fin d) :=
  (ℓ : ℝ)⁻¹ • ∑ k : Fin ℓ, z k
theorem globalMean_def {ℓ d : ℕ} (z : AgentState ℓ d) :
    globalMean z = (ℓ : ℝ)⁻¹ • ∑ k : Fin ℓ, z k := rfl

/-- The local neighbor hull `C_i = co({z_i} ∪ {z_k : k ∈ N_i})` of agent `i`. -/
noncomputable def localHull {ℓ d : ℕ} (G : _root_.Digraph (Fin ℓ)) (z : AgentState ℓ d)
    (i : Fin ℓ) : Set (EuclideanSpace ℝ (Fin d)) :=
  let _ := Classical.decRel G.Adj
  convexHull ℝ ((fun k ↦ z k) '' (G.closedInNeighbors i : Set (Fin ℓ)))
theorem localHull_def {ℓ d : ℕ} (G : _root_.Digraph (Fin ℓ)) [DecidableRel G.Adj]
    (z : AgentState ℓ d) (i : Fin ℓ) :
    localHull G z i = convexHull ℝ ((fun k ↦ z k) '' (G.closedInNeighbors i : Set (Fin ℓ))) := by
  classical
  simp only [localHull]
  congr!

/-- The global convex hull `H(z) = co{z_1, ..., z_ℓ}` of all agent states. -/
def globalHull {ℓ d : ℕ} (z : AgentState ℓ d) : Set (EuclideanSpace ℝ (Fin d)) :=
  convexHull ℝ (range (fun k ↦ z k))
theorem globalHull_def {ℓ d : ℕ} (z : AgentState ℓ d) :
    globalHull z = convexHull ℝ (range (fun k ↦ z k)) := rfl

/-- The disagreement diameter `V(z) = diam(H(z))`. -/
noncomputable def disagreementDiam {ℓ d : ℕ} (z : AgentState ℓ d) : ℝ :=
  Metric.diam (globalHull z)
theorem disagreementDiam_def {ℓ d : ℕ} (z : AgentState ℓ d) :
    disagreementDiam z = Metric.diam (globalHull z) := rfl

/-! ### Finite Convex-Hull Diameter and Intrinsic Geometry -/

/-- The diameter of the convex hull of a nonempty finite image equals the maximum pairwise
distance among its generating points. -/
theorem diam_convexHull_finset_image {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Finset ι} (hS : S.Nonempty) (f : ι → E) :
    Metric.diam (convexHull ℝ (f '' (S : Set ι))) =
      S.sup' hS (fun p ↦ S.sup' hS (fun q ↦ ‖f p - f q‖)) := by
  rw [convexHull_diam]
  set M : ℝ := S.sup' hS (fun p ↦ S.sup' hS (fun q ↦ ‖f p - f q‖))
  have hM_nonneg : 0 ≤ M := by
    obtain ⟨p₀, hp₀⟩ := hS
    calc (0 : ℝ) = ‖f p₀ - f p₀‖ := by simp
      _ ≤ S.sup' ⟨p₀, hp₀⟩ (fun q ↦ ‖f p₀ - f q‖) := Finset.le_sup' (fun q ↦ ‖f p₀ - f q‖) hp₀
      _ ≤ M := Finset.le_sup' (fun p ↦ S.sup' ⟨p₀, hp₀⟩ (fun q ↦ ‖f p - f q‖)) hp₀
  have hbdd : Bornology.IsBounded (f '' (S : Set ι)) := (S.finite_toSet.image f).isBounded
  apply le_antisymm
  · refine Metric.diam_le_of_forall_dist_le hM_nonneg ?_
    rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    rw [dist_eq_norm]
    exact (Finset.le_sup' (fun q' ↦ ‖f p - f q'‖) hq).trans
      (Finset.le_sup' (fun p' ↦ S.sup' hS (fun q' ↦ ‖f p' - f q'‖)) hp)
  · refine Finset.sup'_le hS _ fun p hp ↦ Finset.sup'_le hS _ fun q hq ↦ ?_
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hbdd ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩

/-- For `0 < ℓ`, the disagreement diameter equals the maximum pairwise norm difference
`max_{p, q} ‖z p - z q‖`. -/
theorem disagreementDiam_eq_sup {ℓ d : ℕ} (hℓ : 0 < ℓ) (z : AgentState ℓ d) :
    disagreementDiam z =
      Finset.univ.sup' ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
        (fun p ↦ Finset.univ.sup' ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩ (fun q ↦ ‖z p - z q‖)) := by
  have hrange : range (fun k : Fin ℓ ↦ z k) =
      (fun k ↦ z k) '' ((Finset.univ : Finset (Fin ℓ)) : Set (Fin ℓ)) := by simp
  rw [disagreementDiam, globalHull, hrange]
  exact diam_convexHull_finset_image ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩ (fun k ↦ z k)

/-- Every pairwise agent difference `‖z p - z q‖` is bounded above by `disagreementDiam z`. -/
theorem norm_sub_le_disagreementDiam {ℓ d : ℕ} (z : AgentState ℓ d) (p q : Fin ℓ) :
    ‖z p - z q‖ ≤ disagreementDiam z := by
  have hℓ : 0 < ℓ := Nat.pos_of_ne_zero (Fin.pos p).ne'
  rw [disagreementDiam_eq_sup hℓ z]
  exact (Finset.le_sup' (fun q' ↦ ‖z p - z q'‖) (Finset.mem_univ q)).trans
    (Finset.le_sup' (fun p' ↦ Finset.univ.sup' ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
      (fun q' ↦ ‖z p' - z q'‖)) (Finset.mem_univ p))

/-- For `0 < ℓ`, the disagreement diameter is attained by some pair of agents `(p, q)`. -/
theorem exists_norm_sub_eq_disagreementDiam {ℓ d : ℕ} (hℓ : 0 < ℓ) (z : AgentState ℓ d) :
    ∃ p q : Fin ℓ, ‖z p - z q‖ = disagreementDiam z := by
  have hu : (Finset.univ : Finset (Fin ℓ)).Nonempty := ⟨⟨0, hℓ⟩, Finset.mem_univ _⟩
  rw [disagreementDiam_eq_sup hℓ z]
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup' hu
    (fun p ↦ Finset.univ.sup' hu (fun q ↦ ‖z p - z q‖))
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup' hu (fun q ↦ ‖z p - z q‖)
  exact ⟨p, q, hq.symm.trans hp.symm⟩

theorem localHull_subset_globalHull {ℓ d : ℕ} (G : _root_.Digraph (Fin ℓ)) (z : AgentState ℓ d)
    (i : Fin ℓ) : localHull G z i ⊆ globalHull z := by
  classical
  rw [localHull_def]
  exact convexHull_mono (image_subset_range _ _)
theorem convex_localHull {ℓ d : ℕ} (G : _root_.Digraph (Fin ℓ)) (z : AgentState ℓ d) (i : Fin ℓ) :
    Convex ℝ (localHull G z i) := by
  classical
  rw [localHull_def]
  exact convex_convexHull ℝ _
theorem convex_globalHull {ℓ d : ℕ} (z : AgentState ℓ d) : Convex ℝ (globalHull z) :=
  convex_convexHull ℝ _
theorem isCompact_localHull {ℓ d : ℕ} (G : _root_.Digraph (Fin ℓ)) (z : AgentState ℓ d)
    (i : Fin ℓ) : IsCompact (localHull G z i) := by
  classical
  rw [localHull_def]
  exact ((G.closedInNeighbors i).finite_toSet.image _).isCompact_convexHull ℝ
theorem isClosed_localHull {ℓ d : ℕ} (G : _root_.Digraph (Fin ℓ)) (z : AgentState ℓ d)
    (i : Fin ℓ) : IsClosed (localHull G z i) := (isCompact_localHull G z i).isClosed
theorem isCompact_globalHull {ℓ d : ℕ} (z : AgentState ℓ d) : IsCompact (globalHull z) :=
  (finite_range _).isCompact_convexHull ℝ
theorem isClosed_globalHull {ℓ d : ℕ} (z : AgentState ℓ d) : IsClosed (globalHull z) :=
  (isCompact_globalHull z).isClosed
theorem isClosed_intrinsicFrontier_localHull {ℓ d : ℕ} (G : _root_.Digraph (Fin ℓ))
    (z : AgentState ℓ d) (i : Fin ℓ) : IsClosed (intrinsicFrontier ℝ (localHull G z i)) :=
  isClosed_intrinsicFrontier (affineSpan ℝ (localHull G z i)).isClosed_of_finiteDimensional
theorem mem_localHull_of_mem_closedInNeighbors {ℓ d : ℕ} (G : _root_.Digraph (Fin ℓ))
    [DecidableRel G.Adj] (z : AgentState ℓ d) {i k : Fin ℓ} (hk : k ∈ G.closedInNeighbors i) :
    z k ∈ localHull G z i := by
  rw [localHull_def]
  exact subset_convexHull ℝ _ ⟨k, hk, rfl⟩
theorem self_mem_localHull {ℓ d : ℕ} (G : _root_.Digraph (Fin ℓ)) (z : AgentState ℓ d)
    (i : Fin ℓ) : z i ∈ localHull G z i := by
  classical
  exact mem_localHull_of_mem_closedInNeighbors G z
    ((G.mem_closedInNeighbors_iff i i).2 (Or.inl rfl))

/-- Every strictly positive convex combination of a nonempty finite family of points in a
finite-dimensional real normed space belongs to the intrinsic interior of their convex hull. -/
theorem posWeight_convexComb_mem_intrinsicInterior {ι E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {S : Finset ι} (hS : S.Nonempty)
    (f : ι → E) (w : ι → ℝ) (hw_pos : ∀ i ∈ S, 0 < w i) (hw_sum : ∑ i ∈ S, w i = 1) :
    ∑ i ∈ S, w i • f i ∈ intrinsicInterior ℝ (convexHull ℝ (f '' (S : Set ι))) := by
  classical
  have hC_conv : Convex ℝ (convexHull ℝ (f '' (S : Set ι))) := convex_convexHull ℝ _
  have hC_ne : (convexHull ℝ (f '' (S : Set ι))).Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hS
    exact ⟨f i₀, subset_convexHull ℝ _ ⟨i₀, hi₀, rfl⟩⟩
  obtain ⟨y, hy_ri⟩ := hC_ne.intrinsicInterior hC_conv
  have hy_C : y ∈ convexHull ℝ (f '' (S : Set ι)) := intrinsicInterior_subset hy_ri
  rw [convexHull_eq] at hy_C
  obtain ⟨κ, T, v, g, hv_nonneg, hv_sum, hg_mem, hy_eq⟩ := hy_C
  have ⟨i₀, hi₀⟩ := hS
  let φ : κ → ι := fun j ↦ if hj : j ∈ T then (hg_mem j hj).choose else i₀
  have hφS : ∀ j ∈ T, φ j ∈ S := fun j hj ↦ by
    simpa only [φ, hj, ↓reduceDIte, Finset.mem_coe] using (hg_mem j hj).choose_spec.1
  have hφ_eq : ∀ j ∈ T, f (φ j) = g j := fun j hj ↦ by
    simpa only [φ, hj, ↓reduceDIte] using (hg_mem j hj).choose_spec.2
  let u : ι → ℝ := fun i ↦ ∑ j ∈ T, if φ j = i then v j else 0
  have hu_nonneg : ∀ i ∈ S, 0 ≤ u i := fun i _ ↦
    Finset.sum_nonneg fun j hj ↦ by split_ifs <;> [exact hv_nonneg j hj; exact le_rfl]
  have hu_sum : ∑ i ∈ S, u i = 1 := by
    calc ∑ i ∈ S, u i
        = ∑ j ∈ T, ∑ i ∈ S, if φ j = i then v j else 0 := Finset.sum_comm
      _ = ∑ j ∈ T, v j := Finset.sum_congr rfl fun j hj ↦ by
          rw [Finset.sum_eq_single (φ j)]
          · simp
          · intro i _ hi; simp [Ne.symm hi]
          · intro hnot; exact absurd (hφS j hj) hnot
      _ = 1 := hv_sum
  have hy_sum : ∑ i ∈ S, u i • f i = y := by
    rw [← hy_eq, Finset.centerMass_eq_of_sum_1 T _ hv_sum]
    calc ∑ i ∈ S, u i • f i
        = ∑ i ∈ S, ∑ j ∈ T, (if φ j = i then v j else 0) • f i :=
          Finset.sum_congr rfl fun i _ ↦ Finset.sum_smul ..
      _ = ∑ j ∈ T, ∑ i ∈ S, (if φ j = i then v j else 0) • f i := Finset.sum_comm
      _ = ∑ j ∈ T, v j • g j := Finset.sum_congr rfl fun j hj ↦ by
          rw [Finset.sum_eq_single (φ j)]
          · simp [hφ_eq j hj]
          · intro i _ hi; simp [Ne.symm hi]
          · intro hnot; exact absurd (hφS j hj) hnot
  obtain ⟨m, hmS, hm_min⟩ := Finset.exists_min_image S w hS
  set t : ℝ := min (w m / 2) (1 / 2)
  have ht_pos : 0 < t := lt_min (half_pos (hw_pos m hmS)) (by norm_num)
  have h1t_pos : 0 < 1 - t := sub_pos.2 ((min_le_right _ _).trans_lt (by norm_num))
  let q : ι → ℝ := fun i ↦ (w i - t * u i) / (1 - t)
  have hq_nonneg : ∀ i ∈ S, 0 ≤ q i := fun i hi ↦ by
    apply div_nonneg _ h1t_pos.le
    have hui_le : u i ≤ 1 := hu_sum ▸ Finset.single_le_sum (fun k hk ↦ hu_nonneg k hk) hi
    have ht_le : t ≤ w m / 2 := min_le_left _ _
    have hwm_le : w m ≤ w i := hm_min i hi
    nlinarith [hu_nonneg i hi]
  have hq_sum : ∑ i ∈ S, q i = 1 := by
    simp only [q, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, hw_sum, hu_sum,
      mul_one]
    exact div_self h1t_pos.ne'
  set z : E := ∑ i ∈ S, q i • f i
  have hz_C : z ∈ convexHull ℝ (f '' (S : Set ι)) :=
    hC_conv.sum_mem hq_nonneg hq_sum fun i hi ↦ subset_convexHull ℝ _ ⟨i, hi, rfl⟩
  have hcomb : ∑ i ∈ S, w i • f i ∈ openSegment ℝ y z := by
    refine ⟨t, 1 - t, ht_pos, h1t_pos, add_sub_cancel t 1, ?_⟩
    rw [← hy_sum, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    simp only [q]
    field_simp [h1t_pos.ne']
    ring
  exact hC_conv.openSegment_intrinsicInterior_intrinsicClosure_subset_intrinsicInterior
    hy_ri (subset_intrinsicClosure hz_C) hcomb

/-- The local barycenter of agent `i` lies in the intrinsic interior of its local hull. -/
theorem localBarycenter_mem_intrinsicInterior_localHull {ℓ d : ℕ} (G : _root_.Digraph (Fin ℓ))
    (z : AgentState ℓ d) (i : Fin ℓ) :
    localBarycenter G z i ∈ intrinsicInterior ℝ (localHull G z i) := by
  classical
  have hne : (G.closedInNeighbors i).Nonempty := G.closedInNeighbors_nonempty i
  have hcard_pos : (0 : ℝ) < ((G.closedInNeighbors i).card : ℝ) :=
    Nat.cast_pos.2 (Finset.card_pos.2 hne)
  have hw_sum : ∑ _k ∈ G.closedInNeighbors i, ((G.closedInNeighbors i).card : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard_pos.ne']
  have hmem := posWeight_convexComb_mem_intrinsicInterior hne (fun k ↦ z k)
    (fun _ ↦ ((G.closedInNeighbors i).card : ℝ)⁻¹) (fun _ _ ↦ inv_pos.2 hcard_pos) hw_sum
  rw [localHull_def, localBarycenter_def]
  rwa [← Finset.smul_sum] at hmem

/-- The local barycenter of agent `i` belongs to its local hull. -/
theorem localBarycenter_mem_localHull {ℓ d : ℕ} (G : _root_.Digraph (Fin ℓ)) (z : AgentState ℓ d)
    (i : Fin ℓ) : localBarycenter G z i ∈ localHull G z i :=
  intrinsicInterior_subset (localBarycenter_mem_intrinsicInterior_localHull G z i)

/-- Every nontrivial compact set in a real normed space has a nonempty intrinsic frontier. -/
theorem nonempty_intrinsicFrontier_of_nontrivial {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {C : Set E} (hC : IsCompact C) (hnt : C.Nontrivial) :
    (intrinsicFrontier ℝ C).Nonempty := by
  obtain ⟨p, hp, x, hx, hpx⟩ := hnt
  obtain ⟨T, -, hT⟩ := hC.exists_lineMap_mem_intrinsicFrontier hp hx hpx.symm
  exact ⟨AffineMap.lineMap p x T, hT⟩

/-- For a nontrivial compact set `C` in a finite-dimensional real normed space and `x ∈ C`,
`0 < Metric.infDist x (intrinsicFrontier ℝ C)` holds iff `x ∈ intrinsicInterior ℝ C`. -/
theorem infDist_intrinsicFrontier_pos_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {C : Set E} (hC : IsCompact C) (hnt : C.Nontrivial) {x : E}
    (hx : x ∈ C) :
    0 < Metric.infDist x (intrinsicFrontier ℝ C) ↔ x ∈ intrinsicInterior ℝ C := by
  have hF_closed : IsClosed (intrinsicFrontier ℝ C) :=
    isClosed_intrinsicFrontier (affineSpan ℝ C).isClosed_of_finiteDimensional
  have hF_ne : (intrinsicFrontier ℝ C).Nonempty :=
    nonempty_intrinsicFrontier_of_nontrivial hC hnt
  rw [← hF_closed.notMem_iff_infDist_pos hF_ne, ← hC.isClosed.sdiff_intrinsicInterior]
  simp [hx]

/-- For a nontrivial compact set `C` in a finite-dimensional real normed space,
`Metric.infDist x (intrinsicFrontier ℝ C) = 0` holds iff `x ∈ intrinsicFrontier ℝ C`. -/
theorem infDist_intrinsicFrontier_eq_zero_iff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {C : Set E} (hC : IsCompact C)
    (hnt : C.Nontrivial) (x : E) :
    Metric.infDist x (intrinsicFrontier ℝ C) = 0 ↔ x ∈ intrinsicFrontier ℝ C := by
  have hF_closed : IsClosed (intrinsicFrontier ℝ C) :=
    isClosed_intrinsicFrontier (affineSpan ℝ C).isClosed_of_finiteDimensional
  have hF_ne : (intrinsicFrontier ℝ C).Nonempty :=
    nonempty_intrinsicFrontier_of_nontrivial hC hnt
  exact (hF_closed.mem_iff_infDist_zero hF_ne).symm

/-- The local neighbor hull of agent `i` is nontrivial iff some in-neighbor `k ∈ N_i` has a
different state `z k ≠ z i`. -/
theorem localHull_nontrivial_iff {ℓ d : ℕ} (G : _root_.Digraph (Fin ℓ)) (z : AgentState ℓ d)
    (i : Fin ℓ) : (localHull G z i).Nontrivial ↔ ∃ k ∈ Digraph.inNeighbors G i, z k ≠ z i := by
  classical
  constructor
  · intro hnt
    by_contra hno
    push Not at hno
    have hsub : (fun k ↦ z k) '' (G.closedInNeighbors i : Set (Fin ℓ)) ⊆ {z i} := by
      rintro _ ⟨k, hk, rfl⟩
      rw [Finset.mem_coe, G.mem_closedInNeighbors_iff] at hk
      rcases hk with rfl | hadj
      · rfl
      · exact hno k ((Digraph.mem_inNeighbors_iff G i k).2 hadj)
    have hhull : localHull G z i ⊆ {z i} := by
      rw [localHull_def]; exact convexHull_min hsub (convex_singleton (z i))
    obtain ⟨a, ha, b, hb, hab⟩ := hnt
    exact hab ((hhull ha).trans (hhull hb).symm)
  · rintro ⟨k, hk, hne⟩
    refine ⟨z k, mem_localHull_of_mem_closedInNeighbors G z ?_, z i, self_mem_localHull G z i, hne⟩
    rw [G.mem_closedInNeighbors_iff]
    exact .inr ((Digraph.mem_inNeighbors_iff G i k).1 hk)

/-- The nontriviality condition `∃ k ∈ Digraph.inNeighbors G i, z k ≠ z i` is equivalent to
`z i ∉ ⋂ k ∈ Digraph.inNeighbors G i, ({z k} : Set _)`. -/
theorem localHull_nontrivial_iff_notMem_iInter_singleton {ℓ d : ℕ} (G : _root_.Digraph (Fin ℓ))
    (z : AgentState ℓ d) (i : Fin ℓ) :
    (localHull G z i).Nontrivial ↔
      z i ∉ ⋂ k ∈ Digraph.inNeighbors G i, ({z k} : Set (EuclideanSpace ℝ (Fin d))) := by
  rw [localHull_nontrivial_iff]
  simp [eq_comm]

/-- If every in-neighbor of agent `i` shares state `z i`, then its local hull is the singleton
`{z i}`. -/
theorem localHull_eq_singleton_of_forall_eq {ℓ d : ℕ} (G : _root_.Digraph (Fin ℓ))
    (z : AgentState ℓ d) (i : Fin ℓ) (h : ∀ k ∈ Digraph.inNeighbors G i, z k = z i) :
    localHull G z i = {z i} := by
  classical
  apply Subset.antisymm
  · rw [localHull_def]
    refine convexHull_min ?_ (convex_singleton (z i))
    rintro _ ⟨k, hk, rfl⟩
    rw [Finset.mem_coe, G.mem_closedInNeighbors_iff] at hk
    rcases hk with rfl | hadj
    · rfl
    · exact h k ((Digraph.mem_inNeighbors_iff G i k).2 hadj)
  · exact singleton_subset_iff.2 (self_mem_localHull G z i)

/-- If every in-neighbor of agent `i` shares state `z i`, then the intrinsic interior of its local
hull is `{z i}`. -/
theorem intrinsicInterior_localHull_eq_singleton_of_forall_eq {ℓ d : ℕ}
    (G : _root_.Digraph (Fin ℓ)) (z : AgentState ℓ d) (i : Fin ℓ)
    (h : ∀ k ∈ Digraph.inNeighbors G i, z k = z i) :
    intrinsicInterior ℝ (localHull G z i) = {z i} := by
  rw [localHull_eq_singleton_of_forall_eq G z i h, intrinsicInterior_singleton]

/-! ## 4. Set-Lyapunov Properties of `disagreementDiam` and Asymptotic Consensus -/

/-- The disagreement diameter is always nonnegative. -/
theorem disagreementDiam_nonneg {ℓ d : ℕ} (z : AgentState ℓ d) : 0 ≤ disagreementDiam z :=
  Metric.diam_nonneg

/-- The disagreement diameter vanishes iff `z` lies in the consensus set. -/
theorem disagreementDiam_eq_zero_iff {ℓ d : ℕ} (z : AgentState ℓ d) :
    disagreementDiam z = 0 ↔ z ∈ consensusSet ℓ d := by
  by_cases hℓ : 0 < ℓ
  · constructor
    · intro h0 i j
      exact sub_eq_zero.1 (norm_le_zero_iff.1 (h0 ▸ norm_sub_le_disagreementDiam z i j))
    · intro hmem
      obtain ⟨p, q, hpq⟩ := exists_norm_sub_eq_disagreementDiam hℓ z
      rw [← hpq, hmem p q, sub_self, norm_zero]
  · have hℓ0 : ℓ = 0 := Nat.eq_zero_of_not_pos hℓ
    subst hℓ0
    have hemp : globalHull z = ∅ := by simp [globalHull, range_eq_empty]
    simp [disagreementDiam, hemp, consensusSet]

/-- The disagreement diameter is strictly positive iff `z` is not in the consensus set. -/
theorem disagreementDiam_pos_iff {ℓ d : ℕ} (z : AgentState ℓ d) :
    0 < disagreementDiam z ↔ z ∉ consensusSet ℓ d := by
  rw [← disagreementDiam_eq_zero_iff, lt_iff_le_and_ne]
  exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨disagreementDiam_nonneg z, Ne.symm h⟩⟩

private lemma norm_sub_le_norm_sub_add_two_mul_norm {ℓ d : ℕ} (z w : AgentState ℓ d)
    (p q : Fin ℓ) : ‖z p - z q‖ ≤ ‖w p - w q‖ + 2 * ‖z - w‖ := by
  have h1 : z p - z q = (z p - w p) + (w p - w q) + (w q - z q) := by abel
  have hp : ‖z p - w p‖ ≤ ‖z - w‖ := PiLp.norm_apply_le (z - w) p
  have hq : ‖w q - z q‖ ≤ ‖z - w‖ := by
    rw [norm_sub_rev]
    exact PiLp.norm_apply_le (z - w) q
  calc ‖z p - z q‖
      = ‖(z p - w p) + (w p - w q) + (w q - z q)‖ := by rw [h1]
    _ ≤ ‖(z p - w p) + (w p - w q)‖ + ‖w q - z q‖ := norm_add_le _ _
    _ ≤ ‖z p - w p‖ + ‖w p - w q‖ + ‖w q - z q‖ := by linarith [norm_add_le (z p - w p) (w p - w q)]
    _ ≤ ‖w p - w q‖ + 2 * ‖z - w‖ := by linarith

/-- The disagreement diameter is globally 2-Lipschitz with respect to the product Euclidean norm. -/
theorem lipschitzWith_disagreementDiam (ℓ d : ℕ) :
    LipschitzWith 2 (disagreementDiam (ℓ := ℓ) (d := d)) := by
  refine LipschitzWith.of_dist_le_mul fun z w ↦ ?_
  rw [Real.dist_eq, NNReal.coe_ofNat, dist_eq_norm]
  by_cases hℓ : 0 < ℓ
  · have hbound : ∀ a b : AgentState ℓ d,
        disagreementDiam a - disagreementDiam b ≤ 2 * ‖a - b‖ := by
      intro a b
      obtain ⟨p, q, hpq⟩ := exists_norm_sub_eq_disagreementDiam hℓ a
      linarith [norm_sub_le_norm_sub_add_two_mul_norm a b p q, norm_sub_le_disagreementDiam b p q]
    rw [abs_le]
    exact ⟨by linarith [hbound w z, norm_sub_rev z w], hbound z w⟩
  · obtain rfl : ℓ = 0 := Nat.eq_zero_of_not_pos hℓ
    have hz : disagreementDiam z = 0 := (disagreementDiam_eq_zero_iff z).2 fun i ↦ i.elim0
    have hw : disagreementDiam w = 0 := (disagreementDiam_eq_zero_iff w).2 fun i ↦ i.elim0
    simp [hz, hw]

/-- The disagreement diameter is continuous on `AgentState ℓ d`. -/
theorem continuous_disagreementDiam (ℓ d : ℕ) :
    Continuous (disagreementDiam (ℓ := ℓ) (d := d)) :=
  (lipschitzWith_disagreementDiam ℓ d).continuous

/-- For `0 < ℓ`, the Euclidean distance from `z` to the consensus set equals
`(∑ i, ‖z i - globalMean z‖ ^ 2) ^ (1 / 2)`. -/
theorem infDist_consensusSet_eq {ℓ d : ℕ} (hℓ : 0 < ℓ) (z : AgentState ℓ d) :
    Metric.infDist z (consensusSet ℓ d) =
      Real.sqrt (∑ i : Fin ℓ, ‖z i - globalMean z‖ ^ 2) := by
  have hℓ_ne : (ℓ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hℓ.ne'
  have hpyth : ∀ c : EuclideanSpace ℝ (Fin d),
      ‖z - constAgentState (ℓ := ℓ) c‖ ^ 2 =
        ∑ i : Fin ℓ, ‖z i - globalMean z‖ ^ 2 + (ℓ : ℝ) * ‖globalMean z - c‖ ^ 2 := by
    intro c
    rw [PiLp.norm_sq_eq_of_L2]
    have hsum_zero : ∑ i : Fin ℓ, (z i - globalMean z) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        globalMean, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hℓ_ne, one_smul,
        sub_self]
    have hinner_zero : ∑ i : Fin ℓ, inner ℝ (z i - globalMean z) (globalMean z - c) = 0 := by
      rw [← sum_inner, hsum_zero, inner_zero_left]
    calc ∑ i : Fin ℓ, ‖(z - constAgentState (ℓ := ℓ) c) i‖ ^ 2
        = ∑ i : Fin ℓ, ‖(z i - globalMean z) + (globalMean z - c)‖ ^ 2 :=
          Finset.sum_congr rfl fun i _ ↦ by
            congr 2; change z i - c = _; abel
      _ = ∑ i : Fin ℓ, (‖z i - globalMean z‖ ^ 2 +
            2 * inner ℝ (z i - globalMean z) (globalMean z - c) + ‖globalMean z - c‖ ^ 2) :=
          Finset.sum_congr rfl fun i _ ↦ norm_add_sq_real ..
      _ = ∑ i : Fin ℓ, ‖z i - globalMean z‖ ^ 2 +
            2 * ∑ i : Fin ℓ, inner ℝ (z i - globalMean z) (globalMean z - c) +
            ∑ _i : Fin ℓ, ‖globalMean z - c‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.mul_sum]
      _ = ∑ i : Fin ℓ, ‖z i - globalMean z‖ ^ 2 + (ℓ : ℝ) * ‖globalMean z - c‖ ^ 2 := by
          rw [hinner_zero, mul_zero, add_zero, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
  have hmean_dist : dist z (constAgentState (ℓ := ℓ) (globalMean z)) =
      Real.sqrt (∑ i : Fin ℓ, ‖z i - globalMean z‖ ^ 2) := by
    rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hpyth (globalMean z), sub_self, norm_zero,
      sq, mul_zero, mul_zero, add_zero]
  apply le_antisymm
  · rw [← hmean_dist]
    exact Metric.infDist_le_dist_of_mem (constAgentState_mem_consensusSet (globalMean z))
  · refine (Metric.le_infDist (nonempty_consensusSet ℓ d)).2 fun y hy ↦ ?_
    have hy_eq : y = constAgentState (ℓ := ℓ) (y ⟨0, hℓ⟩) := PiLp.ext fun i ↦ hy i ⟨0, hℓ⟩
    rw [hy_eq, dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), hpyth (y ⟨0, hℓ⟩)]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (by positivity))

/-- For `0 < ℓ`, the disagreement diameter is norm-equivalent to the distance to the consensus
set: `(Real.sqrt ℓ)⁻¹ * Metric.infDist z (consensusSet ℓ d) ≤ disagreementDiam z ≤
2 * Metric.infDist z (consensusSet ℓ d)`. -/
theorem disagreementDiam_bounds {ℓ d : ℕ} (hℓ : 0 < ℓ) (z : AgentState ℓ d) :
    (Real.sqrt ℓ)⁻¹ * Metric.infDist z (consensusSet ℓ d) ≤ disagreementDiam z ∧
      disagreementDiam z ≤ 2 * Metric.infDist z (consensusSet ℓ d) := by
  have hℓ_pos : (0 : ℝ) < ℓ := Nat.cast_pos.2 hℓ
  have hsqrt_pos : 0 < Real.sqrt ℓ := Real.sqrt_pos.2 hℓ_pos
  have hdist := infDist_consensusSet_eq hℓ z
  constructor
  · have hi_le : ∀ i : Fin ℓ, ‖z i - globalMean z‖ ≤ disagreementDiam z := by
      intro i
      have hdiff : z i - globalMean z = (ℓ : ℝ)⁻¹ • ∑ k : Fin ℓ, (z i - z k) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_sub, smul_smul, inv_mul_cancel₀ hℓ_pos.ne', one_smul,
          globalMean]
      rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hℓ_pos)]
      calc (ℓ : ℝ)⁻¹ * ‖∑ k : Fin ℓ, (z i - z k)‖
          ≤ (ℓ : ℝ)⁻¹ * ∑ k : Fin ℓ, ‖z i - z k‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hℓ_pos.le)
        _ ≤ (ℓ : ℝ)⁻¹ * ∑ _k : Fin ℓ, disagreementDiam z :=
            mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun k _ ↦ norm_sub_le_disagreementDiam z i k)
              (inv_nonneg.2 hℓ_pos.le)
        _ = disagreementDiam z := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
              inv_mul_cancel₀ hℓ_pos.ne', one_mul]
    have hsum_le : ∑ i : Fin ℓ, ‖z i - globalMean z‖ ^ 2 ≤ (ℓ : ℝ) * disagreementDiam z ^ 2 := by
      calc ∑ i : Fin ℓ, ‖z i - globalMean z‖ ^ 2
          ≤ ∑ _i : Fin ℓ, disagreementDiam z ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hi_le i) 2
        _ = (ℓ : ℝ) * disagreementDiam z ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdist_le : Metric.infDist z (consensusSet ℓ d) ≤ Real.sqrt ℓ * disagreementDiam z := by
      rw [hdist]
      calc Real.sqrt (∑ i : Fin ℓ, ‖z i - globalMean z‖ ^ 2)
          ≤ Real.sqrt ((ℓ : ℝ) * disagreementDiam z ^ 2) := Real.sqrt_le_sqrt hsum_le
        _ = Real.sqrt ℓ * Real.sqrt (disagreementDiam z ^ 2) := Real.sqrt_mul hℓ_pos.le _
        _ = Real.sqrt ℓ * disagreementDiam z := by rw [Real.sqrt_sq (disagreementDiam_nonneg z)]
    calc (Real.sqrt ℓ)⁻¹ * Metric.infDist z (consensusSet ℓ d)
        ≤ (Real.sqrt ℓ)⁻¹ * (Real.sqrt ℓ * disagreementDiam z) :=
          mul_le_mul_of_nonneg_left hdist_le (inv_nonneg.2 hsqrt_pos.le)
      _ = disagreementDiam z := by rw [← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
  · obtain ⟨p, q, hpq⟩ := exists_norm_sub_eq_disagreementDiam hℓ z
    have hle_dist : ∀ i : Fin ℓ, ‖z i - globalMean z‖ ≤ Metric.infDist z (consensusSet ℓ d) := by
      intro i
      rw [hdist, ← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (Finset.single_le_sum
        (f := fun k : Fin ℓ ↦ ‖z k - globalMean z‖ ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i))
    calc disagreementDiam z
        = ‖z p - z q‖ := hpq.symm
      _ = ‖(z p - globalMean z) - (z q - globalMean z)‖ := by abel_nf
      _ ≤ ‖z p - globalMean z‖ + ‖z q - globalMean z‖ := norm_sub_le _ _
      _ ≤ Metric.infDist z (consensusSet ℓ d) + Metric.infDist z (consensusSet ℓ d) :=
          add_le_add (hle_dist p) (hle_dist q)
      _ = 2 * Metric.infDist z (consensusSet ℓ d) := (two_mul _).symm

/-- A multi-agent trajectory achieves asymptotic consensus if its disagreement diameter converges
to `0` as `j → ∞`. -/
def AchievesAsymptoticConsensus {ℓ d : ℕ} (z : ℕ → AgentState ℓ d) : Prop :=
  Tendsto (fun j ↦ disagreementDiam (z j)) atTop (𝓝 0)
theorem achievesAsymptoticConsensus_def {ℓ d : ℕ} (z : ℕ → AgentState ℓ d) :
    AchievesAsymptoticConsensus z = Tendsto (fun j ↦ disagreementDiam (z j)) atTop (𝓝 0) := rfl
@[simp] theorem achievesAsymptoticConsensus_iff {ℓ d : ℕ} {z : ℕ → AgentState ℓ d} :
    AchievesAsymptoticConsensus z ↔ Tendsto (fun j ↦ disagreementDiam (z j)) atTop (𝓝 0) := Iff.rfl

/-- For a trajectory with bounded-above disagreement diameters, asymptotic consensus is equivalent
to `Filter.limsup (fun j ↦ disagreementDiam (z j)) atTop = 0`. -/
theorem achievesAsymptoticConsensus_iff_limsup_eq_zero {ℓ d : ℕ} {z : ℕ → AgentState ℓ d}
    (hbdd : IsBoundedUnder (· ≤ ·) atTop (fun j ↦ disagreementDiam (z j))) :
    AchievesAsymptoticConsensus z ↔
      limsup (fun j ↦ disagreementDiam (z j)) atTop = 0 := by
  have hbdd_ge : IsBoundedUnder (· ≥ ·) atTop (fun j ↦ disagreementDiam (z j)) :=
    Filter.isBoundedUnder_of ⟨0, fun j ↦ disagreementDiam_nonneg (z j)⟩
  constructor
  · exact fun h ↦ h.limsup_eq
  · intro hlim
    refine tendsto_of_le_liminf_of_limsup_le ?_ hlim.le hbdd hbdd_ge
    exact Filter.le_liminf_of_le hbdd.isCoboundedUnder_ge
      (Eventually.of_forall fun j ↦ disagreementDiam_nonneg (z j))

end Dynamics

end Papers.arxiv_2602_14714
