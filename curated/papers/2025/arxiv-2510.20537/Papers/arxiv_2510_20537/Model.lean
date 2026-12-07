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

public import Mathlib.Analysis.Analytic.Constructions
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2510_20537.Defs

import Mathlib.Analysis.Analytic.Composition
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nonlinear DAG Network Model, Identifiability, NFIR Causality, and Parametrizations

This module develops the discrete-time non-additive and additive nonlinear network models on
directed acyclic graphs (`Digraph V` with `Digraph.IsAcyclic`), the measured input-output functions
$F_i$, identifiability and generic identifiability notions, Nonlinear Finite Impulse Response (NFIR)
causal ancestor-horizon theorems, the additive model, and the Section 3 $K$-analytic parametrization
from `arXiv:2510.20537`:

- **Model & measurements (Section 2.1)**: `restrictExcitation_of_mem`,
  `restrictExcitation_of_notMem`, `supportedOn_restrictExcitation`, `wf_adj_of_isAcyclic`,
  `nodeOutput`, `nodeOutput_eq`, `nodeOutput_of_isSource`, `measuredFunction`,
  `measuredFunction_def`, `nodeOutput_restrictExcitation_eq`, `measuredFunctionSet`,
  `nodeOutput_eq_of_measuredFunctionSet_eq`.
- **Identifiability & analytic class (Section 2.2)**: `IsIdentifiableNodeAt`,
  `IsIdentifiableNetworkAt`, `isIdentifiableNetworkAt_iff_forall`, `IsGenericallyIdentifiableNode`,
  `IsGenericallyIdentifiableNetwork`, `isGenericallyIdentifiableNetwork_iff_forall`,
  `inNeighborOutputMap`, `inNeighborOutputMap_apply`, `eq_on_range_inNeighborOutputMap`,
  `isIdentifiableNodeAt_of_nhds_subset_range`.
- **NFIR causal finite-memory theorems (Equation (2))**: `nodeOutput_eq_of_eq_on_ancestors`,
  `measuredFunction_eq_of_eq_on_excitedAncestors`.
- **Additive model (Equation (4) & Section 5)**: `additiveNodeDynamics`,
  `additiveNodeDynamics_apply`, `IsAdditiveNodeDynamics`, `isAnalyticNodeDynamics_additive`.
- **$K$-analytic parametrization (Section 3, Equation (6))**: `AnalyticTail.eval`,
  `AnalyticTail.eval_def`, `AnalyticTail.eval_at_zero`, `AnalyticTail.zero`,
  `AnalyticTail.eval_zero`, `AnalyticTail.analyticOnNhd_eval`,
  `AnalyticTail.analyticOnNhd_deriv_eval`, `edgeDelayFn`, `edgeDelayFn_def`, `edgeDelayFn_zero`,
  `analyticOnNhd_edgeDelayFn`, `edgeDelayDeriv`, `edgeDelayDeriv_eq`, `edgeDelayFn_linear`,
  `edgeDelayDeriv_linear`, `fullyAdditiveDynamics`, `fullyAdditiveDynamics_apply`,
  `isAnalyticNodeDynamics_fullyAdditive`, `nonAdditiveDynamics`, `nonAdditiveDynamics_apply`,
  `isAnalyticNodeDynamics_nonAdditive`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Relation Set Topology

namespace Papers.arxiv_2510_20537

/-! ### Section 2: Recursive DAG dynamics, measurements, and identifiability -/

section Model

variable {V : Type*}

@[simp]
theorem restrictExcitation_of_mem {Ne : Set V} [DecidablePred (· ∈ Ne)] (u : ExcitationSignal V)
    {i : V} (hi : i ∈ Ne) (k : ℤ) :
    restrictExcitation Ne u i k = u i k := by simp [restrictExcitation_apply, hi]

@[simp]
theorem restrictExcitation_of_notMem {Ne : Set V} [DecidablePred (· ∈ Ne)] (u : ExcitationSignal V)
    {i : V} (hi : i ∉ Ne) (k : ℤ) :
    restrictExcitation Ne u i k = 0 := by simp [restrictExcitation_apply, hi]

/-- `restrictExcitation` is always supported on `Ne`. -/
theorem supportedOn_restrictExcitation (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (u : ExcitationSignal V) : SupportedOn Ne (restrictExcitation Ne u) := by
  intro i hi k
  exact restrictExcitation_of_notMem u hi k

/-- If `u` is already supported on `Ne`, then `restrictExcitation Ne u = u`. -/
theorem restrictExcitation_eq_of_supportedOn {Ne : Set V} [DecidablePred (· ∈ Ne)]
    {u : ExcitationSignal V} (hu : SupportedOn Ne u) :
    restrictExcitation Ne u = u := by
  funext i k
  by_cases hi : i ∈ Ne
  · exact restrictExcitation_of_mem u hi k
  · rw [restrictExcitation_of_notMem u hi k, hu i hi k]

/-- On a finite acyclic digraph `G`, the edge relation `G.Adj` is well-founded (since `TransGen`
is irreflexive and `V` is finite). -/
theorem wf_adj_of_isAcyclic [Finite V] {G : Digraph V} (hG : G.IsAcyclic) :
    WellFounded G.Adj := by
  have hirr : Std.Irrefl (TransGen G.Adj) := ⟨hG⟩
  have htrans : IsTrans V (TransGen G.Adj) := ⟨fun _ _ _ ↦ TransGen.trans⟩
  have hwf_tg : WellFounded (TransGen G.Adj) := Finite.wellFounded_of_trans_of_irrefl _
  exact Subrelation.wf (fun h ↦ TransGen.single h) hwf_tg

/-- Recursive output `y_i^k` of node `i` at time `k` in a finite DAG `G` with dynamics `Φ`
and excitation signal `u`:
`y_i^k = u_i^{k-1} + Φ_i((y_j^{k-ℓ})_{j ∈ N_i, 0 ≤ ℓ ≤ m_{i,j}})`. -/
noncomputable def nodeOutput [Finite V] {G : Digraph V} (hG : G.IsAcyclic) {d : DelayConfig G}
    (Φ : NodeDynamics G d) (u : ExcitationSignal V) (i : V) : ℤ → ℝ :=
  WellFounded.fix (C := fun _ : V ↦ ℤ → ℝ) (wf_adj_of_isAcyclic hG)
    (fun v rec k ↦
      u v (k - 1) + Φ v (fun idx ↦ rec idx.1.1 idx.1.2 (k - idx.2.1))) i

/-- Unfolding equation for `nodeOutput` matching Equation (1) (`eq:general_nonlinear`). -/
theorem nodeOutput_eq [Finite V] {G : Digraph V} (hG : G.IsAcyclic) {d : DelayConfig G}
    (Φ : NodeDynamics G d) (u : ExcitationSignal V) (i : V) (k : ℤ) :
    nodeOutput hG Φ u i k =
      u i (k - 1) + Φ i (fun idx ↦ nodeOutput hG Φ u idx.1.1 (k - idx.2.1)) := by
  conv_lhs => rw [nodeOutput, WellFounded.fix_eq]
  rfl

/-- For a source node `i` (`∀ j, ¬ G.Adj j i`), the node output is `u i (k - 1) + Φ i Fin.elim0`. -/
theorem nodeOutput_of_isSource [Finite V] {G : Digraph V} (hG : G.IsAcyclic) {d : DelayConfig G}
    (Φ : NodeDynamics G d) (u : ExcitationSignal V) {i : V} (hi : G.IsSource i) (k : ℤ) :
    nodeOutput hG Φ u i k = u i (k - 1) + Φ i (fun idx ↦ False.elim (hi idx.1.1 idx.1.2)) := by
  rw [nodeOutput_eq]
  congr 1
  congr 1
  funext idx
  exact False.elim (hi idx.1.1 idx.1.2)

/-- The measured function `F_i` at node `i` (Equation (2), `eq:function_Fi`):
$$F_i(u)(k) = y_i^k - u_i^{k-1} = \Phi_i\big((y_j^{k-\ell})_{j \in \mathcal{N}_i,\, \ell}\big),$$
evaluated on signals supported on the excited set `Ne`. -/
noncomputable def measuredFunction [Finite V] {G : Digraph V} (hG : G.IsAcyclic)
    {d : DelayConfig G} (Φ : NodeDynamics G d) (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (i : V) (u : ExcitationSignal V) (k : ℤ) : ℝ :=
  Φ i (fun idx ↦ nodeOutput hG Φ (restrictExcitation Ne u) idx.1.1 (k - idx.2.1))

/-- Definitional unfolding of `measuredFunction`. -/
lemma measuredFunction_def [Finite V] {G : Digraph V} (hG : G.IsAcyclic) {d : DelayConfig G}
    (Φ : NodeDynamics G d) (Ne : Set V) [DecidablePred (· ∈ Ne)] (i : V)
    (u : ExcitationSignal V) (k : ℤ) :
    measuredFunction hG Φ Ne i u k =
      Φ i (fun idx ↦ nodeOutput hG Φ (restrictExcitation Ne u) idx.1.1 (k - idx.2.1)) := rfl

/-- Fundamental identity relating `nodeOutput` and `measuredFunction`:
`y_i^k = u_i^{k-1} + F_i(u)(k)` for signals restricted to `Ne`. -/
theorem nodeOutput_restrictExcitation_eq [Finite V] {G : Digraph V} (hG : G.IsAcyclic)
    {d : DelayConfig G} (Φ : NodeDynamics G d) (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (i : V) (u : ExcitationSignal V) (k : ℤ) :
    nodeOutput hG Φ (restrictExcitation Ne u) i k =
      restrictExcitation Ne u i (k - 1) + measuredFunction hG Φ Ne i u k := by
  rw [nodeOutput_eq, measuredFunction_def]

/-- Set of measured functions `F(N^e)` (Definition 1, `def:set_measured_functions`), indexed by
all nodes `i ∈ V` (full measurement case `N^m = V`). -/
noncomputable def measuredFunctionSet [Finite V] {G : Digraph V} (hG : G.IsAcyclic)
    {d : DelayConfig G} (Φ : NodeDynamics G d) (Ne : Set V) [DecidablePred (· ∈ Ne)] :
    V → ExcitationSignal V → ℤ → ℝ :=
  fun i ↦ measuredFunction hG Φ Ne i

@[simp]
theorem measuredFunctionSet_apply [Finite V] {G : Digraph V} (hG : G.IsAcyclic)
    {d : DelayConfig G} (Φ : NodeDynamics G d) (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (i : V) (u : ExcitationSignal V) (k : ℤ) :
    measuredFunctionSet hG Φ Ne i u k = measuredFunction hG Φ Ne i u k := rfl

/-- `measuredFunctionSet hG Φ Ne = measuredFunctionSet hG Φ' Ne` is equivalent to agreement of
`y_i^k - u_i^{k-1}` across all excitation signals `u` supported on `Ne` (`SupportedOn Ne u`). -/
theorem measuredFunctionSet_eq_iff_forall_supportedOn [Finite V] {G : Digraph V}
    (hG : G.IsAcyclic) {d : DelayConfig G} {Φ Φ' : NodeDynamics G d}
    {Ne : Set V} [DecidablePred (· ∈ Ne)] :
    measuredFunctionSet hG Φ Ne = measuredFunctionSet hG Φ' Ne ↔
      ∀ (u : ExcitationSignal V), SupportedOn Ne u →
        ∀ (i : V) (k : ℤ), nodeOutput hG Φ u i k = nodeOutput hG Φ' u i k := by
  constructor
  · intro hF u hu i k
    have h1 := nodeOutput_restrictExcitation_eq hG Φ Ne i u k
    have h2 := nodeOutput_restrictExcitation_eq hG Φ' Ne i u k
    rw [restrictExcitation_eq_of_supportedOn hu] at h1 h2
    have hFj : measuredFunction hG Φ Ne i u k = measuredFunction hG Φ' Ne i u k :=
      congrFun (congrFun (congrFun hF i) u) k
    linarith
  · intro h
    funext i u k
    change measuredFunction hG Φ Ne i u k = measuredFunction hG Φ' Ne i u k
    have h1 := nodeOutput_restrictExcitation_eq hG Φ Ne i u k
    have h2 := nodeOutput_restrictExcitation_eq hG Φ' Ne i u k
    have h3 := h (restrictExcitation Ne u) (supportedOn_restrictExcitation Ne u) i k
    linarith

/-- If two node dynamics `Φ` and `Φ'` generate the same measured function set `F(N^e)`, then they
generate identical node outputs `y_j^k` at every node `j` and every time `k` for all signals
restricted to `Ne`. -/
theorem nodeOutput_eq_of_measuredFunctionSet_eq [Finite V] {G : Digraph V} (hG : G.IsAcyclic)
    {d : DelayConfig G} {Φ Φ' : NodeDynamics G d} {Ne : Set V} [DecidablePred (· ∈ Ne)]
    (hF : measuredFunctionSet hG Φ Ne = measuredFunctionSet hG Φ' Ne)
    (u : ExcitationSignal V) (j : V) (k : ℤ) :
    nodeOutput hG Φ (restrictExcitation Ne u) j k =
      nodeOutput hG Φ' (restrictExcitation Ne u) j k :=
  (measuredFunctionSet_eq_iff_forall_supportedOn hG).mp hF
    (restrictExcitation Ne u) (supportedOn_restrictExcitation Ne u) j k

/-- Identifiability of node `i` for a given dynamics `Φ` within a class `C` of node dynamics:
any alternative `Φ' ∈ C` generating the same full-measurement functions `F(N^e)` must satisfy
`Φ' i = Φ i`. -/
def IsIdentifiableNodeAt [Finite V] {G : Digraph V} (hG : G.IsAcyclic) {d : DelayConfig G}
    (C : Set (NodeDynamics G d)) (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (i : V) (Φ : NodeDynamics G d) : Prop :=
  ∀ Φ' ∈ C, measuredFunctionSet hG Φ Ne = measuredFunctionSet hG Φ' Ne → Φ i = Φ' i

theorem isIdentifiableNodeAt_def [Finite V] {G : Digraph V} (hG : G.IsAcyclic)
    {d : DelayConfig G} (C : Set (NodeDynamics G d)) (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (i : V) (Φ : NodeDynamics G d) :
    IsIdentifiableNodeAt hG C Ne i Φ =
      (∀ Φ' ∈ C, measuredFunctionSet hG Φ Ne = measuredFunctionSet hG Φ' Ne → Φ i = Φ' i) := rfl

/-- Identifiability of the entire network for a given dynamics `Φ` within a class `C`:
any `Φ' ∈ C` with `F(N^e) = F'(N^e)` satisfies `Φ = Φ'`. -/
def IsIdentifiableNetworkAt [Finite V] {G : Digraph V} (hG : G.IsAcyclic) {d : DelayConfig G}
    (C : Set (NodeDynamics G d)) (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (Φ : NodeDynamics G d) : Prop :=
  ∀ Φ' ∈ C, measuredFunctionSet hG Φ Ne = measuredFunctionSet hG Φ' Ne → Φ = Φ'

theorem isIdentifiableNetworkAt_def [Finite V] {G : Digraph V} (hG : G.IsAcyclic)
    {d : DelayConfig G} (C : Set (NodeDynamics G d)) (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (Φ : NodeDynamics G d) :
    IsIdentifiableNetworkAt hG C Ne Φ =
      (∀ Φ' ∈ C, measuredFunctionSet hG Φ Ne = measuredFunctionSet hG Φ' Ne → Φ = Φ') := rfl

/-- A network is identifiable at `Φ` if and only if every node `i` is identifiable at `Φ`. -/
theorem isIdentifiableNetworkAt_iff_forall [Finite V] {G : Digraph V} (hG : G.IsAcyclic)
    {d : DelayConfig G} {C : Set (NodeDynamics G d)} {Ne : Set V} [DecidablePred (· ∈ Ne)]
    {Φ : NodeDynamics G d} :
    IsIdentifiableNetworkAt hG C Ne Φ ↔ ∀ i : V, IsIdentifiableNodeAt hG C Ne i Φ := by
  constructor
  · intro h i Φ' hΦ' hF
    exact congrFun (h Φ' hΦ' hF) i
  · intro h Φ' hΦ' hF
    funext i
    exact h i Φ' hΦ' hF

/-- **Definition 2, node level:**
A parameterized family of node dynamics `Φfam : (P → ℝ) → NodeDynamics G d` makes node `i`
**generically identifiable** in class `C` if for Lebesgue-almost all `p`, node `i` is identifiable
at `Φfam p` within `C`. -/
def IsGenericallyIdentifiableNode [Finite V] {P : Type*} [Fintype P]
    {G : Digraph V} (hG : G.IsAcyclic) {d : DelayConfig G}
    (C : Set (NodeDynamics G d)) (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (i : V) (Φfam : (P → ℝ) → NodeDynamics G d) : Prop :=
  (volume : Measure (P → ℝ)) {p | ¬ IsIdentifiableNodeAt hG C Ne i (Φfam p)} = 0

theorem isGenericallyIdentifiableNode_def [Finite V] {P : Type*} [Fintype P]
    {G : Digraph V} (hG : G.IsAcyclic) {d : DelayConfig G}
    (C : Set (NodeDynamics G d)) (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (i : V) (Φfam : (P → ℝ) → NodeDynamics G d) :
    IsGenericallyIdentifiableNode hG C Ne i Φfam =
      ((volume : Measure (P → ℝ)) {p | ¬ IsIdentifiableNodeAt hG C Ne i (Φfam p)} = 0) := rfl

/-- **Definition 2, network level:**
A parameterized family of node dynamics `Φfam : (P → ℝ) → NodeDynamics G d` makes the network `G`
**generically identifiable** in class `C` if for Lebesgue-almost all `p`, the entire network is
identifiable at `Φfam p` within `C`. -/
def IsGenericallyIdentifiableNetwork [Finite V] {P : Type*} [Fintype P]
    {G : Digraph V} (hG : G.IsAcyclic) {d : DelayConfig G}
    (C : Set (NodeDynamics G d)) (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (Φfam : (P → ℝ) → NodeDynamics G d) : Prop :=
  (volume : Measure (P → ℝ)) {p | ¬ IsIdentifiableNetworkAt hG C Ne (Φfam p)} = 0

theorem isGenericallyIdentifiableNetwork_def [Finite V] {P : Type*} [Fintype P]
    {G : Digraph V} (hG : G.IsAcyclic) {d : DelayConfig G}
    (C : Set (NodeDynamics G d)) (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (Φfam : (P → ℝ) → NodeDynamics G d) :
    IsGenericallyIdentifiableNetwork hG C Ne Φfam =
      ((volume : Measure (P → ℝ)) {p | ¬ IsIdentifiableNetworkAt hG C Ne (Φfam p)} = 0) := rfl

/-- A parameterized network family on a finite vertex set is generically identifiable if and only
if every node is generically identifiable (`Definition 2` equivalence remark). -/
theorem isGenericallyIdentifiableNetwork_iff_forall [Finite V] {P : Type*} [Fintype P]
    {G : Digraph V} (hG : G.IsAcyclic) {d : DelayConfig G}
    {C : Set (NodeDynamics G d)} {Ne : Set V} [DecidablePred (· ∈ Ne)]
    {Φfam : (P → ℝ) → NodeDynamics G d} :
    IsGenericallyIdentifiableNetwork hG C Ne Φfam ↔
      ∀ i : V, IsGenericallyIdentifiableNode hG C Ne i Φfam := by
  constructor
  · intro h i
    refine measure_mono_null (fun p hp ↦ ?_) h
    intro hall
    exact hp ((isIdentifiableNetworkAt_iff_forall hG).mp hall i)
  · intro h
    have _ : Countable V := Finite.to_countable
    have hsub : {p : P → ℝ | ¬ IsIdentifiableNetworkAt hG C Ne (Φfam p)} ⊆
        ⋃ i : V, {p : P → ℝ | ¬ IsIdentifiableNodeAt hG C Ne i (Φfam p)} := by
      intro p hp
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion] at hp ⊢
      rw [isIdentifiableNetworkAt_iff_forall hG] at hp
      push Not at hp
      exact hp
    exact measure_mono_null hsub (measure_iUnion_null h)

/-- For fixed `Φ`, the input vector `Ξ_i(u, k)` of delayed in-neighbor outputs feeding into `Φ_i`
at time `k` under excitation signal `u` restricted to `Ne`. -/
noncomputable def inNeighborOutputMap [Finite V] {G : Digraph V} (hG : G.IsAcyclic)
    {d : DelayConfig G} (Φ : NodeDynamics G d) (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (i : V) (u : ExcitationSignal V) (k : ℤ) : NodeInputSpace G d i :=
  fun idx ↦ nodeOutput hG Φ (restrictExcitation Ne u) idx.1.1 (k - idx.2.1)

@[simp]
theorem inNeighborOutputMap_apply [Finite V] {G : Digraph V} (hG : G.IsAcyclic)
    {d : DelayConfig G} (Φ : NodeDynamics G d) (Ne : Set V) [DecidablePred (· ∈ Ne)]
    (i : V) (u : ExcitationSignal V) (k : ℤ) (idx : NodeInputIdx G d i) :
    inNeighborOutputMap hG Φ Ne i u k idx =
      nodeOutput hG Φ (restrictExcitation Ne u) idx.1.1 (k - idx.2.1) := rfl

/-- If `Φ` and `Φ'` produce the same `measuredFunctionSet`, then `Φ_i` and `Φ'_i` agree on the
entire range of `inNeighborOutputMap` at time `0` (in fact at any time `k`). -/
theorem eq_on_range_inNeighborOutputMap [Finite V] {G : Digraph V} (hG : G.IsAcyclic)
    {d : DelayConfig G} {Φ Φ' : NodeDynamics G d} {Ne : Set V} [DecidablePred (· ∈ Ne)]
    (hF : measuredFunctionSet hG Φ Ne = measuredFunctionSet hG Φ' Ne)
    (i : V) (u : ExcitationSignal V) (k : ℤ) :
    Φ i (inNeighborOutputMap hG Φ Ne i u k) = Φ' i (inNeighborOutputMap hG Φ Ne i u k) := by
  have h1 : measuredFunction hG Φ Ne i u k = measuredFunction hG Φ' Ne i u k :=
    congrFun (congrFun (congrFun hF i) u) k
  simp only [measuredFunction_def] at h1
  have hin : (fun idx : NodeInputIdx G d i ↦
      nodeOutput hG Φ' (restrictExcitation Ne u) idx.1.1 (k - idx.2.1)) =
      inNeighborOutputMap hG Φ Ne i u k := by
    funext idx
    exact (nodeOutput_eq_of_measuredFunctionSet_eq hG hF u idx.1.1 (k - idx.2.1)).symm
  rw [hin] at h1
  exact h1

/-- Key identifiability criterion for analytic node functions: if the range of
`u ↦ inNeighborOutputMap hG Φ Ne i u 0` contains a neighborhood of some point `z₀`, then node `i`
is identifiable at `Φ` within the analytic class $\mathcal{F}^A$. -/
theorem isIdentifiableNodeAt_of_nhds_subset_range [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    (hG : G.IsAcyclic) {d : DelayConfig G} {Ne : Set V} [DecidablePred (· ∈ Ne)] {i : V}
    {Φ : NodeDynamics G d} (hΦ : IsAnalyticNodeFn (Φ i))
    {z₀ : NodeInputSpace G d i}
    (hnhds : Set.range (fun u : ExcitationSignal V ↦ inNeighborOutputMap hG Φ Ne i u 0) ∈ 𝓝 z₀) :
    IsIdentifiableNodeAt hG {Ψ | IsAnalyticNodeDynamics Ψ} Ne i Φ := by
  intro Φ' hΦ' hF
  have hev : Φ i =ᶠ[𝓝 z₀] Φ' i := by
    filter_upwards [hnhds] with z hz
    rcases hz with ⟨u, rfl⟩
    exact eq_on_range_inNeighborOutputMap hG hF i u 0
  exact AnalyticOnNhd.eq_of_eventuallyEq hΦ (hΦ' i) hev

end Model

/-! ### NFIR causal ancestor-horizon theorems (Equation (2)) -/

section CausalHorizon

variable {V : Type*}

private theorem nodeOutput_eq_of_lag_invariant [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    {d : DelayConfig G} (Φ : NodeDynamics G d) (u₁ u₂ : ExcitationSignal V) (i : V) (k : ℤ)
    (hagree : ∀ v : V, Relation.ReflTransGen G.Adj v i →
      ∀ s : ℤ, k - (Fintype.card V * maxDelayBound d + 1 : ℕ) ≤ s → s ≤ k - 1 →
        u₁ v s = u₂ v s)
    (σ : V ≃ Fin (Fintype.card V)) (hσ : ∀ ⦃u v : V⦄, G.Adj u v → σ u < σ v)
    (v : V) (m : ℤ) (hvi : Relation.ReflTransGen G.Adj v i) (hm_le : m ≤ k)
    (hinv : (k - m) + ((σ v : ℕ) : ℤ) * (maxDelayBound d : ℤ) ≤
      ((σ i : ℕ) : ℤ) * (maxDelayBound d : ℤ)) :
    nodeOutput hG Φ u₁ v m = nodeOutput hG Φ u₂ v m := by
  induction v using (wf_adj_of_isAcyclic hG).induction generalizing m with
  | h v ih =>
    rw [nodeOutput_eq, nodeOutput_eq]
    have hu : u₁ v (m - 1) = u₂ v (m - 1) := by
      refine hagree v hvi (m - 1) ?_ (by omega)
      have hσv_nonneg : (0 : ℤ) ≤ ((σ v : ℕ) : ℤ) * (maxDelayBound d : ℤ) := by positivity
      have hσi_le : ((σ i : ℕ) : ℤ) * (maxDelayBound d : ℤ) ≤
          (Fintype.card V : ℤ) * (maxDelayBound d : ℤ) :=
        Int.ofNat_le.mpr (Nat.mul_le_mul_right _ (le_of_lt (σ i).2))
      push_cast
      omega
    congr 1
    congr 1
    funext idx
    rcases idx with ⟨⟨j, hji⟩, ⟨ℓ, hℓ⟩⟩
    refine ih j hji (m - ℓ) (ReflTransGen.head hji hvi) (by omega) ?_
    have hσ_lt : (σ j : ℕ) + 1 ≤ (σ v : ℕ) := hσ hji
    have hℓ_le : ℓ ≤ maxDelayBound d := le_trans (Nat.lt_succ_iff.mp hℓ)
      (Finset.le_sup (f := fun p : V × V ↦ d.maxDelay p.1 p.2) (Finset.mem_univ (v, j)))
    have hnat : ℓ + (σ j : ℕ) * maxDelayBound d ≤ (σ v : ℕ) * maxDelayBound d := by
      calc
        ℓ + (σ j : ℕ) * maxDelayBound d
            ≤ maxDelayBound d + (σ j : ℕ) * maxDelayBound d := Nat.add_le_add_right hℓ_le _
        _ = ((σ j : ℕ) + 1) * maxDelayBound d := by ring
        _ ≤ (σ v : ℕ) * maxDelayBound d := Nat.mul_le_mul_right _ hσ_lt
    have hint : (ℓ : ℤ) + ((σ j : ℕ) : ℤ) * (maxDelayBound d : ℤ) ≤
        ((σ v : ℕ) : ℤ) * (maxDelayBound d : ℤ) := by exact_mod_cast hnat
    linarith

/-- **NFIR causality & finite memory for `nodeOutput` (Equation (2)):**
In a finite DAG `G`, `y_i^k` depends only on `u_v^s` at ancestors `v →* i` and times
`k - (|V| * d_max + 1) ≤ s ≤ k - 1`. -/
theorem nodeOutput_eq_of_eq_on_ancestors [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    {d : DelayConfig G} (Φ : NodeDynamics G d) (u₁ u₂ : ExcitationSignal V) (i : V) (k : ℤ)
    (hagree : ∀ v : V, Relation.ReflTransGen G.Adj v i →
      ∀ s : ℤ, k - (Fintype.card V * maxDelayBound d + 1 : ℕ) ≤ s → s ≤ k - 1 →
        u₁ v s = u₂ v s) :
    nodeOutput hG Φ u₁ i k = nodeOutput hG Φ u₂ i k := by
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hG
  exact nodeOutput_eq_of_lag_invariant hG Φ u₁ u₂ i k hagree σ hσ i k ReflTransGen.refl le_rfl
    (by simp)

/-- **NFIR causality & finite memory for `measuredFunction`
(Equation (2)):**
In a finite DAG `G`, `F_i(u)(k)` depends only on `u_j^s` at excited ancestors
`j ∈ \mathcal{N}^{e → i}` and times `k - (maxLagBound d + 1) ≤ s ≤ k - 1`. -/
theorem measuredFunction_eq_of_eq_on_excitedAncestors [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) {d : DelayConfig G} (Φ : NodeDynamics G d)
    (Ne : Set V) [DecidablePred (· ∈ Ne)] (i : V) (u₁ u₂ : ExcitationSignal V) (k : ℤ)
    (hagree : ∀ j ∈ Ne, Relation.ReflTransGen G.Adj j i →
      ∀ s : ℤ, k - (maxLagBound d + 1 : ℕ) ≤ s → s ≤ k - 1 → u₁ j s = u₂ j s) :
    measuredFunction hG Φ Ne i u₁ k = measuredFunction hG Φ Ne i u₂ k := by
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hG
  have hagree_restr : ∀ v : V, Relation.ReflTransGen G.Adj v i →
      ∀ s : ℤ, k - (Fintype.card V * maxDelayBound d + 1 : ℕ) ≤ s → s ≤ k - 1 →
        restrictExcitation Ne u₁ v s = restrictExcitation Ne u₂ v s := by
    intro v hvi s hs_lo hs_hi
    by_cases hv : v ∈ Ne
    · simp only [restrictExcitation_of_mem _ hv]
      rw [← maxLagBound_def] at hs_lo
      exact hagree v hv hvi s hs_lo hs_hi
    · simp only [restrictExcitation_of_notMem _ hv]
  simp only [measuredFunction_def]
  congr 1
  funext idx
  rcases idx with ⟨⟨j, hji⟩, ⟨ℓ, hℓ⟩⟩
  refine nodeOutput_eq_of_lag_invariant hG Φ (restrictExcitation Ne u₁)
    (restrictExcitation Ne u₂) i k hagree_restr σ hσ j (k - ℓ)
    (ReflTransGen.single hji) (by omega) ?_
  have hσ_lt : (σ j : ℕ) + 1 ≤ (σ i : ℕ) := hσ hji
  have hℓ_le : ℓ ≤ maxDelayBound d := le_trans (Nat.lt_succ_iff.mp hℓ)
    (Finset.le_sup (f := fun p : V × V ↦ d.maxDelay p.1 p.2) (Finset.mem_univ (i, j)))
  have hnat : ℓ + (σ j : ℕ) * maxDelayBound d ≤ (σ i : ℕ) * maxDelayBound d := by
    calc
      ℓ + (σ j : ℕ) * maxDelayBound d
          ≤ maxDelayBound d + (σ j : ℕ) * maxDelayBound d := Nat.add_le_add_right hℓ_le _
      _ = ((σ j : ℕ) + 1) * maxDelayBound d := by ring
      _ ≤ (σ i : ℕ) * maxDelayBound d := Nat.mul_le_mul_right _ hσ_lt
  have hint : (ℓ : ℤ) + ((σ j : ℕ) : ℤ) * (maxDelayBound d : ℤ) ≤
      ((σ i : ℕ) : ℤ) * (maxDelayBound d : ℤ) := by exact_mod_cast hnat
  linarith

end CausalHorizon

/-! ### Additive network model (Equation (4)) and $K$-analytic parametrization (Section 3) -/

section Parametrization

variable {V : Type*}

/-- Node dynamics induced by an additive edge-function family `F` (Equation (4)):
$$\Phi_i(y) = \sum_{j \in \mathcal{N}_i} f_{i, j}(y_j^{k-0}, \ldots, y_j^{k-m_{i, j}}).$$ -/
def additiveNodeDynamics [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    {d : DelayConfig G} (F : AdditiveEdgeDynamics G d) : NodeDynamics G d :=
  fun i x ↦ ∑ j : {j : V // G.Adj j i}, F i j (fun ℓ ↦ x ⟨j, ℓ⟩)

@[simp]
theorem additiveNodeDynamics_apply [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    {d : DelayConfig G} (F : AdditiveEdgeDynamics G d) (i : V) (x : NodeInputSpace G d i) :
    additiveNodeDynamics F i x =
      ∑ j : {j : V // G.Adj j i}, F i j (fun ℓ ↦ x ⟨j, ℓ⟩) := rfl

/-- Predicate asserting that node dynamics `Φ` arises from an additive edge-function family
(Equation (4)). -/
def IsAdditiveNodeDynamics [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    {d : DelayConfig G} (Φ : NodeDynamics G d) : Prop :=
  ∃ F : AdditiveEdgeDynamics G d, Φ = additiveNodeDynamics F

/-- An additive edge-function family `F` whose edge functions `F i j` are all real-analytic
on `ℝ^{m_{i, j} + 1}` induces analytic node dynamics in $\mathcal{F}^A$. -/
theorem isAnalyticNodeDynamics_additive [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    {d : DelayConfig G} {F : AdditiveEdgeDynamics G d}
    (hF : ∀ i j, AnalyticOnNhd ℝ (F i j) Set.univ) :
    IsAnalyticNodeDynamics (additiveNodeDynamics F) := by
  intro i x _
  have hfun : additiveNodeDynamics F i =
      fun y : NodeInputSpace G d i ↦ ∑ j : {j : V // G.Adj j i}, F i j (fun ℓ ↦ y ⟨j, ℓ⟩) := rfl
  rw [hfun]
  refine Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ ?_
  let projJ : NodeInputSpace G d i →L[ℝ] (Fin (d.maxDelay i j.1 + 1) → ℝ) :=
    ContinuousLinearMap.pi fun ℓ ↦ ContinuousLinearMap.proj (R := ℝ) (⟨j, ℓ⟩ : NodeInputIdx G d i)
  have hcomp : (fun y : NodeInputSpace G d i ↦ F i j (fun ℓ ↦ y ⟨j, ℓ⟩)) = F i j ∘ projJ := rfl
  rw [hcomp]
  exact (hF i j (projJ x) (Set.mem_univ _)).comp (projJ.analyticAt x)

/-- Evaluate an `AnalyticTail K` at `x : ℝ`: `x ^ (K + 1) * t.factor x`. -/
def AnalyticTail.eval {K : ℕ} (t : AnalyticTail K) (x : ℝ) : ℝ :=
  x ^ (K + 1) * t.factor x

lemma AnalyticTail.eval_def {K : ℕ} (t : AnalyticTail K) (x : ℝ) :
    t.eval x = x ^ (K + 1) * t.factor x := rfl

@[simp]
theorem AnalyticTail.eval_at_zero {K : ℕ} (t : AnalyticTail K) : t.eval 0 = 0 := by
  simp [AnalyticTail.eval]

/-- The zero tail `0`. -/
def AnalyticTail.zero (K : ℕ) : AnalyticTail K where
  factor := fun _ ↦ 0
  analytic := analyticOnNhd_const

@[simp]
theorem AnalyticTail.eval_zero {K : ℕ} (x : ℝ) : (AnalyticTail.zero K).eval x = 0 := by
  simp [AnalyticTail.eval, AnalyticTail.zero]

/-- Evaluating an `AnalyticTail K` is real-analytic everywhere. -/
theorem AnalyticTail.analyticOnNhd_eval {K : ℕ} (t : AnalyticTail K) :
    AnalyticOnNhd ℝ t.eval Set.univ := fun x _ ↦
  (analyticAt_id.pow (K + 1)).mul (t.analytic x (Set.mem_univ x))

/-- The derivative of an `AnalyticTail K` is real-analytic on all of `ℝ`. -/
theorem AnalyticTail.analyticOnNhd_deriv_eval {K : ℕ} (t : AnalyticTail K) :
    AnalyticOnNhd ℝ (deriv t.eval) Set.univ := fun x _ ↦
  (t.analyticOnNhd_eval x (Set.mem_univ x)).deriv

/-- The univariate edge-delay function $f_{i,j}^{\{\ell\}}$ from Equation (6)
(`eq:parameterization`):
$$f_{i,j}^{\{\ell\}}(x) = \sum_{s=1}^K \alpha_{i,j,\ell}^{(s)} x^s + \beta_{i,j,\ell}(x).$$ -/
def edgeDelayFn {G : Digraph V} {d : DelayConfig G} {K : ℕ}
    (α : ParamIdx G d K → ℝ) (β : EdgeDelayIdx G d → AnalyticTail K)
    (e : EdgeDelayIdx G d) (x : ℝ) : ℝ :=
  (∑ s : Fin K, α (e, s) * x ^ (s.1 + 1)) + (β e).eval x

lemma edgeDelayFn_def {G : Digraph V} {d : DelayConfig G} {K : ℕ}
    (α : ParamIdx G d K → ℝ) (β : EdgeDelayIdx G d → AnalyticTail K)
    (e : EdgeDelayIdx G d) (x : ℝ) :
    edgeDelayFn α β e x = (∑ s : Fin K, α (e, s) * x ^ (s.1 + 1)) + (β e).eval x := rfl

@[simp]
theorem edgeDelayFn_zero {G : Digraph V} {d : DelayConfig G} {K : ℕ}
    (α : ParamIdx G d K → ℝ) (β : EdgeDelayIdx G d → AnalyticTail K)
    (e : EdgeDelayIdx G d) :
    edgeDelayFn α β e 0 = 0 := by
  simp [edgeDelayFn, zero_pow (Nat.succ_ne_zero _)]

/-- Every parametrized edge-delay function $f_{i,j}^{\{\ell\}}$ is real-analytic on all of `ℝ`. -/
theorem analyticOnNhd_edgeDelayFn {G : Digraph V} {d : DelayConfig G} {K : ℕ}
    (α : ParamIdx G d K → ℝ) (β : EdgeDelayIdx G d → AnalyticTail K)
    (e : EdgeDelayIdx G d) :
    AnalyticOnNhd ℝ (edgeDelayFn α β e) Set.univ := by
  intro x _
  have hsum : AnalyticAt ℝ (fun y : ℝ ↦ ∑ s : Fin K, α (e, s) * y ^ (s.1 + 1)) x :=
    Finset.analyticAt_fun_sum Finset.univ fun s _ ↦
      analyticAt_const.mul (analyticAt_id.pow (s.1 + 1))
  exact hsum.add ((β e).analyticOnNhd_eval x (Set.mem_univ x))

/-- The derivative $(f_{i,j}^{\{\ell\}})'(x)$ of the parametrized edge-delay function. -/
noncomputable def edgeDelayDeriv {G : Digraph V} {d : DelayConfig G} {K : ℕ}
    (α : ParamIdx G d K → ℝ) (β : EdgeDelayIdx G d → AnalyticTail K)
    (e : EdgeDelayIdx G d) (x : ℝ) : ℝ :=
  deriv (edgeDelayFn α β e) x

/-- Explicit formula for `edgeDelayDeriv α β e x`. -/
theorem edgeDelayDeriv_eq {G : Digraph V} {d : DelayConfig G} {K : ℕ}
    (α : ParamIdx G d K → ℝ) (β : EdgeDelayIdx G d → AnalyticTail K)
    (e : EdgeDelayIdx G d) (x : ℝ) :
    edgeDelayDeriv α β e x =
      (∑ s : Fin K, α (e, s) * ((s.1 + 1 : ℕ) : ℝ) * x ^ s.1) + deriv (β e).eval x := by
  unfold edgeDelayDeriv edgeDelayFn
  have h1 : HasDerivAt (fun y : ℝ ↦ ∑ s : Fin K, α (e, s) * y ^ (s.1 + 1))
      (∑ s : Fin K, α (e, s) * ((s.1 + 1 : ℕ) : ℝ) * x ^ s.1) x := by
    have hterm : ∀ s ∈ (Finset.univ : Finset (Fin K)),
        HasDerivAt (fun y : ℝ ↦ α (e, s) * y ^ (s.1 + 1))
          (α (e, s) * ((s.1 + 1 : ℕ) : ℝ) * x ^ s.1) x := fun s _ ↦ by
      simpa [Nat.add_sub_cancel, mul_assoc] using (hasDerivAt_pow (s.1 + 1) x).const_mul (α (e, s))
    simpa using HasDerivAt.fun_sum hterm
  have h2 : HasDerivAt (β e).eval (deriv (β e).eval x) x :=
    ((β e).analyticOnNhd_eval x (Set.mem_univ x)).differentiableAt.hasDerivAt
  exact (h1.add h2).deriv

/-- When `β = 0` and only the degree-1 term (`s = 0`) is nonzero,
`edgeDelayFn α β e x = α (e, 0) * x`. -/
theorem edgeDelayFn_linear {G : Digraph V} {d : DelayConfig G} {K : ℕ} (hK : 0 < K)
    (α : ParamIdx G d K → ℝ)
    (hlin : ∀ e (s : Fin K), s.1 ≠ 0 → α (e, s) = 0)
    (e : EdgeDelayIdx G d) (x : ℝ) :
    edgeDelayFn α (fun _ ↦ AnalyticTail.zero K) e x = α (e, ⟨0, hK⟩) * x := by
  unfold edgeDelayFn
  simp only [AnalyticTail.eval_zero, add_zero]
  rw [Finset.sum_eq_single ⟨0, hK⟩]
  · simp
  · intro s _ hs
    have hs0 : s.1 ≠ 0 := fun h ↦ hs (Fin.ext h)
    simp [hlin e s hs0]
  · intro h
    exact False.elim (h (Finset.mem_univ _))

/-- Derivative of `edgeDelayFn` in the linear specialization (`β = 0`, higher `α = 0`). -/
theorem edgeDelayDeriv_linear {G : Digraph V} {d : DelayConfig G} {K : ℕ} (hK : 0 < K)
    (α : ParamIdx G d K → ℝ)
    (hlin : ∀ e (s : Fin K), s.1 ≠ 0 → α (e, s) = 0)
    (e : EdgeDelayIdx G d) (x : ℝ) :
    edgeDelayDeriv α (fun _ ↦ AnalyticTail.zero K) e x = α (e, ⟨0, hK⟩) := by
  unfold edgeDelayDeriv
  have hfun : edgeDelayFn α (fun _ ↦ AnalyticTail.zero K) e = fun y ↦ α (e, ⟨0, hK⟩) * y :=
    funext (edgeDelayFn_linear hK α hlin e)
  rw [hfun]
  simp

/-- The fully additive node dynamics (`g_i = 0`) induced by `(α, β)` (Equation (5)). -/
def fullyAdditiveDynamics [Fintype V] {G : Digraph V} [DecidableRel G.Adj] {d : DelayConfig G}
    {K : ℕ} (α : ParamIdx G d K → ℝ) (β : EdgeDelayIdx G d → AnalyticTail K) :
    NodeDynamics G d :=
  fun i x ↦ ∑ idx : NodeInputIdx G d i, edgeDelayFn α β ⟨i, idx⟩ (x idx)

@[simp]
theorem fullyAdditiveDynamics_apply [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    {d : DelayConfig G} {K : ℕ} (α : ParamIdx G d K → ℝ)
    (β : EdgeDelayIdx G d → AnalyticTail K) (i : V) (x : NodeInputSpace G d i) :
    fullyAdditiveDynamics α β i x =
      ∑ idx : NodeInputIdx G d i, edgeDelayFn α β ⟨i, idx⟩ (x idx) := rfl

/-- The fully additive dynamics induced by `(α, β)` belongs to $\mathcal{F}^A$. -/
theorem isAnalyticNodeDynamics_fullyAdditive [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    {d : DelayConfig G} {K : ℕ} (α : ParamIdx G d K → ℝ)
    (β : EdgeDelayIdx G d → AnalyticTail K) :
    IsAnalyticNodeDynamics (fullyAdditiveDynamics α β) := by
  intro i x _
  refine Finset.analyticAt_fun_sum Finset.univ fun idx _ ↦ ?_
  have hproj : AnalyticAt ℝ (fun y : NodeInputSpace G d i ↦ y idx) x :=
    (ContinuousLinearMap.proj (R := ℝ) idx).analyticAt x
  exact AnalyticAt.comp (g := edgeDelayFn α β ⟨i, idx⟩)
    (f := fun y : NodeInputSpace G d i ↦ y idx)
    (analyticOnNhd_edgeDelayFn α β ⟨i, idx⟩ (x idx) (Set.mem_univ _)) hproj

/-- Non-additive (general analytic) parametrization with univariate part `(α, β)` plus
multivariate analytic interaction terms `g_i : NodeInputSpace G d i → ℝ` (Equation (3),
`eq:decomposition_Fi`). -/
def nonAdditiveDynamics [Fintype V] {G : Digraph V} [DecidableRel G.Adj] {d : DelayConfig G}
    {K : ℕ} (α : ParamIdx G d K → ℝ) (β : EdgeDelayIdx G d → AnalyticTail K)
    (g : NodeDynamics G d) : NodeDynamics G d :=
  fun i x ↦ fullyAdditiveDynamics α β i x + g i x

@[simp]
theorem nonAdditiveDynamics_apply [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    {d : DelayConfig G} {K : ℕ} (α : ParamIdx G d K → ℝ)
    (β : EdgeDelayIdx G d → AnalyticTail K) (g : NodeDynamics G d)
    (i : V) (x : NodeInputSpace G d i) :
    nonAdditiveDynamics α β g i x = fullyAdditiveDynamics α β i x + g i x := rfl

/-- `nonAdditiveDynamics α β g` is real-analytic whenever `g` is real-analytic. -/
theorem isAnalyticNodeDynamics_nonAdditive [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    {d : DelayConfig G} {K : ℕ} (α : ParamIdx G d K → ℝ)
    (β : EdgeDelayIdx G d → AnalyticTail K) {g : NodeDynamics G d}
    (hg : IsAnalyticNodeDynamics g) :
    IsAnalyticNodeDynamics (nonAdditiveDynamics α β g) := fun i x hx ↦
  (isAnalyticNodeDynamics_fullyAdditive α β i x hx).add (hg i x hx)

end Parametrization

end Papers.arxiv_2510_20537
