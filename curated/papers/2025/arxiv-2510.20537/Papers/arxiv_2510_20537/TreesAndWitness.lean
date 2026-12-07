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

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import TauCeti.Combinatorics.Digraph.ArrowWalk
public import Papers.arxiv_2510_20537.Sufficiency

import Mathlib.Analysis.Analytic.Linear
import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Combinatorics.SimpleGraph.Walk.Operations
import Mathlib.Combinatorics.SimpleGraph.Walk.Subwalks
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FinCases

/-!
# Directed Trees Characterization and Non-Additive Witness (Proposition 3, `arXiv:2510.20537`)

This module formalizes Proposition 3 of `arXiv:2510.20537` (Section 4.1)
and an intended-domain non-vacuity witness under standard Lean axioms:

- **Directed paths from sources (`exists_source_path_to`,
  `tree_hasVertexDisjointPaths_of_sources_excited`)**: in any finite directed tree
  (`IsDirectedTree`), every node is reached from a source by a directed path, and exciting all
  sources yields pairwise vertex-disjoint directed paths from `Ne` to every node's in-neighbors.
- **Proposition 3**:
  `tree_generic_identifiability_iff_sources_excited`,
  `tree_generic_identifiability_nonAdditive_iff_sources_excited`, and
  `tree_generic_identifiability_validEdge_iff_sources_excited`: in a finite directed tree with at
  least two nodes, generic identifiability in $\mathcal{F}^A$ (for additive dynamics, general
  non-additive dynamics, and non-additive dynamics satisfying Assumption 1 `IsValidEdgeDependence`)
  holds if and only if every source node is excited.
- **Non-vacuity witness (`threeNodeColliderDigraph`, `isDirectedTree_threeNodeCollider`,
  `threeNodeCollider_nonAdditive_identifiable`)**: concrete 3-node collider directed tree
  `0 → 2 ← 1` with a non-zero real-analytic non-additive interaction family witnessing generic
  identifiability with Assumption 1 when both sources `{0, 1}` are excited and non-identifiability
  when only `{0}` is excited.
-/

public section

open Filter Finset Function MeasureTheory Relation Set TauCeti

namespace Papers.arxiv_2510_20537

/-! ### Proposition 3: Directed Trees (Polytrees) -/

section DirectedTrees

variable {V : Type*}

/-- In any finite acyclic digraph `G`, every vertex `v` is reachable by a directed path
`p : ArrowWalk G.AdjHom s v` from some source vertex `s` (`G.IsSource s`). -/
theorem exists_source_path_to [Finite V] {G : Digraph V} (hG : G.IsAcyclic) (v : V) :
    ∃ (s : V) (p : ArrowWalk G.AdjHom s v), G.IsSource s ∧ p.IsPath := by
  classical
  induction v using (wf_adj_of_isAcyclic hG).induction with
  | h v ih =>
    by_cases h : ∃ u : V, G.Adj u v
    · obtain ⟨u, huv⟩ := h
      obtain ⟨s, p, hs, _⟩ := ih u huv
      exact ⟨s, ArrowWalk.cons p (PLift.up huv), hs, hG.isPath_arrowWalk _⟩
    · push Not at h
      exact ⟨v, ArrowWalk.nil v, Digraph.isSource_iff.mpr h, hG.isPath_arrowWalk _⟩

/-- Every directed walk `p` in an acyclic digraph `G` induces an undirected simple path in
`G.toSimpleGraphInclusive` with the exact same vertex list. -/
private theorem exists_undirected_walk_support_eq {G : Digraph V} (hG : G.IsAcyclic)
    {a b : V} (p : ArrowWalk G.AdjHom a b) :
    ∃ w : G.toSimpleGraphInclusive.Walk a b, w.support = p.vertices ∧ w.IsPath := by
  induction p with
  | nil =>
    exact ⟨SimpleGraph.Walk.nil, rfl, SimpleGraph.Walk.IsPath.nil⟩
  | @cons x y p e ih =>
    obtain ⟨w, hw, _⟩ := ih
    have hadj : G.toSimpleGraphInclusive.Adj x y :=
      ⟨hG.ne_of_transGen (TransGen.single e.down), Or.inl e.down⟩
    have hsupp : (w.concat hadj).support = (ArrowWalk.cons p e).vertices := by
      rw [SimpleGraph.Walk.support_concat, hw, ArrowWalk.vertices_cons, List.concat_eq_append]
    refine ⟨w.concat hadj, hsupp, ?_⟩
    rw [SimpleGraph.Walk.isPath_def, hsupp]
    exact (ArrowWalk.isPath_def (ArrowWalk.cons p e)).mp
      (hG.isPath_arrowWalk (ArrowWalk.cons p e))

/-- In a finite directed tree `G`, if every source belongs to `Ne`, then every node `i` admits
pairwise vertex-disjoint directed paths from `Ne` to its in-neighbors. -/
theorem tree_hasVertexDisjointPaths_of_sources_excited
    [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    (htree : IsDirectedTree G) (Ne : Finset V)
    (hsrc : ∀ s : V, G.IsSource s → s ∈ Ne) (i : V) :
    HasVertexDisjointPathsToInNeighbors G Ne i := by
  classical
  have hG : G.IsAcyclic := htree.1
  have hT : G.toSimpleGraphInclusive.IsTree := htree.2
  choose a P ha_src hP_path using fun b : inNeighborFinset G i ↦
    exists_source_path_to hG b.1
  refine ⟨a, P, fun b ↦ hsrc (a b) (ha_src b), hP_path, ?_⟩
  intro b₁ b₂ hne v hv₁ hv₂
  apply hne
  have hwalk_to_i : ∀ b : inNeighborFinset G i, v ∈ (P b).vertices →
      ∃ p : G.toSimpleGraphInclusive.Walk i v, p.IsPath ∧ b.1 ∈ p.support := by
    intro b hv
    have hbi : G.Adj b.1 i := mem_inNeighborFinset.mp b.2
    obtain ⟨wb, hwb_supp, hwb_path⟩ := exists_undirected_walk_support_eq hG (P b)
    have hvw : v ∈ wb.support := hwb_supp ▸ hv
    let r := wb.dropUntil v hvw
    have hr_sub : r.IsSubwalk wb := wb.isSubwalk_dropUntil hvw
    have hr_path : r.IsPath := SimpleGraph.Walk.isPath_of_isSubwalk hr_sub hwb_path
    have hr_supp : r.support ⊆ (P b).vertices :=
      hwb_supp ▸ (SimpleGraph.Walk.isSubwalk_iff_support_isInfix.mp hr_sub).subset
    have hi_notMem : i ∉ (P b).vertices := by
      have hnodup : (ArrowWalk.cons (P b) (PLift.up hbi)).vertices.Nodup :=
        (ArrowWalk.isPath_def _).mp (hG.isPath_arrowWalk _)
      rw [ArrowWalk.vertices_cons, List.concat_eq_append, List.nodup_append] at hnodup
      intro hi_mem
      exact hnodup.2.2 i hi_mem i (List.mem_singleton_self i) rfl
    have hadj : G.toSimpleGraphInclusive.Adj b.1 i :=
      ⟨hG.ne_of_transGen (TransGen.single hbi), Or.inl hbi⟩
    let s := r.concat hadj
    have hs_path : s.IsPath := hr_path.concat (fun hi_r ↦ hi_notMem (hr_supp hi_r)) hadj
    have hb_s : b.1 ∈ s.support :=
      r.support_subset_support_concat hadj r.end_mem_support
    exact ⟨s.reverse, hs_path.reverse, by simpa using hb_s⟩
  obtain ⟨p₁, hp₁_path, hb₁_p₁⟩ := hwalk_to_i b₁ hv₁
  obtain ⟨p₂, hp₂_path, hb₂_p₂⟩ := hwalk_to_i b₂ hv₂
  have hp_eq : p₁ = p₂ :=
    Subtype.ext_iff.mp
      (hT.isAcyclic.subsingleton_path i v |>.elim ⟨p₁, hp₁_path⟩ ⟨p₂, hp₂_path⟩)
  have hb₂_p₁ : b₂.1 ∈ p₁.support := hp_eq ▸ hb₂_p₂
  have hadj₁ : G.toSimpleGraphInclusive.Adj i b₁.1 :=
    ⟨(hG.ne_of_transGen (TransGen.single (mem_inNeighborFinset.mp b₁.2))).symm,
      Or.inr (mem_inNeighborFinset.mp b₁.2)⟩
  have hadj₂ : G.toSimpleGraphInclusive.Adj i b₂.1 :=
    ⟨(hG.ne_of_transGen (TransGen.single (mem_inNeighborFinset.mp b₂.2))).symm,
      Or.inr (mem_inNeighborFinset.mp b₂.2)⟩
  have hsnd₁ : b₁.1 = p₁.snd := hT.isAcyclic.eq_snd_of_adj_start hp₁_path hadj₁ hb₁_p₁
  have hsnd₂ : b₂.1 = p₁.snd := hT.isAcyclic.eq_snd_of_adj_start hp₁_path hadj₂ hb₂_p₁
  exact Subtype.ext (hsnd₁.trans hsnd₂.symm)

/-- Extract a parameter vector `α` from a $K$-generic property and fixed tail `β`. -/
private theorem exists_of_isKGeneric [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    {d : DelayConfig G} {K : ℕ}
    {P : (ParamIdx G d K → ℝ) → (EdgeDelayIdx G d → AnalyticTail K) → Prop}
    (hk : IsKGeneric d K P) (β : EdgeDelayIdx G d → AnalyticTail K) :
    ∃ α : ParamIdx G d K → ℝ, P α β := by
  have hnull : (volume : Measure (ParamIdx G d K → ℝ)) {α | ¬ P α β} = 0 := hk β
  have hpos : 0 < (volume : Measure (ParamIdx G d K → ℝ)) Set.univ :=
    isOpen_univ.measure_pos volume Set.univ_nonempty
  by_contra hnot
  have huniv : {α : ParamIdx G d K → ℝ | ¬ P α β} = Set.univ := by
    ext α
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact fun hP ↦ hnot ⟨α, hP⟩
  rw [huniv] at hnull
  exact hpos.ne' hnull

/-- Extract a witness `(K, α, β)` at delay config `d` from `IsGenericProperty`. -/
private theorem exists_of_isGenericProperty [Fintype V] {G : Digraph V} [DecidableRel G.Adj]
    {PropFamily : ∀ (d : DelayConfig G) (K : ℕ),
      (ParamIdx G d K → ℝ) → (EdgeDelayIdx G d → AnalyticTail K) → Prop}
    (hgen : IsGenericProperty G PropFamily) (d : DelayConfig G) :
    ∃ (K : ℕ) (_ : 0 < K) (α : ParamIdx G d K → ℝ) (β : EdgeDelayIdx G d → AnalyticTail K),
      PropFamily d K α β := by
  obtain ⟨K, hK, hd⟩ := hgen
  let β : EdgeDelayIdx G d → AnalyticTail K := fun _ ↦ AnalyticTail.zero K
  obtain ⟨α, hα⟩ := exists_of_isKGeneric (hd d) β
  exact ⟨K, hK, α, β, hα⟩

/-- **Proposition 3 (`\label{prop:trees}`, Fully additive generic identifiability on directed
trees):**
In a finite directed tree `G` with `1 < Fintype.card V`, the fully additive network is generically
identifiable in $\mathcal{F}^A$ if and only if every source node of `G` belongs to `Ne`. -/
theorem tree_generic_identifiability_iff_sources_excited
    [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (htree : IsDirectedTree G) (hcard : 1 < Fintype.card V) (Ne : Finset V) :
    (∀ s : V, G.IsSource s → s ∈ Ne) ↔
      IsGenericProperty G fun _d _K α β ↦
        IsIdentifiableNetworkAt htree.1 {Ψ | IsAnalyticNodeDynamics Ψ} (Ne : Set V)
          (fullyAdditiveDynamics α β) := by
  rw [isDirectedTree_def] at htree
  constructor
  · intro hsrc
    exact generic_identifiability_fullyAdditive_of_vertexDisjointPaths htree.1 Ne
      (tree_hasVertexDisjointPaths_of_sources_excited htree Ne hsrc)
  · intro hgen s hs
    by_contra hsNe
    obtain ⟨_K, _hK, α, β, hident⟩ := exists_of_isGenericProperty hgen ⟨fun _ _ ↦ 0⟩
    obtain ⟨_, _, _, hnot⟩ := source_unexcited_not_identifiable_of_weaklyConnected
      htree.1 htree.2.connected hcard hs (Finset.mem_coe.not.mpr hsNe)
      (isAnalyticNodeDynamics_fullyAdditive α β)
    exact hnot hident

/-- **Proposition 3 (`\label{prop:trees}`, General non-additive generic identifiability on directed
trees):**
In a finite directed tree `G` with `1 < Fintype.card V`, for any real-analytic higher-order
interaction family `g : ∀ d, NodeDynamics G d`, the non-additive network
`nonAdditiveDynamics α β (g d)` is generically identifiable in $\mathcal{F}^A$ if and only if
every source node of `G` belongs to `Ne`. -/
theorem tree_generic_identifiability_nonAdditive_iff_sources_excited
    [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (htree : IsDirectedTree G) (hcard : 1 < Fintype.card V) (Ne : Finset V)
    (g : ∀ d : DelayConfig G, NodeDynamics G d)
    (hg_an : ∀ d : DelayConfig G, IsAnalyticNodeDynamics (g d)) :
    (∀ s : V, G.IsSource s → s ∈ Ne) ↔
      IsGenericProperty G fun d _K α β ↦
        IsIdentifiableNetworkAt htree.1 {Ψ | IsAnalyticNodeDynamics Ψ} (Ne : Set V)
          (nonAdditiveDynamics α β (g d)) := by
  rw [isDirectedTree_def] at htree
  constructor
  · intro hsrc
    exact generic_identifiability_nonAdditive_isGenericProperty htree.1 Ne
      (tree_hasVertexDisjointPaths_of_sources_excited htree Ne hsrc) g hg_an
  · intro hgen s hs
    by_contra hsNe
    let d₀ : DelayConfig G := ⟨fun _ _ ↦ 0⟩
    obtain ⟨_K, _hK, α, β, hident⟩ := exists_of_isGenericProperty hgen d₀
    obtain ⟨_, _, _, hnot⟩ := source_unexcited_not_identifiable_of_weaklyConnected
      htree.1 htree.2.connected hcard hs (Finset.mem_coe.not.mpr hsNe)
      (isAnalyticNodeDynamics_nonAdditive α β (hg_an d₀))
    exact hnot hident

/-- **Proposition 3 (`\label{prop:trees}`, Non-additive generic identifiability with Assumption 1 on
directed trees):**
In a finite directed tree `G` with `1 < Fintype.card V`, for any real-analytic higher-order
interaction family `g : ∀ d, NodeDynamics G d`, `nonAdditiveDynamics α β (g d)` generically
satisfies `IsValidEdgeDependence` and is identifiable in
`{Ψ | IsAnalyticNodeDynamics Ψ ∧ IsValidEdgeDependence Ψ}` if and only if every source node of `G`
belongs to `Ne`. -/
theorem tree_generic_identifiability_validEdge_iff_sources_excited
    [Fintype V] [DecidableEq V] {G : Digraph V} [DecidableRel G.Adj]
    (htree : IsDirectedTree G) (hcard : 1 < Fintype.card V) (Ne : Finset V)
    (g : ∀ d : DelayConfig G, NodeDynamics G d)
    (hg_an : ∀ d : DelayConfig G, IsAnalyticNodeDynamics (g d)) :
    (∀ s : V, G.IsSource s → s ∈ Ne) ↔
      IsGenericProperty G fun d _K α β ↦
        IsValidEdgeDependence (nonAdditiveDynamics α β (g d)) ∧
        IsIdentifiableNetworkAt htree.1
          {Ψ | IsAnalyticNodeDynamics Ψ ∧ IsValidEdgeDependence Ψ}
          (Ne : Set V) (nonAdditiveDynamics α β (g d)) := by
  rw [isDirectedTree_def] at htree
  constructor
  · intro hsrc
    exact ⟨1, zero_lt_one, fun d ↦
      generic_identifiability_nonAdditive_validEdge_of_vertexDisjointPaths htree.1 d Ne
        (tree_hasVertexDisjointPaths_of_sources_excited htree Ne hsrc) 1 zero_lt_one
        (g d) (hg_an d)⟩
  · intro hgen s hs
    by_contra hsNe
    let d₀ : DelayConfig G := ⟨fun _ _ ↦ 0⟩
    obtain ⟨_K, _hK, α, β, hdep, hident⟩ := exists_of_isGenericProperty hgen d₀
    obtain ⟨_, _, _, hnot⟩ :=
      source_unexcited_not_identifiable_of_weaklyConnected_validEdgeDependence
        htree.1 htree.2.connected hcard hs (Finset.mem_coe.not.mpr hsNe)
        (isAnalyticNodeDynamics_nonAdditive α β (hg_an d₀)) hdep
    exact hnot hident

end DirectedTrees

/-! ### Intended-Domain Non-Vacuity Witness: 3-Node Collider Directed Tree -/

section Witness

/-- The 3-node collider directed tree `0 → 2 ← 1` on `Fin 3`. -/
@[expose]
def threeNodeColliderDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 2) ∨ (u = 1 ∧ v = 2)

/-- Decidable adjacency instance for `threeNodeColliderDigraph`. -/
instance instDecidableRelThreeNodeColliderDigraphAdj :
    DecidableRel threeNodeColliderDigraph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- `threeNodeColliderDigraph` is a directed tree (`IsDirectedTree`). -/
theorem isDirectedTree_threeNodeCollider : IsDirectedTree threeNodeColliderDigraph := by
  rw [isDirectedTree_def]
  refine ⟨?_, ?_⟩
  · intro v hv
    have hlt : ∀ {a b : Fin 3},
        Relation.TransGen threeNodeColliderDigraph.Adj a b → a.1 < b.1 := fun hab ↦ by
      induction hab with
      | single h => rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      | tail _ h ih =>
        exact lt_trans ih (by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
    exact lt_irrefl _ (hlt hv)
  · let φ : SimpleGraph.pathGraph 3 ≃g threeNodeColliderDigraph.toSimpleGraphInclusive :=
      { toEquiv := Equiv.swap (1 : Fin 3) 2
        map_rel_iff' := by
          intro u v
          simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj,
            SimpleGraph.pathGraph_adj]
          fin_cases u <;> fin_cases v <;> decide }
    exact (SimpleGraph.Iso.isTree_iff φ).mp (SimpleGraph.isTree_pathGraph_add_one 2)

/-- Bilinear lag-0 interaction at the collider sink node `2` of `threeNodeColliderDigraph`. -/
private def threeNodeColliderInteraction (d : DelayConfig threeNodeColliderDigraph) :
    NodeDynamics threeNodeColliderDigraph d
  | ⟨0, _⟩ => fun _ ↦ 0
  | ⟨1, _⟩ => fun _ ↦ 0
  | ⟨2, _⟩ => fun x ↦
      x ⟨⟨0, Or.inl ⟨rfl, rfl⟩⟩, ⟨0, Nat.succ_pos _⟩⟩ *
        x ⟨⟨1, Or.inr ⟨rfl, rfl⟩⟩, ⟨0, Nat.succ_pos _⟩⟩

/-- Intended-domain non-vacuity witness for Proposition 3:
on `threeNodeColliderDigraph` (`1 < Fintype.card (Fin 3)`), `threeNodeColliderInteraction` is a
non-zero real-analytic non-additive interaction family that is generically identifiable with
Assumption 1 (`IsValidEdgeDependence`) when both sources `{0, 1}` are excited, fails generic
identifiability when only `{0}` is excited, and admits an explicit parameter realization `α`
satisfying `IsAnalyticNodeDynamics`, `IsValidEdgeDependence`, and `IsIdentifiableNetworkAt`. -/
theorem threeNodeCollider_nonAdditive_identifiable :
    ∃ (g : ∀ d : DelayConfig threeNodeColliderDigraph,
        NodeDynamics threeNodeColliderDigraph d),
      (∀ d, IsAnalyticNodeDynamics (g d)) ∧
      (∀ d, g d ≠ 0) ∧
      (IsGenericProperty threeNodeColliderDigraph fun d _K α β ↦
        IsValidEdgeDependence (nonAdditiveDynamics α β (g d)) ∧
        IsIdentifiableNetworkAt isDirectedTree_threeNodeCollider.1
          {Ψ | IsAnalyticNodeDynamics Ψ ∧ IsValidEdgeDependence Ψ}
          (({0, 1} : Finset (Fin 3)) : Set (Fin 3))
          (nonAdditiveDynamics α β (g d))) ∧
      ¬ (IsGenericProperty threeNodeColliderDigraph fun d _K α β ↦
        IsIdentifiableNetworkAt isDirectedTree_threeNodeCollider.1
          {Ψ | IsAnalyticNodeDynamics Ψ}
          (({0} : Finset (Fin 3)) : Set (Fin 3))
          (nonAdditiveDynamics α β (g d))) ∧
      (∃ (d : DelayConfig threeNodeColliderDigraph)
         (α : ParamIdx threeNodeColliderDigraph d 1 → ℝ),
        let Φ := nonAdditiveDynamics α (fun _ ↦ AnalyticTail.zero 1) (g d)
        IsAnalyticNodeDynamics Φ ∧
        IsValidEdgeDependence Φ ∧
        IsIdentifiableNetworkAt isDirectedTree_threeNodeCollider.1
          {Ψ | IsAnalyticNodeDynamics Ψ}
          (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) Φ ∧
        IsIdentifiableNetworkAt isDirectedTree_threeNodeCollider.1
          {Ψ | IsAnalyticNodeDynamics Ψ ∧ IsValidEdgeDependence Ψ}
          (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) Φ) := by
  have hg_an : ∀ d, IsAnalyticNodeDynamics (threeNodeColliderInteraction d) := by
    intro d
    rw [isAnalyticNodeDynamics_def]
    intro i
    rw [isAnalyticNodeFn_def]
    fin_cases i
    · exact analyticOnNhd_const
    · exact analyticOnNhd_const
    · intro x _
      exact ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : NodeInputIdx threeNodeColliderDigraph d 2 ↦ ℝ)
        ⟨⟨0, Or.inl ⟨rfl, rfl⟩⟩, ⟨0, Nat.succ_pos _⟩⟩).analyticAt x).mul
        ((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : NodeInputIdx threeNodeColliderDigraph d 2 ↦ ℝ)
        ⟨⟨1, Or.inr ⟨rfl, rfl⟩⟩, ⟨0, Nat.succ_pos _⟩⟩).analyticAt x)
  have hg_ne : ∀ d, threeNodeColliderInteraction d ≠ 0 := by
    intro d heq
    have hval : threeNodeColliderInteraction d 2 (fun _ ↦ 1) = 0 := by
      rw [heq]; rfl
    norm_num [threeNodeColliderInteraction] at hval
  have hsrc_all : ∀ s : Fin 3, threeNodeColliderDigraph.IsSource s →
      s ∈ ({0, 1} : Finset (Fin 3)) := by
    intro s hs
    rw [Digraph.isSource_iff] at hs
    fin_cases s
    · simp
    · simp
    · exact False.elim (hs 0 (Or.inl ⟨rfl, rfl⟩))
  have hgen_valid : IsGenericProperty threeNodeColliderDigraph fun d _K α β ↦
      IsValidEdgeDependence (nonAdditiveDynamics α β (threeNodeColliderInteraction d)) ∧
      IsIdentifiableNetworkAt isDirectedTree_threeNodeCollider.1
        {Ψ | IsAnalyticNodeDynamics Ψ ∧ IsValidEdgeDependence Ψ}
        (({0, 1} : Finset (Fin 3)) : Set (Fin 3))
        (nonAdditiveDynamics α β (threeNodeColliderInteraction d)) :=
    (tree_generic_identifiability_validEdge_iff_sources_excited
      isDirectedTree_threeNodeCollider (by decide) {0, 1}
      threeNodeColliderInteraction hg_an).mp hsrc_all
  have hnot_partial : ¬ (IsGenericProperty threeNodeColliderDigraph fun d _K α β ↦
      IsIdentifiableNetworkAt isDirectedTree_threeNodeCollider.1
        {Ψ | IsAnalyticNodeDynamics Ψ}
        (({0} : Finset (Fin 3)) : Set (Fin 3))
        (nonAdditiveDynamics α β (threeNodeColliderInteraction d))) := by
    rw [← tree_generic_identifiability_nonAdditive_iff_sources_excited
      isDirectedTree_threeNodeCollider (by decide) {0}
      threeNodeColliderInteraction hg_an]
    intro h
    have h1 : (1 : Fin 3) ∈ ({0} : Finset (Fin 3)) :=
      h 1 (Digraph.isSource_iff.mpr (by decide))
    exact absurd h1 (by decide)
  let d₀ : DelayConfig threeNodeColliderDigraph := ⟨fun _ _ ↦ 0⟩
  let β₀ : EdgeDelayIdx threeNodeColliderDigraph d₀ → AnalyticTail 1 :=
    fun _ ↦ AnalyticTail.zero 1
  have hk1 : IsKGeneric d₀ 1 fun α β ↦
      IsValidEdgeDependence (nonAdditiveDynamics α β (threeNodeColliderInteraction d₀)) ∧
      IsIdentifiableNetworkAt isDirectedTree_threeNodeCollider.1
        {Ψ | IsAnalyticNodeDynamics Ψ ∧ IsValidEdgeDependence Ψ}
        (({0, 1} : Finset (Fin 3)) : Set (Fin 3))
        (nonAdditiveDynamics α β (threeNodeColliderInteraction d₀)) :=
    generic_identifiability_nonAdditive_validEdge_of_vertexDisjointPaths
      isDirectedTree_threeNodeCollider.1 d₀ {0, 1}
      (tree_hasVertexDisjointPaths_of_sources_excited isDirectedTree_threeNodeCollider {0, 1}
        hsrc_all)
      1 zero_lt_one (threeNodeColliderInteraction d₀) (hg_an d₀)
  have hk1_full : IsKGeneric d₀ 1 fun α β ↦
      IsIdentifiableNetworkAt isDirectedTree_threeNodeCollider.1
        {Ψ | IsAnalyticNodeDynamics Ψ}
        (({0, 1} : Finset (Fin 3)) : Set (Fin 3))
        (nonAdditiveDynamics α β (threeNodeColliderInteraction d₀)) :=
    generic_identifiability_nonAdditive_of_vertexDisjointPaths
      isDirectedTree_threeNodeCollider.1 d₀ {0, 1}
      (tree_hasVertexDisjointPaths_of_sources_excited isDirectedTree_threeNodeCollider {0, 1}
        hsrc_all)
      1 zero_lt_one (threeNodeColliderInteraction d₀) (hg_an d₀)
  have hk_both : IsKGeneric d₀ 1 fun α β ↦
      IsValidEdgeDependence (nonAdditiveDynamics α β (threeNodeColliderInteraction d₀)) ∧
      IsIdentifiableNetworkAt isDirectedTree_threeNodeCollider.1
        {Ψ | IsAnalyticNodeDynamics Ψ}
        (({0, 1} : Finset (Fin 3)) : Set (Fin 3))
        (nonAdditiveDynamics α β (threeNodeColliderInteraction d₀)) ∧
      IsIdentifiableNetworkAt isDirectedTree_threeNodeCollider.1
        {Ψ | IsAnalyticNodeDynamics Ψ ∧ IsValidEdgeDependence Ψ}
        (({0, 1} : Finset (Fin 3)) : Set (Fin 3))
        (nonAdditiveDynamics α β (threeNodeColliderInteraction d₀)) := by
    intro β
    refine measure_mono_null (fun α hα ↦ ?_) (measure_union_null (hk1 β) (hk1_full β))
    by_contra hmem
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at hmem
    exact hα ⟨hmem.1.1, hmem.2, hmem.1.2⟩
  obtain ⟨α₁, hdep₁, hident₁, hident_valid₁⟩ := exists_of_isKGeneric hk_both β₀
  exact ⟨threeNodeColliderInteraction, hg_an, hg_ne, hgen_valid, hnot_partial,
    ⟨d₀, α₁, isAnalyticNodeDynamics_nonAdditive α₁ β₀ (hg_an d₀), hdep₁, hident₁, hident_valid₁⟩⟩

end Witness

end Papers.arxiv_2510_20537
