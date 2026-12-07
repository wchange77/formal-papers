module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu, "Budgeted
   Dynamic Trace Structures for Token-Efficient Sequential Computation", arXiv:2605.22879,
   https://arxiv.org/abs/2605.22879. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Algorithms.Lean.TimeM
public import CslibFrontier.DataStructure.AVLTree.Erase
public import CslibFrontier.Foundations.Analysis.Asymptotics.CostBound
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2605_22879.TraceGraph

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Balanced-Bucket Trace Graphs, Deterministic BFS, and Theorem 5.1

This module formalizes the balanced-dictionary implementation and complexity analysis of
status-filtered trace graphs in `arXiv:2605.22879`:

- Section 3.1 & Section 4.1 (`main.tex:332-346`, `530-560`): `BalancedTraceGraph` backed by
  `Cslib.DataStructure.AVLTree`, representation invariant `ValidRep`, Algorithm 2
  (`\label{alg:upsert}`, `upsertTimed`), `setStateTimed`, deterministic child listing
  (`listChildrenTimed`), and queue-based breadth-first enumeration (`bfsDescendantsTimed`).
- Appendix A.1 (`main.tex:1189-1197`): deterministic breadth-first output independent of
  internal balanced-tree shapes (`bfsDescendantsTimed_deterministic`) and non-decreasing
  shortest-path frontier distance order (`ValidRep.bfsDescendantsTimed_spec`).
- Section 5.1 (`main.tex:742-759`): Theorem 5.1 (`graph_operation_bounds`) — exact non-asymptotic
  and `Cslib.CostIsBigO` bounds for edge upsert (`O(log d)`), state update (`O(log d)`), direct
  child listing (`O(k + log d)`), and state-filtered descendant enumeration (`O(m_P(u) + 1)`).
-/

public section

namespace Papers.arxiv_2605_22879

open Asymptotics Cslib Cslib.Algorithms.Lean Cslib.DataStructure

/-! ### Balanced-bucket trace graph and Algorithm 2 (§3.1, §4.1) -/

/-- Balanced-bucket trace graph storing state-partitioned `AVLTree` adjacency buckets `A[u, σ]`
and a child-to-parent map `M[v] = (u, σ)` (§3.1, `main.tex:332-346`). -/
structure BalancedTraceGraph (V S : Type*) where
  /-- Distinguished root vertex `r`. -/
  root : V
  /-- State-partitioned balanced adjacency buckets `A[u, σ]`. -/
  buckets : V → S → AVLTree V
  /-- Child-to-parent map `M[v] = some (u, σ)`. -/
  parentMap : V → Option (V × S)

namespace BalancedTraceGraph

/-- Representation invariant coupling a `BalancedTraceGraph` to an abstract `TraceGraph`. -/
structure ValidRep {V S : Type*} [LinearOrder V] [DecidableEq S]
    (bt : BalancedTraceGraph V S) (G : TraceGraph V S) : Prop where
  /-- The root matches `G.root`. -/
  root_eq : bt.root = G.root
  /-- Every adjacency bucket is a valid height-balanced AVL tree. -/
  buckets_valid : ∀ u σ, AVLTree.Valid (bt.buckets u σ)
  /-- Adjacency buckets are consistent with the child-to-parent map `M`. -/
  bucket_iff_parentMap : ∀ u v σ,
    v ∈ AVLTree.elements (bt.buckets u σ) ↔ bt.parentMap v = some (u, σ)
  /-- The child-to-parent map represents `G.edges` exactly. -/
  edge_iff_parentMap : ∀ u v σ,
    ⟨u, v, σ⟩ ∈ G.edges ↔ bt.parentMap v = some (u, σ)

/-- The empty balanced trace graph with root `r` represents the edgeless graph on `{r}`. -/
def empty {V S : Type*} (r : V) : BalancedTraceGraph V S where
  root := r
  buckets := fun _ _ => .nil
  parentMap := fun _ => none

/-- `empty r` satisfies `ValidRep` for the edgeless trace graph on `{r}`. -/
theorem validRep_empty {V S : Type*} [LinearOrder V] [DecidableEq S] (r : V) :
    (empty (S := S) r).ValidRep ⟨{r}, r, ∅⟩ where
  root_eq := rfl
  buckets_valid := fun _ _ => AVLTree.valid_nil
  bucket_iff_parentMap := fun _ _ _ => by simp [empty]
  edge_iff_parentMap := fun _ _ _ => by simp [empty]

/-- Any balanced representation satisfies `CurrentParentInvariant` on its abstract graph. -/
theorem ValidRep.currentParentInvariant {V S : Type*} [LinearOrder V] [DecidableEq S]
    {bt : BalancedTraceGraph V S} {G : TraceGraph V S} (hr : bt.ValidRep G) :
    G.CurrentParentInvariant := by
  refine TraceGraph.currentParentInvariant_of_forall fun v _ u₁ σ₁ u₂ σ₂ h₁ h₂ => ?_
  have hm₁ := (hr.edge_iff_parentMap u₁ v σ₁).mp h₁
  have hm₂ := (hr.edge_iff_parentMap u₂ v σ₂).mp h₂
  have heq := Option.some.inj (hm₁.symm.trans hm₂)
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- Every single bucket `A[u, σ]` has cardinality at most the parent's outgoing degree `d(u)`. -/
theorem ValidRep.card_bucket_le_parentDegree {V S : Type*} [LinearOrder V] [DecidableEq S]
    {bt : BalancedTraceGraph V S} {G : TraceGraph V S} (hr : bt.ValidRep G) (u : V) (σ : S) :
    (AVLTree.elements (bt.buckets u σ)).card ≤ G.parentDegree u := by
  rw [TraceGraph.parentDegree_eq_card_filter]
  have hsub : AVLTree.elements (bt.buckets u σ) ⊆
      (G.edges.filter fun e => e.parent = u).image TraceEdge.child := by
    intro v hv
    rw [Finset.mem_image]
    refine ⟨⟨u, v, σ⟩, Finset.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
    exact (hr.edge_iff_parentMap u v σ).mpr ((hr.bucket_iff_parentMap u v σ).mp hv)
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Distinct state buckets at the same parent are disjoint. -/
theorem ValidRep.disjoint_buckets {V S : Type*} [LinearOrder V] [DecidableEq S]
    {bt : BalancedTraceGraph V S} {G : TraceGraph V S} (hr : bt.ValidRep G)
    (u : V) {σ₁ σ₂ : S} (hne : σ₁ ≠ σ₂) :
    Disjoint (AVLTree.elements (bt.buckets u σ₁)) (AVLTree.elements (bt.buckets u σ₂)) := by
  rw [Finset.disjoint_left]
  intro v h₁ h₂
  have hm₁ := (hr.bucket_iff_parentMap u v σ₁).mp h₁
  have hm₂ := (hr.bucket_iff_parentMap u v σ₂).mp h₂
  exact hne (congrArg Prod.snd (Option.some.inj (hm₁.symm.trans hm₂)))

/-- Sum of AVL node counts across all buckets for a parent equals `G.parentDegree u`. -/
theorem ValidRep.sum_numNodes_eq_parentDegree {V S : Type*} [LinearOrder V] [Fintype S]
    [DecidableEq S] {bt : BalancedTraceGraph V S} {G : TraceGraph V S} (hr : bt.ValidRep G)
    (u : V) :
    ∑ σ : S, (bt.buckets u σ).numNodes = G.parentDegree u := by
  have hcard : ∀ σ : S, (bt.buckets u σ).numNodes =
      (G.edges.filter fun e => e.parent = u ∧ e.state = σ).card := by
    intro σ
    rw [← AVLTree.card_elements (hr.buckets_valid u σ).ordered]
    refine Finset.card_bij (fun v _ => ⟨u, v, σ⟩) ?_ ?_ ?_
    · intro v hv
      exact Finset.mem_filter.mpr
        ⟨(hr.edge_iff_parentMap u v σ).mpr ((hr.bucket_iff_parentMap u v σ).mp hv), rfl, rfl⟩
    · intro v₁ _ v₂ _ hEq
      exact (TraceEdge.mk.inj hEq).2.1
    · intro e he
      obtain ⟨heG, rfl, rfl⟩ := Finset.mem_filter.mp he
      exact ⟨e.child, (hr.bucket_iff_parentMap e.parent e.child e.state).mpr
        ((hr.edge_iff_parentMap e.parent e.child e.state).mp heG), rfl⟩
  simp_rw [hcard]
  rw [← Finset.card_biUnion, TraceGraph.parentDegree_eq_card_filter]
  · congr 1
    ext e
    simp [Finset.mem_biUnion, Finset.mem_filter]
  · intro σ₁ _ σ₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e h₁ h₂
    exact hne ((Finset.mem_filter.mp h₁).2.2.symm.trans (Finset.mem_filter.mp h₂).2.2)

/-- Total AVL adjacency node count across `G.vertices` and all states equals `|E|`. -/
theorem ValidRep.total_adj_nodes_eq_card_edges {V S : Type*} [LinearOrder V] [Fintype S]
    [DecidableEq S] {bt : BalancedTraceGraph V S} {G : TraceGraph V S}
    (hr : bt.ValidRep G) (hwf : G.WellFormed) :
    ∑ u ∈ G.vertices, ∑ σ : S, (bt.buckets u σ).numNodes = G.edges.card := by
  simp_rw [hr.sum_numNodes_eq_parentDegree, TraceGraph.parentDegree_eq_card_filter]
  rw [← Finset.card_biUnion]
  · congr 1
    ext e
    simp only [Finset.mem_biUnion, Finset.mem_filter]
    constructor
    · rintro ⟨_, _, he, _⟩; exact he
    · intro he; exact ⟨e.parent, hwf.parent_mem he, he, rfl⟩
  · intro u₁ _ u₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro e h₁ h₂
    exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)

/-- Number of populated entries in `bt.parentMap` over `G.vertices` equals `|E|` (and is
`≤ |V|`). -/
theorem ValidRep.parentMap_entries_eq_card_edges {V S : Type*} [LinearOrder V] [DecidableEq S]
    {bt : BalancedTraceGraph V S} {G : TraceGraph V S}
    (hr : bt.ValidRep G) (hwf : G.WellFormed) :
    (G.vertices.filter fun v => (bt.parentMap v).isSome).card = G.edges.card := by
  symm
  refine Finset.card_bij (fun e _ => e.child) ?_ ?_ ?_
  · intro e he
    have hpm := (hr.edge_iff_parentMap e.parent e.child e.state).mp he
    exact Finset.mem_filter.mpr ⟨hwf.child_mem he, by simp [hpm]⟩
  · intro e₁ he₁ e₂ he₂ hchild
    have hm₁ := (hr.edge_iff_parentMap e₁.parent e₁.child e₁.state).mp he₁
    have hm₂ := (hr.edge_iff_parentMap e₂.parent e₂.child e₂.state).mp he₂
    rw [hchild] at hm₁
    have hpair := Option.some.inj (hm₁.symm.trans hm₂)
    exact TraceEdge.ext (congrArg Prod.fst hpair) hchild (congrArg Prod.snd hpair)
  · intro v hv
    obtain ⟨_, hsome⟩ := Finset.mem_filter.mp hv
    cases hpm : bt.parentMap v with
    | none => simp [hpm] at hsome
    | some p =>
      rcases p with ⟨u, σ⟩
      exact ⟨⟨u, v, σ⟩, (hr.edge_iff_parentMap u v σ).mpr hpm, rfl⟩

/-- **Algorithm 2 (`\label{alg:upsert}`, `main.tex:536-549`)**: upsert a status-labeled trace edge
`(u, v, σ)` on a balanced-bucket graph, counting `O(1)` parent-map operations plus exact
`AVLTree.eraseVisits` and `AVLTree.searchVisits`. -/
def upsertTimed {V S : Type*} [LinearOrder V] [DecidableEq S]
    (bt : BalancedTraceGraph V S) (u v : V) (σ : S) :
    TimeM ℕ (BalancedTraceGraph V S) :=
  match bt.parentMap v with
  | none =>
    let insertCost := AVLTree.searchVisits v (bt.buckets u σ)
    let buckets' : V → S → AVLTree V := fun u' σ' =>
      if u' = u ∧ σ' = σ then AVLTree.insert v (bt.buckets u σ) else bt.buckets u' σ'
    let parentMap' : V → Option (V × S) := fun x =>
      if x = v then some (u, σ) else bt.parentMap x
    ⟨⟨bt.root, buckets', parentMap'⟩, 1 + insertCost + 1⟩
  | some (u₀, σ₀) =>
    let eraseCost := AVLTree.eraseVisits v (bt.buckets u₀ σ₀)
    let buckets₁ : V → S → AVLTree V := fun u' σ' =>
      if u' = u₀ ∧ σ' = σ₀ then AVLTree.erase v (bt.buckets u₀ σ₀) else bt.buckets u' σ'
    let insertCost := AVLTree.searchVisits v (buckets₁ u σ)
    let buckets₂ : V → S → AVLTree V := fun u' σ' =>
      if u' = u ∧ σ' = σ then AVLTree.insert v (buckets₁ u σ) else buckets₁ u' σ'
    let parentMap' : V → Option (V × S) := fun x =>
      if x = v then some (u, σ) else bt.parentMap x
    ⟨⟨bt.root, buckets₂, parentMap'⟩, 1 + eraseCost + insertCost + 1⟩

/-- `upsertTimed` preserves `ValidRep` and realizes `TraceGraph.upsert`. -/
theorem ValidRep.upsertTimed {V S : Type*} [LinearOrder V] [DecidableEq S]
    {bt : BalancedTraceGraph V S} {G : TraceGraph V S} (hr : bt.ValidRep G)
    (u v : V) (σ : S) :
    (bt.upsertTimed u v σ).ret.ValidRep (G.upsert u v σ) := by
  unfold BalancedTraceGraph.upsertTimed
  cases hpm : bt.parentMap v with
  | none =>
    refine ⟨by simp [hr.root_eq], ?_, ?_, ?_⟩
    · intro u' σ'
      dsimp only
      split_ifs
      · exact AVLTree.valid_insert (hr.buckets_valid u σ) v
      · exact hr.buckets_valid u' σ'
    · intro u' w σ'
      dsimp only
      by_cases hwv : w = v
      · subst hwv
        simp only [↓reduceIte]
        by_cases hus : u' = u ∧ σ' = σ
        · obtain ⟨rfl, rfl⟩ := hus
          simp [AVLTree.elements_insert]
        · rw [ite_eq_right hus]
          have hnot : w ∉ AVLTree.elements (bt.buckets u' σ') := by
            rw [hr.bucket_iff_parentMap, hpm]; simp
          simp only [Option.some.injEq, Prod.mk.injEq]
          exact ⟨fun h => absurd h hnot, fun ⟨hu', hσ'⟩ => absurd ⟨hu'.symm, hσ'.symm⟩ hus⟩
      · simp only [ite_eq_right hwv]
        split_ifs with hus
        · obtain ⟨rfl, rfl⟩ := hus
          rw [AVLTree.elements_insert, Finset.mem_insert]
          simp [hwv, hr.bucket_iff_parentMap]
        · exact hr.bucket_iff_parentMap u' w σ'
    · intro u' w σ'
      dsimp only
      rw [TraceGraph.mem_upsert_edges_iff]
      simp only [TraceEdge.mk.injEq]
      by_cases hwv : w = v
      · subst hwv
        simp only [↓reduceIte, ne_eq, not_true_eq_false, and_false, or_false,
          Option.some.injEq, Prod.mk.injEq]
        exact ⟨fun ⟨hu', _, hσ'⟩ => ⟨hu'.symm, hσ'.symm⟩,
          fun ⟨hu', hσ'⟩ => ⟨hu'.symm, trivial, hσ'.symm⟩⟩
      · rw [ite_eq_right hwv]
        constructor
        · rintro (⟨_, hEq, _⟩ | ⟨he, _⟩)
          · exact absurd hEq hwv
          · exact (hr.edge_iff_parentMap u' w σ').mp he
        · intro hm
          exact Or.inr ⟨(hr.edge_iff_parentMap u' w σ').mpr hm, hwv⟩
  | some p =>
    rcases p with ⟨u₀, σ₀⟩
    set buckets₁ : V → S → AVLTree V := fun u' σ' =>
      if u' = u₀ ∧ σ' = σ₀ then AVLTree.erase v (bt.buckets u₀ σ₀) else bt.buckets u' σ'
    have hv₁ : ∀ u' σ', AVLTree.Valid (buckets₁ u' σ') := by
      intro u' σ'
      dsimp only [buckets₁]
      split_ifs
      · exact AVLTree.valid_erase (hr.buckets_valid u₀ σ₀) v
      · exact hr.buckets_valid u' σ'
    have hmem₁ : ∀ u' w σ',
        w ∈ AVLTree.elements (buckets₁ u' σ') ↔ w ≠ v ∧ bt.parentMap w = some (u', σ') := by
      intro u' w σ'
      dsimp only [buckets₁]
      split_ifs with h0
      · obtain ⟨rfl, rfl⟩ := h0
        rw [AVLTree.elements_erase (hr.buckets_valid u' σ').ordered, Finset.mem_erase,
          hr.bucket_iff_parentMap]
      · rw [hr.bucket_iff_parentMap]
        constructor
        · intro hm
          refine ⟨?_, hm⟩
          rintro rfl
          have hEq := Option.some.inj (hpm.symm.trans hm)
          exact h0 ⟨(congrArg Prod.fst hEq).symm, (congrArg Prod.snd hEq).symm⟩
        · exact And.right
    refine ⟨by simp [hr.root_eq], ?_, ?_, ?_⟩
    · intro u' σ'
      dsimp only
      by_cases hus : u' = u ∧ σ' = σ
      · rw [ite_eq_left hus]
        exact AVLTree.valid_insert (hv₁ u σ) v
      · rw [ite_eq_right hus]
        exact hv₁ u' σ'
    · intro u' w σ'
      dsimp only
      by_cases hwv : w = v
      · subst hwv
        simp only [↓reduceIte]
        by_cases hus : u' = u ∧ σ' = σ
        · rw [ite_eq_left hus]
          obtain ⟨rfl, rfl⟩ := hus
          simp [AVLTree.elements_insert]
        · rw [ite_eq_right hus]
          have hnot : w ∉ AVLTree.elements (buckets₁ u' σ') := by
            rw [hmem₁]; simp
          simp only [Option.some.injEq, Prod.mk.injEq]
          exact ⟨fun h => absurd h hnot, fun ⟨hu', hσ'⟩ => absurd ⟨hu'.symm, hσ'.symm⟩ hus⟩
      · simp only [ite_eq_right hwv]
        by_cases hus : u' = u ∧ σ' = σ
        · rw [ite_eq_left hus]
          obtain ⟨rfl, rfl⟩ := hus
          rw [AVLTree.elements_insert, Finset.mem_insert, hmem₁]
          simp [hwv]
        · rw [ite_eq_right hus, hmem₁]
          simp [hwv]
    · intro u' w σ'
      dsimp only
      rw [TraceGraph.mem_upsert_edges_iff]
      simp only [TraceEdge.mk.injEq]
      by_cases hwv : w = v
      · subst hwv
        simp only [↓reduceIte, ne_eq, not_true_eq_false, and_false, or_false,
          Option.some.injEq, Prod.mk.injEq]
        exact ⟨fun ⟨hu', _, hσ'⟩ => ⟨hu'.symm, hσ'.symm⟩,
          fun ⟨hu', hσ'⟩ => ⟨hu'.symm, trivial, hσ'.symm⟩⟩
      · rw [ite_eq_right hwv]
        constructor
        · rintro (⟨_, hEq, _⟩ | ⟨he, _⟩)
          · exact absurd hEq hwv
          · exact (hr.edge_iff_parentMap u' w σ').mp he
        · intro hm
          exact Or.inr ⟨(hr.edge_iff_parentMap u' w σ').mpr hm, hwv⟩

/-- Maximum parent degree affected by `upsert(u, v, σ)`: `max d(u₀) d(u)` if `v` had prior parent
`u₀`, or `d(u)` otherwise. -/
def affectedUpsertDegree {V S : Type*} [DecidableEq V]
    (bt : BalancedTraceGraph V S) (G : TraceGraph V S) (u v : V) : ℕ :=
  match bt.parentMap v with
  | none => G.parentDegree u
  | some (u₀, _) => max (G.parentDegree u₀) (G.parentDegree u)

/-- Exact logarithmic time bound for Algorithm 2 (`upsertTimed`, Theorem 5.1):
at most `2 + 4 * Nat.log 2 (d + 1)` operations where `d` is the affected parent degree. -/
theorem ValidRep.upsertTimed_time_le {V S : Type*} [LinearOrder V] [DecidableEq S]
    {bt : BalancedTraceGraph V S} {G : TraceGraph V S} (hr : bt.ValidRep G)
    (u v : V) (σ : S) :
    (bt.upsertTimed u v σ).time ≤ 2 + 4 * Nat.log 2 (bt.affectedUpsertDegree G u v + 1) := by
  unfold BalancedTraceGraph.upsertTimed affectedUpsertDegree
  cases hpm : bt.parentMap v with
  | none =>
    dsimp only
    have hv := hr.buckets_valid u σ
    have h1 := AVLTree.searchVisits_le_cachedHeight hv.heightConsistent v
    have h2 := hv.cachedHeight_le_two_mul_log
    have h3 : Nat.log 2 ((AVLTree.elements (bt.buckets u σ)).card + 1) ≤
        Nat.log 2 (G.parentDegree u + 1) :=
      Nat.log_mono_right (Nat.add_le_add_right (hr.card_bucket_le_parentDegree u σ) 1)
    omega
  | some p =>
    rcases p with ⟨u₀, σ₀⟩
    dsimp only
    have hv₀ := hr.buckets_valid u₀ σ₀
    have he1 := AVLTree.eraseVisits_le_cachedHeight hv₀.heightConsistent v
    have he2 := hv₀.cachedHeight_le_two_mul_log
    have he3 : Nat.log 2 ((AVLTree.elements (bt.buckets u₀ σ₀)).card + 1) ≤
        Nat.log 2 (max (G.parentDegree u₀) (G.parentDegree u) + 1) :=
      Nat.log_mono_right (Nat.add_le_add_right
        ((hr.card_bucket_le_parentDegree u₀ σ₀).trans (le_max_left _ _)) 1)
    set t₁ : AVLTree V :=
      if u = u₀ ∧ σ = σ₀ then AVLTree.erase v (bt.buckets u₀ σ₀) else bt.buckets u σ
    have hvt₁ : AVLTree.Valid t₁ := by
      dsimp only [t₁]
      split_ifs
      · exact AVLTree.valid_erase hv₀ v
      · exact hr.buckets_valid u σ
    have hcard₁ : (AVLTree.elements t₁).card ≤ G.parentDegree u := by
      dsimp only [t₁]
      split_ifs with h0
      · obtain ⟨rfl, rfl⟩ := h0
        rw [AVLTree.elements_erase hv₀.ordered]
        exact Finset.card_erase_le.trans (hr.card_bucket_le_parentDegree u σ)
      · exact hr.card_bucket_le_parentDegree u σ
    have hi1 := AVLTree.searchVisits_le_cachedHeight hvt₁.heightConsistent v
    have hi2 := hvt₁.cachedHeight_le_two_mul_log
    have hi3 : Nat.log 2 ((AVLTree.elements t₁).card + 1) ≤
        Nat.log 2 (max (G.parentDegree u₀) (G.parentDegree u) + 1) :=
      Nat.log_mono_right (Nat.add_le_add_right (hcard₁.trans (le_max_right _ _)) 1)
    omega

/-- Edge-state update (`main.tex:551-552`) as a specialization of `upsertTimed` keeping `v`'s
existing parent unchanged. -/
def setStateTimed {V S : Type*} [LinearOrder V] [DecidableEq S]
    (bt : BalancedTraceGraph V S) (v : V) (σ : S) :
    TimeM ℕ (BalancedTraceGraph V S) :=
  match bt.parentMap v with
  | none => ⟨bt, 1⟩
  | some (u, _) => bt.upsertTimed u v σ

/-- Affected parent degree for `setState(v, σ)` (`d(u)` if `v` has parent `u`, else `0`). -/
def affectedStateDegree {V S : Type*} [DecidableEq V]
    (bt : BalancedTraceGraph V S) (G : TraceGraph V S) (v : V) : ℕ :=
  match bt.parentMap v with
  | none => 0
  | some (u, _) => G.parentDegree u

/-- `setStateTimed` preserves `ValidRep` and realizes `TraceGraph.setState`. -/
theorem ValidRep.setStateTimed {V S : Type*} [LinearOrder V] [DecidableEq S]
    {bt : BalancedTraceGraph V S} {G : TraceGraph V S} (hr : bt.ValidRep G)
    (v : V) (σ : S) :
    (bt.setStateTimed v σ).ret.ValidRep (G.setState v σ) := by
  unfold BalancedTraceGraph.setStateTimed
  cases hpm : bt.parentMap v with
  | none =>
    refine ⟨by simp [hr.root_eq], hr.buckets_valid, hr.bucket_iff_parentMap, ?_⟩
    intro u' w σ'
    rw [← hr.edge_iff_parentMap u' w σ', TraceGraph.mem_setState_edges_iff]
    constructor
    · rintro ⟨e, he, hEq⟩
      have hne : e.child ≠ v := by
        intro hcv
        have hm := (hr.edge_iff_parentMap e.parent e.child e.state).mp he
        rw [hcv, hpm] at hm
        simp at hm
      rw [ite_eq_right hne] at hEq
      exact hEq ▸ he
    · intro he
      have hne : w ≠ v := by
        intro hwv
        have hm := (hr.edge_iff_parentMap u' w σ').mp he
        rw [hwv, hpm] at hm
        simp at hm
      exact ⟨⟨u', w, σ'⟩, he, by simp [hne]⟩
  | some p =>
    rcases p with ⟨u, σ₀⟩
    have hup := hr.upsertTimed u v σ
    refine ⟨by simpa using hup.root_eq, hup.buckets_valid, hup.bucket_iff_parentMap, ?_⟩
    intro u' w σ'
    rw [← hup.edge_iff_parentMap u' w σ', TraceGraph.mem_setState_edges_iff,
      TraceGraph.mem_upsert_edges_iff]
    simp only [TraceEdge.mk.injEq]
    constructor
    · rintro ⟨e, he, hEq⟩
      by_cases hcv : e.child = v
      · rw [ite_eq_left hcv] at hEq
        have hepm := (hr.edge_iff_parentMap e.parent e.child e.state).mp he
        rw [hcv, hpm] at hepm
        have hpu : e.parent = u := (congrArg Prod.fst (Option.some.inj hepm)).symm
        cases hEq
        exact Or.inl ⟨hpu, hcv, rfl⟩
      · rw [ite_eq_right hcv] at hEq
        subst hEq
        exact Or.inr ⟨he, hcv⟩
    · rintro (⟨rfl, rfl, rfl⟩ | ⟨he, hne⟩)
      · exact ⟨⟨u', w, σ₀⟩, (hr.edge_iff_parentMap u' w σ₀).mpr hpm, by simp⟩
      · exact ⟨⟨u', w, σ'⟩, he, by simp [hne]⟩

/-- Exact logarithmic time bound for `setStateTimed` (Theorem 5.1):
at most `2 + 4 * Nat.log 2 (d + 1)` operations where `d` is the affected parent degree. -/
theorem ValidRep.setStateTimed_time_le {V S : Type*} [LinearOrder V] [DecidableEq S]
    {bt : BalancedTraceGraph V S} {G : TraceGraph V S} (hr : bt.ValidRep G)
    (v : V) (σ : S) :
    (bt.setStateTimed v σ).time ≤ 2 + 4 * Nat.log 2 (bt.affectedStateDegree G v + 1) := by
  unfold BalancedTraceGraph.setStateTimed affectedStateDegree
  cases hpm : bt.parentMap v with
  | none => simp
  | some p =>
    rcases p with ⟨u, σ₀⟩
    have h := hr.upsertTimed_time_le u v σ
    unfold affectedUpsertDegree at h
    rw [hpm] at h
    dsimp only at h ⊢
    rwa [max_self] at h

/-! ### Direct child listing (`listChildrenTimed`, §4.1 & Theorem 5.1) -/

/-- Universe-polymorphic linear-time merge of two sorted lists in `TimeM ℕ`. -/
def mergeSortedTimed {V : Type*} [LinearOrder V] : List V → List V → TimeM ℕ (List V)
  | [], ys => pure ys
  | xs, [] => pure xs
  | x :: xs, y :: ys =>
    if x ≤ y then do
      TimeM.tick 1
      let rest ← mergeSortedTimed xs (y :: ys)
      pure (x :: rest)
    else do
      TimeM.tick 1
      let rest ← mergeSortedTimed (x :: xs) ys
      pure (y :: rest)

/-- `mergeSortedTimed xs ys` returns a permutation of `xs ++ ys`. -/
theorem mergeSortedTimed_perm {V : Type*} [LinearOrder V] (xs ys : List V) :
    List.Perm (mergeSortedTimed xs ys).ret (xs ++ ys) := by
  induction xs generalizing ys with
  | nil => simp [mergeSortedTimed]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [mergeSortedTimed]
    | cons y ys ihy =>
      unfold mergeSortedTimed
      split_ifs
      · simp only [TimeM.ret_bind, TimeM.ret_pure]
        exact (ihx (y :: ys)).cons x
      · simp only [TimeM.ret_bind, TimeM.ret_pure]
        exact (ihy.cons y).trans (List.perm_middle.symm)

/-- Merging two sorted lists via `mergeSortedTimed` yields a sorted list. -/
theorem mergeSortedTimed_pairwise {V : Type*} [LinearOrder V] {xs ys : List V}
    (hxs : xs.Pairwise (· ≤ ·)) (hys : ys.Pairwise (· ≤ ·)) :
    (mergeSortedTimed xs ys).ret.Pairwise (· ≤ ·) := by
  induction xs generalizing ys with
  | nil => simpa [mergeSortedTimed] using hys
  | cons x xs ihx =>
    induction ys with
    | nil => simpa [mergeSortedTimed] using hxs
    | cons y ys ihy =>
      unfold mergeSortedTimed
      split_ifs with hxy
      · simp only [TimeM.ret_bind, TimeM.ret_pure]
        refine List.pairwise_cons.mpr ⟨?_, ihx (List.pairwise_cons.mp hxs).2 hys⟩
        intro z hz
        have hmem := (mergeSortedTimed_perm xs (y :: ys)).mem_iff.mp hz
        rcases List.mem_append.mp hmem with hzx | hzy
        · exact (List.pairwise_cons.mp hxs).1 z hzx
        · rcases List.mem_cons.mp hzy with rfl | hzy'
          · exact hxy
          · exact hxy.trans ((List.pairwise_cons.mp hys).1 z hzy')
      · simp only [TimeM.ret_bind, TimeM.ret_pure]
        have hyx : y ≤ x := le_of_not_ge hxy
        refine List.pairwise_cons.mpr ⟨?_, ihy (List.pairwise_cons.mp hys).2⟩
        intro z hz
        have hmem := (mergeSortedTimed_perm (x :: xs) ys).mem_iff.mp hz
        rcases List.mem_append.mp hmem with hzx | hzy
        · rcases List.mem_cons.mp hzx with rfl | hzx'
          · exact hyx
          · exact hyx.trans ((List.pairwise_cons.mp hxs).1 z hzx')
        · exact (List.pairwise_cons.mp hys).1 z hzy

/-- `mergeSortedTimed xs ys` runs in at most `xs.length + ys.length` comparison ticks. -/
theorem mergeSortedTimed_time_le {V : Type*} [LinearOrder V] (xs ys : List V) :
    (mergeSortedTimed xs ys).time ≤ xs.length + ys.length := by
  induction xs generalizing ys with
  | nil => simp [mergeSortedTimed]
  | cons x xs ihx =>
    induction ys with
    | nil => simp [mergeSortedTimed]
    | cons y ys ihy =>
      unfold mergeSortedTimed
      split_ifs
      · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
        have := ihx (y :: ys)
        simp only [List.length_cons] at this ⊢
        omega
      · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
        simp only [List.length_cons] at ihy ⊢
        omega

/-- Recursive helper scanning the state list `states`, traversing each accepted `AVLTree` bucket
and merging sorted lists via `mergeSortedTimed`. -/
def listChildrenGo {V S : Type*} [LinearOrder V]
    (bt : BalancedTraceGraph V S) (P : S → Bool) (u : V) :
    List S → TimeM ℕ (List V)
  | [] => pure []
  | σ :: rest => do
    let acc ← listChildrenGo bt P u rest
    TimeM.tick 1
    if P σ then
      let bucketList := avlToList (bt.buckets u σ)
      TimeM.tick bucketList.length
      mergeSortedTimed bucketList acc
    else
      pure acc

/-- Direct state-filtered child listing on a balanced-bucket trace graph over an explicit
complete state list `states`. -/
def listChildrenTimed {V S : Type*} [LinearOrder V]
    (bt : BalancedTraceGraph V S) (states : List S) (P : S → Bool) (u : V) :
    TimeM ℕ (List V) :=
  listChildrenGo bt P u states

private theorem listChildrenGo_spec {V S : Type*} [LinearOrder V] [DecidableEq S]
    {bt : BalancedTraceGraph V S} {G : TraceGraph V S} (hr : bt.ValidRep G)
    (P : S → Bool) (u : V) {states : List S} (hnd : states.Nodup) :
    let res := listChildrenGo bt P u states
    (∀ x, x ∈ res.ret ↔ ∃ σ ∈ states, P σ = true ∧ x ∈ AVLTree.elements (bt.buckets u σ)) ∧
    res.ret.Nodup ∧
    res.ret.Pairwise (· ≤ ·) ∧
    res.time ≤ states.length + (states.length + 2) * res.ret.length := by
  induction states with
  | nil =>
    refine ⟨by simp [listChildrenGo], List.nodup_nil, List.Pairwise.nil, by simp [listChildrenGo]⟩
  | cons σ rest ih =>
    obtain ⟨hnotmem, hnd_rest⟩ := List.nodup_cons.mp hnd
    obtain ⟨hmem_acc, hnd_acc, hsort_acc, htime_acc⟩ := ih hnd_rest
    dsimp only [listChildrenGo]
    by_cases hP : P σ = true
    · simp only [hP, ↓reduceIte, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      set acc := listChildrenGo bt P u rest
      set bl := avlToList (bt.buckets u σ)
      have hperm := mergeSortedTimed_perm bl acc.ret
      have hlt_bl : bl.Pairwise (· < ·) := pairwise_lt_avlToList (hr.buckets_valid u σ).ordered
      have hnd_bl : bl.Nodup := hlt_bl.imp ne_of_lt
      have hsort_bl : bl.Pairwise (· ≤ ·) := hlt_bl.imp le_of_lt
      have hsort_m : (mergeSortedTimed bl acc.ret).ret.Pairwise (· ≤ ·) :=
        mergeSortedTimed_pairwise hsort_bl hsort_acc
      have hdisj : ∀ x ∈ bl, x ∉ acc.ret := by
        intro x hxbl hxacc
        obtain ⟨σ', hσ', _, hx'⟩ := (hmem_acc x).mp hxacc
        have hne : σ ≠ σ' := fun hEq => hnotmem (hEq ▸ hσ')
        exact Finset.disjoint_left.mp (hr.disjoint_buckets u hne) (mem_avlToList_iff.mp hxbl) hx'
      have hnd_m : (mergeSortedTimed bl acc.ret).ret.Nodup :=
        hperm.nodup_iff.mpr (List.nodup_append.mpr ⟨hnd_bl, hnd_acc, fun x hx y hy hEq =>
          hdisj x hx (hEq ▸ hy)⟩)
      have hmem_m : ∀ x, x ∈ (mergeSortedTimed bl acc.ret).ret ↔
          ∃ σ' ∈ σ :: rest, P σ' = true ∧ x ∈ AVLTree.elements (bt.buckets u σ') := by
        intro x
        rw [hperm.mem_iff, List.mem_append, mem_avlToList_iff, hmem_acc]
        constructor
        · rintro (hx | ⟨σ', hσ', hP', hx⟩)
          · exact ⟨σ, List.mem_cons_self, hP, hx⟩
          · exact ⟨σ', List.mem_cons_of_mem _ hσ', hP', hx⟩
        · rintro ⟨σ', hσ', hP', hx⟩
          rcases List.mem_cons.mp hσ' with rfl | hσ''
          · exact Or.inl hx
          · exact Or.inr ⟨σ', hσ'', hP', hx⟩
      have hlen_m : (mergeSortedTimed bl acc.ret).ret.length = bl.length + acc.ret.length := by
        simpa [List.length_append] using hperm.length_eq
      have hmt : (mergeSortedTimed bl acc.ret).time ≤ bl.length + acc.ret.length :=
        mergeSortedTimed_time_le bl acc.ret
      have htime : acc.time + (1 + (bl.length + (mergeSortedTimed bl acc.ret).time)) ≤
          (σ :: rest).length +
            ((σ :: rest).length + 2) * (mergeSortedTimed bl acc.ret).ret.length := by
        rw [List.length_cons, hlen_m]
        nlinarith
      exact ⟨hmem_m, hnd_m, hsort_m, htime⟩
    · have hPf : P σ = false := Bool.eq_false_iff.mpr hP
      simp only [hPf, Bool.false_eq_true, ↓reduceIte, TimeM.ret_bind,
        TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure]
      refine ⟨?_, hnd_acc, hsort_acc, ?_⟩
      · intro x
        rw [hmem_acc]
        constructor
        · rintro ⟨σ', hσ', hP', hx⟩
          exact ⟨σ', List.mem_cons_of_mem _ hσ', hP', hx⟩
        · rintro ⟨σ', hσ', hP', hx⟩
          rcases List.mem_cons.mp hσ' with rfl | hσ''
          · exact absurd hP' hP
          · exact ⟨σ', hσ'', hP', hx⟩
      · rw [List.length_cons]
        nlinarith

/-- Correctness and determinism of `listChildrenTimed`: returns the canonical sorted child list
`(G.children P u).sort (· ≤ ·)`, independent of internal AVL shapes and state-list order. -/
theorem ValidRep.listChildrenTimed_ret {V S : Type*} [LinearOrder V] [DecidableEq S]
    {bt : BalancedTraceGraph V S} {G : TraceGraph V S} (hr : bt.ValidRep G)
    {states : List S} (hnd : states.Nodup) (hcomp : ∀ σ : S, σ ∈ states)
    (P : S → Bool) (u : V) :
    (bt.listChildrenTimed states P u).ret = (G.children P u).sort (· ≤ ·) := by
  unfold listChildrenTimed
  obtain ⟨hmem, hnd_res, hsort_res, _⟩ := listChildrenGo_spec hr P u hnd
  have hmem_iff : ∀ x, x ∈ (listChildrenGo bt P u states).ret ↔
      x ∈ (G.children P u).sort (· ≤ ·) := by
    intro x
    rw [hmem, Finset.mem_sort, TraceGraph.mem_children_iff]
    constructor
    · rintro ⟨σ, _, hP, hx⟩
      exact ⟨σ, (hr.edge_iff_parentMap u x σ).mpr ((hr.bucket_iff_parentMap u x σ).mp hx), hP⟩
    · rintro ⟨σ, he, hP⟩
      exact ⟨σ, hcomp σ, hP,
        (hr.bucket_iff_parentMap u x σ).mpr ((hr.edge_iff_parentMap u x σ).mp he)⟩
  have hperm : List.Perm (listChildrenGo bt P u states).ret ((G.children P u).sort (· ≤ ·)) :=
    (List.perm_ext_iff_of_nodup hnd_res (Finset.sort_nodup _ _)).mpr hmem_iff
  exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => le_antisymm h₁ h₂)
    hsort_res (Finset.pairwise_sort _ _)

/-- Exact output-sensitive time bound for `listChildrenTimed` (Theorem 5.1):
`time ≤ |S| + (|S| + 2) * k` where `k = (G.children P u).card`. -/
theorem ValidRep.listChildrenTimed_time_le {V S : Type*} [LinearOrder V] [Fintype S]
    [DecidableEq S] {bt : BalancedTraceGraph V S} {G : TraceGraph V S} (hr : bt.ValidRep G)
    {states : List S} (hnd : states.Nodup) (hcomp : ∀ σ : S, σ ∈ states)
    (P : S → Bool) (u : V) :
    (bt.listChildrenTimed states P u).time ≤
      Fintype.card S + (Fintype.card S + 2) * (G.children P u).card := by
  have hret := hr.listChildrenTimed_ret hnd hcomp P u
  unfold listChildrenTimed at hret ⊢
  obtain ⟨_, _, _, htime⟩ := listChildrenGo_spec hr P u hnd
  have hlen_res : (listChildrenGo bt P u states).ret.length = (G.children P u).card := by
    rw [hret, Finset.length_sort]
  have hlen_states : states.length = Fintype.card S := by
    have hto : states.toFinset = Finset.univ := by
      ext σ; simp [hcomp σ]
    calc states.length = states.toFinset.card := (List.toFinset_card_of_nodup hnd).symm
      _ = (Finset.univ : Finset S).card := by rw [hto]
      _ = Fintype.card S := rfl
  rw [hlen_res, hlen_states] at htime
  exact htime

/-! ### Queue-based deterministic BFS descendant enumeration (§4.1, Thm 5.1, Appendix A.1) -/

/-- Fuel-bounded queue-based BFS loop accumulating `(popped, queue, visited)` with exact
operation counts. -/
def bfsLoop {V : Type*} [DecidableEq V] (succ : V → TimeM ℕ (List V)) :
    ℕ → List V → List V → Finset V → TimeM ℕ (List V × List V × Finset V)
  | 0, popped, queue, visited => pure (popped, queue, visited)
  | _ + 1, popped, [], visited => pure (popped, [], visited)
  | fuel + 1, popped, x :: rest, visited => do
    let cs ← succ x
    let newCs := cs.filter fun y => decide (y ∉ visited)
    let visited' := visited ∪ newCs.toFinset
    TimeM.tick (1 + cs.length)
    bfsLoop succ fuel (popped ++ [x]) (rest ++ newCs) visited'

/-- State-filtered breadth-first descendant enumeration on a balanced-bucket trace graph,
initialized from the sorted direct children of `u`. -/
def bfsDescendantsTimed {V S : Type*} [LinearOrder V]
    (bt : BalancedTraceGraph V S) (states : List S) (P : S → Bool) (u : V) (fuel : ℕ) :
    TimeM ℕ (List V) := do
  let initCs ← bt.listChildrenTimed states P u
  TimeM.tick (1 + initCs.length)
  let res ← bfsLoop (bt.listChildrenTimed states P) fuel [] initCs initCs.toFinset
  pure res.1

/-- Pure abstract breadth-first descendant enumeration depending only on `(G, P, u, fuel)`
(Appendix A.1). -/
def abstractBfsDescendants {V S : Type*} [LinearOrder V]
    (G : TraceGraph V S) (P : S → Bool) (u : V) (fuel : ℕ) : List V :=
  let succ : V → TimeM ℕ (List V) := fun x => pure ((G.children P x).sort (· ≤ ·))
  let initCs := (G.children P u).sort (· ≤ ·)
  (bfsLoop succ fuel [] initCs initCs.toFinset).ret.1

/-- `bfsLoop.ret` depends only on the pure return values `(succ ·).ret`, never on costs. -/
private theorem bfsLoop_ret_congr {V : Type*} [DecidableEq V]
    {succ₁ succ₂ : V → TimeM ℕ (List V)} (h : ∀ x, (succ₁ x).ret = (succ₂ x).ret) :
    ∀ fuel popped queue visited,
      (bfsLoop succ₁ fuel popped queue visited).ret =
        (bfsLoop succ₂ fuel popped queue visited).ret
  | 0, _, _, _ => rfl
  | _ + 1, _, [], _ => rfl
  | fuel + 1, popped, x :: rest, visited => by
    simp only [bfsLoop, TimeM.ret_bind, h x]
    exact bfsLoop_ret_congr h fuel _ _ _

/-- **Appendix A.1 (Deterministic breadth-first order, `main.tex:1189-1197`)**:
`bfsDescendantsTimed` returns the exact same vertex list as `abstractBfsDescendants G P u fuel`,
independent of internal AVL tree shapes and state enumeration order. -/
theorem ValidRep.bfsDescendantsTimed_ret_eq_abstract {V S : Type*} [LinearOrder V] [DecidableEq S]
    {bt : BalancedTraceGraph V S} {G : TraceGraph V S} (hr : bt.ValidRep G)
    {states : List S} (hnd : states.Nodup) (hcomp : ∀ σ : S, σ ∈ states)
    (P : S → Bool) (u : V) (fuel : ℕ) :
    (bt.bfsDescendantsTimed states P u fuel).ret = abstractBfsDescendants G P u fuel := by
  unfold bfsDescendantsTimed abstractBfsDescendants
  simp only [TimeM.ret_bind, TimeM.ret_pure, hr.listChildrenTimed_ret hnd hcomp P u]
  exact congrArg Prod.fst (bfsLoop_ret_congr
    (fun x => hr.listChildrenTimed_ret hnd hcomp P x) fuel [] _ _)

/-- Two balanced representations of the same trace graph (even with different AVL rotations)
produce identical breadth-first descendant lists (Appendix A.1). -/
theorem bfsDescendantsTimed_deterministic {V S : Type*} [LinearOrder V] [DecidableEq S]
    {bt₁ bt₂ : BalancedTraceGraph V S} {G : TraceGraph V S}
    (hr₁ : bt₁.ValidRep G) (hr₂ : bt₂.ValidRep G)
    {states₁ states₂ : List S}
    (hnd₁ : states₁.Nodup) (hcomp₁ : ∀ σ : S, σ ∈ states₁)
    (hnd₂ : states₂.Nodup) (hcomp₂ : ∀ σ : S, σ ∈ states₂)
    (P : S → Bool) (u : V) (fuel : ℕ) :
    (bt₁.bfsDescendantsTimed states₁ P u fuel).ret =
      (bt₂.bfsDescendantsTimed states₂ P u fuel).ret := by
  rw [hr₁.bfsDescendantsTimed_ret_eq_abstract hnd₁ hcomp₁,
    hr₂.bfsDescendantsTimed_ret_eq_abstract hnd₂ hcomp₂]

/-- Queue-based BFS invariant capturing completeness, `Nodup`, closure, and shortest-path
frontier distance monotonicity. -/
private structure BfsInv {V S : Type*} [DecidableEq V]
    (G : TraceGraph V S) (P : S → Bool) (u : V)
    (popped queue : List V) (visited : Finset V) : Prop where
  nodup : (popped ++ queue).Nodup
  toFinset_eq : (popped ++ queue).toFinset = visited
  children_sub : G.children P u ⊆ visited
  visited_sub_desc : ∀ v ∈ visited, v ∈ G.desc P u
  popped_closed : ∀ x ∈ popped, G.children P x ⊆ visited
  dist_mono : (popped ++ queue).Pairwise fun a b =>
    G.filteredDist P u a ≤ G.filteredDist P u b
  queue_gap : ∀ x ∈ queue, ∀ w ∈ popped ++ queue,
    G.filteredDist P u w ≤ G.filteredDist P u x + 1
  head_closed : ∀ x rest, queue = x :: rest →
    ∀ z ∈ G.desc P u, G.filteredDist P u z < G.filteredDist P u x → z ∈ popped

private theorem bfsInv_init {V S : Type*} [LinearOrder V]
    (G : TraceGraph V S) (P : S → Bool) (u : V) :
    let initCs := (G.children P u).sort (· ≤ ·)
    BfsInv G P u [] initCs initCs.toFinset := by
  intro initCs
  have hto : initCs.toFinset = G.children P u := by
    ext x; simp [initCs]
  have hdist1 : ∀ x ∈ initCs, G.filteredDist P u x = 1 := by
    intro x hx
    have hxc : x ∈ G.children P u := (Finset.mem_sort (· ≤ ·)).mp hx
    exact (G.filteredDist_eq_one_iff (TraceGraph.mem_desc_of_mem_children hxc)).mpr hxc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [initCs]
  · simp
  · rw [hto]
  · intro v hv
    rw [hto] at hv
    exact TraceGraph.mem_desc_of_mem_children hv
  · intro x hx; simp at hx
  · simp only [List.nil_append]
    exact List.pairwise_iff_getElem.mpr fun i j hi hj _ => by
      rw [hdist1 _ (List.getElem_mem hi), hdist1 _ (List.getElem_mem hj)]
  · intro x hx w hw
    simp only [List.nil_append] at hw
    rw [hdist1 x hx, hdist1 w hw]
    omega
  · intro x rest hq z hz hlt
    have hx : x ∈ initCs := by rw [hq]; simp
    rw [hdist1 x hx] at hlt
    have hge := (G.filteredDist_spec hz).1
    omega

private theorem bfsInv_step {V S : Type*} [LinearOrder V]
    {G : TraceGraph V S} {P : S → Bool} {u x : V}
    {popped rest : List V} {visited : Finset V}
    (hinv : BfsInv G P u popped (x :: rest) visited) :
    let cs := (G.children P x).sort (· ≤ ·)
    let newCs := cs.filter fun y => decide (y ∉ visited)
    BfsInv G P u (popped ++ [x]) (rest ++ newCs) (visited ∪ newCs.toFinset) := by
  intro cs newCs
  have hx_vis : x ∈ visited := by
    rw [← hinv.toFinset_eq]
    simp
  have hx_desc : x ∈ G.desc P u := hinv.visited_sub_desc x hx_vis
  set d := G.filteredDist P u x
  have hnew_mem : ∀ y, y ∈ newCs ↔ y ∈ G.children P x ∧ y ∉ visited := by
    intro y
    simp [newCs, cs, Finset.mem_sort]
  have hnew_nodup : newCs.Nodup :=
    (Finset.sort_nodup (G.children P x) (· ≤ ·)).filter _
  have hnew_disj : ∀ a ∈ popped ++ x :: rest, ∀ b ∈ newCs, a ≠ b := by
    intro a ha b hb hEq
    subst hEq
    have havis : a ∈ visited := by
      rw [← hinv.toFinset_eq]; exact List.mem_toFinset.mpr ha
    exact ((hnew_mem a).mp hb).2 havis
  have hnew_desc : ∀ y ∈ newCs, y ∈ G.desc P u := fun y hy =>
    TraceGraph.mem_desc_tail hx_desc ((hnew_mem y).mp hy).1
  have hnew_dist : ∀ y ∈ newCs, G.filteredDist P u y = d + 1 := by
    intro y hy
    have ⟨hyc, hynv⟩ := (hnew_mem y).mp hy
    have hydesc := hnew_desc y hy
    have hle : G.filteredDist P u y ≤ d + 1 := G.filteredDist_le_succ hx_desc hyc
    have hge : d + 1 ≤ G.filteredDist P u y := by
      by_contra hlt
      have hle' : G.filteredDist P u y ≤ d := by omega
      have hy1 : 1 ≤ G.filteredDist P u y := (G.filteredDist_spec hydesc).1
      by_cases heq1 : G.filteredDist P u y = 1
      · have hych := (G.filteredDist_eq_one_iff hydesc).mp heq1
        exact hynv (hinv.children_sub hych)
      · have hgt1 : 1 ≤ G.filteredDist P u y - 1 := by omega
        obtain ⟨z, hzdesc, hzdist, hyz⟩ :=
          G.exists_pred_of_filteredDist_eq_succ hgt1 hydesc (by omega)
        have hzpop : z ∈ popped := hinv.head_closed x rest rfl z hzdesc (by omega)
        exact hynv (hinv.popped_closed z hzpop hyz)
    omega
  have happ : (popped ++ [x]) ++ (rest ++ newCs) = (popped ++ x :: rest) ++ newCs := by
    simp [List.append_assoc]
  have hdist_all : ∀ w ∈ popped ++ x :: rest, G.filteredDist P u w ≤ d + 1 :=
    hinv.queue_gap x List.mem_cons_self
  have hdist_mono' : ((popped ++ [x]) ++ (rest ++ newCs)).Pairwise
      (fun a b => G.filteredDist P u a ≤ G.filteredDist P u b) := by
    rw [happ, List.pairwise_append]
    refine ⟨hinv.dist_mono, ?_, ?_⟩
    · exact List.pairwise_iff_getElem.mpr fun i j hi hj _ => by
        rw [hnew_dist _ (List.getElem_mem hi), hnew_dist _ (List.getElem_mem hj)]
    · intro a ha b hb
      rw [hnew_dist b hb]
      exact hdist_all a ha
  refine ⟨?_, ?_, ?_, ?_, ?_, hdist_mono', ?_, ?_⟩
  · rw [happ]
    exact List.nodup_append.mpr ⟨hinv.nodup, hnew_nodup, hnew_disj⟩
  · rw [happ, List.toFinset_append, hinv.toFinset_eq]
  · exact hinv.children_sub.trans Finset.subset_union_left
  · intro v hv
    rcases Finset.mem_union.mp hv with hv₁ | hv₂
    · exact hinv.visited_sub_desc v hv₁
    · exact hnew_desc v (List.mem_toFinset.mp hv₂)
  · intro w hw y hy
    rcases List.mem_append.mp hw with hw₁ | hw₂
    · exact Finset.mem_union_left _ (hinv.popped_closed w hw₁ hy)
    · obtain rfl := List.mem_singleton.mp hw₂
      by_cases hyv : y ∈ visited
      · exact Finset.mem_union_left _ hyv
      · exact Finset.mem_union_right _ (List.mem_toFinset.mpr ((hnew_mem y).mpr ⟨hy, hyv⟩))
  · intro x' hx' w hw
    rw [happ] at hw
    have hx'ge : d ≤ G.filteredDist P u x' := by
      rcases List.mem_append.mp hx' with hx'r | hx'n
      · have hpw := (List.pairwise_append.mp hinv.dist_mono).2.1
        exact (List.pairwise_cons.mp hpw).1 x' hx'r
      · rw [hnew_dist x' hx'n]; omega
    rcases List.mem_append.mp hw with hwo | hwn
    · exact (hdist_all w hwo).trans (by omega)
    · rw [hnew_dist w hwn]; omega
  · intro x' rest' hq z hz hlt
    have hx'_mem : x' ∈ rest ++ newCs := by rw [hq]; simp
    have hx'_le : G.filteredDist P u x' ≤ d + 1 := by
      rcases List.mem_append.mp hx'_mem with hxr | hxn
      · exact hdist_all x' (List.mem_append_right _ (List.mem_cons_of_mem _ hxr))
      · rw [hnew_dist x' hxn]
    by_cases hzlt : G.filteredDist P u z < d
    · exact List.mem_append_left _ (hinv.head_closed x rest rfl z hz hzlt)
    · have hzd : G.filteredDist P u z = d := by omega
      have hz_vis : z ∈ visited := by
        have hd1 : 1 ≤ d := (G.filteredDist_spec hx_desc).1
        by_cases heq1 : d = 1
        · exact hinv.children_sub ((G.filteredDist_eq_one_iff hz).mp (hzd.trans heq1))
        · obtain ⟨z₀, hz₀desc, hz₀dist, hzz₀⟩ :=
            G.exists_pred_of_filteredDist_eq_succ (d := d - 1) (by omega) hz (by omega)
          exact hinv.popped_closed z₀ (hinv.head_closed x rest rfl z₀ hz₀desc (by omega)) hzz₀
      have hz_mem : z ∈ popped ++ [x] ++ rest := by
        have hm : z ∈ popped ++ x :: rest := by
          rw [← List.mem_toFinset, hinv.toFinset_eq]; exact hz_vis
        simpa [List.append_assoc] using hm
      rcases List.mem_append.mp hz_mem with hzp | hzr
      · exact hzp
      · exfalso
        have hq_pw : (x' :: rest').Pairwise
            (fun a b => G.filteredDist P u a ≤ G.filteredDist P u b) := by
          rw [← hq]
          exact (List.pairwise_append.mp hdist_mono').2.1
        have hz_in_q : z ∈ x' :: rest' := by rw [← hq]; exact List.mem_append_left _ hzr
        rcases List.mem_cons.mp hz_in_q with rfl | hzr'
        · omega
        · have := (List.pairwise_cons.mp hq_pw).1 z hzr'
          omega

/-- Running `bfsLoop` preserves `BfsInv`, terminates with empty queue when `fuel ≥ |V|`, and
charges exactly the sum of `(succ x).time + 1 + ⟪succ x⟫.length` over newly popped vertices. -/
private theorem bfsLoop_spec {V S : Type*} [LinearOrder V]
    {G : TraceGraph V S} (hwf : G.WellFormed) (P : S → Bool) (u : V)
    (succ : V → TimeM ℕ (List V))
    (hsucc : ∀ x, (succ x).ret = (G.children P x).sort (· ≤ ·)) :
    ∀ fuel popped queue visited,
      BfsInv G P u popped queue visited →
      let r := bfsLoop succ fuel popped queue visited
      BfsInv G P u r.ret.1 r.ret.2.1 r.ret.2.2 ∧
      (popped.length + fuel ≥ G.vertices.card → r.ret.2.1 = []) ∧
      (∃ added : List V, r.ret.1 = popped ++ added ∧
        r.time = (added.map fun x => (succ x).time + (1 + (G.children P x).card)).sum) := by
  intro fuel
  induction fuel with
  | zero =>
    intro popped queue visited hinv
    refine ⟨hinv, ?_, [], by simp [bfsLoop], by simp [bfsLoop]⟩
    intro hlen
    cases queue with
    | nil => rfl
    | cons x rest =>
      exfalso
      have hsub : (popped ++ x :: rest).toFinset ⊆ G.vertices := by
        intro v hv
        rw [hinv.toFinset_eq] at hv
        exact G.desc_subset_vertices hwf P u (hinv.visited_sub_desc v hv)
      have hcard : (popped ++ x :: rest).length ≤ G.vertices.card := by
        rw [← List.toFinset_card_of_nodup hinv.nodup]
        exact Finset.card_le_card hsub
      simp only [List.length_append, List.length_cons] at hcard
      omega
  | succ fuel ih =>
    intro popped queue visited hinv
    cases queue with
    | nil =>
      refine ⟨hinv, fun _ => rfl, [], by simp [bfsLoop], by simp [bfsLoop]⟩
    | cons x rest =>
      have hinv' : BfsInv G P u (popped ++ [x])
          (rest ++ ((succ x).ret.filter fun y => decide (y ∉ visited)))
          (visited ∪ ((succ x).ret.filter fun y => decide (y ∉ visited)).toFinset) := by
        rw [hsucc x]
        exact bfsInv_step hinv
      obtain ⟨hinv_end, hempty, added, hpop_eq, htime_eq⟩ := ih _ _ _ hinv'
      refine ⟨hinv_end, ?_, x :: added, ?_, ?_⟩
      · intro hlen
        apply hempty
        rw [List.length_append, List.length_singleton]
        omega
      · simp only [bfsLoop, TimeM.ret_bind]
        rw [hpop_eq]
        simp [List.append_assoc]
      · simp only [bfsLoop, TimeM.time_bind, TimeM.time_tick]
        rw [htime_eq, hsucc x, Finset.length_sort, List.map_cons, List.sum_cons]
        omega

/-- Full correctness, completeness, `Nodup`, and Appendix A.1 shortest-path frontier distance
monotonicity of `bfsDescendantsTimed` whenever `fuel ≥ G.vertices.card`. -/
theorem ValidRep.bfsDescendantsTimed_spec {V S : Type*} [LinearOrder V] [DecidableEq S]
    {bt : BalancedTraceGraph V S} {G : TraceGraph V S}
    (hr : bt.ValidRep G) (hwf : G.WellFormed)
    {states : List S} (hnd : states.Nodup) (hcomp : ∀ σ : S, σ ∈ states)
    (P : S → Bool) (u : V) {fuel : ℕ} (hfuel : G.vertices.card ≤ fuel) :
    let out := (bt.bfsDescendantsTimed states P u fuel).ret
    out.Nodup ∧
    (∀ v, v ∈ out ↔ v ∈ G.desc P u) ∧
    out.Pairwise fun a b => G.filteredDist P u a ≤ G.filteredDist P u b := by
  have hsucc : ∀ x, (bt.listChildrenTimed states P x).ret = (G.children P x).sort (· ≤ ·) :=
    fun x => hr.listChildrenTimed_ret hnd hcomp P x
  obtain ⟨hinv_end, hempty, _, _, _⟩ :=
    bfsLoop_spec hwf P u (bt.listChildrenTimed states P) hsucc fuel []
      ((G.children P u).sort (· ≤ ·)) ((G.children P u).sort (· ≤ ·)).toFinset
      (bfsInv_init G P u)
  have hqnil : (bfsLoop (bt.listChildrenTimed states P) fuel []
      ((G.children P u).sort (· ≤ ·)) ((G.children P u).sort (· ≤ ·)).toFinset).ret.2.1 = [] :=
    hempty (by simpa using hfuel)
  dsimp only [bfsDescendantsTimed]
  simp only [TimeM.ret_bind, TimeM.ret_pure, hsucc u]
  set r := (bfsLoop (bt.listChildrenTimed states P) fuel []
    ((G.children P u).sort (· ≤ ·)) ((G.children P u).sort (· ≤ ·)).toFinset).ret
  have hpop_eq : r.1 ++ r.2.1 = r.1 := by rw [hqnil, List.append_nil]
  refine ⟨by rw [← hpop_eq]; exact hinv_end.nodup, ?_,
    by rw [← hpop_eq]; exact hinv_end.dist_mono⟩
  have hmem_vis : ∀ w, w ∈ r.1 ↔ w ∈ r.2.2 := fun w => by
    rw [← hinv_end.toFinset_eq, hpop_eq, List.mem_toFinset]
  intro v
  rw [hmem_vis v]
  constructor
  · exact hinv_end.visited_sub_desc v
  · intro hv
    have hsub : G.desc P u ⊆ (r.2.2 : Set V) :=
      G.desc_subset_of_closed P u (by exact_mod_cast hinv_end.children_sub)
        fun x hx => by
          have hx' : x ∈ r.1 := (hmem_vis x).mpr hx
          exact_mod_cast hinv_end.popped_closed x hx'
    exact hsub hv

/-- Exact linear-in-`m_P(u)` time bound for `bfsDescendantsTimed` (Theorem 5.1):
for `fuel ≥ |V|`, the total step count is at most `(3 * |S| + 7) * (m_P(u) + 1)`. -/
theorem ValidRep.bfsDescendantsTimed_time_le {V S : Type*} [LinearOrder V] [Fintype S]
    [DecidableEq S] {bt : BalancedTraceGraph V S} {G : TraceGraph V S}
    (hr : bt.ValidRep G) (hwf : G.WellFormed)
    {states : List S} (hnd : states.Nodup) (hcomp : ∀ σ : S, σ ∈ states)
    (P : S → Bool) (u : V) {fuel : ℕ} (hfuel : G.vertices.card ≤ fuel) :
    (bt.bfsDescendantsTimed states P u fuel).time ≤
      (3 * Fintype.card S + 7) * (G.reachableEdgeCount P u + 1) := by
  have hsucc : ∀ x, (bt.listChildrenTimed states P x).ret = (G.children P x).sort (· ≤ ·) :=
    fun x => hr.listChildrenTimed_ret hnd hcomp P x
  obtain ⟨_, _, added, hpop_eq, htime_eq⟩ :=
    bfsLoop_spec hwf P u (bt.listChildrenTimed states P) hsucc fuel []
      ((G.children P u).sort (· ≤ ·)) ((G.children P u).sort (· ≤ ·)).toFinset
      (bfsInv_init G P u)
  obtain ⟨hnodup, hmem_desc, _⟩ := hr.bfsDescendantsTimed_spec hwf hnd hcomp P u hfuel
  have hadded_eq : added = (bt.bfsDescendantsTimed states P u fuel).ret := by
    dsimp only [bfsDescendantsTimed]
    simp only [TimeM.ret_bind, TimeM.ret_pure, hsucc u]
    simpa using hpop_eq.symm
  have hadded_nodup : added.Nodup := hadded_eq ▸ hnodup
  have hadded_toFinset : added.toFinset = G.descFinset P u := by
    ext v
    rw [List.mem_toFinset, hadded_eq, hmem_desc, G.mem_descFinset_iff hwf]
  have htime_total : (bt.bfsDescendantsTimed states P u fuel).time =
      (bt.listChildrenTimed states P u).time + (1 + (G.children P u).card) +
        (added.map fun x => (bt.listChildrenTimed states P x).time +
          (1 + (G.children P x).card)).sum := by
    dsimp only [bfsDescendantsTimed]
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, hsucc u, Finset.length_sort]
    rw [htime_eq]
    omega
  have hstep_le : ∀ x, (bt.listChildrenTimed states P x).time + (1 + (G.children P x).card) ≤
      (Fintype.card S + 1) + (Fintype.card S + 3) * (G.children P x).card := by
    intro x
    have hx := hr.listChildrenTimed_time_le hnd hcomp P x
    have hmul : (Fintype.card S + 2) * (G.children P x).card + (G.children P x).card =
        (Fintype.card S + 3) * (G.children P x).card := by ring
    omega
  have hsum_le : (added.map fun x => (bt.listChildrenTimed states P x).time +
        (1 + (G.children P x).card)).sum ≤
      (Fintype.card S + 1) * (G.descFinset P u).card +
        (Fintype.card S + 3) * ∑ x ∈ G.descFinset P u, (G.children P x).card := by
    calc (added.map fun x => (bt.listChildrenTimed states P x).time +
            (1 + (G.children P x).card)).sum
        ≤ (added.map fun x => (Fintype.card S + 1) +
            (Fintype.card S + 3) * (G.children P x).card).sum := by
          exact List.sum_le_sum fun x _ => hstep_le x
      _ = ∑ x ∈ added.toFinset, ((Fintype.card S + 1) +
            (Fintype.card S + 3) * (G.children P x).card) := by
          rw [← List.sum_toFinset _ hadded_nodup]
      _ = (Fintype.card S + 1) * (G.descFinset P u).card +
            (Fintype.card S + 3) * ∑ x ∈ G.descFinset P u, (G.children P x).card := by
          rw [hadded_toFinset, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
            mul_comm (G.descFinset P u).card, Finset.mul_sum]
  have hcard_le := G.card_descFinset_le_reachableEdgeCount hwf P u
  have hsum_ins := G.sum_children_le_reachableEdgeCount hwf P u
  have hu_le : (G.children P u).card ≤ G.reachableEdgeCount P u :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_insert_self u _)).trans hsum_ins
  have hdesc_sum_le : ∑ x ∈ G.descFinset P u, (G.children P x).card ≤
      G.reachableEdgeCount P u :=
    (Finset.sum_le_sum_of_subset (Finset.subset_insert u _)).trans hsum_ins
  have hu_step := hstep_le u
  nlinarith

end BalancedTraceGraph

/-! ### Theorem 5.1: Asymptotic Graph Operation Bounds (`main.tex:742-759`) -/

/-- Helper lemma: `a + b * Nat.log 2 (n + 1)` is `O(Real.log n)` as `n → ∞`. -/
theorem nat_add_mul_log2_isBigO_real_log (a b : ℕ) :
    (fun n : ℕ => ((a + b * Nat.log 2 (n + 1) : ℕ) : ℝ)) =O[Filter.atTop]
      (fun n : ℕ => Real.log (n : ℝ)) := by
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine IsBigO.of_bound ((a : ℝ) / Real.log 2 + 2 * (b : ℝ) / Real.log 2) ?_
  filter_upwards [Filter.eventually_ge_atTop 2] with n hn
  have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hn)
  have hlogn_pos : 0 < Real.log (n : ℝ) := hlog2.trans_le hlogn_ge
  have hpow : ((2 ^ Nat.log 2 (n + 1) : ℕ) : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  have hlog_nat : (Nat.log 2 (n + 1) : ℝ) * Real.log 2 ≤ Real.log ((n + 1 : ℕ) : ℝ) := by
    have h1 : Real.log ((2 ^ Nat.log 2 (n + 1) : ℕ) : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) hpow
    simpa [Nat.cast_pow, Real.log_pow] using h1
  have hlog_succ : Real.log ((n + 1 : ℕ) : ℝ) ≤ 2 * Real.log (n : ℝ) := by
    have hn2 : ((n + 1 : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      have : n + 1 ≤ n * n := by nlinarith
      exact_mod_cast (by simpa [sq] using this)
    calc Real.log ((n + 1 : ℕ) : ℝ) ≤ Real.log ((n : ℝ) ^ 2) :=
          Real.log_le_log (by positivity) hn2
      _ = 2 * Real.log (n : ℝ) := by rw [Real.log_pow]; ring
  have hlog_bound : (Nat.log 2 (n + 1) : ℝ) ≤ 2 * Real.log (n : ℝ) / Real.log 2 := by
    rw [le_div_iff₀ hlog2]
    exact hlog_nat.trans hlog_succ
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hlogn_pos.le]
  have ha : (a : ℝ) ≤ (a : ℝ) / Real.log 2 * Real.log (n : ℝ) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
    exact mul_le_mul_of_nonneg_left hlogn_ge (Nat.cast_nonneg a)
  have hb : (b : ℝ) * (Nat.log 2 (n + 1) : ℝ) ≤
      (2 * (b : ℝ) / Real.log 2) * Real.log (n : ℝ) := by
    calc (b : ℝ) * (Nat.log 2 (n + 1) : ℝ)
        ≤ (b : ℝ) * (2 * Real.log (n : ℝ) / Real.log 2) :=
          mul_le_mul_of_nonneg_left hlog_bound (Nat.cast_nonneg b)
      _ = (2 * (b : ℝ) / Real.log 2) * Real.log (n : ℝ) := by ring
  push_cast
  linarith

/-- Valid upsert input bundle for Theorem 5.1 asymptotic cost analysis. -/
structure UpsertQuery (V S : Type*) [LinearOrder V] [DecidableEq S] where
  /-- Balanced-bucket trace graph. -/
  bt : BalancedTraceGraph V S
  /-- Abstract trace graph represented by `bt`. -/
  graph : TraceGraph V S
  /-- Representation invariant proof. -/
  valid : bt.ValidRep graph
  /-- Target parent vertex. -/
  parent : V
  /-- Target child vertex. -/
  child : V
  /-- New edge state. -/
  state : S

/-- Valid state-update input bundle for Theorem 5.1 asymptotic cost analysis. -/
structure SetStateQuery (V S : Type*) [LinearOrder V] [DecidableEq S] where
  /-- Balanced-bucket trace graph. -/
  bt : BalancedTraceGraph V S
  /-- Abstract trace graph represented by `bt`. -/
  graph : TraceGraph V S
  /-- Representation invariant proof. -/
  valid : bt.ValidRep graph
  /-- Target child vertex. -/
  child : V
  /-- New edge state. -/
  state : S

/-- Valid direct-child listing query bundle for Theorem 5.1 asymptotic cost analysis. -/
structure ChildListQuery (V S : Type*) [LinearOrder V] [Fintype S] [DecidableEq S] where
  /-- Balanced-bucket trace graph. -/
  bt : BalancedTraceGraph V S
  /-- Abstract trace graph represented by `bt`. -/
  graph : TraceGraph V S
  /-- Representation invariant proof. -/
  valid : bt.ValidRep graph
  /-- Complete deduplicated state enumeration. -/
  states : List S
  /-- `states` has no duplicates. -/
  states_nodup : states.Nodup
  /-- `states` covers all edge states. -/
  states_complete : ∀ σ : S, σ ∈ states
  /-- Edge-state filter predicate. -/
  pred : S → Bool
  /-- Queried parent vertex. -/
  parent : V

/-- Valid descendant-enumeration query bundle for Theorem 5.1 asymptotic cost analysis. -/
structure DescendantQuery (V S : Type*) [LinearOrder V] [Fintype S] [DecidableEq S] where
  /-- Balanced-bucket trace graph. -/
  bt : BalancedTraceGraph V S
  /-- Abstract trace graph represented by `bt`. -/
  graph : TraceGraph V S
  /-- Representation invariant proof. -/
  valid : bt.ValidRep graph
  /-- Well-formedness of the abstract graph. -/
  wellFormed : graph.WellFormed
  /-- Complete deduplicated state enumeration. -/
  states : List S
  /-- `states` has no duplicates. -/
  states_nodup : states.Nodup
  /-- `states` covers all edge states. -/
  states_complete : ∀ σ : S, σ ∈ states
  /-- Edge-state filter predicate. -/
  pred : S → Bool
  /-- Source vertex for descendant traversal. -/
  source : V

/-- **Theorem 5.1 (Graph operation bounds, `main.tex:742-759`)**:
Using balanced AVL adjacency buckets and a child-to-parent map, BDTS supports:
1. edge upsert in `O(log d)` time in the affected parent degree `d`;
2. edge-state update in `O(log d)` time in the affected parent degree `d`;
3. direct child listing in `O(k + log d)` time for `k` reported children and parent degree `d`;
4. state-filtered descendant enumeration in `O(m_P(u) + 1)` time. -/
theorem graph_operation_bounds (V S : Type*) [LinearOrder V] [Fintype S] [DecidableEq S] :
    CostIsBigO Filter.atTop (fun d : ℕ => Real.log (d : ℝ))
      (fun q : UpsertQuery V S => q.bt.affectedUpsertDegree q.graph q.parent q.child)
      (fun q : UpsertQuery V S => (q.bt.upsertTimed q.parent q.child q.state).time) ∧
    CostIsBigO Filter.atTop (fun d : ℕ => Real.log (d : ℝ))
      (fun q : SetStateQuery V S => q.bt.affectedStateDegree q.graph q.child)
      (fun q : SetStateQuery V S => (q.bt.setStateTimed q.child q.state).time) ∧
    CostIsBigO Filter.atTop (fun p : ℕ × ℕ => (p.1 : ℝ) + Real.log (p.2 : ℝ))
      (fun q : ChildListQuery V S =>
        ((q.graph.children q.pred q.parent).card, q.graph.parentDegree q.parent))
      (fun q : ChildListQuery V S => (q.bt.listChildrenTimed q.states q.pred q.parent).time) ∧
    CostIsBigO Filter.atTop (fun m : ℕ => (m : ℝ) + 1)
      (fun q : DescendantQuery V S => q.graph.reachableEdgeCount q.pred q.source)
      (fun q : DescendantQuery V S =>
        (q.bt.bfsDescendantsTimed q.states q.pred q.source q.graph.vertices.card).time) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact CostIsBigO.of_le_nat
      (F := fun d => 2 + 4 * Nat.log 2 (d + 1))
      (fun _ _ h => Nat.add_le_add_left
        (Nat.mul_le_mul_left 4 (Nat.log_mono_right (Nat.add_le_add_right h 1))) 2)
      (nat_add_mul_log2_isBigO_real_log 2 4)
      (fun q => q.valid.upsertTimed_time_le q.parent q.child q.state)
  · exact CostIsBigO.of_le_nat
      (F := fun d => 2 + 4 * Nat.log 2 (d + 1))
      (fun _ _ h => Nat.add_le_add_left
        (Nat.mul_le_mul_left 4 (Nat.log_mono_right (Nat.add_le_add_right h 1))) 2)
      (nat_add_mul_log2_isBigO_real_log 2 4)
      (fun q => q.valid.setStateTimed_time_le q.child q.state)
  · let c := Fintype.card S
    refine CostIsBigO.of_le_nat
      (F := fun p : ℕ × ℕ => c + (c + 2) * p.1)
      (fun p₁ p₂ hp => Nat.add_le_add_left (Nat.mul_le_mul_left (c + 2) hp.1) c)
      ?_
      (fun q => q.valid.listChildrenTimed_time_le q.states_nodup q.states_complete q.pred q.parent)
    have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
    refine IsBigO.of_bound ((c : ℝ) / Real.log 2 + (c : ℝ) + 2) ?_
    filter_upwards [Filter.eventually_ge_atTop (0, 2)] with p hp
    have hd : 2 ≤ p.2 := hp.2
    have hlogp : Real.log 2 ≤ Real.log (p.2 : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hd)
    have hlogp_pos : 0 < Real.log (p.2 : ℝ) := hlog2.trans_le hlogp
    have hden_nonneg : 0 ≤ (p.1 : ℝ) + Real.log (p.2 : ℝ) := by positivity
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg hden_nonneg]
    have hc : (c : ℝ) ≤ (c : ℝ) / Real.log 2 * Real.log (p.2 : ℝ) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
      exact mul_le_mul_of_nonneg_left hlogp (Nat.cast_nonneg c)
    have hnonneg1 : 0 ≤ (c : ℝ) / Real.log 2 * (p.1 : ℝ) := by positivity
    have hnonneg2 : 0 ≤ ((c : ℝ) + 2) * Real.log (p.2 : ℝ) := by positivity
    push_cast
    linarith
  · let K := 3 * Fintype.card S + 7
    refine CostIsBigO.of_le_nat
      (F := fun m => K * (m + 1))
      (fun _ _ h => Nat.mul_le_mul_left K (Nat.add_le_add_right h 1))
      ?_
      (fun q => q.valid.bfsDescendantsTimed_time_le q.wellFormed
        q.states_nodup q.states_complete q.pred q.source le_rfl)
    refine IsBigO.of_bound (K : ℝ) ?_
    filter_upwards with m
    rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
    push_cast
    linarith

end Papers.arxiv_2605_22879
