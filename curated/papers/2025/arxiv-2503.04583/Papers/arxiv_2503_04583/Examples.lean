module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Uri Mendlovic, Yossi Matias, "Existence of
   Deadlock-Free Routing for Arbitrary Networks", arXiv:2503.04583 (v1),
   https://arxiv.org/abs/2503.04583v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Network.InArborescence
public import Papers.arxiv_2503_04583.Attraction
public import Papers.arxiv_2503_04583.MainTheorem
public import Papers.arxiv_2503_04583.Routing
public import Papers.arxiv_2503_04583.VirtualChannels

/-!
# Benchmark 4-Vertex, 7-Channel Network and Proof Trace

This module formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
the concrete worked example network, routing scheme, dependency digraph, edge-order reduction
trace, and edge-disjoint spanning trees accompanying Uri Mendlovic and Yossi Matias, *Existence of
Deadlock-Free Routing for Arbitrary Networks*, `arXiv:2503.04583v1`
(`main.tex`):

1. **Benchmark 4-vertex, 7-channel network and deadlock-free routing**: channels `exE12`, `exE23`,
   `exE34`, `exE41`, `exE21`, `exE32`, `exE43` on `Fin 4` (`exampleNetwork`), simple routing
   `exampleRouting`, 4-arc dependency digraph (`exampleRouting_dependencyDigraph_adj_iff`), and
   deadlock-freedom (`isDeadlockFree_exampleRouting`).
2. **Proof trace and disjoint arborescences**: initial total order `exampleInitialOrder` with
   attraction number `4`, attraction subgraph `{exE21, exE12, exE43, exE32}`, and two distinct
   global attractors `0` and `1` (`isGlobalAttractor_exampleInitialOrder_iff`); modified total
   order `modifyEdgeOrder exampleNetwork exampleInitialOrder` with attraction number `3`,
   attraction subgraph `{exE43, exE32, exE21}`, and unique global attractor `0`
   (`isGlobalAttractor_modifyEdgeOrder_exampleInitialOrder_iff`); edge-disjoint spanning trees
   `exampleInTree` (`IsRootedInArborescence 0`) and `exampleOutTree` (`IsRootedArborescence 0`);
   and deadlock-freedom of the induced `twoTreeRouting` (`isDeadlockFree_twoTreeRouting_example`).

## Main declarations

* `Papers.arxiv_2503_04583.exE12`, `Papers.arxiv_2503_04583.exE23`,
  `Papers.arxiv_2503_04583.exE34`, `Papers.arxiv_2503_04583.exE41`,
  `Papers.arxiv_2503_04583.exE21`, `Papers.arxiv_2503_04583.exE32`,
  `Papers.arxiv_2503_04583.exE43`, `Papers.arxiv_2503_04583.exampleNetwork`,
  `Papers.arxiv_2503_04583.card_exampleNetwork`,
  `Papers.arxiv_2503_04583.isStronglyConnected_exampleNetwork`
* `Papers.arxiv_2503_04583.exampleRouting`, `Papers.arxiv_2503_04583.isSimple_exampleRouting`,
  `Papers.arxiv_2503_04583.exampleRouting_dependencyDigraph_adj_iff`,
  `Papers.arxiv_2503_04583.isDeadlockFree_exampleRouting`
* `Papers.arxiv_2503_04583.exampleInitialKey`,
  `Papers.arxiv_2503_04583.exampleInitialKey_injective`,
  `Papers.arxiv_2503_04583.exampleInitialOrder`,
  `Papers.arxiv_2503_04583.respectsDependencies_exampleInitialOrder`,
  `Papers.arxiv_2503_04583.attractionNumber_exampleInitialOrder`,
  `Papers.arxiv_2503_04583.attractionSubgraph_exampleInitialOrder`,
  `Papers.arxiv_2503_04583.isGlobalAttractor_exampleInitialOrder_iff`
* `Papers.arxiv_2503_04583.respectsDependencies_modifyEdgeOrder_exampleInitialOrder`,
  `Papers.arxiv_2503_04583.attractionNumber_modifyEdgeOrder_exampleInitialOrder`,
  `Papers.arxiv_2503_04583.attractionSubgraph_modifyEdgeOrder_exampleInitialOrder`,
  `Papers.arxiv_2503_04583.isGlobalAttractor_modifyEdgeOrder_exampleInitialOrder_iff`
* `Papers.arxiv_2503_04583.exampleInTree`, `Papers.arxiv_2503_04583.exampleOutTree`,
  `Papers.arxiv_2503_04583.exampleInTree_subset_exampleNetwork`,
  `Papers.arxiv_2503_04583.exampleOutTree_subset_exampleNetwork`,
  `Papers.arxiv_2503_04583.disjoint_exampleInTree_exampleOutTree`,
  `Papers.arxiv_2503_04583.isRootedInArborescence_exampleInTree`,
  `Papers.arxiv_2503_04583.isRootedArborescence_exampleOutTree`,
  `Papers.arxiv_2503_04583.isDeadlockFree_twoTreeRouting_example`

## Source correspondence

Source file: `main.tex`:

* Section 1 (`\label{fig:example-deps}`, lines 60–163): `exampleNetwork`, `exampleRouting`,
  `isSimple_exampleRouting`, `exampleRouting_dependencyDigraph_adj_iff`,
  `isDeadlockFree_exampleRouting`.
* Section 2 (`\label{fig:example-proof}`, lines 274–312): `exampleInitialOrder`,
  `respectsDependencies_exampleInitialOrder`, `attractionNumber_exampleInitialOrder`,
  `attractionSubgraph_exampleInitialOrder`, `isGlobalAttractor_exampleInitialOrder_iff`.
* Section 2 (`\label{fig:attraction-subgraph-reordered}`,
  lines 314–386; `\label{fig:inbound-tree}` labels subfigure (f), the outbound tree from $v_1$):
  `respectsDependencies_modifyEdgeOrder_exampleInitialOrder`,
  `attractionNumber_modifyEdgeOrder_exampleInitialOrder`,
  `attractionSubgraph_modifyEdgeOrder_exampleInitialOrder`,
  `isGlobalAttractor_modifyEdgeOrder_exampleInitialOrder_iff`, `exampleInTree`, `exampleOutTree`,
  `isRootedInArborescence_exampleInTree`, `isRootedArborescence_exampleOutTree`,
  `isDeadlockFree_twoTreeRouting_example`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_04583

open Finset TauCeti Combinatorics.Network

/-! ### Private Combinatorial Helpers -/

section Helpers

private lemma directedReachable_of_mem {V : Type*} {Q : V → V → Type*}
    {F : Finset (Σ u v, Q u v)} {u v : V} (e : Q u v) (h : (⟨u, v, e⟩ : Σ x y, Q x y) ∈ F) :
    DirectedReachable F u v :=
  (ReachableWithout.refl _ u).tail e (by simpa using h)

private lemma not_directedReachable_of_closed {V : Type*} {Q : V → V → Type*}
    {F : Finset (Σ u v, Q u v)} (C : Set V) {s t : V} (hs : s ∈ C) (ht : t ∉ C)
    (hcl : ∀ ⦃u w : V⦄ (e : Q u w), u ∈ C → (⟨u, w, e⟩ : Σ x y, Q x y) ∈ F → w ∈ C) :
    ¬ DirectedReachable F s t :=
  fun h ↦ ht (h.mem_of_mem hs fun _ _ e hu hnot ↦ hcl e hu (by simpa using hnot))

private lemma not_directedReachable_of_forall_source_ne {V : Type*} {Q : V → V → Type*}
    {F : Finset (Σ u v, Q u v)} {x w : V} (hne : w ≠ x) (hno : ∀ a ∈ F, a.1 ≠ x) :
    ¬ DirectedReachable F x w :=
  not_directedReachable_of_closed ({x} : Set V) rfl hne fun _ _ _ hu hmem ↦ (hno _ hmem hu).elim

end Helpers

/-! ### 1. Benchmark 4-Vertex, 7-Channel Network and Deadlock-Free Routing -/

section BenchmarkNetwork

/-- Directed channel `0 → 1` ($v_1 \to v_2$) on `Fin 4`. -/
def exE12 : Σ _ _ : Fin 4, Unit := ⟨0, 1, ()⟩
theorem exE12_def : exE12 = ⟨0, 1, ()⟩ := rfl

/-- Directed channel `1 → 2` ($v_2 \to v_3$) on `Fin 4`. -/
def exE23 : Σ _ _ : Fin 4, Unit := ⟨1, 2, ()⟩
theorem exE23_def : exE23 = ⟨1, 2, ()⟩ := rfl

/-- Directed channel `2 → 3` ($v_3 \to v_4$) on `Fin 4`. -/
def exE34 : Σ _ _ : Fin 4, Unit := ⟨2, 3, ()⟩
theorem exE34_def : exE34 = ⟨2, 3, ()⟩ := rfl

/-- Directed channel `3 → 0` ($v_4 \to v_1$) on `Fin 4`. -/
def exE41 : Σ _ _ : Fin 4, Unit := ⟨3, 0, ()⟩
theorem exE41_def : exE41 = ⟨3, 0, ()⟩ := rfl

/-- Directed channel `1 → 0` ($v_2 \to v_1$) on `Fin 4`. -/
def exE21 : Σ _ _ : Fin 4, Unit := ⟨1, 0, ()⟩
theorem exE21_def : exE21 = ⟨1, 0, ()⟩ := rfl

/-- Directed channel `2 → 1` ($v_3 \to v_2$) on `Fin 4`. -/
def exE32 : Σ _ _ : Fin 4, Unit := ⟨2, 1, ()⟩
theorem exE32_def : exE32 = ⟨2, 1, ()⟩ := rfl

/-- Directed channel `3 → 2` ($v_4 \to v_3$) on `Fin 4`. -/
def exE43 : Σ _ _ : Fin 4, Unit := ⟨3, 2, ()⟩
theorem exE43_def : exE43 = ⟨3, 2, ()⟩ := rfl

/-- The 4-vertex, 7-channel benchmark network on `Fin 4`, consisting of the forward 4-cycle
`0 → 1 → 2 → 3 → 0` together with the three reverse channels `1 → 0`, `2 → 1`, and `3 → 2`. -/
def exampleNetwork : Finset (Σ _ _ : Fin 4, Unit) :=
  {exE12, exE23, exE34, exE41, exE21, exE32, exE43}

theorem exampleNetwork_def :
    exampleNetwork = {exE12, exE23, exE34, exE41, exE21, exE32, exE43} := rfl

/-- The benchmark network `exampleNetwork` contains exactly `7` directed channels. -/
@[simp]
theorem card_exampleNetwork : exampleNetwork.card = 7 := by decide

/-- The 7-channel benchmark network `exampleNetwork` is strongly connected on `Fin 4`. -/
theorem isStronglyConnected_exampleNetwork : IsStronglyConnected exampleNetwork := by
  rw [isStronglyConnected_iff]
  have h01 : DirectedReachable exampleNetwork 0 1 := directedReachable_of_mem () (by decide)
  have h12 : DirectedReachable exampleNetwork 1 2 := directedReachable_of_mem () (by decide)
  have h23 : DirectedReachable exampleNetwork 2 3 := directedReachable_of_mem () (by decide)
  have h30 : DirectedReachable exampleNetwork 3 0 := directedReachable_of_mem () (by decide)
  have hto0 : ∀ u : Fin 4, DirectedReachable exampleNetwork u 0 := by
    intro u; fin_cases u
    exacts [ReachableWithout.refl _ 0, h12.trans (h23.trans h30), h23.trans h30, h30]
  have hfrom0 : ∀ v : Fin 4, DirectedReachable exampleNetwork 0 v := by
    intro v; fin_cases v
    exacts [ReachableWithout.refl _ 0, h01, h01.trans h12, h01.trans (h12.trans h23)]
  exact fun u v ↦ (hto0 u).trans (hfrom0 v)

/-- The 16-route deterministic routing scheme on `exampleNetwork`. -/
def exampleRouting : Routing exampleNetwork where
  route s t :=
    let e12 : ArrowSubgraph.restrictHom exampleNetwork 0 1 := ⟨(), by decide⟩
    let e23 : ArrowSubgraph.restrictHom exampleNetwork 1 2 := ⟨(), by decide⟩
    let e34 : ArrowSubgraph.restrictHom exampleNetwork 2 3 := ⟨(), by decide⟩
    let e41 : ArrowSubgraph.restrictHom exampleNetwork 3 0 := ⟨(), by decide⟩
    let e21 : ArrowSubgraph.restrictHom exampleNetwork 1 0 := ⟨(), by decide⟩
    let e32 : ArrowSubgraph.restrictHom exampleNetwork 2 1 := ⟨(), by decide⟩
    let e43 : ArrowSubgraph.restrictHom exampleNetwork 3 2 := ⟨(), by decide⟩
    match s, t with
    | 0, 0 => ArrowWalk.nil 0 | 1, 0 => (ArrowWalk.nil 1).cons e21
    | 2, 0 => ((ArrowWalk.nil 2).cons e34).cons e41 | 3, 0 => (ArrowWalk.nil 3).cons e41
    | 0, 1 => (ArrowWalk.nil 0).cons e12 | 1, 1 => ArrowWalk.nil 1
    | 2, 1 => (ArrowWalk.nil 2).cons e32 | 3, 1 => ((ArrowWalk.nil 3).cons e43).cons e32
    | 0, 2 => ((ArrowWalk.nil 0).cons e12).cons e23 | 1, 2 => (ArrowWalk.nil 1).cons e23
    | 2, 2 => ArrowWalk.nil 2 | 3, 2 => (ArrowWalk.nil 3).cons e43
    | 0, 3 => (((ArrowWalk.nil 0).cons e12).cons e23).cons e34
    | 1, 3 => ((ArrowWalk.nil 1).cons e23).cons e34
    | 2, 3 => (ArrowWalk.nil 2).cons e34 | 3, 3 => ArrowWalk.nil 3

/-- Every route assigned by `exampleRouting` is a simple directed path. -/
theorem isSimple_exampleRouting : exampleRouting.IsSimple := by
  rw [Routing.isSimple_iff]
  intro s t; rw [ArrowWalk.isPath_def]
  fin_cases s <;> fin_cases t <;> simp [exampleRouting, List.concat_eq_append]

private lemma routeChannels_exampleRouting (s t : Fin 4) :
    exampleRouting.routeChannels s t =
      let c12 : ↥exampleNetwork := ⟨exE12, by decide⟩
      let c23 : ↥exampleNetwork := ⟨exE23, by decide⟩
      let c34 : ↥exampleNetwork := ⟨exE34, by decide⟩
      let c41 : ↥exampleNetwork := ⟨exE41, by decide⟩
      let c21 : ↥exampleNetwork := ⟨exE21, by decide⟩
      let c32 : ↥exampleNetwork := ⟨exE32, by decide⟩
      let c43 : ↥exampleNetwork := ⟨exE43, by decide⟩
      match s, t with
      | 0, 0 => [] | 1, 0 => [c21] | 2, 0 => [c34, c41] | 3, 0 => [c41]
      | 0, 1 => [c12] | 1, 1 => [] | 2, 1 => [c32] | 3, 1 => [c43, c32]
      | 0, 2 => [c12, c23] | 1, 2 => [c23] | 2, 2 => [] | 3, 2 => [c43]
      | 0, 3 => [c12, c23, c34] | 1, 3 => [c23, c34] | 2, 3 => [c34] | 3, 3 => [] := by
  fin_cases s <;> fin_cases t <;>
    simp [Routing.routeChannels_def, exampleRouting, exE12, exE23, exE34, exE41, exE21, exE32,
      exE43]

/-- Exact characterization of adjacency in the channel dependency digraph of `exampleRouting`: the
only channel dependencies are `exE34 → exE41`, `exE43 → exE32`, `exE12 → exE23`, and
`exE23 → exE34`. -/
theorem exampleRouting_dependencyDigraph_adj_iff (a b : ↥exampleNetwork) :
    exampleRouting.dependencyDigraph.Adj a b ↔
      (a.1 = exE34 ∧ b.1 = exE41) ∨ (a.1 = exE43 ∧ b.1 = exE32) ∨
        (a.1 = exE12 ∧ b.1 = exE23) ∨ (a.1 = exE23 ∧ b.1 = exE34) := by
  rw [Routing.dependencyDigraph_adj]
  constructor
  · rintro ⟨s, t, i, hi, rfl, rfl⟩
    fin_cases s <;> fin_cases t <;>
      simp only [routeChannels_exampleRouting, List.length_cons, List.length_nil] at hi ⊢ <;>
      try omega
    · obtain rfl : i = 0 := by omega
      exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      exacts [Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)), Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))]
    · obtain rfl : i = 0 := by omega
      exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    · obtain rfl : i = 0 := by omega
      exact Or.inl ⟨rfl, rfl⟩
    · obtain rfl : i = 0 := by omega
      exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · rintro (⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩)
    · exact ⟨2, 0, 0, by simp [routeChannels_exampleRouting],
        Subtype.ext (by simp [routeChannels_exampleRouting, ha]),
        Subtype.ext (by simp [routeChannels_exampleRouting, hb])⟩
    · exact ⟨3, 1, 0, by simp [routeChannels_exampleRouting],
        Subtype.ext (by simp [routeChannels_exampleRouting, ha]),
        Subtype.ext (by simp [routeChannels_exampleRouting, hb])⟩
    · exact ⟨0, 2, 0, by simp [routeChannels_exampleRouting],
        Subtype.ext (by simp [routeChannels_exampleRouting, ha]),
        Subtype.ext (by simp [routeChannels_exampleRouting, hb])⟩
    · exact ⟨1, 3, 0, by simp [routeChannels_exampleRouting],
        Subtype.ext (by simp [routeChannels_exampleRouting, ha]),
        Subtype.ext (by simp [routeChannels_exampleRouting, hb])⟩

/-- Explicit 0-based rank key `↥exampleNetwork → Fin 7` realizing the initial edge ordering
`exE21 < exE12 < exE43 < exE32 < exE23 < exE34 < exE41`. -/
def exampleInitialKey (e : ↥exampleNetwork) : Fin 7 :=
  match e.1.1, e.1.2.1 with
  | 1, 0 => 0 | 0, 1 => 1 | 3, 2 => 2 | 2, 1 => 3 | 1, 2 => 4 | 2, 3 => 5 | _, _ => 6

theorem exampleInitialKey_def (e : ↥exampleNetwork) :
    exampleInitialKey e =
      match e.1.1, e.1.2.1 with
      | 1, 0 => 0 | 0, 1 => 1 | 3, 2 => 2 | 2, 1 => 3 | 1, 2 => 4 | 2, 3 => 5 | _, _ => 6 := rfl

/-- The explicit rank key `exampleInitialKey` is injective on `↥exampleNetwork`. -/
theorem exampleInitialKey_injective : Function.Injective exampleInitialKey := by
  intro a b; revert a b; decide

/-- The initial linear order `exE21 < exE12 < exE43 < exE32 < exE23 < exE34 < exE41` on
`↥exampleNetwork`, lifted from `Fin 7` via `exampleInitialKey`. -/
@[instance_reducible]
def exampleInitialOrder : LinearOrder ↥exampleNetwork :=
  LinearOrder.lift' exampleInitialKey exampleInitialKey_injective

theorem lt_exampleInitialOrder_iff {a b : ↥exampleNetwork} :
    @LT.lt ↥exampleNetwork exampleInitialOrder.toLT a b ↔
      exampleInitialKey a < exampleInitialKey b := Iff.rfl

/-- The initial total order `exampleInitialOrder` respects all channel dependencies of
`exampleRouting`. -/
theorem respectsDependencies_exampleInitialOrder :
    exampleRouting.RespectsDependencies exampleInitialOrder := by
  rw [Routing.respectsDependencies_iff]
  intro a b hab
  rw [exampleRouting_dependencyDigraph_adj_iff] at hab
  rw [lt_exampleInitialOrder_iff]
  rcases hab with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
    simp [exampleInitialKey, ha, hb, exE34, exE41, exE43, exE32, exE12, exE23]

/-- The deterministic routing scheme `exampleRouting` on `exampleNetwork` is deadlock-free. -/
theorem isDeadlockFree_exampleRouting : exampleRouting.IsDeadlockFree :=
  exampleRouting.isDeadlockFree_iff_exists_respectsDependencies.mpr
    ⟨exampleInitialOrder, respectsDependencies_exampleInitialOrder⟩

end BenchmarkNetwork

/-! ### 2. Proof Trace: Attraction Subgraphs, Reordering, and Disjoint Arborescences -/

section ProofTrace

private lemma edgeRank_of_chain7 (l : LinearOrder ↥exampleNetwork)
    (c0 c1 c2 c3 c4 c5 c6 : ↥exampleNetwork)
    (h01 : @LT.lt ↥exampleNetwork l.toLT c0 c1) (h12 : @LT.lt ↥exampleNetwork l.toLT c1 c2)
    (h23 : @LT.lt ↥exampleNetwork l.toLT c2 c3) (h34 : @LT.lt ↥exampleNetwork l.toLT c3 c4)
    (h45 : @LT.lt ↥exampleNetwork l.toLT c4 c5) (h56 : @LT.lt ↥exampleNetwork l.toLT c5 c6) :
    edgeRank l c0 = 0 ∧ edgeRank l c1 = 1 ∧ edgeRank l c2 = 2 ∧ edgeRank l c3 = 3 ∧
      edgeRank l c4 = 4 ∧ edgeRank l c5 = 5 ∧ edgeRank l c6 = 6 := by
  have r01 := edgeRank_lt_iff.mpr h01; have r12 := edgeRank_lt_iff.mpr h12
  have r23 := edgeRank_lt_iff.mpr h23; have r34 := edgeRank_lt_iff.mpr h34
  have r45 := edgeRank_lt_iff.mpr h45; have r56 := edgeRank_lt_iff.mpr h56
  have r6 : edgeRank l c6 < 7 := card_exampleNetwork ▸ edgeRank_lt_card l c6
  omega

private lemma prefixEdges_eq_of_ranks (l : LinearOrder ↥exampleNetwork) (k : ℕ)
    (S : Finset (Σ _ _ : Fin 4, Unit)) (hS : S ⊆ exampleNetwork)
    (hiff : ∀ e : ↥exampleNetwork, edgeRank l e < k ↔ e.1 ∈ S) :
    prefixEdges exampleNetwork l k = S := by
  ext a; rw [mem_prefixEdges_iff]
  exact ⟨fun ⟨ha, hr⟩ ↦ (hiff ⟨a, ha⟩).mp hr, fun haS ↦ ⟨hS haS, (hiff ⟨a, hS haS⟩).mpr haS⟩⟩

private lemma mem_exampleNetwork_cases (e : ↥exampleNetwork) :
    e = ⟨exE12, by decide⟩ ∨ e = ⟨exE23, by decide⟩ ∨ e = ⟨exE34, by decide⟩ ∨
    e = ⟨exE41, by decide⟩ ∨ e = ⟨exE21, by decide⟩ ∨ e = ⟨exE32, by decide⟩ ∨
    e = ⟨exE43, by decide⟩ := by revert e; decide

private lemma prefixEdges_exampleInitialOrder_eq :
    prefixEdges exampleNetwork exampleInitialOrder 3 = {exE21, exE12, exE43} ∧
    prefixEdges exampleNetwork exampleInitialOrder 4 = {exE21, exE12, exE43, exE32} := by
  let l₀ := exampleInitialOrder
  obtain ⟨r0, r1, r2, r3, r4, r5, r6⟩ :
      edgeRank l₀ ⟨exE21, by decide⟩ = 0 ∧ edgeRank l₀ ⟨exE12, by decide⟩ = 1 ∧
      edgeRank l₀ ⟨exE43, by decide⟩ = 2 ∧ edgeRank l₀ ⟨exE32, by decide⟩ = 3 ∧
      edgeRank l₀ ⟨exE23, by decide⟩ = 4 ∧ edgeRank l₀ ⟨exE34, by decide⟩ = 5 ∧
      edgeRank l₀ ⟨exE41, by decide⟩ = 6 := by
    refine edgeRank_of_chain7 l₀ ⟨exE21, by decide⟩ ⟨exE12, by decide⟩ ⟨exE43, by decide⟩
      ⟨exE32, by decide⟩ ⟨exE23, by decide⟩ ⟨exE34, by decide⟩ ⟨exE41, by decide⟩
      ?_ ?_ ?_ ?_ ?_ ?_ <;> (rw [lt_exampleInitialOrder_iff]; decide)
  refine ⟨prefixEdges_eq_of_ranks l₀ 3 _ (by decide) fun e ↦ ?_,
    prefixEdges_eq_of_ranks l₀ 4 _ (by decide) fun e ↦ ?_⟩ <;>
    (rcases mem_exampleNetwork_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (first | rw [r0] | rw [r1] | rw [r2] | rw [r3] | rw [r4] | rw [r5] | rw [r6]) <;> decide)

private lemma not_directedReachable_zero_of_subset_initialSubgraph
    {F : Finset (Σ _ _ : Fin 4, Unit)} (hF : F ⊆ {exE21, exE12, exE43, exE32})
    {w : Fin 4} (hw : w ∉ ({0, 1} : Set (Fin 4))) : ¬ DirectedReachable F 0 w := by
  refine not_directedReachable_of_closed ({0, 1} : Set (Fin 4)) (by simp) hw ?_
  intro x y ⟨⟩ hx hmem
  have hmem4 := hF hmem; clear hF hmem
  rcases hx with rfl | hx1
  · have hy : y = 1 := by revert y hmem4; decide
    simp [hy]
  · have hx' : x = 1 := hx1; subst hx'
    have hy : y = 0 := by revert y hmem4; decide
    simp [hy]

private lemma isGlobalAttractor_initialSubgraph_iff (v : Fin 4) :
    IsGlobalAttractor ({exE21, exE12, exE43, exE32} : Finset (Σ _ _ : Fin 4, Unit)) v ↔
      v = 0 ∨ v = 1 := by
  let S : Finset (Σ _ _ : Fin 4, Unit) := {exE21, exE12, exE43, exE32}
  have h10 : DirectedReachable S 1 0 := directedReachable_of_mem () (by decide)
  have h01 : DirectedReachable S 0 1 := directedReachable_of_mem () (by decide)
  have h21 : DirectedReachable S 2 1 := directedReachable_of_mem () (by decide)
  have h32 : DirectedReachable S 3 2 := directedReachable_of_mem () (by decide)
  have hga1 : IsGlobalAttractor S 1 := by
    rw [isGlobalAttractor_iff_forall]
    intro u; fin_cases u; exacts [h01, ReachableWithout.refl _ 1, h21, h32.trans h21]
  have hga0 : IsGlobalAttractor S 0 :=
    isGlobalAttractor_iff_forall.mpr fun u ↦ (isGlobalAttractor_iff_forall.mp hga1 u).trans h10
  refine ⟨fun hv ↦ ?_, fun h ↦ h.elim (· ▸ hga0) (· ▸ hga1)⟩
  fin_cases v
  · exact Or.inl rfl
  · exact Or.inr rfl
  all_goals exact (not_directedReachable_zero_of_subset_initialSubgraph Subset.rfl (by decide)
    (isGlobalAttractor_iff_forall.mp hv 0)).elim

/-- Under `exampleInitialOrder`, the attraction number of `exampleNetwork` equals `4`. -/
theorem attractionNumber_exampleInitialOrder :
    attractionNumber exampleNetwork exampleInitialOrder = 4 := by
  have hle : attractionNumber exampleNetwork exampleInitialOrder ≤ 4 := by
    rw [attractionNumber_le_iff isStronglyConnected_exampleNetwork exampleInitialOrder,
      prefixEdges_exampleInitialOrder_eq.2]
    exact ⟨0, (isGlobalAttractor_initialSubgraph_iff 0).mpr (Or.inl rfl)⟩
  have hnot3 : ¬ attractionNumber exampleNetwork exampleInitialOrder ≤ 3 := by
    rw [attractionNumber_le_iff isStronglyConnected_exampleNetwork exampleInitialOrder,
      prefixEdges_exampleInitialOrder_eq.1]
    rintro ⟨v, hv⟩
    fin_cases v
    · exact not_directedReachable_of_forall_source_ne (by decide) (by decide)
        (isGlobalAttractor_iff_forall.mp hv 2)
    · exact not_directedReachable_of_forall_source_ne (by decide) (by decide)
        (isGlobalAttractor_iff_forall.mp hv 2)
    all_goals
      exact not_directedReachable_zero_of_subset_initialSubgraph (by decide) (by decide)
        (isGlobalAttractor_iff_forall.mp hv 0)
  omega

/-- Under `exampleInitialOrder`, the attraction subgraph of `exampleNetwork` is
`{exE21, exE12, exE43, exE32}`. -/
theorem attractionSubgraph_exampleInitialOrder :
    attractionSubgraph exampleNetwork exampleInitialOrder = {exE21, exE12, exE43, exE32} := by
  rw [attractionSubgraph_def, attractionNumber_exampleInitialOrder,
    prefixEdges_exampleInitialOrder_eq.2]

/-- Under `exampleInitialOrder`, the global attractors of the attraction subgraph are precisely
vertices `0` and `1`. -/
theorem isGlobalAttractor_exampleInitialOrder_iff (v : Fin 4) :
    IsGlobalAttractor (attractionSubgraph exampleNetwork exampleInitialOrder) v ↔
      v = 0 ∨ v = 1 :=
  attractionSubgraph_exampleInitialOrder ▸ isGlobalAttractor_initialSubgraph_iff v

/-- The modified edge ordering `modifyEdgeOrder exampleNetwork exampleInitialOrder` continues to
respect all channel dependencies of `exampleRouting`. -/
theorem respectsDependencies_modifyEdgeOrder_exampleInitialOrder :
    exampleRouting.RespectsDependencies (modifyEdgeOrder exampleNetwork exampleInitialOrder) :=
  Routing.respectsDependencies_iff _ _ |>.mpr fun _ _ hab ↦
    lt_modifyEdgeOrder_of_lt_of_target_eq_source (respectsDependencies_exampleInitialOrder hab)
      (exampleRouting.target_eq_source_of_dependencyDigraph_adj hab)

private lemma edgeTier_exampleInitialOrder_values :
    let t := edgeTier exampleNetwork exampleInitialOrder
    t ⟨exE43, by decide⟩ = 0 ∧ t ⟨exE32, by decide⟩ = 0 ∧ t ⟨exE21, by decide⟩ = 1 ∧
    t ⟨exE12, by decide⟩ = 1 ∧ t ⟨exE23, by decide⟩ = 2 ∧ t ⟨exE34, by decide⟩ = 2 ∧
    t ⟨exE41, by decide⟩ = 2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [edgeTier_eq_zero_iff]
    refine ⟨by rw [attractionSubgraph_exampleInitialOrder]; decide, ?_⟩
    rw [isGlobalAttractor_exampleInitialOrder_iff, isGlobalAttractor_exampleInitialOrder_iff]
    simp [exE43_def]
  · rw [edgeTier_eq_zero_iff]
    refine ⟨by rw [attractionSubgraph_exampleInitialOrder]; decide, ?_⟩
    rw [isGlobalAttractor_exampleInitialOrder_iff, isGlobalAttractor_exampleInitialOrder_iff]
    simp [exE32_def]
  · rw [edgeTier_eq_one_iff]
    refine ⟨by rw [attractionSubgraph_exampleInitialOrder]; decide, ?_, ?_⟩ <;>
      rw [isGlobalAttractor_exampleInitialOrder_iff] <;> simp [exE21_def]
  · rw [edgeTier_eq_one_iff]
    refine ⟨by rw [attractionSubgraph_exampleInitialOrder]; decide, ?_, ?_⟩ <;>
      rw [isGlobalAttractor_exampleInitialOrder_iff] <;> simp [exE12_def]
  all_goals rw [edgeTier_eq_two_iff, attractionSubgraph_exampleInitialOrder]; decide

private lemma prefixEdges_modifyEdgeOrder_eq :
    let l' := modifyEdgeOrder exampleNetwork exampleInitialOrder
    prefixEdges exampleNetwork l' 2 = {exE43, exE32} ∧
    prefixEdges exampleNetwork l' 3 = {exE43, exE32, exE21} := by
  obtain ⟨t43, t32, t21, t12, t23, t34, t41⟩ := edgeTier_exampleInitialOrder_values
  let l' := modifyEdgeOrder exampleNetwork exampleInitialOrder
  obtain ⟨r0, r1, r2, r3, r4, r5, r6⟩ :
      edgeRank l' ⟨exE43, by decide⟩ = 0 ∧ edgeRank l' ⟨exE32, by decide⟩ = 1 ∧
      edgeRank l' ⟨exE21, by decide⟩ = 2 ∧ edgeRank l' ⟨exE12, by decide⟩ = 3 ∧
      edgeRank l' ⟨exE23, by decide⟩ = 4 ∧ edgeRank l' ⟨exE34, by decide⟩ = 5 ∧
      edgeRank l' ⟨exE41, by decide⟩ = 6 :=
    edgeRank_of_chain7 l'
      ⟨exE43, by decide⟩ ⟨exE32, by decide⟩ ⟨exE21, by decide⟩ ⟨exE12, by decide⟩
      ⟨exE23, by decide⟩ ⟨exE34, by decide⟩ ⟨exE41, by decide⟩
      (lt_modifyEdgeOrder_iff.mpr <| Or.inr ⟨t43.trans t32.symm,
        lt_exampleInitialOrder_iff.mpr (by decide)⟩)
      (lt_modifyEdgeOrder_iff.mpr <| Or.inl (by rw [t32, t21]; decide))
      (lt_modifyEdgeOrder_iff.mpr <| Or.inr ⟨t21.trans t12.symm,
        lt_exampleInitialOrder_iff.mpr (by decide)⟩)
      (lt_modifyEdgeOrder_iff.mpr <| Or.inl (by rw [t12, t23]; decide))
      (lt_modifyEdgeOrder_iff.mpr <| Or.inr ⟨t23.trans t34.symm,
        lt_exampleInitialOrder_iff.mpr (by decide)⟩)
      (lt_modifyEdgeOrder_iff.mpr <| Or.inr ⟨t34.trans t41.symm,
        lt_exampleInitialOrder_iff.mpr (by decide)⟩)
  refine ⟨prefixEdges_eq_of_ranks l' 2 _ (by decide) fun e ↦ ?_,
    prefixEdges_eq_of_ranks l' 3 _ (by decide) fun e ↦ ?_⟩ <;>
    (rcases mem_exampleNetwork_cases e with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (first | rw [r0] | rw [r1] | rw [r2] | rw [r3] | rw [r4] | rw [r5] | rw [r6]) <;> decide)

/-- Modifying `exampleInitialOrder` via `modifyEdgeOrder` reduces the attraction number from `4`
to `3`. -/
theorem attractionNumber_modifyEdgeOrder_exampleInitialOrder :
    attractionNumber exampleNetwork (modifyEdgeOrder exampleNetwork exampleInitialOrder) = 3 := by
  have hlt : attractionNumber exampleNetwork
      (modifyEdgeOrder exampleNetwork exampleInitialOrder) < 4 :=
    (attractionNumber_modifyEdgeOrder_lt isStronglyConnected_exampleNetwork exampleInitialOrder
      ⟨0, 1, by decide,
        (isGlobalAttractor_exampleInitialOrder_iff 0).mpr (Or.inl rfl),
        (isGlobalAttractor_exampleInitialOrder_iff 1).mpr (Or.inr rfl)⟩).trans_eq
      attractionNumber_exampleInitialOrder
  have hnot2 : ¬ attractionNumber exampleNetwork
      (modifyEdgeOrder exampleNetwork exampleInitialOrder) ≤ 2 := by
    rw [attractionNumber_le_iff isStronglyConnected_exampleNetwork
      (modifyEdgeOrder exampleNetwork exampleInitialOrder), prefixEdges_modifyEdgeOrder_eq.1]
    rintro ⟨v, hv⟩
    fin_cases v
    · exact not_directedReachable_of_forall_source_ne (by decide) (by decide)
        (isGlobalAttractor_iff_forall.mp hv 1)
    all_goals
      exact not_directedReachable_of_forall_source_ne (by decide) (by decide)
        (isGlobalAttractor_iff_forall.mp hv 0)
  omega

/-- Under `modifyEdgeOrder exampleNetwork exampleInitialOrder`, the attraction subgraph of
`exampleNetwork` is `{exE43, exE32, exE21}`. -/
theorem attractionSubgraph_modifyEdgeOrder_exampleInitialOrder :
    attractionSubgraph exampleNetwork (modifyEdgeOrder exampleNetwork exampleInitialOrder) =
      {exE43, exE32, exE21} := by
  rw [attractionSubgraph_def, attractionNumber_modifyEdgeOrder_exampleInitialOrder,
    prefixEdges_modifyEdgeOrder_eq.2]

/-- The inbound spanning tree `3 → 2 → 1 → 0` of `exampleNetwork` rooted at vertex `0`. -/
def exampleInTree : Finset (Σ _ _ : Fin 4, Unit) := {exE43, exE32, exE21}
theorem exampleInTree_def : exampleInTree = {exE43, exE32, exE21} := rfl

/-- The outbound spanning tree `0 → 1 → 2 → 3` of `exampleNetwork` rooted at vertex `0`. -/
def exampleOutTree : Finset (Σ _ _ : Fin 4, Unit) := {exE12, exE23, exE34}
theorem exampleOutTree_def : exampleOutTree = {exE12, exE23, exE34} := rfl

private lemma directedReachable_exampleInTree_zero (v : Fin 4) :
    DirectedReachable exampleInTree v 0 := by
  have h10 : DirectedReachable exampleInTree 1 0 := directedReachable_of_mem () (by decide)
  have h21 : DirectedReachable exampleInTree 2 1 := directedReachable_of_mem () (by decide)
  have h32 : DirectedReachable exampleInTree 3 2 := directedReachable_of_mem () (by decide)
  fin_cases v; exacts [ReachableWithout.refl _ 0, h10, h21.trans h10, h32.trans (h21.trans h10)]

/-- Under `modifyEdgeOrder exampleNetwork exampleInitialOrder`, vertex `0` is the unique global
attractor of the attraction subgraph. -/
theorem isGlobalAttractor_modifyEdgeOrder_exampleInitialOrder_iff (v : Fin 4) :
    IsGlobalAttractor
        (attractionSubgraph exampleNetwork (modifyEdgeOrder exampleNetwork exampleInitialOrder)) v ↔
      v = 0 := by
  rw [attractionSubgraph_modifyEdgeOrder_exampleInitialOrder, ← exampleInTree_def]
  refine ⟨fun hv ↦ by_contra fun hv0 ↦
    not_directedReachable_of_forall_source_ne hv0 (by decide)
      (isGlobalAttractor_iff_forall.mp hv 0), fun hv ↦ ?_⟩
  subst hv
  exact isGlobalAttractor_iff_forall.mpr directedReachable_exampleInTree_zero

/-- `exampleInTree` is a channel subset of `exampleNetwork`. -/
theorem exampleInTree_subset_exampleNetwork : exampleInTree ⊆ exampleNetwork := by decide

/-- `exampleOutTree` is a channel subset of `exampleNetwork`. -/
theorem exampleOutTree_subset_exampleNetwork : exampleOutTree ⊆ exampleNetwork := by decide

/-- `exampleInTree` and `exampleOutTree` are edge-disjoint channel sets. -/
theorem disjoint_exampleInTree_exampleOutTree : Disjoint exampleInTree exampleOutTree := by decide

/-- `exampleInTree` is a spanning in-arborescence rooted at vertex `0`. -/
theorem isRootedInArborescence_exampleInTree : IsRootedInArborescence 0 exampleInTree := by
  rw [isRootedInArborescence_iff_outDegree_and_reachable]
  refine ⟨by rw [ArrowSubgraph.outDegree_def, ArrowSubgraph.outArcs_def]; decide, fun v hv ↦ ?_,
    directedReachable_exampleInTree_zero⟩
  rw [ArrowSubgraph.outDegree_def, ArrowSubgraph.outArcs_def]
  fin_cases v <;> first | exact (hv rfl).elim | decide

/-- `exampleOutTree` is a spanning out-arborescence rooted at vertex `0`. -/
theorem isRootedArborescence_exampleOutTree : IsRootedArborescence 0 exampleOutTree := by
  rw [isRootedArborescence_iff_inDegree_and_reachable]
  refine ⟨by rw [ArrowSubgraph.inDegree_def, ArrowSubgraph.inArcs_def]; decide, fun v hv ↦ ?_,
    fun v ↦ ?_⟩
  · rw [ArrowSubgraph.inDegree_def, ArrowSubgraph.inArcs_def]
    fin_cases v <;> first | exact (hv rfl).elim | decide
  · have h01 : DirectedReachable exampleOutTree 0 1 := directedReachable_of_mem () (by decide)
    have h12 : DirectedReachable exampleOutTree 1 2 := directedReachable_of_mem () (by decide)
    have h23 : DirectedReachable exampleOutTree 2 3 := directedReachable_of_mem () (by decide)
    fin_cases v; exacts [ReachableWithout.refl _ 0, h01, h01.trans h12, h01.trans (h12.trans h23)]

/-- The canonical two-tree routing induced by `exampleInTree` and `exampleOutTree` on
`exampleNetwork` is deadlock-free. -/
theorem isDeadlockFree_twoTreeRouting_example :
    (twoTreeRouting exampleInTree_subset_exampleNetwork exampleOutTree_subset_exampleNetwork
      isRootedInArborescence_exampleInTree isRootedArborescence_exampleOutTree).IsDeadlockFree :=
  isDeadlockFree_twoTreeRouting exampleInTree_subset_exampleNetwork
    exampleOutTree_subset_exampleNetwork disjoint_exampleInTree_exampleOutTree
    isRootedInArborescence_exampleInTree isRootedArborescence_exampleOutTree

end ProofTrace

end Papers.arxiv_2503_04583
