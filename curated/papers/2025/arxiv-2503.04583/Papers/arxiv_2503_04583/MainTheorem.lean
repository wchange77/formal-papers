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
public import PaperLib.Combinatorics.Network.SpanningArborescence
public import Papers.arxiv_2503_04583.Attraction
public import Papers.arxiv_2503_04583.Routing
public import Papers.arxiv_2503_04583.VirtualChannels

/-!
# Necessary and Sufficient Two-Tree Characterization of Deadlock-Free Routing (`arXiv:2503.04583`)

This module formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
the necessary and sufficient characterization of networks admitting deadlock-free deterministic
routing from Uri Mendlovic and Yossi Matias, *Existence of Deadlock-Free Routing for Arbitrary
Networks*, `arXiv:2503.04583v1` (`main.tex`).

Networks are represented as finite channel sets `E : Finset (Σ u v, Q u v)` over arbitrary vertex
types `V : Type u` and arrow families `Q : V → V → Type v` (supporting parallel channels,
antiparallel channels, and self-loops without `[Fintype V]`, `[Finite V]`, or `[DecidableEq V]`
hypotheses on public declarations):

1. **Strong connectivity bridges and dependency-respecting deadlock freedom**:
   `Routing.isStronglyConnected`, `Routing.RespectsDependencies.isDeadlockFree`, and
   `isStronglyConnected_of_disjoint_arborescences`.
2. **Sufficiency of the two-tree condition and two-virtual-channel theorem**:
   canonical two-tree routing `twoTreeRouting`, its deadlock-freedom
   `isDeadlockFree_twoTreeRouting`, simple-routing refinement
   `exists_isSimple_isDeadlockFree_of_disjoint_arborescences`, and universal two-channel virtual
   splitting `exists_isDeadlockFree_routing_splitVirtualChannels_two`.
3. **Single-attractor extraction**:
   complement channel set `nonAttractionEdges`, outbound reachability from a unique global
   attractor `directedReachable_nonAttractionEdges_of_unique_globalAttractor`, and edge-disjoint
   spanning in-arborescence and out-arborescence extraction
   `exists_disjoint_arborescences_of_unique_globalAttractor` and
   `exists_disjoint_arborescences_of_subsingleton_globalAttractor`.
4. **Multiple-attractors reduction**:
   dependency preservation `respectsDependencies_modifyEdgeOrder` and strict attraction number
   reduction `exists_lt_attractionNumber_of_multiple_globalAttractors`.
5. **Constructive iterative order refinement and main equivalence**:
   `stepEdgeOrder`, `refineEdgeOrder`, `respectsDependencies_refineEdgeOrder`,
   `existsUnique_isGlobalAttractor_refineEdgeOrder`, necessity
   `exists_disjoint_arborescences_of_isDeadlockFree`, the main equivalence
   `exists_isDeadlockFree_routing_iff`, and the four-way equivalence
   `tfae_exists_isDeadlockFree_routing`.

## Main declarations

* `Papers.arxiv_2503_04583.Routing.isStronglyConnected`,
  `Papers.arxiv_2503_04583.Routing.RespectsDependencies.isDeadlockFree`,
  `Papers.arxiv_2503_04583.isStronglyConnected_of_disjoint_arborescences`
* `Papers.arxiv_2503_04583.twoTreeRouting`,
  `Papers.arxiv_2503_04583.isDeadlockFree_twoTreeRouting`,
  `Papers.arxiv_2503_04583.exists_isSimple_isDeadlockFree_of_disjoint_arborescences`,
  `Papers.arxiv_2503_04583.exists_isDeadlockFree_routing_splitVirtualChannels_two`
* `Papers.arxiv_2503_04583.nonAttractionEdges`,
  `Papers.arxiv_2503_04583.directedReachable_nonAttractionEdges_of_unique_globalAttractor`,
  `Papers.arxiv_2503_04583.exists_disjoint_arborescences_of_unique_globalAttractor`,
  `Papers.arxiv_2503_04583.exists_disjoint_arborescences_of_subsingleton_globalAttractor`
* `Papers.arxiv_2503_04583.respectsDependencies_modifyEdgeOrder`,
  `Papers.arxiv_2503_04583.exists_lt_attractionNumber_of_multiple_globalAttractors`
* `Papers.arxiv_2503_04583.stepEdgeOrder`, `Papers.arxiv_2503_04583.refineEdgeOrder`,
  `Papers.arxiv_2503_04583.respectsDependencies_refineEdgeOrder`,
  `Papers.arxiv_2503_04583.existsUnique_isGlobalAttractor_refineEdgeOrder`,
  `Papers.arxiv_2503_04583.exists_disjoint_arborescences_of_isDeadlockFree`,
  `Papers.arxiv_2503_04583.exists_isDeadlockFree_routing_iff`,
  `Papers.arxiv_2503_04583.tfae_exists_isDeadlockFree_routing`

## Source correspondence

Source file: `main.tex` (`arXiv:2503.04583v1`):

* Section 1, line 165: deadlock-free routing on any strongly connected network by splitting each
  channel into two virtual channels (`exists_isDeadlockFree_routing_splitVirtualChannels_two`).
* Section 2, lines 171–178 (`\label{thm:main}`, sufficiency): routing via a common root along an
  in-arborescence followed by an edge-disjoint out-arborescence (`twoTreeRouting`,
  `isDeadlockFree_twoTreeRouting`, `exists_isSimple_isDeadlockFree_of_disjoint_arborescences`).
* Section 2, lines 201–210: outbound reachability outside `E_s` and
  extraction of edge-disjoint in- and out-arborescences from a single global attractor
  (`nonAttractionEdges`, `directedReachable_nonAttractionEdges_of_unique_globalAttractor`,
  `exists_disjoint_arborescences_of_unique_globalAttractor`,
  `exists_disjoint_arborescences_of_subsingleton_globalAttractor`).
* Section 2, lines 212–229: dependency-preserving edge-order
  modification strictly reducing the attraction number when multiple global attractors exist
  (`respectsDependencies_modifyEdgeOrder`,
  `exists_lt_attractionNumber_of_multiple_globalAttractors`).
* Section 2, lines 171–174 & 233–243 (`\label{thm:main}`, necessity, constructive refinement, and
  main equivalence): `stepEdgeOrder`, `refineEdgeOrder`, `respectsDependencies_refineEdgeOrder`,
  `existsUnique_isGlobalAttractor_refineEdgeOrder`,
  `exists_disjoint_arborescences_of_isDeadlockFree`, `exists_isDeadlockFree_routing_iff`, and
  `tfae_exists_isDeadlockFree_routing`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_04583

open Finset Relation TauCeti Combinatorics.Network

universe u v

/-! ### 1. Strong Connectivity Bridges and Dependency-Respecting Deadlock Freedom -/

section ConnectivityBridges

variable {V : Type u} {Q : V → V → Type v}

/-- Every deterministic routing scheme on `E` witnesses strong connectivity of `(V, E)`. -/
theorem Routing.isStronglyConnected {E : Finset (Σ u v, Q u v)} (R : Routing E) :
    IsStronglyConnected E :=
  (isStronglyConnected_iff E).mpr R.directedReachable

/-- Any routing scheme whose channel dependencies are respected by a linear order on `↥E` is
deadlock-free. -/
theorem Routing.RespectsDependencies.isDeadlockFree {E : Finset (Σ u v, Q u v)}
    {R : Routing E} {l : LinearOrder ↥E} (hl : R.RespectsDependencies l) :
    R.IsDeadlockFree :=
  R.isDeadlockFree_iff_exists_respectsDependencies.mpr ⟨l, hl⟩

/-- Any network containing an in-arborescence `T_in ⊆ E` and an arborescence `T_out ⊆ E` rooted at
the same vertex `v` is strongly connected. -/
theorem isStronglyConnected_of_disjoint_arborescences {v : V}
    {T_in T_out E : Finset (Σ u v, Q u v)} (h_in : T_in ⊆ E) (h_out : T_out ⊆ E)
    (hT_in : IsRootedInArborescence v T_in) (hT_out : IsRootedArborescence v T_out) :
    IsStronglyConnected E := by
  rw [isStronglyConnected_iff]
  intro s t
  have hsv : DirectedReachable E s v :=
    (hT_in.reachable s).mono (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr h_in))
  have hvt : DirectedReachable E v t :=
    (hT_out.reachable t).mono (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr h_out))
  exact hsv.trans hvt

end ConnectivityBridges

/-! ### 2. Sufficiency of the Two-Tree Condition and Two-Virtual-Channel Splitting -/

section TwoTreeSufficiency

variable {V : Type u} {Q : V → V → Type v}

/-- Canonical two-tree routing scheme on `E` induced by an in-arborescence `T_in ⊆ E` rooted at `v`
and an arborescence `T_out ⊆ E` rooted at `v`: every message from `s` to `t` is routed from `s` to
`v` along `T_in` and then from `v` to `t` along `T_out`. -/
noncomputable def twoTreeRouting {v : V} {T_in T_out E : Finset (Σ u v, Q u v)}
    (h_in : T_in ⊆ E) (h_out : T_out ⊆ E)
    (hT_in : IsRootedInArborescence v T_in) (hT_out : IsRootedArborescence v T_out) :
    Routing E where
  route s t :=
    (ArrowSubgraph.mapWalkOfSubset h_in (hT_in.walk s)).comp
      (ArrowSubgraph.mapWalkOfSubset h_out (rootedArborescenceWalk hT_out t))

/-- Definitional unfolding of `twoTreeRouting`. -/
theorem twoTreeRouting_def {v : V} {T_in T_out E : Finset (Σ u v, Q u v)}
    (h_in : T_in ⊆ E) (h_out : T_out ⊆ E)
    (hT_in : IsRootedInArborescence v T_in) (hT_out : IsRootedArborescence v T_out) :
    twoTreeRouting h_in h_out hT_in hT_out =
      ⟨fun s t ↦
        (ArrowSubgraph.mapWalkOfSubset h_in (hT_in.walk s)).comp
          (ArrowSubgraph.mapWalkOfSubset h_out (rootedArborescenceWalk hT_out t))⟩ := by
  rw [twoTreeRouting]

@[simp, grind =]
theorem twoTreeRouting_route {v : V} {T_in T_out E : Finset (Σ u v, Q u v)}
    (h_in : T_in ⊆ E) (h_out : T_out ⊆ E)
    (hT_in : IsRootedInArborescence v T_in) (hT_out : IsRootedArborescence v T_out) (s t : V) :
    (twoTreeRouting h_in h_out hT_in hT_out).route s t =
      (ArrowSubgraph.mapWalkOfSubset h_in (hT_in.walk s)).comp
        (ArrowSubgraph.mapWalkOfSubset h_out (rootedArborescenceWalk hT_out t)) := by
  rw [twoTreeRouting]

private def stepInSubgraph (F E : Finset (Σ u v, Q u v)) (x y : ↥E) : Prop :=
  x.1 ∈ F ∧ y.1 ∈ F ∧ x.1.2.1 = y.1.1

private theorem not_transGen_stepInSubgraph {F E : Finset (Σ u v, Q u v)}
    (hF : ArrowSubgraph.IsAcyclic F) (a : ↥E) :
    ¬ TransGen (stepInSubgraph F E) a a := by
  have hwalk : ∀ {x y : ↥E}, TransGen (stepInSubgraph F E) x y →
      x.1 ∈ F ∧ y.1 ∈ F ∧
        Nonempty (ArrowWalk (ArrowSubgraph.restrictHom F) x.1.2.1 y.1.1) := by
    intro x y hxy
    induction hxy with
    | single h =>
      exact ⟨h.1, h.2.1, ⟨h.2.2 ▸ ArrowWalk.nil x.1.2.1⟩⟩
    | @tail y z _ hyz ih =>
      obtain ⟨hx, hy, ⟨p⟩⟩ := ih
      have hp' : ArrowWalk (ArrowSubgraph.restrictHom F) x.1.2.1 y.1.2.1 :=
        p.cons ⟨y.1.2.2, hy⟩
      exact ⟨hx, hyz.2.1, ⟨hyz.2.2 ▸ hp'⟩⟩
  intro haa
  obtain ⟨ha, -, ⟨p⟩⟩ := hwalk haa
  let c : ArrowWalk (ArrowSubgraph.restrictHom F) a.1.2.1 a.1.2.1 :=
    p.cons ⟨a.1.2.2, ha⟩
  have hnil : c = ArrowWalk.nil a.1.2.1 :=
    @TauCeti.Quiver.IsAcyclic.eq_nil V ⟨ArrowSubgraph.restrictHom F⟩
      (ArrowSubgraph.isAcyclic_iff.mp hF) a.1.2.1 c
  exact @Quiver.Path.cons_ne_nil V ⟨ArrowSubgraph.restrictHom F⟩ a.1.2.1 a.1.1 p
    ⟨a.1.2.2, ha⟩ hnil

private theorem mem_map_mapWalkOfSubset {F E : Finset (Σ u v, Q u v)} (hFE : F ⊆ E)
    {s t : V} (p : ArrowWalk (ArrowSubgraph.restrictHom F) s t) {e : ↥E}
    (he : e ∈ (ArrowSubgraph.mapWalkOfSubset hFE p).arrows.map (restrictedArcEquivChannel E)) :
    e.1 ∈ F := by
  rw [ArrowSubgraph.arrows_mapWalkOfSubset, List.mem_map] at he
  obtain ⟨a, ha, rfl⟩ := he
  rw [List.mem_map] at ha
  obtain ⟨b, _, rfl⟩ := ha
  exact b.2.2.2

private theorem twoTreeRouting_adj_cases {v : V} {T_in T_out E : Finset (Σ u v, Q u v)}
    (h_in : T_in ⊆ E) (h_out : T_out ⊆ E)
    (hT_in : IsRootedInArborescence v T_in) (hT_out : IsRootedArborescence v T_out)
    {x y : ↥E}
    (hadj : (twoTreeRouting h_in h_out hT_in hT_out).dependencyDigraph.Adj x y) :
    stepInSubgraph T_in E x y ∨
      (x.1 ∈ T_in ∧ y.1 ∈ T_out) ∨
      stepInSubgraph T_out E x y := by
  have hinc : x.1.2.1 = y.1.1 :=
    (twoTreeRouting h_in h_out hT_in hT_out).target_eq_source_of_dependencyDigraph_adj hadj
  obtain ⟨s, t, i, hi, rfl, rfl⟩ := hadj
  let l₁ : List ↥E :=
    (ArrowSubgraph.mapWalkOfSubset h_in (hT_in.walk s)).arrows.map (restrictedArcEquivChannel E)
  let l₂ : List ↥E :=
    (ArrowSubgraph.mapWalkOfSubset h_out (rootedArborescenceWalk hT_out t)).arrows.map
      (restrictedArcEquivChannel E)
  have hrc : (twoTreeRouting h_in h_out hT_in hT_out).routeChannels s t = l₁ ++ l₂ := by
    rw [Routing.routeChannels_def, twoTreeRouting_route, ArrowWalk.arrows_comp, List.map_append]
  have hi_app : i + 1 < (l₁ ++ l₂).length := hrc ▸ hi
  have hi_lt : i < (l₁ ++ l₂).length := Nat.lt_of_succ_lt hi_app
  have hx_eq : ((twoTreeRouting h_in h_out hT_in hT_out).routeChannels s t)[i]'
      (Nat.lt_of_succ_lt hi) = (l₁ ++ l₂)[i]'hi_lt := (List.getElem_of_eq hrc.symm hi_lt).symm
  have hy_eq : ((twoTreeRouting h_in h_out hT_in hT_out).routeChannels s t)[i + 1]'hi =
      (l₁ ++ l₂)[i + 1]'hi_app := (List.getElem_of_eq hrc.symm hi_app).symm
  rw [hx_eq, hy_eq] at hinc ⊢
  by_cases h1 : i + 1 < l₁.length
  · have h0 : i < l₁.length := Nat.lt_of_succ_lt h1
    rw [List.getElem_append_left h0, List.getElem_append_left h1] at hinc ⊢
    exact Or.inl ⟨mem_map_mapWalkOfSubset h_in (hT_in.walk s) (List.getElem_mem h0),
      mem_map_mapWalkOfSubset h_in (hT_in.walk s) (List.getElem_mem h1), hinc⟩
  · by_cases h2 : i < l₁.length
    · have h_eq : i + 1 = l₁.length := by omega
      have hl₂_pos : 0 < l₂.length := by rw [List.length_append] at hi_app; omega
      have hget2 : (l₁ ++ l₂)[i + 1]'hi_app = l₂[0]'hl₂_pos := by
        simp [h_eq]
      rw [List.getElem_append_left h2, hget2]
      exact Or.inr (Or.inl ⟨mem_map_mapWalkOfSubset h_in (hT_in.walk s) (List.getElem_mem h2),
        mem_map_mapWalkOfSubset h_out (rootedArborescenceWalk hT_out t)
          (List.getElem_mem hl₂_pos)⟩)
    · have hle0 : l₁.length ≤ i := Nat.le_of_not_lt h2
      have hle1 : l₁.length ≤ i + 1 := Nat.le_succ_of_le hle0
      have hk0 : i - l₁.length < l₂.length := by rw [List.length_append] at hi_lt; omega
      have hk1 : i + 1 - l₁.length < l₂.length := by rw [List.length_append] at hi_app; omega
      rw [List.getElem_append_right hle0, List.getElem_append_right hle1] at hinc ⊢
      exact Or.inr (Or.inr ⟨mem_map_mapWalkOfSubset h_out (rootedArborescenceWalk hT_out t)
          (List.getElem_mem hk0),
        mem_map_mapWalkOfSubset h_out (rootedArborescenceWalk hT_out t)
          (List.getElem_mem hk1), hinc⟩)

/-- **Sufficiency of the two-tree condition**: if `T_in ⊆ E` is an in-arborescence rooted at `v`,
`T_out ⊆ E` is an arborescence rooted at `v`, and `T_in` and `T_out` are edge-disjoint, then the
canonical two-tree routing scheme `twoTreeRouting h_in h_out hT_in hT_out` is deadlock-free. -/
theorem isDeadlockFree_twoTreeRouting {v : V} {T_in T_out E : Finset (Σ u v, Q u v)}
    (h_in : T_in ⊆ E) (h_out : T_out ⊆ E) (hdisj : Disjoint T_in T_out)
    (hT_in : IsRootedInArborescence v T_in) (hT_out : IsRootedArborescence v T_out) :
    (twoTreeRouting h_in h_out hT_in hT_out).IsDeadlockFree := by
  let R := twoTreeRouting h_in h_out hT_in hT_out
  rw [R.isDeadlockFree_iff_isAcyclic_dependencyDigraph, Digraph.isAcyclic_iff]
  have htrans : ∀ {x y : ↥E}, TransGen R.dependencyDigraph.Adj x y →
      (TransGen (stepInSubgraph T_in E) x y ∧ x.1 ∈ T_in ∧ y.1 ∈ T_in) ∨
        (x.1 ∈ T_in ∧ y.1 ∈ T_out) ∨
        (TransGen (stepInSubgraph T_out E) x y ∧ x.1 ∈ T_out ∧ y.1 ∈ T_out) := by
    intro x y hxy
    induction hxy with
    | single hadj =>
      rcases twoTreeRouting_adj_cases h_in h_out hT_in hT_out hadj with h | h | h
      · exact Or.inl ⟨.single h, h.1, h.2.1⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨.single h, h.1, h.2.1⟩)
    | tail _ hadj ih =>
      have hstep := twoTreeRouting_adj_cases h_in h_out hT_in hT_out hadj
      rcases ih with ⟨ht_in, hx_in, hy_in⟩ | ⟨hx_in, hy_out⟩ | ⟨ht_out, hx_out, hy_out⟩
      · rcases hstep with h | h | h
        · exact Or.inl ⟨ht_in.tail h, hx_in, h.2.1⟩
        · exact Or.inr (Or.inl ⟨hx_in, h.2⟩)
        · exact (Finset.disjoint_left.mp hdisj hy_in h.1).elim
      · rcases hstep with h | h | h
        · exact (Finset.disjoint_left.mp hdisj h.1 hy_out).elim
        · exact (Finset.disjoint_left.mp hdisj h.1 hy_out).elim
        · exact Or.inr (Or.inl ⟨hx_in, h.2.1⟩)
      · rcases hstep with h | h | h
        · exact (Finset.disjoint_left.mp hdisj h.1 hy_out).elim
        · exact (Finset.disjoint_left.mp hdisj h.1 hy_out).elim
        · exact Or.inr (Or.inr ⟨ht_out.tail h, hx_out, h.2.1⟩)
  intro a haa
  rcases htrans haa with ⟨ht_in, _, _⟩ | ⟨ha_in, ha_out⟩ | ⟨ht_out, _, _⟩
  · exact not_transGen_stepInSubgraph hT_in.1.1.isAcyclic a ht_in
  · exact Finset.disjoint_left.mp hdisj ha_in ha_out
  · exact not_transGen_stepInSubgraph
      (isAcyclic_of_isBranching
        ((isArborescence_iff T_out).mp ((isRootedArborescence_iff v T_out).mp hT_out).1).1)
      a ht_out

/-- Whenever `E` contains edge-disjoint spanning in- and out-arborescences rooted at the same
vertex `v`, `E` admits a simple deadlock-free routing scheme. -/
theorem exists_isSimple_isDeadlockFree_of_disjoint_arborescences {v : V}
    {T_in T_out E : Finset (Σ u v, Q u v)} (h_in : T_in ⊆ E) (h_out : T_out ⊆ E)
    (hdisj : Disjoint T_in T_out) (hT_in : IsRootedInArborescence v T_in)
    (hT_out : IsRootedArborescence v T_out) :
    ∃ R : Routing E, R.IsSimple ∧ R.IsDeadlockFree :=
  Routing.exists_isSimple_isDeadlockFree_of_isDeadlockFree
    (isDeadlockFree_twoTreeRouting h_in h_out hdisj hT_in hT_out)

private def embedVirtualArc (k : ℕ) (i : Fin k) :
    (Σ u v, Q u v) ↪ (Σ u v, VirtualHom Q k u v) where
  toFun a := ⟨a.1, a.2.1, (a.2.2, i)⟩
  inj' := by rintro ⟨u₁, v₁, e₁⟩ ⟨u₂, v₂, e₂⟩ h; cases h; rfl

private theorem mem_map_embedVirtualArc {B : Finset (Σ u v, Q u v)} {k : ℕ} {i : Fin k}
    {u w : V} {e : Q u w} {c : Fin k} :
    (⟨u, w, (e, c)⟩ : Σ x y, VirtualHom Q k x y) ∈ B.map (embedVirtualArc k i) ↔
      c = i ∧ (⟨u, w, e⟩ : Σ x y, Q x y) ∈ B := by
  simp only [Finset.mem_map, embedVirtualArc]
  exact ⟨fun ⟨⟨_, _, _⟩, hB, hEq⟩ ↦ by cases hEq; exact ⟨rfl, hB⟩,
    fun ⟨hc, hB⟩ ↦ hc ▸ ⟨⟨u, w, e⟩, hB, rfl⟩⟩

private def toVirtualRestrictedWalk {B : Finset (Σ u v, Q u v)} (k : ℕ) (i : Fin k) {s : V} :
    ∀ {t : V}, ArrowWalk (ArrowSubgraph.restrictHom B) s t →
      ArrowWalk (ArrowSubgraph.restrictHom (B.map (embedVirtualArc k i))) s t
  | _, @Quiver.Path.nil _ .(_) _ => ArrowWalk.nil s
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e =>
    (toVirtualRestrictedWalk k i p).cons ⟨(e.1, i), mem_map_embedVirtualArc.mpr ⟨rfl, e.2⟩⟩

private def ofVirtualRestrictedWalk {B : Finset (Σ u v, Q u v)} (k : ℕ) (i : Fin k) {s : V} :
    ∀ {t : V}, ArrowWalk (ArrowSubgraph.restrictHom (B.map (embedVirtualArc k i))) s t →
      ArrowWalk (ArrowSubgraph.restrictHom B) s t
  | _, @Quiver.Path.nil _ .(_) _ => ArrowWalk.nil s
  | _, @Quiver.Path.cons _ .(_) _ _ _ q e =>
    (ofVirtualRestrictedWalk k i q).cons ⟨e.1.1, (mem_map_embedVirtualArc.mp e.2).2⟩

private def virtualRestrictedWalkEquiv {B : Finset (Σ u v, Q u v)} (k : ℕ) (i : Fin k)
    (s t : V) :
    ArrowWalk (ArrowSubgraph.restrictHom B) s t ≃
      ArrowWalk (ArrowSubgraph.restrictHom (B.map (embedVirtualArc k i))) s t where
  toFun := toVirtualRestrictedWalk k i
  invFun := ofVirtualRestrictedWalk k i
  left_inv p := by
    induction p with
    | nil => rfl
    | cons p e ih =>
      change ArrowWalk.cons (ofVirtualRestrictedWalk k i (toVirtualRestrictedWalk k i p))
          ⟨e.1, e.2⟩ = ArrowWalk.cons p e
      rw [ih]; rfl
  right_inv q := by
    induction q with
    | nil => rfl
    | @cons x y q e ih =>
      rcases e with ⟨⟨e₀, c⟩, he⟩
      obtain ⟨rfl, heB⟩ := mem_map_embedVirtualArc.mp he
      change ArrowWalk.cons (toVirtualRestrictedWalk k c (ofVirtualRestrictedWalk k c q))
          ⟨(e₀, c), mem_map_embedVirtualArc.mpr ⟨rfl, heB⟩⟩ = ArrowWalk.cons q ⟨(e₀, c), he⟩
      rw [ih]

private theorem isRootedArborescence_map_embedVirtualArc {r : V} {B : Finset (Σ u v, Q u v)}
    (hB : IsRootedArborescence r B) (k : ℕ) (i : Fin k) :
    IsRootedArborescence r (B.map (embedVirtualArc k i)) := by
  rw [isRootedArborescence_iff_forall_unique_walk] at hB ⊢
  intro v
  obtain ⟨hU⟩ := hB v
  let ev := virtualRestrictedWalkEquiv (B := B) k i r v
  exact ⟨⟨⟨ev hU.default⟩,
    fun q ↦ (ev.apply_symm_apply q).symm.trans (congrArg ev (hU.uniq (ev.symm q)))⟩⟩

private theorem isRootedInArborescence_map_embedVirtualArc {r : V} {B : Finset (Σ u v, Q u v)}
    (hB : IsRootedInArborescence r B) (k : ℕ) (i : Fin k) :
    IsRootedInArborescence r (B.map (embedVirtualArc k i)) := by
  rw [isRootedInArborescence_iff_forall_unique_walk] at hB ⊢
  intro v
  obtain ⟨hU⟩ := hB v
  let ev := virtualRestrictedWalkEquiv (B := B) k i v r
  exact ⟨⟨⟨ev hU.default⟩,
    fun q ↦ (ev.apply_symm_apply q).symm.trans (congrArg ev (hU.uniq (ev.symm q)))⟩⟩

/-- **Two-virtual-channel theorem**: every nonempty strongly connected network `(V, E)` admits a
deadlock-free deterministic routing scheme after splitting each channel of `E` into two virtual
channels (`splitVirtualChannels E 2`). -/
theorem exists_isDeadlockFree_routing_splitVirtualChannels_two [Nonempty V]
    {E : Finset (Σ u v, Q u v)} (hG : IsStronglyConnected E) :
    ∃ R : Routing (splitVirtualChannels E 2), R.IsDeadlockFree := by
  let v : V := Classical.arbitrary V
  have hsc := (isStronglyConnected_iff E).mp hG
  obtain ⟨T₁, hT₁E, hT₁⟩ :=
    exists_subset_isRootedInArborescence_of_forall_directedReachable (r := v) fun u ↦ hsc u v
  obtain ⟨T₂, hT₂E, hT₂⟩ :=
    exists_subset_isRootedArborescence_of_forall_directedReachable (r := v) fun t ↦ hsc v t
  have h_in : T₁.map (embedVirtualArc 2 0) ⊆ splitVirtualChannels E 2 := fun ⟨_, _, _, _⟩ ha ↦
    mem_splitVirtualChannels.mpr (hT₁E (mem_map_embedVirtualArc.mp ha).2)
  have h_out : T₂.map (embedVirtualArc 2 1) ⊆ splitVirtualChannels E 2 := fun ⟨_, _, _, _⟩ ha ↦
    mem_splitVirtualChannels.mpr (hT₂E (mem_map_embedVirtualArc.mp ha).2)
  have hdisj : Disjoint (T₁.map (embedVirtualArc 2 0)) (T₂.map (embedVirtualArc 2 1)) :=
    Finset.disjoint_left.mpr fun ⟨_, _, _, _⟩ h₀ h₁ ↦
      absurd ((mem_map_embedVirtualArc.mp h₀).1.symm.trans (mem_map_embedVirtualArc.mp h₁).1)
        (by decide)
  exact ⟨twoTreeRouting h_in h_out (isRootedInArborescence_map_embedVirtualArc hT₁ 2 0)
      (isRootedArborescence_map_embedVirtualArc hT₂ 2 1),
    isDeadlockFree_twoTreeRouting h_in h_out hdisj
      (isRootedInArborescence_map_embedVirtualArc hT₁ 2 0)
      (isRootedArborescence_map_embedVirtualArc hT₂ 2 1)⟩

end TwoTreeSufficiency

/-! ### 3. Single-Attractor Lemma -/

section SingleAttractor

variable {V : Type u} {Q : V → V → Type v}

/-- The complement `E \ E_s` of the attraction subgraph `attractionSubgraph E l` inside `E`,
defined without `DecidableEq` as the set of channels of rank at least `attractionNumber E l` under
`l`. -/
noncomputable def nonAttractionEdges (E : Finset (Σ u v, Q u v)) (l : LinearOrder ↥E) :
    Finset (Σ u v, Q u v) :=
  (E.attach.filter (fun e : ↥E ↦ attractionNumber E l ≤ edgeRank l e)).map
    ⟨Subtype.val, Subtype.val_injective⟩

/-- Definitional unfolding of `nonAttractionEdges`. -/
theorem nonAttractionEdges_def (E : Finset (Σ u v, Q u v)) (l : LinearOrder ↥E) :
    nonAttractionEdges E l =
      (E.attach.filter (fun e : ↥E ↦ attractionNumber E l ≤ edgeRank l e)).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by
  rw [nonAttractionEdges]

/-- Every channel in `nonAttractionEdges E l` belongs to `E`. -/
theorem nonAttractionEdges_subset (E : Finset (Σ u v, Q u v)) (l : LinearOrder ↥E) :
    nonAttractionEdges E l ⊆ E := by
  intro a ha
  rw [nonAttractionEdges_def, Finset.mem_map] at ha
  obtain ⟨e, _, rfl⟩ := ha
  exact e.2

theorem mem_nonAttractionEdges_coe {E : Finset (Σ u v, Q u v)} {l : LinearOrder ↥E} {e : ↥E} :
    e.1 ∈ nonAttractionEdges E l ↔ attractionNumber E l ≤ edgeRank l e := by
  rw [nonAttractionEdges_def, Finset.mem_map]
  constructor
  · rintro ⟨x, hx, hxval⟩
    have hx' : x = e := Subtype.ext hxval
    subst hx'
    exact (Finset.mem_filter.mp hx).2
  · intro hle
    exact ⟨e, Finset.mem_filter.mpr ⟨E.mem_attach e, hle⟩, rfl⟩

/-- A channel belongs to `nonAttractionEdges E l` if and only if it belongs to `E` and not to
`attractionSubgraph E l`. -/
@[simp, grind =]
theorem mem_nonAttractionEdges_iff {E : Finset (Σ u v, Q u v)} {l : LinearOrder ↥E}
    {a : Σ u v, Q u v} :
    a ∈ nonAttractionEdges E l ↔ a ∈ E ∧ a ∉ attractionSubgraph E l := by
  constructor
  · intro ha
    have haE : a ∈ E := nonAttractionEdges_subset E l ha
    have hle : attractionNumber E l ≤ edgeRank l ⟨a, haE⟩ :=
      (mem_nonAttractionEdges_coe (e := ⟨a, haE⟩)).mp ha
    refine ⟨haE, fun ha_att ↦ ?_⟩
    rw [attractionSubgraph_def] at ha_att
    exact Nat.not_lt_of_ge hle ((mem_prefixEdges_coe (e := ⟨a, haE⟩)).mp ha_att)
  · rintro ⟨haE, ha_not⟩
    refine (mem_nonAttractionEdges_coe (e := ⟨a, haE⟩)).mpr ?_
    exact Nat.le_of_not_lt fun hlt ↦ ha_not <| by
      rw [attractionSubgraph_def]
      exact (mem_prefixEdges_coe (e := ⟨a, haE⟩)).mpr hlt

/-- `attractionSubgraph E l` and `nonAttractionEdges E l` are disjoint subsets of `E`. -/
theorem disjoint_attractionSubgraph_nonAttractionEdges (E : Finset (Σ u v, Q u v))
    (l : LinearOrder ↥E) :
    Disjoint (attractionSubgraph E l) (nonAttractionEdges E l) :=
  Finset.disjoint_left.mpr fun _ ha hb ↦ (mem_nonAttractionEdges_iff.mp hb).2 ha

private def liftWalkToSubset {F E : Finset (Σ u v, Q u v)} :
    ∀ {s t : V} (p : ArrowWalk (ArrowSubgraph.restrictHom E) s t),
      (∀ a ∈ p.arrows, (restrictedArcEquivChannel E a).1 ∈ F) →
      ArrowWalk (ArrowSubgraph.restrictHom F) s t
  | s, _, @Quiver.Path.nil _ .(_) _, _ => ArrowWalk.nil s
  | _, _, @Quiver.Path.cons _ .(_) _ x y q e, hp =>
    (liftWalkToSubset q fun a ha ↦
      hp a (by simp [ArrowWalk.arrows_cons, ha])).cons
      ⟨e.1, hp ⟨x, y, e⟩ (by simp [ArrowWalk.arrows_cons])⟩

/-- When `v` is the unique global attractor of `attractionSubgraph E l` under a channel total order
`l` respecting a routing scheme `R`, every vertex `t` is directed-reachable from `v` using only
channels in `nonAttractionEdges E l`. -/
theorem directedReachable_nonAttractionEdges_of_unique_globalAttractor
    {E : Finset (Σ u v, Q u v)} (l : LinearOrder ↥E) {R : Routing E}
    (hl : R.RespectsDependencies l) {v : V}
    (hv : ∀ w : V, IsGlobalAttractor (attractionSubgraph E l) w ↔ w = v) (t : V) :
    DirectedReachable (nonAttractionEdges E l) v t := by
  obtain ⟨R', hsimp, hl'⟩ := R.exists_isSimple_respectsDependencies hl
  let p := R'.route v t
  have hp_path : p.IsPath := Routing.isSimple_iff.mp hsimp v t
  refine directedReachable_iff_nonempty_restrictWalk.mpr ⟨liftWalkToSubset p fun a ha ↦ ?_⟩
  let c : ↥E := restrictedArcEquivChannel E a
  have hc_mem : c ∈ R'.routeChannels v t := by
    rw [Routing.routeChannels_def]
    exact List.mem_map_of_mem ha
  obtain ⟨k, hk, hget_k⟩ := List.mem_iff_getElem.mp hc_mem
  have hpos : 0 < (R'.routeChannels v t).length := Nat.zero_lt_of_lt hk
  have hpos_p : 0 < p.arrows.length := by
    simpa [Routing.routeChannels_def, p] using hpos
  let e₀ : ↥E := (R'.routeChannels v t)[0]'hpos
  have he₀_src : e₀.1.1 = v := R'.routeChannels_head_source hpos
  have he₀_tgt_ne : e₀.1.2.1 ≠ v := by
    have he₀_eq : e₀ = restrictedArcEquivChannel E (p.arrows[0]'hpos_p) := by
      simp [e₀, Routing.routeChannels_def, List.getElem_map, p]
    have htgt_mem : e₀.1.2.1 ∈ p.arrows.map (fun b ↦ b.2.1) := by
      rw [he₀_eq, restrictedArcEquivChannel_apply]
      exact List.mem_map.mpr ⟨p.arrows[0]'hpos_p, List.getElem_mem hpos_p, rfl⟩
    have hnodup : (v :: p.arrows.map (fun b ↦ b.2.1)).Nodup :=
      (congrArg List.Nodup p.vertices_eq_cons_map_target_arrows).mp
        ((ArrowWalk.isPath_def p).mp hp_path)
    intro heq
    rw [heq] at htgt_mem
    exact (List.nodup_cons.mp hnodup).1 htgt_mem
  have he₀_not_att : e₀.1 ∉ attractionSubgraph E l := by
    intro he₀_att
    have hv_ga : IsGlobalAttractor (attractionSubgraph E l) e₀.1.1 :=
      he₀_src.symm ▸ (hv v).mpr rfl
    exact he₀_tgt_ne ((hv e₀.1.2.1).mp (IsGlobalAttractor.of_mem he₀_att hv_ga))
  have he₀_rank : attractionNumber E l ≤ edgeRank l e₀ :=
    (mem_nonAttractionEdges_coe (e := e₀)).mp (mem_nonAttractionEdges_iff.mpr ⟨e₀.2, he₀_not_att⟩)
  refine (mem_nonAttractionEdges_coe (e := c)).mpr ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · simpa [e₀, hget_k] using he₀_rank
  · have hlt : @LT.lt ↥E l.toLT e₀ c := by
      simpa [e₀, hget_k] using R'.lt_routeChannels_of_lt hl' hk_pos hk
    exact he₀_rank.trans (edgeRank_lt_iff.mpr hlt).le

/-- **Single-attractor lemma (pinned root form)**: if `v` is the unique global attractor of
`attractionSubgraph E l` under a channel total order `l` respecting a routing scheme `R`, then `E`
contains an in-arborescence `T_in` and an edge-disjoint arborescence `T_out`, both rooted at `v`.
-/
theorem exists_disjoint_arborescences_of_unique_globalAttractor
    {E : Finset (Σ u v, Q u v)} (l : LinearOrder ↥E) {R : Routing E}
    (hl : R.RespectsDependencies l) {v : V}
    (hv : ∀ w : V, IsGlobalAttractor (attractionSubgraph E l) w ↔ w = v) :
    ∃ T_in T_out : Finset (Σ u v, Q u v),
      T_in ⊆ E ∧ T_out ⊆ E ∧ Disjoint T_in T_out ∧
        IsRootedInArborescence v T_in ∧ IsRootedArborescence v T_out := by
  have hv_in : ∀ u : V, DirectedReachable (attractionSubgraph E l) u v :=
    isGlobalAttractor_iff_forall.mp ((hv v).mpr rfl)
  obtain ⟨T_in, hT_in_sub, hT_in⟩ :=
    exists_subset_isRootedInArborescence_of_forall_directedReachable hv_in
  obtain ⟨T_out, hT_out_sub, hT_out⟩ :=
    exists_subset_isRootedArborescence_of_forall_directedReachable
      (directedReachable_nonAttractionEdges_of_unique_globalAttractor l hl hv)
  exact ⟨T_in, T_out,
    hT_in_sub.trans (attractionSubgraph_subset E l),
    hT_out_sub.trans (nonAttractionEdges_subset E l),
    (disjoint_attractionSubgraph_nonAttractionEdges E l).mono hT_in_sub hT_out_sub,
    hT_in, hT_out⟩

/-- **Single-attractor lemma (at-most-one attractor form)**: in a nonempty strongly connected
network `(V, E)` with a channel total order `l` respecting a routing scheme `R`, if
`attractionSubgraph E l` admits at most one global attractor, then `E` contains edge-disjoint
spanning in- and out-arborescences rooted at a common vertex `v`. -/
theorem exists_disjoint_arborescences_of_subsingleton_globalAttractor [Nonempty V]
    {E : Finset (Σ u v, Q u v)} (hG : IsStronglyConnected E) (l : LinearOrder ↥E)
    {R : Routing E} (hl : R.RespectsDependencies l)
    (hsub : ∀ u w : V,
      IsGlobalAttractor (attractionSubgraph E l) u →
        IsGlobalAttractor (attractionSubgraph E l) w → u = w) :
    ∃ (v : V) (T_in T_out : Finset (Σ u v, Q u v)),
      T_in ⊆ E ∧ T_out ⊆ E ∧ Disjoint T_in T_out ∧
        IsRootedInArborescence v T_in ∧ IsRootedArborescence v T_out := by
  obtain ⟨v, hv₀⟩ := exists_isGlobalAttractor_attractionSubgraph hG l
  have hv : ∀ w : V, IsGlobalAttractor (attractionSubgraph E l) w ↔ w = v :=
    fun w ↦ ⟨fun hw ↦ hsub w v hw hv₀, fun h ↦ h ▸ hv₀⟩
  obtain ⟨T_in, T_out, h⟩ := exists_disjoint_arborescences_of_unique_globalAttractor l hl hv
  exact ⟨v, T_in, T_out, h⟩

end SingleAttractor

/-! ### 4. Multiple-Attractors Lemma -/

section MultipleAttractors

variable {V : Type u} {Q : V → V → Type v}

/-- Modifying a channel total order `l` via `modifyEdgeOrder E l` preserves the property of
respecting the channel dependencies of any routing scheme `R`. -/
theorem respectsDependencies_modifyEdgeOrder {E : Finset (Σ u v, Q u v)} (l : LinearOrder ↥E)
    {R : Routing E} (hl : R.RespectsDependencies l) :
    R.RespectsDependencies (modifyEdgeOrder E l) := by
  rw [R.respectsDependencies_iff] at hl ⊢
  intro a b hab
  exact lt_modifyEdgeOrder_of_lt_of_target_eq_source (hl hab)
    (R.target_eq_source_of_dependencyDigraph_adj hab)

/-- **Multiple-attractors lemma**: in a nonempty strongly connected network `(V, E)` with a channel
total order `l` respecting a routing scheme `R`, if `attractionSubgraph E l` admits two distinct
global attractors, then there exists a modified channel total order `l'` still respecting the
dependencies of `R` whose attraction number is strictly smaller than `attractionNumber E l`. -/
theorem exists_lt_attractionNumber_of_multiple_globalAttractors [Nonempty V]
    {E : Finset (Σ u v, Q u v)} (hG : IsStronglyConnected E) (l : LinearOrder ↥E)
    {R : Routing E} (hl : R.RespectsDependencies l)
    (hmult : ∃ u v : V, u ≠ v ∧
      IsGlobalAttractor (attractionSubgraph E l) u ∧
      IsGlobalAttractor (attractionSubgraph E l) v) :
    ∃ l' : LinearOrder ↥E,
      R.RespectsDependencies l' ∧ attractionNumber E l' < attractionNumber E l :=
  ⟨modifyEdgeOrder E l, respectsDependencies_modifyEdgeOrder l hl,
    attractionNumber_modifyEdgeOrder_lt hG l hmult⟩

end MultipleAttractors

/-! ### 5. Constructive Order Refinement and Main Equivalence Theorem -/

section MainEquivalence

variable {V : Type u} {Q : V → V → Type v}

/-- One step of constructive channel-order refinement: applies `modifyEdgeOrder E l` when
`attractionSubgraph E l` has more than one global attractor, and leaves `l` unchanged otherwise. -/
@[instance_reducible]
noncomputable def stepEdgeOrder (E : Finset (Σ u v, Q u v)) (l : LinearOrder ↥E) :
    LinearOrder ↥E :=
  @ite _
    (∃ u v : V, u ≠ v ∧
      IsGlobalAttractor (attractionSubgraph E l) u ∧
      IsGlobalAttractor (attractionSubgraph E l) v)
    (Classical.propDecidable _) (modifyEdgeOrder E l) l

/-- Definitional unfolding of `stepEdgeOrder`. -/
theorem stepEdgeOrder_def (E : Finset (Σ u v, Q u v)) (l : LinearOrder ↥E) :
    stepEdgeOrder E l =
      @ite _
        (∃ u v : V, u ≠ v ∧
          IsGlobalAttractor (attractionSubgraph E l) u ∧
          IsGlobalAttractor (attractionSubgraph E l) v)
        (Classical.propDecidable _) (modifyEdgeOrder E l) l := by
  rw [stepEdgeOrder]

/-- Constructive iterative channel-order refinement: iterates `stepEdgeOrder E` `E.card` times from
an initial linear order `l` on `↥E`, reaching a dependency-respecting order whose attraction
subgraph has a unique global attractor. -/
@[instance_reducible]
noncomputable def refineEdgeOrder (E : Finset (Σ u v, Q u v)) (l : LinearOrder ↥E) :
    LinearOrder ↥E :=
  (stepEdgeOrder E)^[E.card] l

/-- Definitional unfolding of `refineEdgeOrder`. -/
theorem refineEdgeOrder_def (E : Finset (Σ u v, Q u v)) (l : LinearOrder ↥E) :
    refineEdgeOrder E l = (stepEdgeOrder E)^[E.card] l := by
  rw [refineEdgeOrder]

/-- One step of `stepEdgeOrder E` preserves `R.RespectsDependencies`. -/
theorem respectsDependencies_stepEdgeOrder {E : Finset (Σ u v, Q u v)} (l : LinearOrder ↥E)
    {R : Routing E} (hl : R.RespectsDependencies l) :
    R.RespectsDependencies (stepEdgeOrder E l) := by
  classical
  rw [stepEdgeOrder_def]
  split_ifs
  · exact respectsDependencies_modifyEdgeOrder l hl
  · exact hl

/-- Iterative refinement `refineEdgeOrder E l` preserves `R.RespectsDependencies`. -/
theorem respectsDependencies_refineEdgeOrder {E : Finset (Σ u v, Q u v)} (l : LinearOrder ↥E)
    {R : Routing E} (hl : R.RespectsDependencies l) :
    R.RespectsDependencies (refineEdgeOrder E l) := by
  rw [refineEdgeOrder_def]
  suffices ∀ n : ℕ, R.RespectsDependencies ((stepEdgeOrder E)^[n] l) from this E.card
  intro n
  induction n with
  | zero => exact hl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact respectsDependencies_stepEdgeOrder _ ih

private theorem attractionNumber_iterate_stepEdgeOrder_add_le [Nonempty V]
    {E : Finset (Σ u v, Q u v)} (hG : IsStronglyConnected E) (l : LinearOrder ↥E) :
    ∀ n : ℕ,
      (∃ u v : V, u ≠ v ∧
        IsGlobalAttractor (attractionSubgraph E ((stepEdgeOrder E)^[n] l)) u ∧
        IsGlobalAttractor (attractionSubgraph E ((stepEdgeOrder E)^[n] l)) v) →
      attractionNumber E ((stepEdgeOrder E)^[n] l) + n ≤ attractionNumber E l
  | 0, _ => Nat.add_zero _ ▸ le_rfl
  | n + 1, hsucc => by
    classical
    rw [Function.iterate_succ_apply'] at hsucc ⊢
    let ln := (stepEdgeOrder E)^[n] l
    have hstep_def := stepEdgeOrder_def E ln
    split_ifs at hstep_def with hln
    · have ih : attractionNumber E ln + n ≤ attractionNumber E l :=
        attractionNumber_iterate_stepEdgeOrder_add_le hG l n hln
      have hlt : attractionNumber E (stepEdgeOrder E ln) < attractionNumber E ln := by
        rw [hstep_def]
        exact attractionNumber_modifyEdgeOrder_lt hG ln hln
      change attractionNumber E (stepEdgeOrder E ln) + (n + 1) ≤ attractionNumber E l
      omega
    · exfalso
      exact hln (hstep_def ▸ hsucc)

/-- In any nonempty strongly connected network `(V, E)`, the refined channel total order
`refineEdgeOrder E l` induces an attraction subgraph with a unique global attractor. -/
theorem existsUnique_isGlobalAttractor_refineEdgeOrder [Nonempty V]
    {E : Finset (Σ u v, Q u v)} (hG : IsStronglyConnected E) (l : LinearOrder ↥E) :
    ∃! v : V, IsGlobalAttractor (attractionSubgraph E (refineEdgeOrder E l)) v := by
  obtain ⟨v, hv⟩ := exists_isGlobalAttractor_attractionSubgraph hG (refineEdgeOrder E l)
  refine ⟨v, hv, fun u hu ↦ ?_⟩
  by_contra huv
  have hmult : ∃ x y : V, x ≠ y ∧
      IsGlobalAttractor (attractionSubgraph E (refineEdgeOrder E l)) x ∧
      IsGlobalAttractor (attractionSubgraph E (refineEdgeOrder E l)) y :=
    ⟨u, v, huv, hu, hv⟩
  have hadd_le : attractionNumber E (refineEdgeOrder E l) + E.card ≤ attractionNumber E l := by
    rw [refineEdgeOrder_def] at hmult ⊢
    exact attractionNumber_iterate_stepEdgeOrder_add_le hG l E.card hmult
  have hle_card : attractionNumber E l ≤ E.card := attractionNumber_le_card hG l
  have hlt : attractionNumber E (modifyEdgeOrder E (refineEdgeOrder E l)) <
      attractionNumber E (refineEdgeOrder E l) :=
    attractionNumber_modifyEdgeOrder_lt hG (refineEdgeOrder E l) hmult
  omega

/-- **Necessity of the two-tree condition**: if a nonempty network `(V, E)` admits a deadlock-free
deterministic routing scheme `R`, then `E` contains an in-arborescence `T_in` and an edge-disjoint
arborescence `T_out` rooted at a common vertex `v`. -/
theorem exists_disjoint_arborescences_of_isDeadlockFree [Nonempty V]
    {E : Finset (Σ u v, Q u v)} {R : Routing E} (hR : R.IsDeadlockFree) :
    ∃ (v : V) (T_in T_out : Finset (Σ u v, Q u v)),
      T_in ⊆ E ∧ T_out ⊆ E ∧ Disjoint T_in T_out ∧
        IsRootedInArborescence v T_in ∧ IsRootedArborescence v T_out := by
  obtain ⟨l₀, hl₀⟩ := R.isDeadlockFree_iff_exists_respectsDependencies.mp hR
  let l := refineEdgeOrder E l₀
  have hl : R.RespectsDependencies l := respectsDependencies_refineEdgeOrder l₀ hl₀
  obtain ⟨v, hv_ga, hv_uniq⟩ :=
    existsUnique_isGlobalAttractor_refineEdgeOrder R.isStronglyConnected l₀
  have hv : ∀ w : V, IsGlobalAttractor (attractionSubgraph E l) w ↔ w = v :=
    fun w ↦ ⟨hv_uniq w, fun h ↦ h ▸ hv_ga⟩
  obtain ⟨T_in, T_out, h⟩ := exists_disjoint_arborescences_of_unique_globalAttractor l hl hv
  exact ⟨v, T_in, T_out, h⟩

/-- **Necessary and sufficient two-tree characterization of deadlock-free routing**: a nonempty
network `(V, E)` admits a deadlock-free deterministic routing scheme if and only if `E` contains
two edge-disjoint spanning directed trees rooted at the same vertex `v`, one directed into `v`
(`IsRootedInArborescence v T_in`) and one directed away from `v` (`IsRootedArborescence v T_out`).
-/
theorem exists_isDeadlockFree_routing_iff [Nonempty V] (E : Finset (Σ u v, Q u v)) :
    (∃ R : Routing E, R.IsDeadlockFree) ↔
      ∃ (v : V) (T_in T_out : Finset (Σ u v, Q u v)),
        T_in ⊆ E ∧ T_out ⊆ E ∧ Disjoint T_in T_out ∧
          IsRootedInArborescence v T_in ∧ IsRootedArborescence v T_out := by
  refine ⟨fun ⟨_, hR⟩ ↦ exists_disjoint_arborescences_of_isDeadlockFree hR, ?_⟩
  rintro ⟨v, T_in, T_out, h_in, h_out, hdisj, hT_in, hT_out⟩
  exact ⟨twoTreeRouting h_in h_out hT_in hT_out,
    isDeadlockFree_twoTreeRouting h_in h_out hdisj hT_in hT_out⟩

/-- **Four-way characterization of deadlock-free routability**: on any nonempty network `(V, E)`,
the following are equivalent:
1. `E` admits a deadlock-free deterministic routing scheme;
2. `E` admits a simple deadlock-free deterministic routing scheme;
3. `E` admits a deterministic routing scheme whose channel dependency digraph is acyclic;
4. `E` contains an in-arborescence `T_in` and an edge-disjoint arborescence `T_out` rooted at a
   common vertex `v`. -/
theorem tfae_exists_isDeadlockFree_routing [Nonempty V] (E : Finset (Σ u v, Q u v)) :
    List.TFAE
      [∃ R : Routing E, R.IsDeadlockFree,
        ∃ R : Routing E, R.IsSimple ∧ R.IsDeadlockFree,
        ∃ R : Routing E, R.dependencyDigraph.IsAcyclic,
        ∃ (v : V) (T_in T_out : Finset (Σ u v, Q u v)),
          T_in ⊆ E ∧ T_out ⊆ E ∧ Disjoint T_in T_out ∧
            IsRootedInArborescence v T_in ∧ IsRootedArborescence v T_out] := by
  tfae_have 1 → 2 := fun ⟨R, hR⟩ ↦ R.exists_isSimple_isDeadlockFree_of_isDeadlockFree hR
  tfae_have 2 → 3 := fun ⟨R, _, hR⟩ ↦ ⟨R, R.isDeadlockFree_iff_isAcyclic_dependencyDigraph.mp hR⟩
  tfae_have 3 → 4 := fun ⟨R, hacyc⟩ ↦
    exists_disjoint_arborescences_of_isDeadlockFree
      (R.isDeadlockFree_iff_isAcyclic_dependencyDigraph.mpr hacyc)
  tfae_have 4 → 1 := fun ⟨_, _, _, h_in, h_out, hdisj, hT_in, hT_out⟩ ↦
    ⟨twoTreeRouting h_in h_out hT_in hT_out,
      isDeadlockFree_twoTreeRouting h_in h_out hdisj hT_in hT_out⟩
  tfae_finish

end MainEquivalence

end Papers.arxiv_2503_04583
