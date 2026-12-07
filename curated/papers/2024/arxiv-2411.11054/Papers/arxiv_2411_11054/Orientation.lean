module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Merav Parter, Elad Tzalik, "Connectivity
   Certificate against Bounded-Degree Faults: Simpler, Better and Supporting Vertex Faults",
   arXiv:2411.11054, https://arxiv.org/abs/2411.11054. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Combinatorics.Graph.Delete
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card
public import TauCeti.Combinatorics.Graph.Connectivity.Walk.Basic
public import TauCeti.Combinatorics.Graph.Orientation.Indegree

import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Common
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Multigraph Blocking Sets and Bounded-Outdegree Orientations

Unified divide-and-conquer orientation engine for Mathlib multigraphs `Graph α β` using TauCeti's
`Graph.Orientation` and `Graph.Reachable`. This powers both the simple-graph size bound
(Section 2, Lemma at `main.tex:381-406`) and the multigraph size bound (Section 3,
`main.tex:451-459`) of Parter and Tzalik (`arXiv:2411.11054`).

## Main definitions

* `MultigraphFault`: a mixed fault set `F = (F^V, F^E)` on a multigraph `Graph α β`.
* `deleteMultigraphFault`, `multigraphDamagesEdge`, `multigraphDamagedEdges`,
  `hasBoundedMultigraphFaultDegree`: fault deletion, edge damage, and incident damaged-edge
  faulty degree for multigraphs.
* `MultigraphBlockingSet`, `MultigraphBlockingSet.IsMFD`: connectivity blocking sets and `f`-MFD
  blocking sets on `Graph α β`.

## Main results

* `MultigraphBlockingSet.induce`, `MultigraphBlockingSet.IsMFD.induce`: hereditary property on
  induced subgraphs `G.induce S`.
* `exists_orientation_outdegree_le_simple`: any finite simple `Graph α β` with an `f`-MFD
  blocking set (`f ≥ 1`) admits an orientation with outdegree at most
  `10 * f * log₂((|V(G)| + 2 f) / f)`.
* `exists_orientation_outdegree_le_loopless`: any finite loopless `Graph α β` with an `f`-MFD
  blocking set admits an orientation with outdegree at most `(f + 1) * log₂ |V(G)|`.
-/

public section

namespace Papers.arxiv_2411_11054

open scoped Graph

universe u v

variable {α : Type u} {β : Type v}

/-! ### Multigraph fault sets, deletion, and damaged-edge faulty degree -/

/-- A mixed fault set `F = (F^V, F^E)` for a multigraph `Graph α β`. -/
@[ext]
structure MultigraphFault (α : Type u) (β : Type v) where
  /-- Failing vertices `F^V ⊆ α`. -/
  verts : Set α
  /-- Failing edges `F^E ⊆ β`. -/
  edges : Set β

attribute [nolint defsWithUnderscore] MultigraphFault.verts MultigraphFault.edges

namespace MultigraphFault

/-- Insert a single edge into a multigraph fault set. -/
@[nolint defsWithUnderscore]
def insertEdge (F : MultigraphFault α β) (e : β) : MultigraphFault α β :=
  ⟨F.verts, insert e F.edges⟩

/-- Restrict a multigraph fault set to a vertex subset `S` and edge set `E₀`. -/
@[nolint defsWithUnderscore]
def restrict (F : MultigraphFault α β) (S : Set α) (E₀ : Set β) : MultigraphFault α β :=
  ⟨F.verts ∩ S, F.edges ∩ E₀⟩

@[simp]
theorem insertEdge_verts (F : MultigraphFault α β) (e : β) :
    (F.insertEdge e).verts = F.verts := by rfl

@[simp]
theorem insertEdge_edges (F : MultigraphFault α β) (e : β) :
    (F.insertEdge e).edges = insert e F.edges := by rfl

@[simp]
theorem restrict_verts (F : MultigraphFault α β) (S : Set α) (E₀ : Set β) :
    (F.restrict S E₀).verts = F.verts ∩ S := by rfl

@[simp]
theorem restrict_edges (F : MultigraphFault α β) (S : Set α) (E₀ : Set β) :
    (F.restrict S E₀).edges = F.edges ∩ E₀ := by rfl

end MultigraphFault

/-- The fault-deleted multigraph `G - F = (G.deleteVerts F.verts).deleteEdges F.edges`. -/
@[nolint defsWithUnderscore]
def deleteMultigraphFault (G : Graph α β) (F : MultigraphFault α β) : Graph α β :=
  (G.deleteVerts F.verts).deleteEdges F.edges

theorem vertexSet_deleteMultigraphFault (G : Graph α β) (F : MultigraphFault α β) :
    V(deleteMultigraphFault G F) = V(G) \ F.verts := by
  calc
    V(deleteMultigraphFault G F) = V(G.deleteVerts F.verts) := Graph.vertexSet_deleteEdges _ _
    _ = V(G) \ F.verts := Graph.vertexSet_deleteVerts G F.verts

theorem deleteMultigraphFault_isLink {G : Graph α β} {F : MultigraphFault α β}
    {e : β} {x y : α} :
    (deleteMultigraphFault G F).IsLink e x y ↔
      G.IsLink e x y ∧ x ∉ F.verts ∧ y ∉ F.verts ∧ e ∉ F.edges := by
  simp [deleteMultigraphFault, and_assoc]

theorem deleteMultigraphFault_empty_verts (G : Graph α β) (F : Set β) :
    deleteMultigraphFault G ⟨∅, F⟩ = G.deleteEdges F := by
  simp [deleteMultigraphFault]

theorem deleteMultigraphFault_le (G : Graph α β) (F : MultigraphFault α β) :
    deleteMultigraphFault G F ≤ G :=
  ((G.deleteVerts F.verts).deleteEdges_le).trans (G.deleteVerts_le (X := F.verts))

theorem deleteMultigraphFault_mono_graph {G H : Graph α β} (hHG : H ≤ G)
    (F : MultigraphFault α β) :
    deleteMultigraphFault H F ≤ deleteMultigraphFault G F := by
  refine ⟨?_, ?_⟩
  · rw [vertexSet_deleteMultigraphFault, vertexSet_deleteMultigraphFault]
    exact Set.sdiff_subset_sdiff_left hHG.vertexSet_mono
  · intro e x y hxy
    rw [deleteMultigraphFault_isLink] at hxy ⊢
    exact ⟨hHG.isLink_mono hxy.1, hxy.2⟩

/-- A fault set `F` damages an edge `e` in `G` if `e ∉ E(G - F)` (`main.tex:304-306`). -/
@[nolint defsWithUnderscore]
def multigraphDamagesEdge (G : Graph α β) (F : MultigraphFault α β) (e : β) : Prop :=
  e ∉ E(deleteMultigraphFault G F)

theorem not_multigraphDamagesEdge_iff {G : Graph α β} {F : MultigraphFault α β} {e : β} :
    ¬ multigraphDamagesEdge G F e ↔
      ∃ x y, G.IsLink e x y ∧ x ∉ F.verts ∧ y ∉ F.verts ∧ e ∉ F.edges := by
  simp only [multigraphDamagesEdge, not_not, Graph.edge_mem_iff_exists_isLink,
    deleteMultigraphFault_isLink]

theorem not_multigraphDamagesEdge_of_isLink {G : Graph α β} {F : MultigraphFault α β}
    {e : β} {x y : α} (hxy : G.IsLink e x y) :
    ¬ multigraphDamagesEdge G F e ↔ x ∉ F.verts ∧ y ∉ F.verts ∧ e ∉ F.edges := by
  rw [not_multigraphDamagesEdge_iff]
  constructor
  · rintro ⟨a, b, hab, ha, hb, he⟩
    rcases hxy.eq_and_eq_or_eq_and_eq hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha, hb, he⟩
    · exact ⟨hb, ha, he⟩
  · rintro ⟨hx, hy, he⟩
    exact ⟨x, y, hxy, hx, hy, he⟩

/-- The set of edges incident to `v` in `G` that are damaged by `F`. For simple graphs this is in
bijection with `{u ∈ N_G(v) | u ∈ F^V ∨ {u, v} ∈ F^E}`; for general multigraphs it counts each
incident damaged edge with multiplicity. -/
@[nolint defsWithUnderscore]
def multigraphDamagedEdges (G : Graph α β) (v : α) (F : MultigraphFault α β) : Set β :=
  {e : β | G.Inc e v ∧ multigraphDamagesEdge G F e}

theorem mem_multigraphDamagedEdges_iff {G : Graph α β} {v : α} {F : MultigraphFault α β} {e : β} :
    e ∈ multigraphDamagedEdges G v F ↔ G.Inc e v ∧ multigraphDamagesEdge G F e := by rfl

/-- A multigraph fault set `F` has faulty degree at most `f` in `G` if every surviving vertex
`v ∈ V(G) \ F^V` is incident to at most `f` damaged edges. -/
@[nolint defsWithUnderscore]
def hasBoundedMultigraphFaultDegree (G : Graph α β) (F : MultigraphFault α β) (f : ℕ) : Prop :=
  ∀ v : α, v ∈ V(G) → v ∉ F.verts → (multigraphDamagedEdges G v F).encard ≤ f

theorem hasBoundedMultigraphFaultDegree_iff {G : Graph α β} {F : MultigraphFault α β} {f : ℕ} :
    hasBoundedMultigraphFaultDegree G F f ↔
      ∀ v : α, v ∈ V(G) → v ∉ F.verts → (multigraphDamagedEdges G v F).encard ≤ f := by rfl

theorem hasBoundedMultigraphFaultDegree.anti_graph {G H : Graph α β} {F : MultigraphFault α β}
    {f : ℕ} (hF : hasBoundedMultigraphFaultDegree G F f) (hHG : H ≤ G) :
    hasBoundedMultigraphFaultDegree H F f := by
  intro v hvH hvF
  have hsub : multigraphDamagedEdges H v F ⊆ multigraphDamagedEdges G v F := by
    intro e he
    obtain ⟨⟨u, huv⟩, hdmg⟩ := he
    refine ⟨⟨u, hHG.isLink_mono huv⟩, ?_⟩
    intro hsurv
    apply hdmg
    have h1 := (not_multigraphDamagesEdge_of_isLink (hHG.isLink_mono huv)).mp
      (not_not.mpr hsurv)
    exact not_not.mp ((not_multigraphDamagesEdge_of_isLink huv).mpr h1)
  exact (Set.encard_le_encard hsub).trans (hF v (hHG.vertexSet_mono hvH) hvF)

theorem hasBoundedMultigraphFaultDegree.insertEdge {G : Graph α β} {F : MultigraphFault α β}
    {f : ℕ} (hF : hasBoundedMultigraphFaultDegree G F f) (e₀ : β) :
    hasBoundedMultigraphFaultDegree G (F.insertEdge e₀) (f + 1) := by
  intro v hvG hvF
  have hsub : multigraphDamagedEdges G v (F.insertEdge e₀) ⊆
      insert e₀ (multigraphDamagedEdges G v F) := by
    intro e he
    by_cases hee : e = e₀
    · exact Set.mem_insert_iff.mpr (Or.inl hee)
    · refine Set.mem_insert_iff.mpr (Or.inr ⟨he.1, ?_⟩)
      obtain ⟨u, huv⟩ := he.1
      intro hsurv
      apply he.2
      have h1 := (not_multigraphDamagesEdge_of_isLink huv).mp (not_not.mpr hsurv)
      exact not_not.mp ((not_multigraphDamagesEdge_of_isLink huv).mpr
        ⟨h1.1, h1.2.1, fun hmem ↦ by
          rcases Set.mem_insert_iff.mp hmem with rfl | hmem'
          · exact hee rfl
          · exact h1.2.2 hmem'⟩)
  calc
    (multigraphDamagedEdges G v (F.insertEdge e₀)).encard
      ≤ (insert e₀ (multigraphDamagedEdges G v F)).encard := Set.encard_le_encard hsub
    _ ≤ (multigraphDamagedEdges G v F).encard + 1 := Set.encard_insert_le _ _
    _ ≤ (f : ℕ∞) + 1 := add_le_add_left (hF v hvG hvF) 1
    _ = ((f + 1 : ℕ) : ℕ∞) := by norm_cast

theorem deleteMultigraphFault_induce_restrict (G : Graph α β) (S : Set α)
    (F : MultigraphFault α β) :
    deleteMultigraphFault (G.induce S) (F.restrict S E(G.induce S)) =
      deleteMultigraphFault (G.induce S) F := by
  refine Graph.ext ?_ ?_
  · simp only [vertexSet_deleteMultigraphFault, MultigraphFault.restrict_verts]
    ext x
    simp only [Set.mem_sdiff, Set.mem_inter_iff, not_and]
    exact ⟨fun ⟨hxS, h⟩ ↦ ⟨hxS, fun hxF ↦ h hxF hxS⟩, fun ⟨hxS, hxF⟩ ↦ ⟨hxS, fun h _ ↦ hxF h⟩⟩
  · intro e x y
    simp only [deleteMultigraphFault_isLink, Graph.induce_isLink, MultigraphFault.restrict_verts,
      MultigraphFault.restrict_edges, Set.mem_inter_iff, not_and]
    constructor
    · rintro ⟨⟨hxy, hxS, hyS⟩, hxF, hyF, heF⟩
      refine ⟨⟨hxy, hxS, hyS⟩, fun h ↦ hxF h hxS, fun h ↦ hyF h hyS, fun h ↦ heF h ?_⟩
      exact ⟨x, y, hxy, hxS, hyS⟩
    · rintro ⟨⟨hxy, hxS, hyS⟩, hxF, hyF, heF⟩
      exact ⟨⟨hxy, hxS, hyS⟩, fun h _ ↦ hxF h, fun h _ ↦ hyF h, fun h _ ↦ heF h⟩

/-! ### Reachability transfer under subgraph inclusion -/

private def graph_walk_mono {G H : Graph α β} (hHG : H ≤ G) {x y : α} :
    H.Walk x y → G.Walk x y
  | .nil => .nil
  | .cons e h rest => .cons e (hHG.isLink_mono h) (graph_walk_mono hHG rest)

theorem graph_reachable_mono {G H : Graph α β} (hHG : H ≤ G) {x y : α} (h : H.Reachable x y) :
    G.Reachable x y :=
  Graph.reachable_def.mpr ⟨hHG.vertexSet_mono h.left_mem, h.elim fun p ↦ ⟨graph_walk_mono hHG p⟩⟩

/-! ### Multigraph connectivity blocking sets and hereditary property -/

/-- The prefix subgraph `G_{<i}` of a multigraph `G` retaining the first `i` edges of `edges`. -/
@[nolint defsWithUnderscore]
def multigraphPrefix (G : Graph α β) (edges : List β) (i : ℕ) : Graph α β :=
  G.restrict {e : β | e ∈ edges.take i}

theorem vertexSet_multigraphPrefix (G : Graph α β) (edges : List β) (i : ℕ) :
    V(multigraphPrefix G edges i) = V(G) := by
  simp [multigraphPrefix]

theorem multigraphPrefix_le (G : Graph α β) (edges : List β) (i : ℕ) :
    multigraphPrefix G edges i ≤ G :=
  Graph.restrict_le

theorem multigraphPrefix_isLink {G : Graph α β} {edges : List β} {i : ℕ}
    {e : β} {x y : α} :
    (multigraphPrefix G edges i).IsLink e x y ↔ e ∈ edges.take i ∧ G.IsLink e x y := by
  simp [multigraphPrefix]

/-- A connectivity blocking set for a multigraph `G : Graph α β`. -/
structure MultigraphBlockingSet (G : Graph α β) where
  /-- The ordering `e_1, ..., e_m` of the edge set `E(G)`. -/
  edges : List β
  /-- Each edge appears once in the ordering. -/
  edges_nodup : edges.Nodup
  /-- The list contains precisely `E(G)`. -/
  edges_eq : ∀ e, e ∈ edges ↔ e ∈ E(G)
  /-- The blocking fault set `F_i` associated with `e_i`. -/
  fault : Fin edges.length → MultigraphFault α β
  /-- Condition (1): `F_i` does not damage `e_i`. -/
  not_damages : ∀ i : Fin edges.length, ¬ multigraphDamagesEdge G (fault i) edges[i]
  /-- Condition (2): the endpoints of `e_i` are disconnected in `G_{<i} - F_i`. -/
  disconnected : ∀ (i : Fin edges.length) (x y : α),
    G.IsLink edges[i] x y →
    ¬ (deleteMultigraphFault (multigraphPrefix G edges i.1) (fault i)).Reachable x y

attribute [nolint defsWithUnderscore] MultigraphBlockingSet.edges MultigraphBlockingSet.fault

/-- An `f`-MFD connectivity blocking set on a multigraph `G : Graph α β`. -/
@[nolint defsWithUnderscore]
def MultigraphBlockingSet.IsMFD {G : Graph α β}
    (B : MultigraphBlockingSet G) (f : ℕ) : Prop :=
  ∀ i : Fin B.edges.length, hasBoundedMultigraphFaultDegree G (B.fault i) f

theorem MultigraphBlockingSet.isMFD_iff {G : Graph α β}
    {B : MultigraphBlockingSet G} {f : ℕ} :
    B.IsMFD f ↔ ∀ i : Fin B.edges.length, hasBoundedMultigraphFaultDegree G (B.fault i) f := by rfl

private theorem list_filter_take_index {γ : Type*} (p : γ → Bool) (l : List γ)
    {k : ℕ} (hk : k < (l.filter p).length) :
    ∃ (i : Fin l.length),
      l[i] = (l.filter p)[k] ∧
      ∀ b ∈ (l.filter p).take k, b ∈ l.take i.1 := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a rest ih =>
    cases hpa : p a with
    | false =>
      simp only [List.filter_cons, hpa, Bool.false_eq_true, ↓reduceIte] at hk ⊢
      obtain ⟨i, hi_eq, hi_take⟩ := ih hk
      exact ⟨i.succ, hi_eq, fun b hb ↦ List.mem_cons_of_mem a (hi_take b hb)⟩
    | true =>
      simp only [List.filter_cons, hpa, ↓reduceIte] at hk ⊢
      cases k with
      | zero =>
        refine ⟨⟨0, Nat.zero_lt_succ _⟩, by simp, by simp⟩
      | succ k' =>
        have hk' : k' < (rest.filter p).length := by simpa using hk
        obtain ⟨i, hi_eq, hi_take⟩ := ih hk'
        refine ⟨i.succ, hi_eq, fun b hb ↦ ?_⟩
        simp only [List.take_succ_cons, List.mem_cons] at hb
        rcases hb with rfl | hb'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (hi_take b hb')

/-- Hereditary property of multigraph blocking sets under induced subgraphs `G.induce S`
(`S ⊆ V(G)`). -/
@[nolint defsWithUnderscore]
noncomputable def MultigraphBlockingSet.induce {G : Graph α β}
    (B : MultigraphBlockingSet G) {S : Set α} (hS : S ⊆ V(G)) :
    MultigraphBlockingSet (G.induce S) := by
  classical
  let pred : β → Bool := fun e ↦ decide (e ∈ E(G.induce S))
  let edgesS : List β := B.edges.filter pred
  have hGS : G.induce S ≤ G := Graph.induce_le hS
  have hedgesS_nodup : edgesS.Nodup := B.edges_nodup.filter pred
  have hedgesS_eq : ∀ e, e ∈ edgesS ↔ e ∈ E(G.induce S) := by
    intro e
    simp only [edgesS, List.mem_filter, pred, decide_eq_true_eq]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨(B.edges_eq e).mpr (hGS.edgeSet_mono h), h⟩⟩
  let orig : ∀ k : Fin edgesS.length,
      { i : Fin B.edges.length //
          B.edges[i] = edgesS[k] ∧ ∀ b ∈ edgesS.take k.1, b ∈ B.edges.take i.1 } :=
    fun k ↦
      let h := list_filter_take_index pred B.edges k.2
      ⟨h.choose, h.choose_spec⟩
  refine
    { edges := edgesS
      edges_nodup := hedgesS_nodup
      edges_eq := hedgesS_eq
      fault := fun k ↦ (B.fault (orig k).1).restrict S E(G.induce S)
      not_damages := ?_
      disconnected := ?_ }
  · intro k
    let i := (orig k).1
    have heq : B.edges[i] = edgesS[k] := (orig k).2.1
    have hmemS : edgesS[k] ∈ E(G.induce S) := (hedgesS_eq _).mp (List.getElem_mem k.2)
    obtain ⟨x, y, hxyS⟩ := Graph.exists_isLink_of_mem_edgeSet hmemS
    have hxyG : G.IsLink B.edges[i] x y := heq.symm ▸ hGS.isLink_mono hxyS
    have hnot := (not_multigraphDamagesEdge_of_isLink hxyG).mp (B.not_damages i)
    rw [not_multigraphDamagesEdge_of_isLink hxyS]
    simp only [MultigraphFault.restrict_verts, MultigraphFault.restrict_edges, Set.mem_inter_iff,
      not_and]
    exact ⟨fun h _ ↦ hnot.1 h, fun h _ ↦ hnot.2.1 h, fun h _ ↦ hnot.2.2 (heq.symm ▸ h)⟩
  · intro k x y hxyS hreach
    let i := (orig k).1
    have heq : B.edges[i] = edgesS[k] := (orig k).2.1
    have htake := (orig k).2.2
    have hpref_le : multigraphPrefix (G.induce S) edgesS k.1 ≤
        multigraphPrefix G B.edges i.1 := by
      refine ⟨hGS.vertexSet_mono, fun e a b hab ↦ ?_⟩
      rw [multigraphPrefix_isLink] at hab ⊢
      exact ⟨htake e hab.1, hGS.isLink_mono hab.2⟩
    have hdel_le :
        deleteMultigraphFault (multigraphPrefix (G.induce S) edgesS k.1)
          ((B.fault i).restrict S E(G.induce S)) ≤
        deleteMultigraphFault (multigraphPrefix G B.edges i.1) (B.fault i) := by
      refine ⟨?_, ?_⟩
      · intro v hv
        rw [vertexSet_deleteMultigraphFault] at hv ⊢
        simp only [multigraphPrefix, Graph.vertexSet_restrict, MultigraphFault.restrict_verts,
          Set.mem_sdiff, Set.mem_inter_iff, not_and] at hv ⊢
        exact ⟨hS hv.1, fun h ↦ hv.2 h hv.1⟩
      · intro e a b hab
        rw [deleteMultigraphFault_isLink] at hab ⊢
        simp only [MultigraphFault.restrict_verts, MultigraphFault.restrict_edges,
          Set.mem_inter_iff, not_and] at hab
        have haS : a ∈ S := hab.1.left_mem
        have hbS : b ∈ S := hab.1.right_mem
        have heS : e ∈ E(G.induce S) := (multigraphPrefix_le _ _ _).edgeSet_mono hab.1.edge_mem
        exact ⟨hpref_le.isLink_mono hab.1, fun h ↦ hab.2.1 h haS, fun h ↦ hab.2.2.1 h hbS,
          fun h ↦ hab.2.2.2 h heS⟩
    have hxyG : G.IsLink B.edges[i] x y := heq.symm ▸ hGS.isLink_mono hxyS
    exact B.disconnected i x y hxyG (graph_reachable_mono hdel_le hreach)

/-- Hereditary property for `f`-MFD multigraph blocking sets. -/
theorem MultigraphBlockingSet.IsMFD.induce {G : Graph α β} {B : MultigraphBlockingSet G}
    {f : ℕ} (hB : B.IsMFD f) {S : Set α} (hS : S ⊆ V(G)) :
    (B.induce hS).IsMFD f := by
  classical
  rw [MultigraphBlockingSet.isMFD_iff] at hB ⊢
  intro k
  dsimp only [MultigraphBlockingSet.induce]
  intro v hvS hvF
  let idx := (list_filter_take_index (fun e ↦ decide (e ∈ E(G.induce S))) B.edges k.2).choose
  have hdel := deleteMultigraphFault_induce_restrict G S (B.fault idx)
  have heq : multigraphDamagedEdges (G.induce S) v ((B.fault idx).restrict S E(G.induce S)) =
      multigraphDamagedEdges (G.induce S) v (B.fault idx) := by
    ext e
    simp only [mem_multigraphDamagedEdges_iff, multigraphDamagesEdge, hdel]
  rw [heq]
  have hvF' : v ∉ (B.fault idx).verts := by
    simp only [MultigraphFault.restrict_verts, Set.mem_inter_iff, not_and] at hvF
    exact fun h ↦ hvF h hvS
  exact (hB idx).anti_graph (Graph.induce_le hS) v hvS hvF'

/-! ### Partitioning from the last edge and gluing orientations -/

private theorem exists_cut_partition {G : Graph α β} [Finite V(G)] {f : ℕ}
    (B : MultigraphBlockingSet G) (hB : B.IsMFD f) (hE : E(G).Nonempty) :
    ∃ (L R : Set α),
      L ∪ R = V(G) ∧ Disjoint L R ∧ L.Nonempty ∧ R.Nonempty ∧
      Nat.card L ≤ Nat.card V(G) / 2 ∧
      Nat.card R < Nat.card V(G) ∧
      ∀ v ∈ L, {e : β | ∃ y ∈ R, G.IsLink e v y}.encard ≤ f + 1 := by
  classical
  have hlen_pos : 0 < B.edges.length := by
    obtain ⟨e₀, he₀⟩ := hE
    have hmem : e₀ ∈ B.edges := (B.edges_eq e₀).mpr he₀
    exact List.length_pos_of_mem hmem
  let lastIdx : Fin B.edges.length := ⟨B.edges.length - 1, Nat.sub_lt hlen_pos Nat.one_pos⟩
  let em : β := B.edges[lastIdx]
  let Fm : MultigraphFault α β := B.fault lastIdx
  let FmStar : MultigraphFault α β := Fm.insertEdge em
  have hem_mem : em ∈ E(G) := (B.edges_eq em).mp (List.getElem_mem lastIdx.2)
  obtain ⟨um, vm, humvm⟩ := Graph.exists_isLink_of_mem_edgeSet hem_mem
  have hnotdmg : um ∉ Fm.verts ∧ vm ∉ Fm.verts ∧ em ∉ Fm.edges :=
    (not_multigraphDamagesEdge_of_isLink humvm).mp (B.not_damages lastIdx)
  -- `G - Fm*` equals `G_{<m} - Fm` since `em` is the last edge in `B.edges`.
  have hcut_eq : deleteMultigraphFault G FmStar =
      deleteMultigraphFault (multigraphPrefix G B.edges lastIdx.1) Fm := by
    refine Graph.ext ?_ ?_
    · simp [vertexSet_deleteMultigraphFault, multigraphPrefix, FmStar]
    · intro e x y
      simp only [deleteMultigraphFault_isLink, multigraphPrefix_isLink, FmStar,
        MultigraphFault.insertEdge_verts, MultigraphFault.insertEdge_edges, Set.mem_insert_iff,
        not_or]
      constructor
      · rintro ⟨hxy, hx, hy, hne, hnotFm⟩
        refine ⟨⟨?_, hxy⟩, hx, hy, hnotFm⟩
        have heB : e ∈ B.edges := (B.edges_eq e).mpr hxy.edge_mem
        obtain ⟨j, hjlen, hj_eq⟩ := List.mem_iff_getElem.mp heB
        have hj_lt : j < lastIdx.1 := by
          have hj_ne : j ≠ lastIdx.1 := by
            intro hEq
            exact hne (hj_eq.symm.trans (by simp [em, hEq]))
          have hlast_val : lastIdx.1 = B.edges.length - 1 := rfl
          omega
        rw [List.mem_iff_getElem]
        exact ⟨j, by simp [hj_lt], by simpa using hj_eq⟩
      · rintro ⟨⟨htake, hxy⟩, hx, hy, hnotFm⟩
        refine ⟨hxy, hx, hy, ?_, hnotFm⟩
        intro hEq
        subst hEq
        obtain ⟨j, hj, hj_eq⟩ := List.mem_iff_getElem.mp htake
        rw [List.length_take] at hj
        have hj_lt : j < lastIdx.1 := (Nat.lt_min.mp hj).1
        have hj_len : j < B.edges.length := (Nat.lt_min.mp hj).2
        have hget : B.edges[j]'hj_len = B.edges[lastIdx.1] := by simpa [em] using hj_eq
        exact (Nat.ne_of_lt hj_lt) ((List.Nodup.getElem_inj_iff B.edges_nodup).mp hget)
  let Gcut : Graph α β := deleteMultigraphFault G FmStar
  have hdisc : ¬ Gcut.Reachable um vm := by
    rw [show Gcut = deleteMultigraphFault (multigraphPrefix G B.edges lastIdx.1) Fm from hcut_eq]
    exact B.disconnected lastIdx um vm humvm
  -- Define `A = {x ∈ V(G) \ Fm.verts | Gcut.Reachable um x}` and `Bset = (V(G) \ Fm.verts) \ A`.
  let A : Set α := {x : α | Gcut.Reachable um x}
  let Bset : Set α := (V(G) \ Fm.verts) \ A
  have hA_sub : A ⊆ V(G) \ Fm.verts := by
    intro x hx
    have hxV : x ∈ V(Gcut) := hx.right_mem
    simpa only [Gcut, vertexSet_deleteMultigraphFault, FmStar,
      MultigraphFault.insertEdge_verts] using hxV
  have hB_sub : Bset ⊆ V(G) \ Fm.verts := Set.sdiff_subset
  have hA_ne : A.Nonempty := by
    refine ⟨um, Graph.Reachable.refl ?_⟩
    simp only [Gcut, vertexSet_deleteMultigraphFault, FmStar, MultigraphFault.insertEdge_verts,
      Set.mem_sdiff]
    exact ⟨humvm.left_mem, hnotdmg.1⟩
  have hB_ne : Bset.Nonempty := by
    refine ⟨vm, ⟨humvm.right_mem, hnotdmg.2.1⟩, hdisc⟩
  have hAB_disj : Disjoint A Bset := disjoint_sdiff_self_right
  have hAB_subV : A ∪ Bset ⊆ V(G) := Set.union_subset (hA_sub.trans Set.sdiff_subset)
    (hB_sub.trans Set.sdiff_subset)
  have hFinV : V(G).Finite := Set.finite_coe_iff.mp ‹Finite V(G)›
  have hFinA : A.Finite := hFinV.subset (hA_sub.trans Set.sdiff_subset)
  have hFinB : Bset.Finite := hFinV.subset (hB_sub.trans Set.sdiff_subset)
  have hcard_sum : Nat.card A + Nat.card Bset ≤ Nat.card V(G) := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
      ← Set.ncard_union_eq hAB_disj hFinA hFinB]
    exact Set.ncard_le_ncard hAB_subV hFinV
  -- Choose `L` to be the smaller of `A` and `Bset`, and `R = V(G) \ L`.
  let L : Set α := if Nat.card A ≤ Nat.card Bset then A else Bset
  let R : Set α := V(G) \ L
  have hL_sub_surv : L ⊆ V(G) \ Fm.verts := by
    dsimp only [L]
    split_ifs
    · exact hA_sub
    · exact hB_sub
  have hL_subV : L ⊆ V(G) := hL_sub_surv.trans Set.sdiff_subset
  have hL_ne : L.Nonempty := by
    dsimp only [L]
    split_ifs
    · exact hA_ne
    · exact hB_ne
  have hR_ne : R.Nonempty := by
    dsimp only [R, L]
    split_ifs
    · obtain ⟨b, hb⟩ := hB_ne
      exact ⟨b, hB_sub hb |>.1, fun hbA ↦ hb.2 hbA⟩
    · obtain ⟨a, ha⟩ := hA_ne
      exact ⟨a, hA_sub ha |>.1, fun haB ↦ haB.2 ha⟩
  have hL_half : Nat.card L ≤ Nat.card V(G) / 2 := by
    dsimp only [L]
    split_ifs with hle
    · omega
    · omega
  have hFinL : L.Finite := hFinV.subset hL_subV
  have hFinR : R.Finite := hFinV.subset Set.sdiff_subset
  have hR_lt : Nat.card R < Nat.card V(G) := by
    have hLR_union : L ∪ R = V(G) := Set.union_sdiff_cancel hL_subV
    have hLR_disj : Disjoint L R := disjoint_sdiff_self_right
    have hL_pos : 0 < Nat.card L := by
      rw [Nat.card_coe_set_eq]
      exact (Set.ncard_pos hFinL).mpr hL_ne
    have hsum : Nat.card L + Nat.card R = Nat.card V(G) := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, Nat.card_coe_set_eq,
        ← Set.ncard_union_eq hLR_disj hFinL hFinR, hLR_union]
    omega
  refine ⟨L, R, Set.union_sdiff_cancel hL_subV, disjoint_sdiff_self_right, hL_ne, hR_ne,
    hL_half, hR_lt, ?_⟩
  -- Bound crossing edges from any `v ∈ L` to `R` by `f + 1`.
  intro v hvL
  have hv_surv : v ∈ V(G) ∧ v ∉ Fm.verts := hL_sub_surv hvL
  have hFstar_deg : hasBoundedMultigraphFaultDegree G FmStar (f + 1) :=
    (hB lastIdx).insertEdge em
  have hsub_dmg : {e : β | ∃ y ∈ R, G.IsLink e v y} ⊆ multigraphDamagedEdges G v FmStar := by
    rintro e ⟨y, hyR, hvy⟩
    refine ⟨hvy.inc_left, ?_⟩
    intro hsurv
    have hlink_cut : Gcut.IsLink e v y := by
      have h1 := (not_multigraphDamagesEdge_of_isLink hvy).mp (not_not.mpr hsurv)
      exact deleteMultigraphFault_isLink.mpr ⟨hvy, h1⟩
    have hreach_vy : Gcut.Reachable v y := hlink_cut.reachable
    -- In `Gcut`, `A` is closed under reachability, contradicting `v ∈ L`, `y ∈ R`.
    have hy_notL : y ∉ L := hyR.2
    dsimp only [L] at hvL hy_notL
    split_ifs at hvL hy_notL with hle
    · exact hy_notL (hvL.trans hreach_vy)
    · have hy_surv : y ∈ V(G) \ Fm.verts := by
        simpa only [Gcut, vertexSet_deleteMultigraphFault, FmStar,
          MultigraphFault.insertEdge_verts] using hlink_cut.right_mem
      have hyA : y ∈ A := by
        by_contra hy_notA
        exact hy_notL ⟨hy_surv, hy_notA⟩
      exact hvL.2 (hyA.trans hreach_vy.symm)
  calc
    {e : β | ∃ y ∈ R, G.IsLink e v y}.encard
      ≤ (multigraphDamagedEdges G v FmStar).encard := Set.encard_le_encard hsub_dmg
    _ ≤ ((f + 1 : ℕ) : ℕ∞) := hFstar_deg v hv_surv.1 hv_surv.2

private theorem glue_orientations {G : Graph α β} [Fintype E(G)]
    {L R : Set α} (hLR : L ∪ R = V(G)) (hdisj : Disjoint L R)
    [Fintype E(G.induce L)] [Fintype E(G.induce R)]
    (oL : Graph.Orientation (G.induce L)) (oR : Graph.Orientation (G.induce R)) :
    ∃ o : Graph.Orientation G,
      (∀ (v : V(G)) (hvR : v.1 ∈ R), o.outdegree v = oR.outdegree ⟨v.1, hvR⟩) ∧
      (∀ (v : V(G)) (hvL : v.1 ∈ L),
        (o.outdegree v : ℕ∞) ≤ (oL.outdegree ⟨v.1, hvL⟩ : ℕ∞) +
          {e : β | ∃ y ∈ R, G.IsLink e v.1 y}.encard) := by
  classical
  have hL_sub : L ⊆ V(G) := hLR ▸ Set.subset_union_left
  have hR_sub : R ⊆ V(G) := hLR ▸ Set.subset_union_right
  have hLR_not : ∀ x ∈ L, x ∉ R := fun x hxL hxR ↦ Set.disjoint_left.mp hdisj hxL hxR
  have hRL_not : ∀ x ∈ R, x ∉ L := fun x hxR hxL ↦ Set.disjoint_right.mp hdisj hxR hxL
  -- Every edge of `G` is in `G.induce L`, in `G.induce R`, or crosses between `L` and `R`.
  have hcross_exists : ∀ e : E(G), e.1 ∉ E(G.induce L) → e.1 ∉ E(G.induce R) →
      ∃ x y, G.IsLink e.1 x y ∧ x ∈ L ∧ y ∈ R := by
    intro e hnL hnR
    obtain ⟨a, b, hab⟩ := Graph.exists_isLink_of_mem_edgeSet e.2
    have haV : a ∈ L ∪ R := hLR.symm ▸ hab.left_mem
    have hbV : b ∈ L ∪ R := hLR.symm ▸ hab.right_mem
    rcases haV with haL | haR <;> rcases hbV with hbL | hbR
    · exact False.elim (hnL ⟨a, b, hab, haL, hbL⟩)
    · exact ⟨a, b, hab, haL, hbR⟩
    · exact ⟨b, a, hab.symm, hbL, haR⟩
    · exact False.elim (hnR ⟨a, b, hab, haR, hbR⟩)
  let tailFun : E(G) → V(G) := fun e ↦
    if hL : e.1 ∈ E(G.induce L) then
      ⟨(oL.tail ⟨e.1, hL⟩).1, hL_sub (oL.tail ⟨e.1, hL⟩).2⟩
    else if hR : e.1 ∈ E(G.induce R) then
      ⟨(oR.tail ⟨e.1, hR⟩).1, hR_sub (oR.tail ⟨e.1, hR⟩).2⟩
    else
      let h := hcross_exists e hL hR
      ⟨h.choose, hL_sub h.choose_spec.choose_spec.2.1⟩
  let headFun : E(G) → V(G) := fun e ↦
    if hL : e.1 ∈ E(G.induce L) then
      ⟨(oL.head ⟨e.1, hL⟩).1, hL_sub (oL.head ⟨e.1, hL⟩).2⟩
    else if hR : e.1 ∈ E(G.induce R) then
      ⟨(oR.head ⟨e.1, hR⟩).1, hR_sub (oR.head ⟨e.1, hR⟩).2⟩
    else
      let h := hcross_exists e hL hR
      ⟨h.choose_spec.choose, hR_sub h.choose_spec.choose_spec.2.2⟩
  let o : Graph.Orientation G :=
    { tail := tailFun
      head := headFun
      isLink := fun e ↦ by
        dsimp only [tailFun, headFun]
        split_ifs with hL hR
        · exact (Graph.induce_le hL_sub).isLink_mono (oL.isLink ⟨e.1, hL⟩)
        · exact (Graph.induce_le hR_sub).isLink_mono (oR.isLink ⟨e.1, hR⟩)
        · exact (hcross_exists e hL hR).choose_spec.choose_spec.1 }
  refine ⟨o, ?_, ?_⟩
  · -- Outdegree on `R`: equals `oR.outdegree`.
    intro v hvR
    rw [Graph.Orientation.outdegree_def, Graph.Orientation.outdegree_def]
    refine Finset.card_bij (fun e he ↦ ⟨e.1, ?_⟩) ?_ ?_ ?_
    · have htail : o.tail e = v := (Finset.mem_filter.mp he).2
      by_contra hnR
      dsimp only [o, tailFun] at htail
      simp only [hnR, ↓reduceDIte] at htail
      split_ifs at htail with hL
      · have hvL : v.1 ∈ L := by
          have h1 := congrArg (Subtype.val : V(G) → α) htail
          exact h1 ▸ (oL.tail ⟨e.1, hL⟩).2
        exact hLR_not v.1 hvL hvR
      · have hvL : v.1 ∈ L := by
          have h1 := congrArg (Subtype.val : V(G) → α) htail
          exact h1 ▸ (hcross_exists e hL hnR).choose_spec.choose_spec.2.1
        exact hLR_not v.1 hvL hvR
    · intro e he
      have htail : o.tail e = v := (Finset.mem_filter.mp he).2
      have hR : e.1 ∈ E(G.induce R) := by
        by_contra hnR
        dsimp only [o, tailFun] at htail
        simp only [hnR, ↓reduceDIte] at htail
        split_ifs at htail with hL
        · exact hLR_not v.1
            (congrArg (Subtype.val : V(G) → α) htail ▸ (oL.tail ⟨e.1, hL⟩).2) hvR
        · exact hLR_not v.1
            (congrArg (Subtype.val : V(G) → α) htail ▸
              (hcross_exists e hL hnR).choose_spec.choose_spec.2.1) hvR
      have hnL : e.1 ∉ E(G.induce L) := by
        intro hL
        obtain ⟨x, y, hxyL, hxL, _⟩ := hL
        obtain ⟨a, b, hab, haR, hbR⟩ := hR
        rcases hxyL.eq_and_eq_or_eq_and_eq hab with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hLR_not _ hxL haR
        · exact hLR_not _ hxL hbR
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply Subtype.ext
      dsimp only [o, tailFun] at htail
      simp only [hnL, ↓reduceDIte, hR] at htail
      exact congrArg (Subtype.val : V(G) → α) htail
    · intro e₁ _ e₂ _ hEq
      exact Subtype.ext (congrArg (Subtype.val : E(G.induce R) → β) hEq)
    · intro eR heR
      have htailR : oR.tail eR = ⟨v.1, hvR⟩ := (Finset.mem_filter.mp heR).2
      have heG : eR.1 ∈ E(G) := (Graph.induce_le hR_sub).edgeSet_mono eR.2
      have hnL : eR.1 ∉ E(G.induce L) := by
        intro hL
        obtain ⟨x, y, hxy, hxL, _⟩ := hL
        obtain ⟨a, b, hab, haR, hbR⟩ := eR.2
        rcases hxy.eq_and_eq_or_eq_and_eq hab with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hLR_not _ hxL haR
        · exact hLR_not _ hxL hbR
      refine ⟨⟨eR.1, heG⟩, ?_, Subtype.ext rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      apply Subtype.ext
      dsimp only [o, tailFun]
      simp only [hnL, ↓reduceDIte, eR.2]
      exact congrArg Subtype.val htailR
  · -- Outdegree on `L`: at most `oL.outdegree + #{crossing edges from v to R}`.
    intro v hvL
    rw [Graph.Orientation.outdegree_def, Graph.Orientation.outdegree_def]
    let S_all : Finset E(G) := Finset.univ.filter (fun e ↦ o.tail e = v)
    let S_in : Finset E(G) := S_all.filter (fun e ↦ e.1 ∈ E(G.induce L))
    let S_out : Finset E(G) := S_all.filter (fun e ↦ e.1 ∉ E(G.induce L))
    have hsplit : S_all.card = S_in.card + S_out.card := by
      have hdisj_in : Disjoint S_in S_out := by
        rw [Finset.disjoint_left]
        intro e he1 he2
        exact (Finset.mem_filter.mp he2).2 (Finset.mem_filter.mp he1).2
      have hunion : S_in ∪ S_out = S_all := by
        ext e
        simp only [S_in, S_out, Finset.mem_union, Finset.mem_filter]
        tauto
      rw [← hunion, Finset.card_union_of_disjoint hdisj_in]
    have hcard_in : (S_in.card : ℕ∞) ≤
        ((Finset.univ.filter (fun e ↦ oL.tail e = ⟨v.1, hvL⟩)).card : ℕ∞) := by
      let TL : Finset E(G.induce L) := Finset.univ.filter (fun e ↦ oL.tail e = ⟨v.1, hvL⟩)
      have hsub_img : Subtype.val '' (S_in : Set E(G)) ⊆
          Subtype.val '' (TL : Set E(G.induce L)) := by
        rintro _ ⟨e, he, rfl⟩
        obtain ⟨heS, hL⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he)
        have htail : o.tail e = v := (Finset.mem_filter.mp heS).2
        refine ⟨⟨e.1, hL⟩, ?_, rfl⟩
        rw [Finset.mem_coe]
        simp only [TL, Finset.mem_filter, Finset.mem_univ, true_and]
        apply Subtype.ext
        dsimp only [o, tailFun] at htail
        simp only [hL, ↓reduceDIte] at htail
        exact congrArg (Subtype.val : V(G) → α) htail
      calc
        (S_in.card : ℕ∞) = (S_in : Set E(G)).encard := (Set.encard_coe_eq_coe_finsetCard _).symm
        _ = (Subtype.val '' (S_in : Set E(G))).encard :=
          (Subtype.val_injective.encard_image _).symm
        _ ≤ (Subtype.val '' (TL : Set E(G.induce L))).encard := Set.encard_le_encard hsub_img
        _ = (TL : Set E(G.induce L)).encard := Subtype.val_injective.encard_image _
        _ = (TL.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    have hcard_out : (S_out.card : ℕ∞) ≤ {e : β | ∃ y ∈ R, G.IsLink e v.1 y}.encard := by
      have hsub : Subtype.val '' (S_out : Set E(G)) ⊆ {e : β | ∃ y ∈ R, G.IsLink e v.1 y} := by
        rintro _ ⟨e, he, rfl⟩
        obtain ⟨heS, hnL⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp he)
        have htail : o.tail e = v := (Finset.mem_filter.mp heS).2
        have hnR : e.1 ∉ E(G.induce R) := by
          intro hR
          dsimp only [o, tailFun] at htail
          simp only [hnL, ↓reduceDIte, hR] at htail
          exact hRL_not v.1 (congrArg Subtype.val htail ▸ (oR.tail ⟨e.1, hR⟩).2) hvL
        have hlink : G.IsLink e.1 (o.tail e).1 (o.head e).1 := o.isLink e
        rw [htail] at hlink
        have hheadR : (o.head e).1 ∈ R := by
          dsimp only [o, headFun]
          simp only [hnL, ↓reduceDIte, hnR]
          exact (hcross_exists e hnL hnR).choose_spec.choose_spec.2.2
        exact ⟨(o.head e).1, hheadR, hlink⟩
      calc
        (S_out.card : ℕ∞) = (S_out : Set E(G)).encard := (Set.encard_coe_eq_coe_finsetCard _).symm
        _ = (Subtype.val '' (S_out : Set E(G))).encard :=
          (Subtype.val_injective.encard_image _).symm
        _ ≤ {e : β | ∃ y ∈ R, G.IsLink e v.1 y}.encard := Set.encard_le_encard hsub
    calc
      (S_all.card : ℕ∞) = (S_in.card : ℕ∞) + (S_out.card : ℕ∞) := by
        rw [hsplit, Nat.cast_add]
      _ ≤ ((Finset.univ.filter (fun e ↦ oL.tail e = ⟨v.1, hvL⟩)).card : ℕ∞) +
            {e : β | ∃ y ∈ R, G.IsLink e v.1 y}.encard :=
        add_le_add hcard_in hcard_out

/-! ### Unified recursive orientation bound -/

private theorem exists_orientation_outdegree_le_general
    {P : Graph α β → Prop}
    (hP_induce : ∀ {G : Graph α β} {S : Set α}, P G → S ⊆ V(G) → P (G.induce S))
    {f n₀ : ℕ} {Φ : ℕ → ℝ}
    (hΦ_mono : ∀ {a b : ℕ}, 1 ≤ a → a ≤ b → Φ a ≤ Φ b)
    (hΦ_base : ∀ (G : Graph α β) [Finite V(G)] [Fintype E(G)],
      P G → Nat.card V(G) ≤ n₀ →
      ∃ o : Graph.Orientation G, ∀ v : V(G), (o.outdegree v : ℝ) ≤ Φ (Nat.card V(G)))
    (hΦ_step : ∀ n : ℕ, n₀ < n → Φ (n / 2) + (f + 1 : ℝ) ≤ Φ n)
    (hΦ_nonneg : ∀ n : ℕ, 1 ≤ n → 0 ≤ Φ n)
    (G : Graph α β) [Finite V(G)] [Fintype E(G)]
    (hPG : P G) (B : MultigraphBlockingSet G) (hB : B.IsMFD f) :
    ∃ o : Graph.Orientation G, ∀ v : V(G), (o.outdegree v : ℝ) ≤ Φ (Nat.card V(G)) := by
  classical
  have hmain : ∀ n : ℕ, ∀ (H : Graph α β) [Finite V(H)] [Fintype E(H)],
      Nat.card V(H) = n → P H → ∀ BH : MultigraphBlockingSet H, BH.IsMFD f →
      ∃ o : Graph.Orientation H, ∀ v : V(H), (o.outdegree v : ℝ) ≤ Φ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro H _ _ hcard hPH BH hBH
      by_cases hbase : n ≤ n₀
      · simpa only [hcard] using hΦ_base H hPH (hcard.symm ▸ hbase)
      · have hn_gt : n₀ < n := Nat.lt_of_not_ge hbase
        by_cases hE : E(H).Nonempty
        · obtain ⟨L, R, hLR, hdisj, hL_ne, hR_ne, hL_half, hR_lt, hcross⟩ :=
            exists_cut_partition BH hBH hE
          have hL_sub : L ⊆ V(H) := hLR ▸ Set.subset_union_left
          have hR_sub : R ⊆ V(H) := hLR ▸ Set.subset_union_right
          have hFinV : V(H).Finite := Set.finite_coe_iff.mp ‹Finite V(H)›
          have hFinL : L.Finite := hFinV.subset hL_sub
          have hFinR : R.Finite := hFinV.subset hR_sub
          have hFinEL : E(H.induce L).Finite :=
            (Set.toFinite E(H)).subset (Graph.induce_le hL_sub).edgeSet_mono
          have hFinER : E(H.induce R).Finite :=
            (Set.toFinite E(H)).subset (Graph.induce_le hR_sub).edgeSet_mono
          have _ : Finite V(H.induce L) := hFinL.to_subtype
          have _ : Finite V(H.induce R) := hFinR.to_subtype
          let _ : Fintype E(H.induce L) := hFinEL.fintype
          let _ : Fintype E(H.induce R) := hFinER.fintype
          have hL_lt_n : Nat.card V(H.induce L) < n := by
            have h1 : Nat.card L ≤ n / 2 := hcard ▸ hL_half
            have h2 : n / 2 < n := Nat.div_lt_self (by omega) (by omega)
            exact lt_of_le_of_lt h1 h2
          have hR_lt_n : Nat.card V(H.induce R) < n := hcard ▸ hR_lt
          obtain ⟨oL, hoL⟩ := ih (Nat.card V(H.induce L)) hL_lt_n (H.induce L) rfl
            (hP_induce hPH hL_sub) (BH.induce hL_sub) (hBH.induce hL_sub)
          obtain ⟨oR, hoR⟩ := ih (Nat.card V(H.induce R)) hR_lt_n (H.induce R) rfl
            (hP_induce hPH hR_sub) (BH.induce hR_sub) (hBH.induce hR_sub)
          obtain ⟨o, ho_R, ho_L⟩ := glue_orientations hLR hdisj oL oR
          refine ⟨o, fun v ↦ ?_⟩
          have hvLR : v.1 ∈ L ∪ R := hLR.symm ▸ v.2
          rcases hvLR with hvL | hvR
          · have hL_pos : 1 ≤ Nat.card V(H.induce L) := by
              rw [Graph.vertexSet_induce, Nat.card_coe_set_eq]
              exact Nat.succ_le_of_lt ((Set.ncard_pos hFinL).mpr hL_ne)
            have hL_le_half : Nat.card V(H.induce L) ≤ n / 2 := hcard ▸ hL_half
            have hout_enat : (o.outdegree v : ℕ∞) ≤
                ((oL.outdegree ⟨v.1, hvL⟩ + (f + 1) : ℕ) : ℕ∞) := by
              calc
                (o.outdegree v : ℕ∞)
                  ≤ (oL.outdegree ⟨v.1, hvL⟩ : ℕ∞) +
                      {e : β | ∃ y ∈ R, H.IsLink e v.1 y}.encard := ho_L v hvL
                _ ≤ (oL.outdegree ⟨v.1, hvL⟩ : ℕ∞) + ((f + 1 : ℕ) : ℕ∞) :=
                  add_le_add_right (hcross v.1 hvL) _
                _ = ((oL.outdegree ⟨v.1, hvL⟩ + (f + 1) : ℕ) : ℕ∞) := by norm_cast
            have hout_nat : o.outdegree v ≤ oL.outdegree ⟨v.1, hvL⟩ + (f + 1) :=
              Nat.cast_le.mp hout_enat
            calc
              (o.outdegree v : ℝ)
                ≤ (oL.outdegree ⟨v.1, hvL⟩ : ℝ) + (f + 1 : ℝ) := by exact_mod_cast hout_nat
              _ ≤ Φ (Nat.card V(H.induce L)) + (f + 1 : ℝ) := by linarith [hoL ⟨v.1, hvL⟩]
              _ ≤ Φ (n / 2) + (f + 1 : ℝ) := by linarith [hΦ_mono hL_pos hL_le_half]
              _ ≤ Φ n := hΦ_step n hn_gt
          · have hR_pos : 1 ≤ Nat.card V(H.induce R) := by
              rw [Graph.vertexSet_induce, Nat.card_coe_set_eq]
              exact Nat.succ_le_of_lt ((Set.ncard_pos hFinR).mpr hR_ne)
            rw [ho_R v hvR]
            exact (hoR ⟨v.1, hvR⟩).trans (hΦ_mono hR_pos (Nat.le_of_lt hR_lt_n))
        · have hE_empty : E(H) = ∅ := Set.not_nonempty_iff_eq_empty.mp hE
          let o : Graph.Orientation H := Graph.Orientation.ofEdgeEnds H
          refine ⟨o, fun v ↦ ?_⟩
          have hout0 : o.outdegree v = 0 := by
            rw [Graph.Orientation.outdegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
            intro e _
            exact False.elim (by simpa [hE_empty] using e.2)
          rw [hout0, Nat.cast_zero]
          exact hΦ_nonneg n (by omega)
  exact hmain (Nat.card V(G)) G rfl hPG B hB

/-! ### Simple-graph orientation theorem (Lemma 2.7 core, `main.tex:387-405`) -/

private theorem outdegree_le_card_of_simple {G : Graph α β} [G.Simple]
    [Finite V(G)] [Fintype E(G)] (o : Graph.Orientation G) (v : V(G)) :
    o.outdegree v ≤ Nat.card V(G) := by
  classical
  let _ : Fintype V(G) := Fintype.ofFinite V(G)
  rw [Graph.Orientation.outdegree_def, Nat.card_eq_fintype_card]
  have hinj : Set.InjOn (fun e : E(G) ↦ o.head e)
      (Finset.univ.filter (fun e : E(G) ↦ o.tail e = v) : Set E(G)) := by
    intro e₁ he₁ e₂ he₂ hhead
    have ht₁ : o.tail e₁ = v := (Finset.mem_filter.mp (Finset.mem_coe.mp he₁)).2
    have ht₂ : o.tail e₂ = v := (Finset.mem_filter.mp (Finset.mem_coe.mp he₂)).2
    have hlink₁ : G.IsLink e₁.1 v.1 (o.head e₁).1 := ht₁ ▸ o.isLink e₁
    have hlink₂ : G.IsLink e₂.1 v.1 (o.head e₂).1 := ht₂ ▸ o.isLink e₂
    dsimp only at hhead
    rw [← hhead] at hlink₂
    exact Subtype.ext (hlink₁.eq hlink₂)
  calc
    (Finset.univ.filter (fun e : E(G) ↦ o.tail e = v)).card
      ≤ (Finset.univ : Finset V(G)).card :=
        Finset.card_le_card_of_injOn (fun e ↦ o.head e) (fun _ _ ↦ Finset.mem_univ _) hinj
    _ = Fintype.card V(G) := Finset.card_univ

private theorem one_fifth_le_logb_two_six_fifths :
    (1 / 5 : ℝ) ≤ Real.logb 2 (6 / 5 : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, le_div_iff₀ hlog2_pos]
  have h5 : (2 : ℝ) ≤ (6 / 5 : ℝ) ^ (5 : ℕ) := by norm_num
  have hlog := Real.log_le_log (by norm_num) h5
  rw [Real.log_pow] at hlog
  push_cast at hlog
  linarith

/-- Core orientation theorem of Lemma 2.7 (`main.tex:387-405`): any finite simple graph `G` with an
`f`-MFD blocking set (`f ≥ 1`) admits an orientation with outdegree at most
`10 * f * log₂((|V(G)| + 2 f) / f)` at every vertex. -/
theorem exists_orientation_outdegree_le_simple (G : Graph α β) [G.Simple]
    [Finite V(G)] [Fintype E(G)] {f : ℕ} (hf : 1 ≤ f)
    (B : MultigraphBlockingSet G) (hB : B.IsMFD f) :
    ∃ o : Graph.Orientation G,
      ∀ v : V(G), (o.outdegree v : ℝ) ≤
        10 * (f : ℝ) * Real.logb 2 (((Nat.card V(G) : ℝ) + 2 * f) / f) := by
  have hf_pos : (0 : ℝ) < f := Nat.cast_pos.mpr (by omega)
  let Φ : ℕ → ℝ := fun n ↦ 10 * (f : ℝ) * Real.logb 2 (((n : ℝ) + 2 * f) / f)
  refine exists_orientation_outdegree_le_general (P := Graph.Simple)
    (fun hS hsub ↦ hS.anti (Graph.induce_le hsub)) (f := f) (n₀ := 10 * f) (Φ := Φ)
    ?_ ?_ ?_ ?_ G ‹G.Simple› B hB
  · intro a b _ hab
    dsimp only [Φ]
    have hle : ((a : ℝ) + 2 * f) / f ≤ ((b : ℝ) + 2 * f) / f := by
      gcongr
    have hpos : 0 < ((a : ℝ) + 2 * f) / f := by positivity
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) hpos hle
    nlinarith
  · intro H _ _ hH hcard
    have _ : H.Simple := hH
    refine ⟨Graph.Orientation.ofEdgeEnds H, fun v ↦ ?_⟩
    have hout : ((Graph.Orientation.ofEdgeEnds H).outdegree v : ℝ) ≤ Nat.card V(H) :=
      Nat.cast_le.mpr (outdegree_le_card_of_simple _ v)
    have hcardR : (Nat.card V(H) : ℝ) ≤ 10 * (f : ℝ) := by exact_mod_cast hcard
    have hge2 : (2 : ℝ) ≤ ((Nat.card V(H) : ℝ) + 2 * f) / f := by
      rw [le_div_iff₀ hf_pos]
      have h0 : (0 : ℝ) ≤ Nat.card V(H) := Nat.cast_nonneg _
      linarith
    have hlog1 : (1 : ℝ) ≤ Real.logb 2 (((Nat.card V(H) : ℝ) + 2 * f) / f) := by
      calc
        (1 : ℝ) = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
        _ ≤ Real.logb 2 (((Nat.card V(H) : ℝ) + 2 * f) / f) :=
          Real.logb_le_logb_of_le (by norm_num) (by norm_num) hge2
    dsimp only [Φ]
    nlinarith
  · intro n hn
    dsimp only [Φ]
    have hnR : 10 * (f : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hhalf : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have h2 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
      have h2R : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
      linarith
    have hf1 : (f : ℝ) + 1 ≤ 2 * (f : ℝ) := by
      have : (1 : ℝ) ≤ f := by exact_mod_cast hf
      linarith
    have hpos1 : 0 < (((n / 2 : ℕ) : ℝ) + 2 * f) / f := by positivity
    have hpos2 : 0 < ((n : ℝ) / 2 + 2 * f) / f := by positivity
    have hlog_half : Real.logb 2 ((((n / 2 : ℕ) : ℝ) + 2 * f) / f) ≤
        Real.logb 2 (((n : ℝ) / 2 + 2 * f) / f) := by
      apply Real.logb_le_logb_of_le (by norm_num) hpos1
      gcongr
    have hlog_add :
        Real.logb 2 (((n : ℝ) / 2 + 2 * f) / f) + 1 / 5 ≤
          Real.logb 2 (((n : ℝ) + 2 * f) / f) := by
      calc
        Real.logb 2 (((n : ℝ) / 2 + 2 * f) / f) + 1 / 5
          ≤ Real.logb 2 (((n : ℝ) / 2 + 2 * f) / f) + Real.logb 2 (6 / 5 : ℝ) := by
            linarith [one_fifth_le_logb_two_six_fifths]
        _ = Real.logb 2 ((((n : ℝ) / 2 + 2 * f) / f) * (6 / 5 : ℝ)) :=
            (Real.logb_mul (ne_of_gt hpos2) (by norm_num)).symm
        _ ≤ Real.logb 2 (((n : ℝ) + 2 * f) / f) := by
            apply Real.logb_le_logb_of_le (by norm_num) (by positivity)
            rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hf_pos]
            linarith
    nlinarith
  · intro n _
    dsimp only [Φ]
    have hge1 : (1 : ℝ) ≤ ((n : ℝ) + 2 * f) / f := by
      rw [le_div_iff₀ hf_pos]
      have h0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      linarith
    have hlog0 : 0 ≤ Real.logb 2 (((n : ℝ) + 2 * f) / f) :=
      Real.logb_nonneg (by norm_num) hge1
    positivity

/-! ### Loopless multigraph orientation theorem (Section 3, `main.tex:453`) -/

/-- Orientation theorem for loopless multigraphs: any finite loopless multigraph `G` with an
`f`-MFD blocking set admits an orientation with outdegree at most `(f + 1) * log₂ |V(G)|` at
every vertex. -/
theorem exists_orientation_outdegree_le_loopless (G : Graph α β) [G.Loopless]
    [Finite V(G)] [Fintype E(G)] {f : ℕ}
    (B : MultigraphBlockingSet G) (hB : B.IsMFD f) :
    ∃ o : Graph.Orientation G,
      ∀ v : V(G), (o.outdegree v : ℝ) ≤ (f + 1 : ℝ) * Real.logb 2 (Nat.card V(G) : ℝ) := by
  let Φ : ℕ → ℝ := fun n ↦ (f + 1 : ℝ) * Real.logb 2 (n : ℝ)
  refine exists_orientation_outdegree_le_general (P := Graph.Loopless)
    (fun hL hsub ↦ hL.anti (Graph.induce_le hsub)) (f := f) (n₀ := 1) (Φ := Φ)
    ?_ ?_ ?_ ?_ G ‹G.Loopless› B hB
  · intro a b ha hab
    dsimp only [Φ]
    have ha_pos : (0 : ℝ) < a := Nat.cast_pos.mpr (by omega)
    have hle : (a : ℝ) ≤ b := Nat.cast_le.mpr hab
    have hlog := Real.logb_le_logb_of_le (b := 2) (by norm_num) ha_pos hle
    have hf1 : (0 : ℝ) ≤ f + 1 := by positivity
    exact mul_le_mul_of_nonneg_left hlog hf1
  · intro H _ _ hL hcard
    classical
    have _ : H.Loopless := hL
    refine ⟨Graph.Orientation.ofEdgeEnds H, fun v ↦ ?_⟩
    have hE_empty : E(H) = ∅ := by
      by_contra hne
      have hnt := H.vertexSet_nontrivial_of_edgeSet_nonempty_of_loopless
        (Set.nonempty_iff_ne_empty.mpr hne)
      have hFinV : V(H).Finite := Set.finite_coe_iff.mp ‹Finite V(H)›
      have h2 : 1 < Nat.card V(H) := by
        rw [Nat.card_coe_set_eq]
        exact (Set.one_lt_ncard_iff_nontrivial (s := V(H))).mpr hnt
      omega
    have hout0 : (Graph.Orientation.ofEdgeEnds H).outdegree v = 0 := by
      rw [Graph.Orientation.outdegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro e _
      exact False.elim (by simpa [hE_empty] using e.2)
    rw [hout0, Nat.cast_zero]
    dsimp only [Φ]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hcard with h0 | h1
    · simp [h0]
    · simp [h1]
  · intro n hn
    dsimp only [Φ]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hhalf_pos : (0 : ℝ) < ((n / 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.div_pos hn (by omega))
    have hhalf_le : ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) / 2 := by
      have h2 : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
      have h2R : (2 : ℝ) * ((n / 2 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h2
      linarith
    have hlog : Real.logb 2 ((n / 2 : ℕ) : ℝ) + 1 ≤ Real.logb 2 (n : ℝ) := by
      calc
        Real.logb 2 ((n / 2 : ℕ) : ℝ) + 1
          ≤ Real.logb 2 ((n : ℝ) / 2) + 1 := by
            linarith [Real.logb_le_logb_of_le (b := 2) (by norm_num) hhalf_pos hhalf_le]
        _ = (Real.logb 2 (n : ℝ) - Real.logb 2 2) + 1 := by
            rw [Real.logb_div (ne_of_gt hn_pos) (by norm_num)]
        _ = Real.logb 2 (n : ℝ) := by
            rw [Real.logb_self_eq_one (by norm_num)]
            ring
    have hf1 : (0 : ℝ) ≤ f + 1 := by positivity
    nlinarith
  · intro n hn
    dsimp only [Φ]
    have hge1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    exact mul_nonneg (by positivity) (Real.logb_nonneg (by norm_num) hge1)

end Papers.arxiv_2411_11054
