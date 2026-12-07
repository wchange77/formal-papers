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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Set.Card

import Mathlib.Tactic.Common

/-!
# Faulty-Degree Connectivity Certificates and Blocking Sets

Core definitions for the formalization of Parter and Tzalik, *"Connectivity Certificate against
Bounded-Degree Faults: Simpler, Better and Supporting Vertex Faults"* (`arXiv:2411.11054`).

## Main definitions

* `MixedFault`: a mixed set `F = F^V ∪ F^E` of failing vertices and failing edges.
* `damagedNeighbors`, `hasBoundedFaultDegree`, `faultDegree`: the faulty degree `deg_G(v, F)` and
  `deg_G(F) ≤ f` over non-failing vertices (`main.tex:204-205`).
* `deleteFault`, `survivingEdgeSet`, `damagesEdge`: the fault-deleted graph `G - F` and edge-damage
  predicate (`main.tex:304-306`).
* `IsEFDCertificate`: `f`-EFD connectivity certificate (Definition 1.1, `main.tex:181-183`).
* `IsMFDCertificate`, `IsVFDCertificate`: `f`-MFD and `f`-VFD connectivity certificates
  (Definition 1.2, `def:MFD`, `main.tex:226-228`).
* `ConnectivityBlockingSet`, `ConnectivityBlockingSet.IsMFD`: connectivity blocking sets and
  `f`-MFD connectivity blocking sets (Definitions 2.2 and 2.4, `def:blocking_set`,
  `def:mfd_blocking_set`, `main.tex:327-346`).
* `ftGreedyMFDCertificate`: the greedy MFD certificate algorithm
  `FTGreedyMFDCertificate(G, f)` (Algorithm 1, `alg:mfd-greedy-certificate`, `main.tex:310-322`).
-/

public section

namespace Papers.arxiv_2411_11054

universe u

variable {V : Type u}

/-! ### Mixed fault sets and faulty degree -/

/-- A mixed fault set `F = F^V ∪ F^E` consisting of a set of failing vertices and a set of
failing edges on a vertex type `V` (`main.tex:204-205`). -/
@[ext]
structure MixedFault (V : Type u) where
  /-- The vertex part `F^V ⊆ V` of the fault set. -/
  verts : Set V
  /-- The edge part `F^E ⊆ Sym2 V` of the fault set. -/
  edges : Set (Sym2 V)

attribute [nolint defsWithUnderscore] MixedFault.verts MixedFault.edges

namespace MixedFault

/-- The empty mixed fault set. -/
@[nolint defsWithUnderscore]
def empty : MixedFault V := ⟨∅, ∅⟩

/-- A pure edge fault set `F ⊆ Sym2 V` viewed as a mixed fault set. -/
@[nolint defsWithUnderscore]
def ofEdges (F : Set (Sym2 V)) : MixedFault V := ⟨∅, F⟩

/-- A pure vertex fault set `S ⊆ V` viewed as a mixed fault set. -/
@[nolint defsWithUnderscore]
def ofVerts (S : Set V) : MixedFault V := ⟨S, ∅⟩

/-- Insert a single edge into the edge part of a mixed fault set. -/
@[nolint defsWithUnderscore]
def insertEdge (F : MixedFault V) (e : Sym2 V) : MixedFault V :=
  ⟨F.verts, insert e F.edges⟩

/-- Restrict a mixed fault set to an induced vertex subset `S ⊆ V`, corresponding to
`(F^V ∩ S) ∪ (F^E ∩ (S choose 2))` (`main.tex:358`). -/
@[nolint defsWithUnderscore]
def restrict (F : MixedFault V) (S : Set V) : MixedFault S :=
  ⟨Subtype.val ⁻¹' F.verts, Sym2.map Subtype.val ⁻¹' F.edges⟩

@[simp]
theorem empty_verts : (empty : MixedFault V).verts = ∅ := by rfl

@[simp]
theorem empty_edges : (empty : MixedFault V).edges = ∅ := by rfl

@[simp]
theorem ofEdges_verts (F : Set (Sym2 V)) : (ofEdges F).verts = ∅ := by rfl

@[simp]
theorem ofEdges_edges (F : Set (Sym2 V)) : (ofEdges F).edges = F := by rfl

@[simp]
theorem ofVerts_verts (S : Set V) : (ofVerts S).verts = S := by rfl

@[simp]
theorem ofVerts_edges (S : Set V) : (ofVerts S).edges = ∅ := by rfl

@[simp]
theorem insertEdge_verts (F : MixedFault V) (e : Sym2 V) :
    (F.insertEdge e).verts = F.verts := by rfl

@[simp]
theorem insertEdge_edges (F : MixedFault V) (e : Sym2 V) :
    (F.insertEdge e).edges = insert e F.edges := by rfl

@[simp]
theorem mem_restrict_verts (F : MixedFault V) (S : Set V) (x : S) :
    x ∈ (F.restrict S).verts ↔ (x : V) ∈ F.verts := by rfl

@[simp]
theorem mem_restrict_edges (F : MixedFault V) (S : Set V) (e : Sym2 S) :
    e ∈ (F.restrict S).edges ↔ e.map Subtype.val ∈ F.edges := by rfl

end MixedFault

/-- The set of neighbors of `v` in `G` affected by a mixed fault set `F`:
`{u ∈ N_G(v) | u ∈ F^V or {u, v} ∈ F^E}` (`main.tex:204`). -/
@[nolint defsWithUnderscore]
def damagedNeighbors (G : SimpleGraph V) (v : V) (F : MixedFault V) : Set V :=
  {u : V | G.Adj v u ∧ (u ∈ F.verts ∨ s(u, v) ∈ F.edges)}

theorem mem_damagedNeighbors_iff {G : SimpleGraph V} {v u : V} {F : MixedFault V} :
    u ∈ damagedNeighbors G v F ↔ G.Adj v u ∧ (u ∈ F.verts ∨ s(u, v) ∈ F.edges) := by rfl

theorem damagedNeighbors_mono_graph {G H : SimpleGraph V} (hHG : H ≤ G)
    (v : V) (F : MixedFault V) :
    damagedNeighbors H v F ⊆ damagedNeighbors G v F :=
  fun _ hu ↦ ⟨hHG hu.1, hu.2⟩

/-- The mixed faulty degree `deg_G(F) = sup_{v ∈ V \ F^V} |deg_G(v, F)|` in `ℕ∞`
(`main.tex:204`). -/
@[nolint defsWithUnderscore]
noncomputable def faultDegree (G : SimpleGraph V) (F : MixedFault V) : ℕ∞ :=
  ⨆ (v : V) (_ : v ∉ F.verts), (damagedNeighbors G v F).encard

/-- A mixed fault set `F` is an `f`-MFD set in `G` (`deg_G(F) ≤ f`, `main.tex:204-205`):
every non-failing vertex `v ∉ F^V` has at most `f` damaged neighbors. -/
@[nolint defsWithUnderscore]
def hasBoundedFaultDegree (G : SimpleGraph V) (F : MixedFault V) (f : ℕ) : Prop :=
  ∀ v : V, v ∉ F.verts → (damagedNeighbors G v F).encard ≤ f

theorem hasBoundedFaultDegree_iff {G : SimpleGraph V} {F : MixedFault V} {f : ℕ} :
    hasBoundedFaultDegree G F f ↔
      ∀ v : V, v ∉ F.verts → (damagedNeighbors G v F).encard ≤ f := by rfl

theorem faultDegree_le_iff {G : SimpleGraph V} {F : MixedFault V} {f : ℕ} :
    faultDegree G F ≤ f ↔ hasBoundedFaultDegree G F f := by
  simp only [faultDegree, hasBoundedFaultDegree, iSup_le_iff]

theorem hasBoundedFaultDegree.anti_graph {G H : SimpleGraph V} {F : MixedFault V} {f : ℕ}
    (hF : hasBoundedFaultDegree G F f) (hHG : H ≤ G) :
    hasBoundedFaultDegree H F f :=
  fun v hv ↦ (Set.encard_le_encard (damagedNeighbors_mono_graph hHG v F)).trans (hF v hv)

theorem hasBoundedFaultDegree.mono_bound {G : SimpleGraph V} {F : MixedFault V} {f f' : ℕ}
    (hF : hasBoundedFaultDegree G F f) (hf : f ≤ f') :
    hasBoundedFaultDegree G F f' :=
  fun v hv ↦ (hF v hv).trans (Nat.cast_le.mpr hf)

theorem hasBoundedFaultDegree.induce {G : SimpleGraph V} {F : MixedFault V} {f : ℕ}
    (hF : hasBoundedFaultDegree G F f) (S : Set V) :
    hasBoundedFaultDegree (G.induce S) (F.restrict S) f := by
  intro v hv
  have hsub : Subtype.val '' damagedNeighbors (G.induce S) v (F.restrict S) ⊆
      damagedNeighbors G v.1 F := by
    rintro _ ⟨u, hu, rfl⟩
    refine ⟨hu.1, ?_⟩
    rcases hu.2 with huV | huE
    · exact Or.inl huV
    · exact Or.inr huE
  calc
    (damagedNeighbors (G.induce S) v (F.restrict S)).encard
      = (Subtype.val '' damagedNeighbors (G.induce S) v (F.restrict S)).encard :=
        (Subtype.val_injective.encard_image _).symm
    _ ≤ (damagedNeighbors G v.1 F).encard := Set.encard_le_encard hsub
    _ ≤ f := hF v.1 hv

theorem hasBoundedFaultDegree.insertEdge {G : SimpleGraph V} {F : MixedFault V} {f : ℕ}
    (hF : hasBoundedFaultDegree G F f) (e : Sym2 V) :
    hasBoundedFaultDegree G (F.insertEdge e) (f + 1) := by
  classical
  intro v hv
  induction e using Sym2.ind with
  | _ a b =>
    have hsub : damagedNeighbors G v (F.insertEdge s(a, b)) ⊆
        damagedNeighbors G v F ∪ (if v = a then {b} else if v = b then {a} else ∅) := by
      intro u hu
      rcases hu.2 with huV | huE
      · exact Or.inl ⟨hu.1, Or.inl huV⟩
      · rcases Set.mem_insert_iff.mp huE with hEq | huF
        · rw [Sym2.eq_iff] at hEq
          rcases hEq with ⟨hu_eq, hv_eq⟩ | ⟨hu_eq, hv_eq⟩
          · right
            subst hu_eq
            subst hv_eq
            have hvu : v ≠ u := hu.1.ne
            simp [hvu]
          · right
            subst hu_eq
            subst hv_eq
            simp
        · exact Or.inl ⟨hu.1, Or.inr huF⟩
    have hcard_extra :
        (if v = a then ({b} : Set V) else if v = b then {a} else ∅).encard ≤ 1 := by
      split_ifs <;> simp
    calc
      (damagedNeighbors G v (F.insertEdge s(a, b))).encard
        ≤ (damagedNeighbors G v F ∪
            (if v = a then {b} else if v = b then {a} else ∅)).encard :=
          Set.encard_le_encard hsub
      _ ≤ (damagedNeighbors G v F).encard +
            (if v = a then ({b} : Set V) else if v = b then {a} else ∅).encard :=
          Set.encard_union_le _ _
      _ ≤ (f : ℕ∞) + 1 := add_le_add (hF v hv) hcard_extra
      _ = ((f + 1 : ℕ) : ℕ∞) := by norm_cast

/-! ### Fault deletion and damaging an edge -/

/-- The graph `G - F` obtained from a simple graph `G` by deleting the failing vertices `F.verts`
and the failing edges `F.edges`. -/
@[nolint defsWithUnderscore]
def deleteFault (G : SimpleGraph V) (F : MixedFault V) :
    SimpleGraph {v : V // v ∉ F.verts} :=
  (G.deleteEdges F.edges).induce {v : V | v ∉ F.verts}

theorem deleteFault_adj {G : SimpleGraph V} {F : MixedFault V}
    {u v : {x : V // x ∉ F.verts}} :
    (deleteFault G F).Adj u v ↔ G.Adj u.1 v.1 ∧ s(u.1, v.1) ∉ F.edges := by
  simp [deleteFault, SimpleGraph.deleteEdges_adj]

theorem deleteFault_mono {G H : SimpleGraph V} (hHG : H ≤ G) (F : MixedFault V) :
    deleteFault H F ≤ deleteFault G F := by
  intro u v huv
  rw [deleteFault_adj] at huv ⊢
  exact ⟨hHG huv.1, huv.2⟩

/-- The set of edges of `G` surviving in `G - F` (i.e. belonging to `G` with neither endpoint in
`F.verts` and not in `F.edges`). -/
@[nolint defsWithUnderscore]
def survivingEdgeSet (G : SimpleGraph V) (F : MixedFault V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | e ∉ F.edges ∧ ∀ u ∈ e, u ∉ F.verts}

/-- Definition 2.1 (`main.tex:304-306`): a fault set `F` damages an edge `e` if `e ∉ G - F`. -/
@[nolint defsWithUnderscore]
def damagesEdge (G : SimpleGraph V) (F : MixedFault V) (e : Sym2 V) : Prop :=
  e ∉ survivingEdgeSet G F

theorem not_damagesEdge_iff {G : SimpleGraph V} {F : MixedFault V} {e : Sym2 V} :
    ¬ damagesEdge G F e ↔ e ∈ G.edgeSet ∧ e ∉ F.edges ∧ ∀ u ∈ e, u ∉ F.verts := by
  simp only [damagesEdge, survivingEdgeSet, Set.mem_ofPred_eq, not_not]

theorem not_damagesEdge_pair_iff {G : SimpleGraph V} {F : MixedFault V} {u v : V} :
    ¬ damagesEdge G F s(u, v) ↔ G.Adj u v ∧ s(u, v) ∉ F.edges ∧ u ∉ F.verts ∧ v ∉ F.verts := by
  rw [not_damagesEdge_iff]
  simp only [SimpleGraph.mem_edgeSet, Sym2.mem_iff, forall_eq_or_imp, forall_eq]

theorem not_damagesEdge_of_subset {G H : SimpleGraph V} {F F' : MixedFault V} {e : Sym2 V}
    (heH : e ∈ H.edgeSet) (hF : ¬ damagesEdge G F e)
    (hV : F'.verts ⊆ F.verts) (hE : F'.edges ⊆ F.edges) :
    ¬ damagesEdge H F' e := by
  rw [not_damagesEdge_iff] at hF ⊢
  exact ⟨heH, fun h ↦ hF.2.1 (hE h), fun u hu h ↦ hF.2.2 u hu (hV h)⟩

/-! ### EFD, MFD, and VFD connectivity certificates -/

/-- Definition 1.1 (`main.tex:181-183`, Bodwin–Haeupler–Parter 2024): an edge-subgraph `H ≤ G` is
an `f`-Edge-Faulty-Degree (`f`-EFD) connectivity certificate if for every edge fault set
`F ⊆ E(G)` with `deg_F(x) ≤ f` for all vertices `x`, any two vertices are connected in `H - F` iff
they are connected in `G - F`. -/
@[nolint defsWithUnderscore]
def IsEFDCertificate (G H : SimpleGraph V) (f : ℕ) : Prop :=
  H ≤ G ∧
    ∀ F : Set (Sym2 V), F ⊆ G.edgeSet →
      (∀ x : V, {u : V | s(x, u) ∈ F}.encard ≤ f) →
      ∀ u v : V, (H.deleteEdges F).Reachable u v ↔ (G.deleteEdges F).Reachable u v

theorem isEFDCertificate_iff {G H : SimpleGraph V} {f : ℕ} :
    IsEFDCertificate G H f ↔
      H ≤ G ∧
        ∀ F : Set (Sym2 V), F ⊆ G.edgeSet →
          (∀ x : V, {u : V | s(x, u) ∈ F}.encard ≤ f) →
          ∀ u v : V, (H.deleteEdges F).Reachable u v ↔ (G.deleteEdges F).Reachable u v := by rfl

/-- Definition 1.2 (`def:MFD`, `main.tex:226-228`): a subgraph `H ≤ G` is an
`f`-Mixed-Faulty-Degree (`f`-MFD) connectivity certificate if for every `f`-MFD fault set `F` in
`G` (i.e. `deg_G(F) ≤ f`), `G - F` and `H - F` have the same connected components (equivalently,
the same reachability relation on surviving vertices). -/
@[nolint defsWithUnderscore]
def IsMFDCertificate (G H : SimpleGraph V) (f : ℕ) : Prop :=
  H ≤ G ∧
    ∀ F : MixedFault V, hasBoundedFaultDegree G F f →
      ∀ u v : {x : V // x ∉ F.verts},
        (deleteFault H F).Reachable u v ↔ (deleteFault G F).Reachable u v

theorem isMFDCertificate_iff {G H : SimpleGraph V} {f : ℕ} :
    IsMFDCertificate G H f ↔
      H ≤ G ∧
        ∀ F : MixedFault V, hasBoundedFaultDegree G F f →
          ∀ u v : {x : V // x ∉ F.verts},
            (deleteFault H F).Reachable u v ↔ (deleteFault G F).Reachable u v := by rfl

/-- Definition 1.2 (`def:MFD`, `main.tex:226-228`, vertex-fault specialization): a subgraph `H ≤ G`
is an `f`-Vertex-Faulty-Degree (`f`-VFD) connectivity certificate if for every vertex fault set
`S ⊆ V` where each non-failing vertex has at most `f` neighbors in `S`, `G - S` and `H - S` have
the same connected components. -/
@[nolint defsWithUnderscore]
def IsVFDCertificate (G H : SimpleGraph V) (f : ℕ) : Prop :=
  H ≤ G ∧
    ∀ S : Set V,
      (∀ v : V, v ∉ S → {u : V | G.Adj v u ∧ u ∈ S}.encard ≤ f) →
      ∀ u v : {x : V // x ∉ S},
        (H.induce {x : V | x ∉ S}).Reachable u v ↔ (G.induce {x : V | x ∉ S}).Reachable u v

theorem isVFDCertificate_iff {G H : SimpleGraph V} {f : ℕ} :
    IsVFDCertificate G H f ↔
      H ≤ G ∧
        ∀ S : Set V,
          (∀ v : V, v ∉ S → {u : V | G.Adj v u ∧ u ∈ S}.encard ≤ f) →
          ∀ u v : {x : V // x ∉ S},
            (H.induce {x : V | x ∉ S}).Reachable u v ↔
              (G.induce {x : V | x ∉ S}).Reachable u v := by rfl

/-- Same reachability on surviving vertices is equivalent to having the exact same set of
connected component vertex supports (`main.tex:227`). -/
theorem same_connectedComponent_supps_iff {G H : SimpleGraph V} :
    (∀ u v : V, H.Reachable u v ↔ G.Reachable u v) ↔
      Set.range (fun C : H.ConnectedComponent ↦ C.supp) =
        Set.range (fun C : G.ConnectedComponent ↦ C.supp) := by
  constructor
  · intro h
    ext S
    simp only [Set.mem_range]
    constructor
    · rintro ⟨C, rfl⟩
      induction C using SimpleGraph.ConnectedComponent.ind with
      | h u =>
        refine ⟨G.connectedComponentMk u, ?_⟩
        ext v
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff,
          SimpleGraph.ConnectedComponent.mem_supp_iff,
          SimpleGraph.ConnectedComponent.eq, SimpleGraph.ConnectedComponent.eq]
        exact (h v u).symm
    · rintro ⟨C, rfl⟩
      induction C using SimpleGraph.ConnectedComponent.ind with
      | h u =>
        refine ⟨H.connectedComponentMk u, ?_⟩
        ext v
        rw [SimpleGraph.ConnectedComponent.mem_supp_iff,
          SimpleGraph.ConnectedComponent.mem_supp_iff,
          SimpleGraph.ConnectedComponent.eq, SimpleGraph.ConnectedComponent.eq]
        exact h v u
  · intro h u v
    have hmem : (H.connectedComponentMk u).supp ∈
        Set.range (fun C : G.ConnectedComponent ↦ C.supp) := h ▸ ⟨H.connectedComponentMk u, rfl⟩
    obtain ⟨C, hC⟩ := hmem
    dsimp only at hC
    have huC : u ∈ C.supp := by
      rw [hC]
      simp
    have hCG : C = G.connectedComponentMk u := by
      rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at huC
      exact huC.symm
    subst hCG
    have hv : v ∈ (G.connectedComponentMk u).supp ↔ v ∈ (H.connectedComponentMk u).supp := by
      rw [hC]
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.mem_supp_iff,
      SimpleGraph.ConnectedComponent.eq, SimpleGraph.ConnectedComponent.eq] at hv
    exact ⟨fun huv ↦ (hv.mpr huv.symm).symm, fun huv ↦ (hv.mp huv.symm).symm⟩

/-- Every `f`-MFD connectivity certificate is in particular an `f`-EFD connectivity certificate. -/
theorem IsMFDCertificate.isEFDCertificate {G H : SimpleGraph V} {f : ℕ}
    (h : IsMFDCertificate G H f) : IsEFDCertificate G H f := by
  refine ⟨h.1, fun F hFG hdeg u v ↦ ?_⟩
  have hF : hasBoundedFaultDegree G (MixedFault.ofEdges F) f := by
    intro x _
    have hsub : damagedNeighbors G x (MixedFault.ofEdges F) ⊆ {u : V | s(x, u) ∈ F} := by
      intro y hy
      rcases hy.2 with hyV | hyE
      · exact False.elim hyV
      · simpa [Sym2.eq_swap] using hyE
    exact (Set.encard_le_encard hsub).trans (hdeg x)
  have hreach := h.2 (MixedFault.ofEdges F) hF ⟨u, Set.notMem_empty u⟩ ⟨v, Set.notMem_empty v⟩
  let isoG : deleteFault G (MixedFault.ofEdges F) ≃g G.deleteEdges F :=
    { toEquiv := Equiv.subtypeUnivEquiv Set.notMem_empty
      map_rel_iff' := by
        intro x y
        simp only [SimpleGraph.deleteEdges_adj, deleteFault_adj, MixedFault.ofEdges_edges]
        rfl }
  let isoH : deleteFault H (MixedFault.ofEdges F) ≃g H.deleteEdges F :=
    { toEquiv := Equiv.subtypeUnivEquiv Set.notMem_empty
      map_rel_iff' := by
        intro x y
        simp only [SimpleGraph.deleteEdges_adj, deleteFault_adj, MixedFault.ofEdges_edges]
        rfl }
  have hH := isoH.reachable_iff (u := ⟨u, Set.notMem_empty u⟩) (v := ⟨v, Set.notMem_empty v⟩)
  have hG := isoG.reachable_iff (u := ⟨u, Set.notMem_empty u⟩) (v := ⟨v, Set.notMem_empty v⟩)
  exact hH.trans (hreach.trans hG.symm)

/-- Every `f`-MFD connectivity certificate is in particular an `f`-VFD connectivity certificate. -/
theorem IsMFDCertificate.isVFDCertificate {G H : SimpleGraph V} {f : ℕ}
    (h : IsMFDCertificate G H f) : IsVFDCertificate G H f := by
  refine ⟨h.1, fun S hdeg u v ↦ ?_⟩
  have hF : hasBoundedFaultDegree G (MixedFault.ofVerts S) f := by
    intro x hx
    have heq : damagedNeighbors G x (MixedFault.ofVerts S) = {u : V | G.Adj x u ∧ u ∈ S} := by
      ext y
      simp [damagedNeighbors]
    rw [heq]
    exact hdeg x hx
  have hreach := h.2 (MixedFault.ofVerts S) hF u v
  have hGeq : deleteFault G (MixedFault.ofVerts S) = G.induce {x : V | x ∉ S} := by
    ext x y
    simp [deleteFault_adj, SimpleGraph.induce, SimpleGraph.comap]
  have hHeq : deleteFault H (MixedFault.ofVerts S) = H.induce {x : V | x ∉ S} := by
    ext x y
    simp [deleteFault_adj, SimpleGraph.induce, SimpleGraph.comap]
  rwa [hHeq, hGeq] at hreach

/-! ### Prefix graphs, connectivity blocking sets, and Algorithm 1 -/

/-- The prefix graph `G_{<i} = (V, {e_1, ..., e_{i-1}})` induced by the first `i` edges in an edge
ordering `edges` (`main.tex:292`). -/
@[nolint defsWithUnderscore]
def prefixGraph (edges : List (Sym2 V)) (i : ℕ) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e : Sym2 V | e ∈ edges.take i}

theorem prefixGraph_adj {edges : List (Sym2 V)} {i : ℕ} {u v : V} :
    (prefixGraph edges i).Adj u v ↔ s(u, v) ∈ edges.take i ∧ u ≠ v := by rfl

theorem prefixGraph_le_of_subset {G : SimpleGraph V} {edges : List (Sym2 V)}
    (hsub : ∀ e ∈ edges, e ∈ G.edgeSet) (i : ℕ) :
    prefixGraph edges i ≤ G := by
  intro u v huv
  have hmem := hsub s(u, v) (List.mem_of_mem_take huv.1)
  simpa only [SimpleGraph.mem_edgeSet] using hmem

theorem prefixGraph_mono {edges : List (Sym2 V)} {i j : ℕ} (hij : i ≤ j) :
    prefixGraph edges i ≤ prefixGraph edges j := by
  intro u v huv
  exact ⟨List.take_subset_take_left edges hij huv.1, huv.2⟩

/-- Definition 2.2 (`def:blocking_set`, `main.tex:327-329`): a connectivity blocking set for a
simple graph `G = (V, E)` consists of an ordering `e_1, ..., e_m` of `E` and fault sets `F_i`
such that (1) `F_i` does not damage `e_i`, and (2) the endpoints of `e_i` are disconnected in
`G_{<i} - F_i`. -/
structure ConnectivityBlockingSet (G : SimpleGraph V) where
  /-- The ordering `e_1, ..., e_m` of the edges of `G`. -/
  edges : List (Sym2 V)
  /-- Each edge of `G` appears once in the ordering. -/
  edges_nodup : edges.Nodup
  /-- The list contains precisely the edges of `G`. -/
  edges_eq : ∀ e, e ∈ edges ↔ e ∈ G.edgeSet
  /-- The blocking fault set `F_i` associated with `e_i`. -/
  fault : Fin edges.length → MixedFault V
  /-- Condition (1): `F_i` does not damage `e_i`. -/
  not_damages : ∀ i : Fin edges.length, ¬ damagesEdge G (fault i) edges[i]
  /-- Condition (2): the endpoints of `e_i` are disconnected in `G_{<i} - F_i`. -/
  disconnected : ∀ (i : Fin edges.length) (u v : V),
    edges[i] = s(u, v) →
    ∀ (hu : u ∉ (fault i).verts) (hv : v ∉ (fault i).verts),
      ¬ (deleteFault (prefixGraph edges i.1) (fault i)).Reachable ⟨u, hu⟩ ⟨v, hv⟩

attribute [nolint defsWithUnderscore] ConnectivityBlockingSet.edges ConnectivityBlockingSet.fault

/-- Definition 2.4 (`def:mfd_blocking_set`, `main.tex:344-346`): a connectivity blocking set is an
`f`-MFD connectivity blocking set if `deg_G(F_i) ≤ f` for all `i`. -/
@[nolint defsWithUnderscore]
def ConnectivityBlockingSet.IsMFD {G : SimpleGraph V}
    (B : ConnectivityBlockingSet G) (f : ℕ) : Prop :=
  ∀ i : Fin B.edges.length, hasBoundedFaultDegree G (B.fault i) f

theorem ConnectivityBlockingSet.isMFD_iff {G : SimpleGraph V}
    {B : ConnectivityBlockingSet G} {f : ℕ} :
    B.IsMFD f ↔ ∀ i : Fin B.edges.length, hasBoundedFaultDegree G (B.fault i) f := by rfl

/-- Line 3 of Algorithm 1 (`alg:mfd-greedy-certificate`, `main.tex:316`): whether there exists an
`f`-MFD fault set `F` in `G` not damaging `e = {u, v}` such that `u` and `v` are disconnected in
`H - F`. -/
@[nolint defsWithUnderscore]
def GreedyAddCondition (G H : SimpleGraph V) (f : ℕ) (e : Sym2 V) : Prop :=
  ∃ (u v : V) (F : MixedFault V),
    e = s(u, v) ∧ G.Adj u v ∧ hasBoundedFaultDegree G F f ∧
    ¬ damagesEdge G F e ∧
    ∀ (hu : u ∉ F.verts) (hv : v ∉ F.verts),
      ¬ (deleteFault H F).Reachable ⟨u, hu⟩ ⟨v, hv⟩

theorem greedyAddCondition_iff {G H : SimpleGraph V} {f : ℕ} {e : Sym2 V} :
    GreedyAddCondition G H f e ↔
      ∃ (u v : V) (F : MixedFault V),
        e = s(u, v) ∧ G.Adj u v ∧ hasBoundedFaultDegree G F f ∧
        ¬ damagesEdge G F e ∧
        ∀ (hu : u ∉ F.verts) (hv : v ∉ F.verts),
          ¬ (deleteFault H F).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by rfl

/-- Single iteration of the loop in Algorithm 1 (`alg:mfd-greedy-certificate`, `main.tex:315-319`).
-/
@[nolint defsWithUnderscore]
noncomputable def greedyStep (G H : SimpleGraph V) (f : ℕ) (e : Sym2 V) : SimpleGraph V := by
  classical
  exact if GreedyAddCondition G H f e then H ⊔ SimpleGraph.fromEdgeSet {e} else H

theorem greedyStep_of_cond {G H : SimpleGraph V} {f : ℕ} {e : Sym2 V}
    (h : GreedyAddCondition G H f e) :
    greedyStep G H f e = H ⊔ SimpleGraph.fromEdgeSet {e} := by
  classical
  simp only [greedyStep, ite_eq_left_iff]
  exact fun hn ↦ False.elim (hn h)

theorem greedyStep_of_not_cond {G H : SimpleGraph V} {f : ℕ} {e : Sym2 V}
    (h : ¬ GreedyAddCondition G H f e) :
    greedyStep G H f e = H := by
  classical
  simp only [greedyStep, ite_eq_right_iff]
  exact fun hp ↦ False.elim (h hp)

/-- Algorithm 1 (`alg:mfd-greedy-certificate`, `main.tex:310-322`): `FTGreedyMFDCertificate(G, f)`
starts from `(V, ∅)` and processes `edges` in order, inserting `e_i` whenever
`GreedyAddCondition G H f e_i` holds. -/
@[nolint defsWithUnderscore]
noncomputable def ftGreedyMFDCertificate (G : SimpleGraph V) (f : ℕ)
    (edges : List (Sym2 V)) : SimpleGraph V :=
  edges.foldl (fun H e ↦ greedyStep G H f e) ⊥

@[simp]
theorem ftGreedyMFDCertificate_nil (G : SimpleGraph V) (f : ℕ) :
    ftGreedyMFDCertificate G f [] = ⊥ := by rfl

theorem ftGreedyMFDCertificate_append_singleton (G : SimpleGraph V) (f : ℕ)
    (edges : List (Sym2 V)) (e : Sym2 V) :
    ftGreedyMFDCertificate G f (edges ++ [e]) =
      greedyStep G (ftGreedyMFDCertificate G f edges) f e := by
  simp only [ftGreedyMFDCertificate, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem le_greedyStep (G H : SimpleGraph V) (f : ℕ) (e : Sym2 V) :
    H ≤ greedyStep G H f e := by
  classical
  simp only [greedyStep]
  split_ifs
  · exact le_sup_left
  · exact le_rfl

theorem greedyStep_le {G H : SimpleGraph V} {f : ℕ} {e : Sym2 V}
    (hHG : H ≤ G) (heG : e ∈ G.edgeSet) :
    greedyStep G H f e ≤ G := by
  classical
  simp only [greedyStep]
  split_ifs
  · refine sup_le hHG ?_
    intro u v huv
    have hmem : s(u, v) = e := Set.mem_singleton_iff.mp huv.1
    rw [← hmem] at heG
    simpa only [SimpleGraph.mem_edgeSet] using heG
  · exact hHG

theorem ftGreedyMFDCertificate_le {G : SimpleGraph V} {f : ℕ} {edges : List (Sym2 V)}
    (hsub : ∀ e ∈ edges, e ∈ G.edgeSet) :
    ftGreedyMFDCertificate G f edges ≤ G := by
  have hfold : ∀ (l : List (Sym2 V)) (H : SimpleGraph V),
      H ≤ G → (∀ e ∈ l, e ∈ G.edgeSet) → l.foldl (fun H e ↦ greedyStep G H f e) H ≤ G := by
    intro l
    induction l with
    | nil => intro H hHG _; exact hHG
    | cons e rest ih =>
      intro H hHG hl
      exact ih _ (greedyStep_le hHG (hl e List.mem_cons_self))
        (fun e' he' ↦ hl e' (List.mem_cons_of_mem e he'))
  exact hfold edges ⊥ bot_le hsub

end Papers.arxiv_2411_11054
