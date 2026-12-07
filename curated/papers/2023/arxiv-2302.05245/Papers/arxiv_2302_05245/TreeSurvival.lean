module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Éric Fusy, Gregory Kucherov, "Count-min
   sketch with variable number of hash functions: an experimental study", arXiv:2302.05245,
   https://arxiv.org/abs/2302.05245. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_05245.Defs

/-!
# Recursive Tree-Survival Peeling, Embedding Transport, and Local Acyclicity

This module defines the recursive depth-`r` vertex tree-survival predicate `VertTreeSurv`, proves
its monotonicity, invariance under vertex/edge embeddings (`mapVerts`, `mapEdges`), and locality
under subhypergraph restriction (`vertTreeSurv_iff_of_no_escape`), and establishes the
deterministic link between parallel 2-core peeling (`peelIter`) and `VertTreeSurv` in locally
acyclic neighborhoods (`vertTreeSurv_of_mem_peelIter_of_no_witnessCycle`).

## Main definitions

- `Papers.arxiv_2302_05245.VertTreeSurv`: recursive depth-`r` vertex tree-survival predicate.
- `Papers.arxiv_2302_05245.mapVerts`, `Papers.arxiv_2302_05245.mapEdges`: injective embedding
  transport on `MultiHypergraph`.
- `Papers.arxiv_2302_05245.HasVertexPath`: vertex reachability within `r` hyperedge hops.
- `Papers.arxiv_2302_05245.HasWitnessCycle`: local cycle witness within edge-distance `r + 1`.

## Main results

- `Papers.arxiv_2302_05245.VertTreeSurv.mono`: monotonicity under subhypergraph inclusion.
- `Papers.arxiv_2302_05245.vertTreeSurv_mapVerts_iff`,
  `Papers.arxiv_2302_05245.vertTreeSurv_mapEdges_iff`: embedding invariance.
- `Papers.arxiv_2302_05245.vertTreeSurv_iff_of_no_escape`: locality under subhypergraph
  restriction when boundary vertices are unreachable within `r` hops.
- `Papers.arxiv_2302_05245.vertTreeSurv_of_mem_peelIter_of_no_witnessCycle`: parallel peeling
  survival implies tree-survival on locally acyclic neighborhoods.
-/

public section

namespace Papers.arxiv_2302_05245

open Finset

section TreeSurvival

variable {V E : Type*}

/-- Recursive depth-`r` vertex tree-survival predicate: a vertex `v` survives `0` steps trivially,
and survives `r + 1` steps if it is incident to some edge `e` whose other vertices survive `r`
steps after deleting `v` (and all edges incident to `v`). -/
def VertTreeSurv (H : MultiHypergraph V E) : ℕ → V → Prop
  | 0, _ => True
  | r + 1, v =>
    ∃ e ∈ H.incEdges v, ∀ u ∈ H.inc e, u ≠ v →
      VertTreeSurv (H.induce (@Finset.erase V (Classical.decEq V) H.verts v)) r u

lemma vertTreeSurv_zero (H : MultiHypergraph V E) (v : V) :
    VertTreeSurv H 0 v ↔ True := by rfl

lemma vertTreeSurv_succ_iff (H : MultiHypergraph V E) (r : ℕ) (v : V) :
    VertTreeSurv H (r + 1) v ↔
      ∃ e ∈ H.incEdges v, ∀ u ∈ H.inc e, u ≠ v →
        VertTreeSurv (H.induce (@Finset.erase V (Classical.decEq V) H.verts v)) r u := by rfl

/-- Monotonicity of `VertTreeSurv` under subhypergraph inclusion. -/
theorem VertTreeSurv.mono {H₁ H₂ : MultiHypergraph V E} (hsub : H₁.IsSubhypergraph H₂)
    {r : ℕ} {v : V} (hs : VertTreeSurv H₁ r v) :
    VertTreeSurv H₂ r v := by
  induction r generalizing H₁ H₂ v with
  | zero => trivial
  | succ r ih =>
    rcases hs with ⟨e, he, hall⟩
    refine ⟨e, hsub.incEdges_subset v he, fun u hu huv => ?_⟩
    have he₁ : e ∈ H₁.edges := (MultiHypergraph.mem_incEdges_iff.mp he).1
    have hu₁ : u ∈ H₁.inc e := by rwa [hsub.2.2 he₁]
    have hsub' :
        (H₁.induce (@Finset.erase V (Classical.decEq V) H₁.verts v)).IsSubhypergraph
          (H₂.induce (@Finset.erase V (Classical.decEq V) H₂.verts v)) := by
      refine MultiHypergraph.isSubhypergraph_induce_of_isSubhypergraph
        ((H₁.isSubhypergraph_induce _).trans hsub) ?_
      intro x hx
      rw [MultiHypergraph.mem_induce_verts_iff] at hx
      rw [@Finset.mem_erase V (Classical.decEq V)] at hx ⊢
      exact ⟨hx.2.1, hsub.1 hx.1⟩
    exact ih hsub' (hall u hu₁ huv)

/-- Transport a `MultiHypergraph` along an injective vertex map `φ : V₁ ↪ V₂`. -/
noncomputable def mapVerts {V₁ V₂ E : Type*} (φ : V₁ ↪ V₂) (H : MultiHypergraph V₁ E) :
    MultiHypergraph V₂ E :=
  { verts := H.verts.map φ
    edges := H.edges
    inc := fun e => (H.inc e).map φ
    inc_subset_verts := fun _ he => Finset.map_subset_map.mpr (H.inc_subset_verts he)
    inc_eq_empty_of_notMem := fun _ he => by simp [H.inc_eq_empty_of_notMem he] }

lemma mapVerts_verts {V₁ V₂ E : Type*} (φ : V₁ ↪ V₂) (H : MultiHypergraph V₁ E) :
    (mapVerts φ H).verts = H.verts.map φ := by rfl

lemma mapVerts_edges {V₁ V₂ E : Type*} (φ : V₁ ↪ V₂) (H : MultiHypergraph V₁ E) :
    (mapVerts φ H).edges = H.edges := by rfl

lemma mapVerts_inc {V₁ V₂ E : Type*} (φ : V₁ ↪ V₂) (H : MultiHypergraph V₁ E) (e : E) :
    (mapVerts φ H).inc e = (H.inc e).map φ := by rfl

lemma mapVerts_incEdges {V₁ V₂ E : Type*} (φ : V₁ ↪ V₂) (H : MultiHypergraph V₁ E) (v : V₁) :
    (mapVerts φ H).incEdges (φ v) = H.incEdges v := by
  ext e
  rw [MultiHypergraph.mem_incEdges_iff, MultiHypergraph.mem_incEdges_iff, mapVerts_edges,
    mapVerts_inc, Finset.mem_map']

lemma mapVerts_induce_erase {V₁ V₂ E : Type*} (φ : V₁ ↪ V₂) (H : MultiHypergraph V₁ E) (v : V₁) :
    mapVerts φ (H.induce (@Finset.erase V₁ (Classical.decEq V₁) H.verts v)) =
      (mapVerts φ H).induce (@Finset.erase V₂ (Classical.decEq V₂) (mapVerts φ H).verts (φ v)) := by
  apply MultiHypergraph.ext
  · ext x
    simp only [mapVerts_verts, MultiHypergraph.mem_induce_verts_iff, Finset.mem_map]
    constructor
    · rintro ⟨a, ⟨ha1, ha2⟩, rfl⟩
      rw [@Finset.mem_erase V₁ (Classical.decEq V₁)] at ha2
      refine ⟨⟨a, ha1, rfl⟩, ?_⟩
      rw [@Finset.mem_erase V₂ (Classical.decEq V₂)]
      exact ⟨fun h => ha2.1 (φ.injective h), Finset.mem_map.mpr ⟨a, ha1, rfl⟩⟩
    · rintro ⟨⟨a, ha1, rfl⟩, h2⟩
      rw [@Finset.mem_erase V₂ (Classical.decEq V₂)] at h2
      refine ⟨a, ⟨ha1, ?_⟩, rfl⟩
      rw [@Finset.mem_erase V₁ (Classical.decEq V₁)]
      exact ⟨fun h => h2.1 (congrArg φ h), ha1⟩
  · ext e
    simp only [mapVerts_edges, MultiHypergraph.mem_induce_edges_iff]
    constructor
    · rintro ⟨he, hsub⟩
      refine ⟨he, fun y hy => ?_⟩
      rw [mapVerts_inc, Finset.mem_map] at hy
      rcases hy with ⟨a, ha, rfl⟩
      have ha' := hsub ha
      rw [@Finset.mem_erase V₁ (Classical.decEq V₁)] at ha'
      rw [@Finset.mem_erase V₂ (Classical.decEq V₂)]
      exact ⟨fun h => ha'.1 (φ.injective h), Finset.mem_map.mpr ⟨a, ha'.2, rfl⟩⟩
    · rintro ⟨he, hsub⟩
      refine ⟨he, fun a ha => ?_⟩
      have hφa := hsub (by rw [mapVerts_inc]; exact Finset.mem_map.mpr ⟨a, ha, rfl⟩)
      rw [@Finset.mem_erase V₂ (Classical.decEq V₂)] at hφa
      rw [@Finset.mem_erase V₁ (Classical.decEq V₁)]
      exact ⟨fun h => hφa.1 (congrArg φ h), H.inc_subset_verts he ha⟩
  · funext e
    by_cases he : e ∈ (H.induce (@Finset.erase V₁ (Classical.decEq V₁) H.verts v)).edges
    · have he2 : e ∈ ((mapVerts φ H).induce
          (@Finset.erase V₂ (Classical.decEq V₂) (mapVerts φ H).verts (φ v))).edges := by
        rw [MultiHypergraph.mem_induce_edges_iff] at he ⊢
        refine ⟨he.1, fun y hy => ?_⟩
        rw [mapVerts_inc, Finset.mem_map] at hy
        rcases hy with ⟨a, ha, rfl⟩
        have ha' := he.2 ha
        rw [@Finset.mem_erase V₁ (Classical.decEq V₁)] at ha'
        rw [@Finset.mem_erase V₂ (Classical.decEq V₂)]
        exact ⟨fun h => ha'.1 (φ.injective h), Finset.mem_map.mpr ⟨a, ha'.2, rfl⟩⟩
      rw [mapVerts_inc, MultiHypergraph.induce_inc_of_mem he,
        MultiHypergraph.induce_inc_of_mem he2, mapVerts_inc]
    · have he2 : e ∉ ((mapVerts φ H).induce
          (@Finset.erase V₂ (Classical.decEq V₂) (mapVerts φ H).verts (φ v))).edges := by
        intro hmem
        apply he
        rw [MultiHypergraph.mem_induce_edges_iff] at hmem ⊢
        refine ⟨hmem.1, fun a ha => ?_⟩
        have hφa := hmem.2 (by rw [mapVerts_inc]; exact Finset.mem_map.mpr ⟨a, ha, rfl⟩)
        rw [@Finset.mem_erase V₂ (Classical.decEq V₂)] at hφa
        rw [@Finset.mem_erase V₁ (Classical.decEq V₁)]
        exact ⟨fun h => hφa.1 (congrArg φ h), H.inc_subset_verts hmem.1 ha⟩
      rw [mapVerts_inc, (H.induce _).inc_eq_empty_of_notMem he,
        ((mapVerts φ H).induce _).inc_eq_empty_of_notMem he2, Finset.map_empty]

theorem vertTreeSurv_mapVerts_iff {V₁ V₂ E : Type*} (φ : V₁ ↪ V₂) (H : MultiHypergraph V₁ E)
    (r : ℕ) (v : V₁) :
    VertTreeSurv (mapVerts φ H) r (φ v) ↔ VertTreeSurv H r v := by
  induction r generalizing H v with
  | zero => exact Iff.rfl
  | succ r ih =>
    rw [vertTreeSurv_succ_iff, vertTreeSurv_succ_iff, mapVerts_incEdges]
    constructor
    · rintro ⟨e, he, hall⟩
      refine ⟨e, he, fun u hu huv => ?_⟩
      have h1 := hall (φ u) (by rw [mapVerts_inc]; exact (Finset.mem_map' φ).mpr hu)
        (fun h => huv (φ.injective h))
      rw [← mapVerts_induce_erase] at h1
      exact (ih _ u).mp h1
    · rintro ⟨e, he, hall⟩
      refine ⟨e, he, fun y hy hyv => ?_⟩
      rw [mapVerts_inc, Finset.mem_map] at hy
      rcases hy with ⟨u, hu, rfl⟩
      rw [← mapVerts_induce_erase]
      exact (ih _ u).mpr (hall u hu (fun h => hyv (congrArg φ h)))

/-- Transport a `MultiHypergraph` along an injective edge map `ψ : E₁ ↪ E₂`. -/
noncomputable def mapEdges {V E₁ E₂ : Type*} (ψ : E₁ ↪ E₂) (H : MultiHypergraph V E₁) :
    MultiHypergraph V E₂ := by
  classical
  exact
    { verts := H.verts
      edges := H.edges.map ψ
      inc := fun e₂ => if h : ∃ e₁, ψ e₁ = e₂ then H.inc h.choose else ∅
      inc_subset_verts := fun e₂ he₂ => by
        rcases Finset.mem_map.mp he₂ with ⟨e₁, he₁, rfl⟩
        split_ifs with h
        · rw [ψ.injective h.choose_spec]
          exact H.inc_subset_verts he₁
        · exact absurd ⟨e₁, rfl⟩ h
      inc_eq_empty_of_notMem := fun e₂ he₂ => by
        split_ifs with h
        · rcases h with ⟨e₁, rfl⟩
          have hex' : ∃ e, ψ e = ψ e₁ := ⟨e₁, rfl⟩
          have hch : hex'.choose = e₁ := ψ.injective hex'.choose_spec
          have hnot : e₁ ∉ H.edges := fun hm => he₂ (Finset.mem_map.mpr ⟨e₁, hm, rfl⟩)
          rw [hch]
          exact H.inc_eq_empty_of_notMem hnot
        · rfl }

lemma mapEdges_verts {V E₁ E₂ : Type*} (ψ : E₁ ↪ E₂) (H : MultiHypergraph V E₁) :
    (mapEdges ψ H).verts = H.verts := by rfl

lemma mapEdges_edges {V E₁ E₂ : Type*} (ψ : E₁ ↪ E₂) (H : MultiHypergraph V E₁) :
    (mapEdges ψ H).edges = H.edges.map ψ := by rfl

lemma mapEdges_inc_apply {V E₁ E₂ : Type*} (ψ : E₁ ↪ E₂) (H : MultiHypergraph V E₁) (e₁ : E₁) :
    (mapEdges ψ H).inc (ψ e₁) = H.inc e₁ := by
  classical
  unfold mapEdges
  dsimp only
  split_ifs with h
  · rw [ψ.injective h.choose_spec]
  · exact absurd ⟨e₁, rfl⟩ h

lemma mapEdges_induce {V E₁ E₂ : Type*} (ψ : E₁ ↪ E₂) (H : MultiHypergraph V E₁) (S : Finset V) :
    mapEdges ψ (H.induce S) = (mapEdges ψ H).induce S := by
  apply MultiHypergraph.ext
  · simp [mapEdges_verts, MultiHypergraph.induce_verts]
  · ext e₂
    simp only [mapEdges_edges, MultiHypergraph.mem_induce_edges_iff, Finset.mem_map]
    constructor
    · rintro ⟨e₁, ⟨he₁, hsub⟩, rfl⟩
      rw [mapEdges_inc_apply]
      exact ⟨⟨e₁, he₁, rfl⟩, hsub⟩
    · rintro ⟨⟨e₁, he₁, rfl⟩, hsub⟩
      rw [mapEdges_inc_apply] at hsub
      exact ⟨e₁, ⟨he₁, hsub⟩, rfl⟩
  · funext e₂
    by_cases hex : ∃ e₁, ψ e₁ = e₂
    · rcases hex with ⟨e₁, rfl⟩
      rw [mapEdges_inc_apply]
      by_cases he₁ : e₁ ∈ (H.induce S).edges
      · have he₂ : ψ e₁ ∈ ((mapEdges ψ H).induce S).edges := by
          rw [MultiHypergraph.mem_induce_edges_iff] at he₁ ⊢
          rw [mapEdges_edges, mapEdges_inc_apply]
          exact ⟨(Finset.mem_map' ψ).mpr he₁.1, he₁.2⟩
        rw [MultiHypergraph.induce_inc_of_mem he₁, MultiHypergraph.induce_inc_of_mem he₂,
          mapEdges_inc_apply]
      · have he₂ : ψ e₁ ∉ ((mapEdges ψ H).induce S).edges := by
          intro hm
          apply he₁
          rw [MultiHypergraph.mem_induce_edges_iff] at hm ⊢
          rw [mapEdges_edges, Finset.mem_map', mapEdges_inc_apply] at hm
          exact hm
        rw [(H.induce S).inc_eq_empty_of_notMem he₁,
          ((mapEdges ψ H).induce S).inc_eq_empty_of_notMem he₂]
    · have hnot1 : e₂ ∉ (mapEdges ψ (H.induce S)).edges := by
        rw [mapEdges_edges, Finset.mem_map]
        rintro ⟨e₁, _, rfl⟩
        exact hex ⟨e₁, rfl⟩
      have hnot2 : e₂ ∉ ((mapEdges ψ H).induce S).edges := by
        intro hm
        rw [MultiHypergraph.mem_induce_edges_iff, mapEdges_edges, Finset.mem_map] at hm
        rcases hm.1 with ⟨e₁, _, rfl⟩
        exact hex ⟨e₁, rfl⟩
      rw [(mapEdges ψ (H.induce S)).inc_eq_empty_of_notMem hnot1,
        ((mapEdges ψ H).induce S).inc_eq_empty_of_notMem hnot2]

theorem vertTreeSurv_mapEdges_iff {V E₁ E₂ : Type*} (ψ : E₁ ↪ E₂) (H : MultiHypergraph V E₁)
    (r : ℕ) (v : V) :
    VertTreeSurv (mapEdges ψ H) r v ↔ VertTreeSurv H r v := by
  induction r generalizing H v with
  | zero => exact Iff.rfl
  | succ r ih =>
    rw [vertTreeSurv_succ_iff, vertTreeSurv_succ_iff]
    constructor
    · rintro ⟨e₂, he₂, hall⟩
      have ⟨he₂_edges, hv₂⟩ := MultiHypergraph.mem_incEdges_iff.mp he₂
      rw [mapEdges_edges, Finset.mem_map] at he₂_edges
      rcases he₂_edges with ⟨e₁, he₁, rfl⟩
      rw [mapEdges_inc_apply] at hv₂
      refine ⟨e₁, MultiHypergraph.mem_incEdges_iff.mpr ⟨he₁, hv₂⟩, fun u hu huv => ?_⟩
      have h1 := hall u (by rwa [mapEdges_inc_apply]) huv
      rw [mapEdges_verts, ← mapEdges_induce] at h1
      exact (ih _ u).mp h1
    · rintro ⟨e₁, he₁, hall⟩
      have ⟨he₁_edges, hv₁⟩ := MultiHypergraph.mem_incEdges_iff.mp he₁
      refine ⟨ψ e₁, MultiHypergraph.mem_incEdges_iff.mpr
        ⟨by rw [mapEdges_edges]; exact (Finset.mem_map' ψ).mpr he₁_edges,
          by rwa [mapEdges_inc_apply]⟩, fun u hu huv => ?_⟩
      rw [mapEdges_inc_apply] at hu
      rw [mapEdges_verts, ← mapEdges_induce]
      exact (ih _ u).mpr (hall u hu huv)

/-- Vertex reachability within `r` hyperedge hops in `H`. -/
@[expose] def HasVertexPath (H : MultiHypergraph V E) : ℕ → V → V → Prop
  | 0, u, w => u = w
  | r + 1, u, w =>
    HasVertexPath H r u w ∨ ∃ e ∈ H.incEdges u, ∃ x ∈ H.inc e, HasVertexPath H r x w

lemma hasVertexPath_zero_iff (H : MultiHypergraph V E) (u w : V) :
    HasVertexPath H 0 u w ↔ u = w := by rfl

lemma hasVertexPath_succ_iff (H : MultiHypergraph V E) (r : ℕ) (u w : V) :
    HasVertexPath H (r + 1) u w ↔
      HasVertexPath H r u w ∨ ∃ e ∈ H.incEdges u, ∃ x ∈ H.inc e, HasVertexPath H r x w := by rfl

lemma hasVertexPath_self (H : MultiHypergraph V E) (r : ℕ) (u : V) :
    HasVertexPath H r u u := by
  induction r with
  | zero => rfl
  | succ r ih => exact Or.inl ih

lemma HasVertexPath.mono_subhypergraph {H₁ H₂ : MultiHypergraph V E}
    (hsub : H₁.IsSubhypergraph H₂) {r : ℕ} {u w : V} (hp : HasVertexPath H₁ r u w) :
    HasVertexPath H₂ r u w := by
  induction r generalizing u with
  | zero => exact hp
  | succ r ih =>
    rcases hp with h0 | ⟨e, he, x, hx, hrest⟩
    · exact Or.inl (ih h0)
    · have he₁ : e ∈ H₁.edges := (MultiHypergraph.mem_incEdges_iff.mp he).1
      exact Or.inr ⟨e, hsub.incEdges_subset u he, x, (hsub.2.2 he₁) ▸ hx, ih hrest⟩

/-- **Locality of `VertTreeSurv`**: if `H₁` is a subhypergraph of `H₂`, every edge in
`H₂.edges \ H₁.edges` meeting `H₁.verts` only enters `H₁.verts` through `badVerts`, and no vertex
in `badVerts` is reachable from `u` within `r` hops in `H₁`, then `VertTreeSurv H₂ r u` holds iff
`VertTreeSurv H₁ r u` holds. -/
theorem vertTreeSurv_iff_of_no_escape {H₁ H₂ : MultiHypergraph V E}
    (hsub : H₁.IsSubhypergraph H₂) (badVerts : Finset V) {r : ℕ} {u : V}
    (hu : u ∈ H₁.verts)
    (hbdry : ∀ e ∈ H₂.edges, e ∉ H₁.edges → ∀ x ∈ H₂.inc e, x ∈ H₁.verts → x ∈ badVerts)
    (hno : ∀ w ∈ badVerts, ¬ HasVertexPath H₁ r u w) :
    VertTreeSurv H₂ r u ↔ VertTreeSurv H₁ r u := by
  constructor
  · intro hs
    induction r generalizing H₁ H₂ u with
    | zero => trivial
    | succ r ih =>
      rcases hs with ⟨e, he, hall⟩
      have ⟨he₂_edges, hu_e₂⟩ := MultiHypergraph.mem_incEdges_iff.mp he
      have he₁_edges : e ∈ H₁.edges := by
        by_contra hnot
        have hu_bad : u ∈ badVerts := hbdry e he₂_edges hnot u hu_e₂ hu
        exact hno u hu_bad (hasVertexPath_self H₁ (r + 1) u)
      have he_inc : H₁.inc e = H₂.inc e := hsub.2.2 he₁_edges
      have hu_e₁ : u ∈ H₁.inc e := he_inc ▸ hu_e₂
      refine ⟨e, MultiHypergraph.mem_incEdges_iff.mpr ⟨he₁_edges, hu_e₁⟩, fun x hx hxu => ?_⟩
      let H₁' := H₁.induce (@Finset.erase V (Classical.decEq V) H₁.verts u)
      let H₂' := H₂.induce (@Finset.erase V (Classical.decEq V) H₂.verts u)
      have hsub' : H₁'.IsSubhypergraph H₂' := by
        refine MultiHypergraph.isSubhypergraph_induce_of_isSubhypergraph
          ((H₁.isSubhypergraph_induce _).trans hsub) ?_
        intro y hy
        rw [MultiHypergraph.mem_induce_verts_iff] at hy
        rw [@Finset.mem_erase V (Classical.decEq V)] at hy ⊢
        exact ⟨hy.2.1, hsub.1 hy.1⟩
      have hx_verts : x ∈ H₁'.verts := by
        rw [MultiHypergraph.mem_induce_verts_iff, @Finset.mem_erase V (Classical.decEq V)]
        exact ⟨H₁.inc_subset_verts he₁_edges hx, hxu, H₁.inc_subset_verts he₁_edges hx⟩
      have hbdry' : ∀ f ∈ H₂'.edges, f ∉ H₁'.edges → ∀ y ∈ H₂'.inc f, y ∈ H₁'.verts →
          y ∈ badVerts := by
        intro f hf₂ hf₁ y hy_inc hy_verts
        have ⟨hf₂_edges, hf₂_sub⟩ := MultiHypergraph.mem_induce_edges_iff.mp hf₂
        have hf_not1 : f ∉ H₁.edges := by
          intro hm
          apply hf₁
          rw [MultiHypergraph.mem_induce_edges_iff]
          refine ⟨hm, fun z hz => ?_⟩
          have hz₂ : z ∈ H₂.inc f := (hsub.2.2 hm) ▸ hz
          have hz_er := hf₂_sub hz₂
          rw [@Finset.mem_erase V (Classical.decEq V)] at hz_er ⊢
          exact ⟨hz_er.1, H₁.inc_subset_verts hm hz⟩
        have hy_inc2 : y ∈ H₂.inc f := by
          rwa [MultiHypergraph.induce_inc_of_mem hf₂] at hy_inc
        have hy_verts1 : y ∈ H₁.verts := (MultiHypergraph.mem_induce_verts_iff.mp hy_verts).1
        exact hbdry f hf₂_edges hf_not1 y hy_inc2 hy_verts1
      have hno' : ∀ w ∈ badVerts, ¬ HasVertexPath H₁' r x w := by
        intro w hw hp
        apply hno w hw
        exact Or.inr ⟨e, MultiHypergraph.mem_incEdges_iff.mpr ⟨he₁_edges, hu_e₁⟩, x, hx,
          hp.mono_subhypergraph (H₁.isSubhypergraph_induce _)⟩
      exact ih hsub' hx_verts hbdry' hno' (hall x (he_inc ▸ hx) hxu)
  · exact VertTreeSurv.mono hsub

/-- Existence of a local witness cycle within edge-distance `r + 1` of edge `e₀`:
an injective chain of `L + 1` edges (`1 ≤ L ≤ r + 1`) starting at `e₀` with distinct connecting
vertices `v 0, ..., v (L - 1)` such that the final edge `f L` hits an earlier edge `f s` (`s < L`)
at some vertex `w`, either with `s + 1 < L` or with `s + 1 = L` and `w ≠ v (L - 1)`. -/
@[expose] def HasWitnessCycle (H : MultiHypergraph V E) (r : ℕ) (e₀ : E) : Prop :=
  ∃ (L : ℕ), 1 ≤ L ∧ L ≤ r + 1 ∧
    ∃ (f : Fin (L + 1) → E) (v : Fin L → V),
      Function.Injective f ∧ f 0 = e₀ ∧ (∀ i, f i ∈ H.edges) ∧
      Function.Injective v ∧
      (∀ i : Fin L, v i ∈ H.inc (f i.castSucc) ∧ v i ∈ H.inc (f i.succ)) ∧
      ∃ (s : Fin L) (w : V),
        w ∈ H.inc (f (Fin.last L)) ∧ w ∈ H.inc (f s.castSucc) ∧
        (s.val + 1 < L ∨ (s.val + 1 = L ∧ ∀ hlt : L - 1 < L, w ≠ v ⟨L - 1, hlt⟩))

private lemma snoc_injective {α : Type*} {n : ℕ} {f : Fin n → α} {x : α}
    (hf : Function.Injective f) (hx : ∀ i : Fin n, x ≠ f i) :
    Function.Injective (Fin.snoc (α := fun _ => α) f x) := by
  intro a b
  refine Fin.lastCases ?_ (fun a' => ?_) a <;> refine Fin.lastCases ?_ (fun b' => ?_) b
  · intro _; rfl
  · simp only [Fin.snoc_last, Fin.snoc_castSucc]
    intro hab
    exact absurd hab (hx b')
  · simp only [Fin.snoc_castSucc, Fin.snoc_last]
    intro hab
    exact absurd hab.symm (hx a')
  · simp only [Fin.snoc_castSucc]
    intro hab
    exact congrArg Fin.castSucc (hf hab)

private lemma snoc_zero {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) (x : α) :
    Fin.snoc (α := fun _ => α) f x 0 = f 0 := by
  change Fin.snoc (α := fun _ => α) f x (0 : Fin (n + 1)).castSucc = f 0
  simp

private lemma snoc_castSucc_succ {α : Type*} {n : ℕ} (f : Fin (n + 1) → α) (x : α) (a : Fin n) :
    Fin.snoc (α := fun _ => α) f x a.castSucc.succ = f a.succ := by
  have h : a.castSucc.succ = a.succ.castSucc := Fin.ext (by simp)
  rw [h, Fin.snoc_castSucc]

private lemma vertTreeSurv_along_path {H : MultiHypergraph V E} {r : ℕ} {e₀ : E}
    (hno : ¬ HasWitnessCycle H r e₀) :
    ∀ t k : ℕ, k + t ≤ r →
      ∀ (f : Fin (k + 1) → E) (v : Fin (k + 1) → V),
        Function.Injective f → f 0 = e₀ → (∀ i, f i ∈ H.edges) →
        Function.Injective v →
        (∀ i : Fin k, v i.castSucc ∈ H.inc (f i.castSucc) ∧ v i.castSucc ∈ H.inc (f i.succ)) →
        v (Fin.last k) ∈ H.inc (f (Fin.last k)) →
        f (Fin.last k) ∈ (peelIter H (t + 1)).edges →
        VertTreeSurv
          ((eraseEdge H e₀).induce
            (by classical exact H.verts \ Finset.image (fun i : Fin k => v i.castSucc) Finset.univ))
          (t + 1) (v (Fin.last k)) := by
  intro t
  induction t with
  | zero =>
    intro k hkt f v hf_inj hf0 hf_edges hv_inj hv_inc hv_last hpeel
    classical
    let F : Finset V := Finset.image (fun i : Fin k => v i.castSucc) Finset.univ
    have ⟨_, hall⟩ := mem_peelIter_succ_edges_iff.mp hpeel
    rcases hall (v (Fin.last k)) hv_last with ⟨e', he'_edges0, hne, hve'⟩
    have he'_edges : e' ∈ H.edges := by simpa using he'_edges0
    have he'_ne_prev : ∀ j : Fin (k + 1), e' ≠ f j := by
      intro j hEq
      subst hEq
      have hne' : j ≠ Fin.last k := fun h => hne (congrArg f h)
      have hjk : j.val < k :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h => hne' (Fin.ext h))
      apply hno
      refine ⟨k, by omega, by omega, f, fun i : Fin k => v i.castSucc, hf_inj, hf0, hf_edges,
        fun a b hab => Fin.castSucc_injective k (hv_inj hab), hv_inc,
        ⟨j.val, hjk⟩, v (Fin.last k), hv_last, hve', ?_⟩
      by_cases hj1 : j.val + 1 < k
      · exact Or.inl hj1
      · refine Or.inr ⟨by dsimp; omega, fun hlt heq_v => ?_⟩
        have hlast_eq : Fin.last k = (⟨k - 1, hlt⟩ : Fin k).castSucc := hv_inj heq_v
        have hval := congrArg Fin.val hlast_eq
        simp at hval
        omega
    have he'_ne_e0 : e' ≠ e₀ := hf0 ▸ he'_ne_prev 0
    have he'_disj_F : ∀ x ∈ H.inc e', x ∉ F := by
      intro x hx hxF
      rcases Finset.mem_image.mp hxF with ⟨i, _, rfl⟩
      apply hno
      let f' : Fin (k + 2) → E := Fin.snoc (α := fun _ => E) f e'
      let v' : Fin (k + 1) → V := v
      have hf'_inj : Function.Injective f' := snoc_injective hf_inj he'_ne_prev
      have hf'0 : f' 0 = e₀ := (snoc_zero f e').trans hf0
      have hf'_edges : ∀ a, f' a ∈ H.edges := fun a =>
        Fin.lastCases (by simpa [f'] using he'_edges) (fun a' => by simpa [f'] using hf_edges a') a
      have hv'_inc :
          ∀ a : Fin (k + 1), v' a ∈ H.inc (f' a.castSucc) ∧ v' a ∈ H.inc (f' a.succ) := by
        intro a
        refine Fin.lastCases ?_ (fun a' => ?_) a
        · simp [f', v', hv_last, hve']
        · have h1 : f' a'.castSucc.castSucc = f a'.castSucc := by simp [f']
          have h2 : f' a'.castSucc.succ = f a'.succ := snoc_castSucc_succ f e' a'
          rw [h1, h2]
          exact hv_inc a'
      refine ⟨k + 1, by omega, by omega, f', v', hf'_inj, hf'0, hf'_edges, hv_inj, hv'_inc,
        i.castSucc, v i.castSucc, by simpa [f'] using hx, ?_, Or.inl (by simp)⟩
      have h1 : f' i.castSucc.castSucc = f i.castSucc := by simp [f']
      rw [h1]
      exact (hv_inc i).1
    have he'_sub : (eraseEdge H e₀).inc e' ⊆ H.verts \ F := by
      rw [eraseEdge_inc_of_ne he'_ne_e0]
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨H.inc_subset_verts he'_edges hx, he'_disj_F x hx⟩
    have he'_ind : e' ∈ ((eraseEdge H e₀).induce (H.verts \ F)).edges := by
      rw [MultiHypergraph.mem_induce_edges_iff, mem_eraseEdge_edges_iff]
      exact ⟨⟨he'_ne_e0, he'_edges⟩, he'_sub⟩
    have he'_mem : e' ∈ ((eraseEdge H e₀).induce (H.verts \ F)).incEdges (v (Fin.last k)) := by
      rw [MultiHypergraph.mem_incEdges_iff]
      refine ⟨he'_ind, ?_⟩
      rw [MultiHypergraph.induce_inc_of_mem he'_ind, eraseEdge_inc_of_ne he'_ne_e0]
      exact hve'
    rw [vertTreeSurv_succ_iff]
    exact ⟨e', he'_mem, fun _ _ _ => trivial⟩
  | succ t ih =>
    intro k hkt f v hf_inj hf0 hf_edges hv_inj hv_inc hv_last hpeel
    classical
    let F : Finset V := Finset.image (fun i : Fin k => v i.castSucc) Finset.univ
    have ⟨_, hall⟩ := mem_peelIter_succ_edges_iff.mp hpeel
    rcases hall (v (Fin.last k)) hv_last with ⟨e', he'_peel, hne, hve'⟩
    have he'_edges : e' ∈ H.edges := (isSubhypergraph_peelIter H (t + 1)).2.1 he'_peel
    have he'_ne_prev : ∀ j : Fin (k + 1), e' ≠ f j := by
      intro j hEq
      subst hEq
      have hne' : j ≠ Fin.last k := fun h => hne (congrArg f h)
      have hjk : j.val < k :=
        Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp j.isLt) (fun h => hne' (Fin.ext h))
      apply hno
      refine ⟨k, by omega, by omega, f, fun i : Fin k => v i.castSucc, hf_inj, hf0, hf_edges,
        fun a b hab => Fin.castSucc_injective k (hv_inj hab), hv_inc,
        ⟨j.val, hjk⟩, v (Fin.last k), hv_last, hve', ?_⟩
      by_cases hj1 : j.val + 1 < k
      · exact Or.inl hj1
      · refine Or.inr ⟨by dsimp; omega, fun hlt heq_v => ?_⟩
        have hlast_eq : Fin.last k = (⟨k - 1, hlt⟩ : Fin k).castSucc := hv_inj heq_v
        have hval := congrArg Fin.val hlast_eq
        simp at hval
        omega
    have he'_ne_e0 : e' ≠ e₀ := hf0 ▸ he'_ne_prev 0
    have he'_disj_F : ∀ x ∈ H.inc e', x ∉ F := by
      intro x hx hxF
      rcases Finset.mem_image.mp hxF with ⟨i, _, rfl⟩
      apply hno
      let f' : Fin (k + 2) → E := Fin.snoc (α := fun _ => E) f e'
      let v' : Fin (k + 1) → V := v
      have hf'_inj : Function.Injective f' := snoc_injective hf_inj he'_ne_prev
      have hf'0 : f' 0 = e₀ := (snoc_zero f e').trans hf0
      have hf'_edges : ∀ a, f' a ∈ H.edges := fun a =>
        Fin.lastCases (by simpa [f'] using he'_edges) (fun a' => by simpa [f'] using hf_edges a') a
      have hv'_inc :
          ∀ a : Fin (k + 1), v' a ∈ H.inc (f' a.castSucc) ∧ v' a ∈ H.inc (f' a.succ) := by
        intro a
        refine Fin.lastCases ?_ (fun a' => ?_) a
        · simp [f', v', hv_last, hve']
        · have h1 : f' a'.castSucc.castSucc = f a'.castSucc := by simp [f']
          have h2 : f' a'.castSucc.succ = f a'.succ := snoc_castSucc_succ f e' a'
          rw [h1, h2]
          exact hv_inc a'
      refine ⟨k + 1, by omega, by omega, f', v', hf'_inj, hf'0, hf'_edges, hv_inj, hv'_inc,
        i.castSucc, v i.castSucc, by simpa [f'] using hx, ?_, Or.inl (by simp)⟩
      have h1 : f' i.castSucc.castSucc = f i.castSucc := by simp [f']
      rw [h1]
      exact (hv_inc i).1
    have he'_sub : (eraseEdge H e₀).inc e' ⊆ H.verts \ F := by
      rw [eraseEdge_inc_of_ne he'_ne_e0]
      intro x hx
      exact Finset.mem_sdiff.mpr ⟨H.inc_subset_verts he'_edges hx, he'_disj_F x hx⟩
    have he'_ind : e' ∈ ((eraseEdge H e₀).induce (H.verts \ F)).edges := by
      rw [MultiHypergraph.mem_induce_edges_iff, mem_eraseEdge_edges_iff]
      exact ⟨⟨he'_ne_e0, he'_edges⟩, he'_sub⟩
    have he'_mem : e' ∈ ((eraseEdge H e₀).induce (H.verts \ F)).incEdges (v (Fin.last k)) := by
      rw [MultiHypergraph.mem_incEdges_iff]
      refine ⟨he'_ind, ?_⟩
      rw [MultiHypergraph.induce_inc_of_mem he'_ind, eraseEdge_inc_of_ne he'_ne_e0]
      exact hve'
    rw [vertTreeSurv_succ_iff]
    refine ⟨e', he'_mem, fun u hu huv => ?_⟩
    rw [MultiHypergraph.induce_inc_of_mem he'_ind, eraseEdge_inc_of_ne he'_ne_e0] at hu
    have hu_not_F : u ∉ F := he'_disj_F u hu
    let f' : Fin (k + 2) → E := Fin.snoc (α := fun _ => E) f e'
    let v' : Fin (k + 2) → V := Fin.snoc (α := fun _ => V) v u
    have hf'_inj : Function.Injective f' := snoc_injective hf_inj he'_ne_prev
    have hf'0 : f' 0 = e₀ := (snoc_zero f e').trans hf0
    have hf'_edges : ∀ a, f' a ∈ H.edges := fun a =>
      Fin.lastCases (by simpa [f'] using he'_edges) (fun a' => by simpa [f'] using hf_edges a') a
    have hu_ne_v : ∀ a : Fin (k + 1), u ≠ v a := fun a =>
      Fin.lastCases huv (fun a' hEq =>
        hu_not_F (Finset.mem_image.mpr ⟨a', Finset.mem_univ _, hEq.symm⟩)) a
    have hv'_inj : Function.Injective v' := snoc_injective hv_inj hu_ne_v
    have hv'_inc :
        ∀ a : Fin (k + 1), v' a.castSucc ∈ H.inc (f' a.castSucc) ∧
          v' a.castSucc ∈ H.inc (f' a.succ) := by
      intro a
      refine Fin.lastCases ?_ (fun a' => ?_) a
      · simp [f', v', hv_last, hve']
      · have h1 : f' a'.castSucc.castSucc = f a'.castSucc := by simp [f']
        have h2 : f' a'.castSucc.succ = f a'.succ := snoc_castSucc_succ f e' a'
        have h3 : v' a'.castSucc.castSucc = v a'.castSucc := by simp [v']
        rw [h1, h2, h3]
        exact hv_inc a'
    have hstep := ih (k + 1) (by omega) f' v' hf'_inj hf'0 hf'_edges hv'_inj hv'_inc
      (by simpa [f', v'] using hu) (by simpa [f'] using he'_peel)
    have hEq_G :
        ((eraseEdge H e₀).induce (H.verts \ F)).induce
          (@Finset.erase V (Classical.decEq V)
            (((eraseEdge H e₀).induce (H.verts \ F)).verts) (v (Fin.last k))) =
        (eraseEdge H e₀).induce
          (H.verts \ Finset.image (fun i : Fin (k + 1) => v' i.castSucc) Finset.univ) := by
      have hsub_sets :
          @Finset.erase V (Classical.decEq V)
            (((eraseEdge H e₀).induce (H.verts \ F)).verts) (v (Fin.last k)) ⊆ H.verts \ F := by
        intro x hx
        rw [@Finset.mem_erase V (Classical.decEq V), MultiHypergraph.mem_induce_verts_iff] at hx
        exact hx.2.2
      rw [MultiHypergraph.induce_induce hsub_sets]
      congr 1
      ext x
      rw [@Finset.mem_erase V (Classical.decEq V), MultiHypergraph.mem_induce_verts_iff,
        eraseEdge_verts, Finset.mem_sdiff, Finset.mem_sdiff]
      constructor
      · rintro ⟨hxne, hxV, _, hxnotF⟩
        refine ⟨hxV, ?_⟩
        intro hximg
        rcases Finset.mem_image.mp hximg with ⟨i, _, hi_eq⟩
        revert hi_eq
        refine Fin.lastCases ?_ (fun i' => ?_) i
        · intro hi_eq
          simp only [v', Fin.snoc_castSucc] at hi_eq
          exact hxne hi_eq.symm
        · intro hi_eq
          simp only [v', Fin.snoc_castSucc] at hi_eq
          exact hxnotF (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, hi_eq⟩)
      · rintro ⟨hxV, hxnot⟩
        have hxne : x ≠ v (Fin.last k) := by
          intro hEq
          apply hxnot
          exact Finset.mem_image.mpr ⟨Fin.last k, Finset.mem_univ _, by simp [v', hEq]⟩
        have hxnotF : x ∉ F := by
          intro hxF
          rcases Finset.mem_image.mp hxF with ⟨i, _, rfl⟩
          apply hxnot
          exact Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, by simp [v']⟩
        exact ⟨hxne, hxV, hxV, hxnotF⟩
    rw [hEq_G]
    simpa [v'] using hstep

/-- **Deterministic acyclic-peeling theorem**: if `e₀ ∈ (peelIter H r).edges` and `H` has no
witness cycle within edge-distance `r` of `e₀`, then every vertex `v ∈ H.inc e₀` satisfies
`VertTreeSurv (eraseEdge H e₀) r v`. -/
theorem vertTreeSurv_of_mem_peelIter_of_no_witnessCycle {H : MultiHypergraph V E} {r : ℕ}
    {e₀ : E} (hpeel : e₀ ∈ (peelIter H r).edges) (hno : ¬ HasWitnessCycle H r e₀)
    {v : V} (hv : v ∈ H.inc e₀) :
    VertTreeSurv (eraseEdge H e₀) r v := by
  cases r with
  | zero => trivial
  | succ r =>
    classical
    have hno' : ¬ HasWitnessCycle H r e₀ := by
      intro ⟨L, hL1, hL2, rest⟩
      exact hno ⟨L, hL1, by omega, rest⟩
    have he₀_edges : e₀ ∈ H.edges := (isSubhypergraph_peelIter H (r + 1)).2.1 hpeel
    have hres := vertTreeSurv_along_path hno' r 0 (by omega) (fun _ => e₀) (fun _ => v)
      (fun a b _ => Fin.ext (by omega)) rfl (fun _ => he₀_edges)
      (fun a b _ => Fin.ext (by omega)) (fun i => i.elim0) hv hpeel
    have hEq :
        (eraseEdge H e₀).induce
          (H.verts \ Finset.image (fun i : Fin 0 => v) Finset.univ) =
        eraseEdge H e₀ := by
      have hemp : (Finset.image (fun i : Fin 0 => v) Finset.univ) = ∅ := by simp
      rw [hemp, Finset.sdiff_empty, ← eraseEdge_verts H e₀, MultiHypergraph.induce_verts_self]
    rwa [hEq] at hres

end TreeSurvival

end Papers.arxiv_2302_05245
