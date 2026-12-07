module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alkida Balliu, Janne H. Korhonen, Fabian
   Kuhn, Henrik Lievonen, Dennis Olivetti, Shreyas Pai, Ami Paz, Joel Rybicki, Stefan Schmid,
   Jan Studený, Jukka Suomela, Jara Uitto, "Sinkless Orientation Made Simple", arXiv:2108.02655,
   https://arxiv.org/abs/2108.02655. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2108_02655.Defs

import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Global and Cluster Sinkless Orientation Constructions

This module formalizes the global sinkless orientation algorithm described in Section 1.1 of
Alkida Balliu et al., *Sinkless Orientation Made Simple* (`arXiv:2108.02655`, `main.tex:75-76`),
together with reusable rooted and cycle-directed orientation routines for connected graphs and
clusters (used both for the `K_{5,5}` witness in `LowerBound.lean` and for intra-cluster
orientation in `UpperBound.lean`).

## Main definitions

- `Papers.arxiv_2108_02655.orientTowardRoot`: orient a graph towards a root vertex by decreasing
  graph distance, breaking ties by vertex ID.
- `Papers.arxiv_2108_02655.orientTowardCycle`: orient a cycle consistently and all remaining
  edges towards the cycle by decreasing distance.
- `Papers.arxiv_2108_02655.globalSinklessOrient`: component-wise global sinkless orientation on
  any finite simple graph.

## Main results

- `Papers.arxiv_2108_02655.orientTowardRoot_isLocalOrientation`,
  `Papers.arxiv_2108_02655.orientTowardRoot_exists_out`: consistency and non-sink property of
  rooted BFS orientation on connected graphs.
- `Papers.arxiv_2108_02655.orientTowardCycle_isLocalOrientation`,
  `Papers.arxiv_2108_02655.orientTowardCycle_exists_out`: consistency and everywhere-outgoing
  property of cycle-directed orientation on connected graphs with a cycle.
- `Papers.arxiv_2108_02655.globalSinklessOrient_valid`: every finite simple graph admits a valid
  sinkless orientation (`main.tex:75-76`).
-/

public section

namespace Papers.arxiv_2108_02655

open SimpleGraph

/-! ### Orienting a connected graph towards a root vertex -/

/-- Orient every edge of `G` towards a root vertex `r` by decreasing `G.edist r ·`, breaking ties
by orienting from larger to smaller `id`. -/
noncomputable def orientTowardRoot {V : Type*} (G : SimpleGraph V) (id : V → ℕ) (r : V)
    (u : V) (k : ℕ) : EdgeDir := by
  classical
  exact if h : ∃ w : V, id w = k then
    let w := h.choose
    if G.edist r w < G.edist r u then .out
    else if G.edist r u < G.edist r w then .in
    else if id w < id u then .out
    else .in
  else .in

theorem orientTowardRoot_apply_id {V : Type*} (G : SimpleGraph V) {id : V → ℕ}
    (hid : Function.Injective id) (r u w : V) :
    orientTowardRoot G id r u (id w) =
      if G.edist r w < G.edist r u then .out
      else if G.edist r u < G.edist r w then .in
      else if id w < id u then .out
      else .in := by
  classical
  have hex : ∃ w' : V, id w' = id w := ⟨w, rfl⟩
  simp only [orientTowardRoot, hex, ↓reduceDIte]
  have heq : hex.choose = w := hid hex.choose_spec
  rw [heq]

/-- `orientTowardRoot` is always a consistent local orientation when `id` is injective. -/
theorem orientTowardRoot_isLocalOrientation {V : Type*} (G : SimpleGraph V) {id : V → ℕ}
    (hid : Function.Injective id) (r : V) :
    IsLocalOrientation G id (orientTowardRoot G id r) := by
  rw [isLocalOrientation_iff]
  intro u v huv
  rw [orientTowardRoot_apply_id G hid r u v, orientTowardRoot_apply_id G hid r v u]
  rcases lt_trichotomy (G.edist r v) (G.edist r u) with hlt | heq | hgt
  · have hnot : ¬ G.edist r u < G.edist r v := not_lt.2 hlt.le
    simp [hlt, hnot]
  · have h1 : ¬ G.edist r v < G.edist r u := by rw [heq]; exact lt_irrefl _
    have h2 : ¬ G.edist r u < G.edist r v := by rw [heq]; exact lt_irrefl _
    have hne : id v ≠ id u := fun h => huv.ne.symm (hid h)
    rcases lt_or_gt_of_ne hne with hil | hig
    · have hnot : ¬ id u < id v := not_lt.2 hil.le
      simp [h1, h2, hil, hnot]
    · have hnot : ¬ id v < id u := not_lt.2 hig.le
      simp [h1, h2, hig, hnot]
  · have hnot : ¬ G.edist r v < G.edist r u := not_lt.2 hgt.le
    simp [hgt, hnot]

/-- In a connected graph, every vertex `u ≠ r` has an outgoing edge under `orientTowardRoot`. -/
theorem orientTowardRoot_exists_out {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {id : V → ℕ} (hid : Function.Injective id) (r u : V) (hu : u ≠ r) :
    ∃ w : V, G.Adj u w ∧ orientTowardRoot G id r u (id w) = .out := by
  obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_edist r u
  cases hrev : p.reverse with
  | nil =>
    have : p.length = 0 := by
      have hlen := congrArg Walk.length hrev
      simp only [Walk.length_reverse, Walk.length_nil] at hlen
      exact hlen
    exact absurd (Walk.eq_of_length_eq_zero this).symm hu
  | @cons _ w _ hadj q =>
    have hqlen : q.length + 1 = p.length := by
      have hlen := congrArg Walk.length hrev
      simp only [Walk.length_reverse, Walk.length_cons] at hlen
      exact hlen.symm
    have hdw_le : G.edist r w ≤ (q.length : ℕ∞) := by
      have hle := G.edist_le q.reverse
      rwa [Walk.length_reverse] at hle
    have hlt : G.edist r w < G.edist r u := by
      rw [← hp, ← hqlen]
      exact hdw_le.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self q.length))
    refine ⟨w, hadj, ?_⟩
    rw [orientTowardRoot_apply_id G hid r u w]
    simp [hlt]

/-! ### Orienting a connected graph towards a cycle -/

/-- Extended distance from a vertex `x` to the vertex set of a walk `c`. -/
noncomputable def edistToWalk {V : Type*} {G : SimpleGraph V} {a : V}
    (c : G.Walk a a) (x : V) : ℕ∞ :=
  ⨅ z ∈ c.support, G.edist x z

private lemma edistToWalk_le_of_mem {V : Type*} {G : SimpleGraph V} {a : V}
    (c : G.Walk a a) {x z : V} (hz : z ∈ c.support) :
    edistToWalk c x ≤ G.edist x z :=
  iInf₂_le z hz

private lemma exists_mem_support_edist_eq_edistToWalk {V : Type*} {G : SimpleGraph V} {a : V}
    (c : G.Walk a a) (x : V) :
    ∃ z ∈ c.support, G.edist x z = edistToWalk c x := by
  classical
  let s : Finset V := c.support.toFinset
  have hs : s.Nonempty := ⟨a, List.mem_toFinset.2 (Walk.start_mem_support c)⟩
  obtain ⟨z, hz, hmin⟩ := s.exists_min_image (fun y => G.edist x y) hs
  have hzc : z ∈ c.support := List.mem_toFinset.1 hz
  refine ⟨z, hzc, le_antisymm ?_ (edistToWalk_le_of_mem c hzc)⟩
  refine le_iInf fun y => le_iInf fun hy => ?_
  exact hmin y (List.mem_toFinset.2 hy)

private lemma exists_dart_fst_eq_of_mem_support {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) (hne : ¬ p.Nil) :
    ∀ x ∈ p.support, x = b ∨ ∃ d ∈ p.darts, d.fst = x := by
  induction p with
  | nil => exact absurd Walk.Nil.nil hne
  | @cons u v b huv q ih =>
    intro x hx
    simp only [Walk.support_cons, List.mem_cons] at hx
    rcases hx with hxu | hxq
    · exact Or.inr ⟨⟨(u, v), huv⟩, List.mem_cons_self .., hxu.symm⟩
    · cases q with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hxq
        exact Or.inl hxq
      | cons hvw q' =>
        rcases ih (by simp) x hxq with rfl | ⟨d, hd, hfst⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨d, List.mem_cons_of_mem _ hd, hfst⟩

private lemma exists_dart_fst_eq_of_cycle {V : Type*} {G : SimpleGraph V} {a : V}
    {c : G.Walk a a} (hc : c.IsCycle) {x : V} (hx : x ∈ c.support) :
    ∃ d ∈ c.darts, d.fst = x := by
  rcases exists_dart_fst_eq_of_mem_support c (fun h => hc.ne_nil (Walk.eq_nil_iff_nil.2 h)) x hx
    with hxa | h
  · subst hxa
    cases c with
    | nil => exact absurd rfl hc.ne_nil
    | @cons _ v _ hav q =>
      exact ⟨⟨(x, v), hav⟩, List.mem_cons_self .., rfl⟩
  · exact h

private lemma not_mem_darts_symm_of_isCycle {V : Type*} {G : SimpleGraph V} {a : V}
    {c : G.Walk a a} (hc : c.IsCycle) {d : G.Dart} (hd : d ∈ c.darts) :
    d.symm ∉ c.darts := by
  intro hsymm
  have hne : d ≠ d.symm := fun h => by
    have := congrArg (fun x : G.Dart => x.fst) h
    exact d.adj.ne this
  have hnodup_edges : (c.darts.map Dart.edge).Nodup := by
    simpa [Walk.edges] using hc.edges_nodup
  have hnodup_darts : c.darts.Nodup := List.Nodup.of_map Dart.edge hnodup_edges
  have hinj := (List.nodup_map_iff_inj_on hnodup_darts).1 hnodup_edges
  exact hne (hinj d hd d.symm hsymm (Dart.edge_symm d).symm)

private lemma mem_darts_or_symm_of_mem_edges {V : Type*} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) {u w : V} (hadj : G.Adj u w) (he : s(u, w) ∈ p.edges) :
    (⟨(u, w), hadj⟩ : G.Dart) ∈ p.darts ∨ (⟨(w, u), hadj.symm⟩ : G.Dart) ∈ p.darts := by
  simp only [Walk.edges, List.mem_map] at he
  obtain ⟨d, hd, hde⟩ := he
  rcases d with ⟨⟨x, y⟩, hxy⟩
  change s(x, y) = s(u, w) at hde
  rw [Sym2.eq_iff] at hde
  rcases hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl hd
  · exact Or.inr hd

/-- Orient a graph containing a cycle `c`: edges on `c` follow the cyclic direction of `c`, and all
remaining edges are oriented towards `c` by decreasing `edistToWalk c`, breaking ties by `id`. -/
noncomputable def orientTowardCycle {V : Type*} (G : SimpleGraph V) (id : V → ℕ) {a : V}
    (c : G.Walk a a) (u : V) (k : ℕ) : EdgeDir := by
  classical
  exact if h : ∃ w : V, id w = k then
    let w := h.choose
    if hadj : G.Adj u w then
      if s(u, w) ∈ c.edges then
        if (⟨(u, w), hadj⟩ : G.Dart) ∈ c.darts then .out else .in
      else if edistToWalk c w < edistToWalk c u then .out
      else if edistToWalk c u < edistToWalk c w then .in
      else if id w < id u then .out
      else .in
    else .in
  else .in

private lemma orientTowardCycle_apply_adj {V : Type*} (G : SimpleGraph V) {id : V → ℕ}
    (hid : Function.Injective id) {a : V} (c : G.Walk a a) {u w : V} (hadj : G.Adj u w) :
    orientTowardCycle G id c u (id w) =
      @ite _ (s(u, w) ∈ c.edges) (Classical.propDecidable _)
        (@ite _ ((⟨(u, w), hadj⟩ : G.Dart) ∈ c.darts) (Classical.propDecidable _) .out .in)
        (@ite _ (edistToWalk c w < edistToWalk c u) (Classical.propDecidable _) .out
          (@ite _ (edistToWalk c u < edistToWalk c w) (Classical.propDecidable _) .in
            (if id w < id u then .out else .in))) := by
  classical
  have hex : ∃ w' : V, id w' = id w := ⟨w, rfl⟩
  simp only [orientTowardCycle, hex, ↓reduceDIte]
  have heq : hex.choose = w := hid hex.choose_spec
  have hadj' : G.Adj u hex.choose := heq.symm ▸ hadj
  simp only [hadj', ↓reduceDIte]
  revert hadj'
  rw [heq]
  intro _
  split_ifs <;> rfl

private lemma orientTowardCycle_eq_out_of_mem_darts {V : Type*} (G : SimpleGraph V) {id : V → ℕ}
    (hid : Function.Injective id) {a : V} (c : G.Walk a a) {u w : V} (hadj : G.Adj u w)
    (he : s(u, w) ∈ c.edges) (hd : (⟨(u, w), hadj⟩ : G.Dart) ∈ c.darts) :
    orientTowardCycle G id c u (id w) = .out := by
  rw [orientTowardCycle_apply_adj G hid c hadj]
  simp [he, hd]

private lemma orientTowardCycle_eq_in_of_not_mem_darts {V : Type*} (G : SimpleGraph V) {id : V → ℕ}
    (hid : Function.Injective id) {a : V} (c : G.Walk a a) {u w : V} (hadj : G.Adj u w)
    (he : s(u, w) ∈ c.edges) (hd : (⟨(u, w), hadj⟩ : G.Dart) ∉ c.darts) :
    orientTowardCycle G id c u (id w) = .in := by
  rw [orientTowardCycle_apply_adj G hid c hadj]
  simp [he, hd]

private lemma orientTowardCycle_eq_of_not_mem_edges {V : Type*} (G : SimpleGraph V) {id : V → ℕ}
    (hid : Function.Injective id) {a : V} (c : G.Walk a a) {u w : V} (hadj : G.Adj u w)
    (he : s(u, w) ∉ c.edges) :
    orientTowardCycle G id c u (id w) =
      if edistToWalk c w < edistToWalk c u then .out
      else if edistToWalk c u < edistToWalk c w then .in
      else if id w < id u then .out
      else .in := by
  classical
  rw [orientTowardCycle_apply_adj G hid c hadj]
  simp only [he, ↓reduceIte]
  split_ifs <;> rfl

/-- `orientTowardCycle` is a consistent local orientation whenever `c` is a cycle and `id` is
injective. -/
theorem orientTowardCycle_isLocalOrientation {V : Type*} (G : SimpleGraph V) {id : V → ℕ}
    (hid : Function.Injective id) {a : V} {c : G.Walk a a} (hc : c.IsCycle) :
    IsLocalOrientation G id (orientTowardCycle G id c) := by
  rw [isLocalOrientation_iff]
  intro u v huv
  by_cases he : s(u, v) ∈ c.edges
  · have he' : s(v, u) ∈ c.edges := by rwa [Sym2.eq_swap]
    rcases mem_darts_or_symm_of_mem_edges c huv he with hd | hds
    · have hnot : (⟨(v, u), huv.symm⟩ : G.Dart) ∉ c.darts :=
        not_mem_darts_symm_of_isCycle hc hd
      rw [orientTowardCycle_eq_out_of_mem_darts G hid c huv he hd,
        orientTowardCycle_eq_in_of_not_mem_darts G hid c huv.symm he' hnot]
      rfl
    · have hnot : (⟨(u, v), huv⟩ : G.Dart) ∉ c.darts := fun hd =>
        not_mem_darts_symm_of_isCycle hc hd hds
      rw [orientTowardCycle_eq_in_of_not_mem_darts G hid c huv he hnot,
        orientTowardCycle_eq_out_of_mem_darts G hid c huv.symm he' hds]
      rfl
  · have he' : s(v, u) ∉ c.edges := by rwa [Sym2.eq_swap]
    rw [orientTowardCycle_eq_of_not_mem_edges G hid c huv he,
      orientTowardCycle_eq_of_not_mem_edges G hid c huv.symm he']
    rcases lt_trichotomy (edistToWalk c v) (edistToWalk c u) with hlt | heq | hgt
    · have hnot : ¬ edistToWalk c u < edistToWalk c v := not_lt.2 hlt.le
      simp [hlt, hnot]
    · have h1 : ¬ edistToWalk c v < edistToWalk c u := by rw [heq]; exact lt_irrefl _
      have h2 : ¬ edistToWalk c u < edistToWalk c v := by rw [heq]; exact lt_irrefl _
      have hne : id v ≠ id u := fun h => huv.ne.symm (hid h)
      rcases lt_or_gt_of_ne hne with hil | hig
      · have hnot : ¬ id u < id v := not_lt.2 hil.le
        simp [h1, h2, hil, hnot]
      · have hnot : ¬ id v < id u := not_lt.2 hig.le
        simp [h1, h2, hig, hnot]
    · have hnot : ¬ edistToWalk c v < edistToWalk c u := not_lt.2 hgt.le
      simp [hgt, hnot]

/-- In a connected graph containing a cycle `c`, EVERY vertex has an outgoing edge under
`orientTowardCycle`. -/
theorem orientTowardCycle_exists_out {V : Type*} {G : SimpleGraph V} (hconn : G.Connected)
    {id : V → ℕ} (hid : Function.Injective id) {a : V} {c : G.Walk a a} (hc : c.IsCycle) (u : V) :
    ∃ w : V, G.Adj u w ∧ orientTowardCycle G id c u (id w) = .out := by
  by_cases hu : u ∈ c.support
  · obtain ⟨d, hd, hfst⟩ := exists_dart_fst_eq_of_cycle hc hu
    rcases d with ⟨⟨x, w⟩, hxw⟩
    dsimp only at hfst
    subst hfst
    have hedge : s(x, w) ∈ c.edges := by
      simp only [Walk.edges, List.mem_map]
      exact ⟨⟨(x, w), hxw⟩, hd, rfl⟩
    exact ⟨w, hxw, orientTowardCycle_eq_out_of_mem_darts G hid c hxw hedge hd⟩
  · obtain ⟨z, hz, hdz⟩ := exists_mem_support_edist_eq_edistToWalk c u
    have huz : u ≠ z := fun h => hu (h ▸ hz)
    obtain ⟨p, hp⟩ := hconn.exists_walk_length_eq_edist u z
    cases p with
    | nil => exact absurd rfl huz
    | @cons _ w _ huw q =>
      have hlt : edistToWalk c w < edistToWalk c u := by
        have hdw : edistToWalk c w ≤ (q.length : ℕ∞) :=
          (edistToWalk_le_of_mem c hz).trans (G.edist_le q)
        rw [← hdz, ← hp, Walk.length_cons]
        exact hdw.trans_lt (Nat.cast_lt.mpr (Nat.lt_succ_self q.length))
      have hne : s(u, w) ∉ c.edges := fun he => hu (Walk.fst_mem_support_of_mem_edges c he)
      refine ⟨w, huw, ?_⟩
      rw [orientTowardCycle_eq_of_not_mem_edges G hid c huw hne]
      simp [hlt]

/-! ### Global sinkless orientation of any finite graph (`main.tex`, §1.1) -/

/-- A valid sinkless orientation exists on every connected finite simple graph
(`main.tex:75-76`). -/
theorem exists_sinkless_of_connected {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hconn : G.Connected) {id : V → ℕ} (hid : Function.Injective id) :
    ∃ out : V → ℕ → EdgeDir, IsLocalSinklessOrientation G id out := by
  classical
  by_cases hacyc : G.IsAcyclic
  · have htree : G.IsTree := ⟨hconn, hacyc⟩
    by_cases hsub : Subsingleton V
    · refine ⟨orientTowardRoot G id hconn.nonempty.some,
        (isLocalSinklessOrientation_iff G id _).2
          ⟨orientTowardRoot_isLocalOrientation G hid _, fun v hdeg => ?_⟩⟩
      have hle : G.degree v ≤ Fintype.card V - 1 := by
        have := G.degree_lt_card_verts v
        omega
      have hcard : Fintype.card V ≤ 1 := Fintype.card_le_one_iff_subsingleton.2 hsub
      omega
    · have : Nontrivial V := not_subsingleton_iff_nontrivial.1 hsub
      obtain ⟨r, hr⟩ := htree.exists_vert_degree_one_of_nontrivial
      refine ⟨orientTowardRoot G id r,
        (isLocalSinklessOrientation_iff G id _).2
          ⟨orientTowardRoot_isLocalOrientation G hid r, fun v hdeg => ?_⟩⟩
      have hvr : v ≠ r := by
        rintro rfl
        omega
      exact orientTowardRoot_exists_out hconn hid r v hvr
  · obtain ⟨a, c, hc⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.1 hacyc
    exact ⟨orientTowardCycle G id c,
      (isLocalSinklessOrientation_iff G id _).2
        ⟨orientTowardCycle_isLocalOrientation G hid hc,
          fun v _ => orientTowardCycle_exists_out hconn hid hc v⟩⟩

/-- Global sinkless orientation constructed component-by-component on any finite simple graph
(`main.tex:75-76`). -/
theorem exists_global_sinkless_orientation {V : Type*} [Fintype V] (G : SimpleGraph V)
    {id : V → ℕ} (hid : Function.Injective id) :
    ∃ out : V → ℕ → EdgeDir, IsLocalSinklessOrientation G id out := by
  classical
  have hcomp : ∀ C : G.ConnectedComponent,
      ∃ out : C.supp → ℕ → EdgeDir,
        IsLocalSinklessOrientation C.toSimpleGraph (fun x => id x.1) out := fun C =>
    exists_sinkless_of_connected C.toSimpleGraph C.connected_toSimpleGraph
      (hid.comp Subtype.val_injective)
  choose compOut hcompOut using hcomp
  refine ⟨fun u k => compOut (G.connectedComponentMk u) ⟨u, rfl⟩ k,
    (isLocalSinklessOrientation_iff G id _).2 ⟨(isLocalOrientation_iff G id _).2 ?_, ?_⟩⟩
  · intro u v huv
    have heqC : G.connectedComponentMk u = G.connectedComponentMk v :=
      ConnectedComponent.sound huv.reachable
    have hcomp_or :=
      (isLocalOrientation_iff _ _ _).1
        ((isLocalSinklessOrientation_iff _ _ _).1 (hcompOut (G.connectedComponentMk u))).1
    have hadjC : (G.connectedComponentMk u).toSimpleGraph.Adj ⟨u, rfl⟩ ⟨v, heqC.symm⟩ := huv
    have hdir := hcomp_or ⟨u, rfl⟩ ⟨v, heqC.symm⟩ hadjC
    dsimp only at hdir
    rw [hdir]
    congr 1
    have hcomp_eq : ∀ {C₁ C₂ : G.ConnectedComponent} (_ : C₁ = C₂) (x₁ : C₁.supp) (x₂ : C₂.supp),
        x₁.1 = x₂.1 → compOut C₁ x₁ (id u) = compOut C₂ x₂ (id u) := by
      rintro C₁ _ rfl ⟨x, hx₁⟩ ⟨_, hx₂⟩ rfl
      rfl
    exact hcomp_eq heqC ⟨v, heqC.symm⟩ ⟨v, rfl⟩ rfl
  · intro v hdeg
    let C := G.connectedComponentMk v
    have hcard : (C.toSimpleGraph.neighborFinset ⟨v, rfl⟩).card = (G.neighborFinset v).card := by
      refine Finset.card_bij (fun x _ => x.1)
        (fun x hx => (G.mem_neighborFinset v x.1).2 ((C.toSimpleGraph.mem_neighborFinset _ _).1 hx))
        (fun _ _ _ _ h => Subtype.ext h)
        (fun w hw => ?_)
      have hvw : G.Adj v w := (G.mem_neighborFinset v w).1 hw
      have hmem : w ∈ C.supp := (ConnectedComponent.sound hvw.reachable).symm
      exact ⟨⟨w, hmem⟩, (C.toSimpleGraph.mem_neighborFinset _ _).2 hvw, rfl⟩
    rw [SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree]
      at hcard
    have hdegC : 3 ≤ C.toSimpleGraph.degree ⟨v, rfl⟩ := by omega
    have hcomp_sink := ((isLocalSinklessOrientation_iff _ _ _).1 (hcompOut C)).2
    obtain ⟨w, hvw, hout⟩ := hcomp_sink ⟨v, rfl⟩ hdegC
    exact ⟨w.1, hvw, hout⟩

/-- Canonical global sinkless orientation of a finite simple graph `G` with injective IDs `id`. -/
noncomputable def globalSinklessOrient {V : Type*} [Fintype V] (G : SimpleGraph V)
    {id : V → ℕ} (hid : Function.Injective id) : V → ℕ → EdgeDir :=
  (exists_global_sinkless_orientation G hid).choose

theorem globalSinklessOrient_valid {V : Type*} [Fintype V] (G : SimpleGraph V)
    {id : V → ℕ} (hid : Function.Injective id) :
    IsLocalSinklessOrientation G id (globalSinklessOrient G hid) :=
  (exists_global_sinkless_orientation G hid).choose_spec

end Papers.arxiv_2108_02655
