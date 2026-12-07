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

public import Papers.arxiv_2108_02655.Clustering
public import Papers.arxiv_2108_02655.Defs
public import Papers.arxiv_2108_02655.HighDegree

import Mathlib.Data.Finset.Sort

/-!
# Inter-Cluster High-Degree Orientation in SLOCAL (Section 3.2, Step 2)

This module formalizes Step 2 of the `O(log log n)` `SLOCAL` sinkless orientation algorithm
(`main.tex:313-316`) of Alkida Balliu et al., *Sinkless Orientation Made Simple*
(`arXiv:2108.02655`): given a valid radius-`2T` clustering `center : V → ℕ`, we orient all
inter-cluster edges with `SLOCAL` locality `4T + 2` by simulating the greedy multigraph algorithm
of Section 3.1 (`HighDegree.lean`) on the virtual cluster multigraph.

## Main definitions

- `Papers.arxiv_2108_02655.IsValidInterClusterOrient`: specification of a consistent orientation
  of all inter-cluster edges in which every high-degree cluster (`≥ degreeBound n` inter-cluster
  edges) has at least one outgoing inter-cluster edge.
- `Papers.arxiv_2108_02655.interClusterStep`: `SLOCAL` algorithm of locality `4 * clusterParam n
  + 2` implementing the greedy inter-cluster orientation.

## Main results

- `Papers.arxiv_2108_02655.interClusterStep_locality`: exact locality `4 * clusterParam n + 2`.
- `Papers.arxiv_2108_02655.interClusterStep_valid`: for any valid clustering `center`,
  `interClusterStep` preserves `center` and produces an `IsValidInterClusterOrient`.
-/

public section

namespace Papers.arxiv_2108_02655

open Combinatorics SimpleGraph

/-! ### Specification of inter-cluster orientation -/

/-- Specification of the output of Step 2 (`main.tex:313-316`): a consistent orientation of every
inter-cluster edge such that every high-degree cluster (`≥ degreeBound n` inter-cluster edges)
has at least one outgoing inter-cluster edge. -/
structure IsValidInterClusterOrient {V : Type*} [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
    (center : V → ℕ) (interDir : V → ℕ → Option EdgeDir) : Prop where
  /-- Every inter-cluster edge `{u, w}` is oriented consistently at both endpoints. -/
  consistent : ∀ u w : V, G.Adj u w → center u ≠ center w →
    ∃ d : EdgeDir, interDir u (id w) = some d ∧ interDir w (id u) = some d.flip
  /-- Every high-degree cluster has at least one outgoing inter-cluster edge. -/
  high_degree_out : ∀ c : V, center c = id c →
    degreeBound (Fintype.card V) ≤
      interClusterEdgeCount G (Finset.univ.filter fun x => center x = id c) →
    ∃ u w : V, center u = id c ∧ center w ≠ id c ∧ G.Adj u w ∧ interDir u (id w) = some .out

/-! ### Step 2 `SLOCAL` algorithm (`locality = 4T + 2`) -/

private def viewCenter (view : SlocalView (Unit × ℕ) (ℕ × (ℕ → Option EdgeDir))) (xId : ℕ) :
    Option ℕ :=
  (view.nodeInput xId).map Prod.snd

/-- All inter-cluster edges visible in `view` with one endpoint in cluster `cId` and the other
outside `cId`. -/
private noncomputable def viewInterEdgesFor
    (view : SlocalView (Unit × ℕ) (ℕ × (ℕ → Option EdgeDir))) (cId : ℕ) : Finset (Sym2 ℕ) := by
  classical
  exact view.ballEdges.filter fun e =>
    (∃ a ∈ view.ballIds, a ∈ e ∧ viewCenter view a = some cId) ∧
    (∃ b ∈ view.ballIds, b ∈ e ∧ viewCenter view b ≠ some cId)

/-- Extract already-oriented inter-cluster edges from the stored states of previously processed
nodes visible in `view`. -/
private noncomputable def initEdgeOrient
    (view : SlocalView (Unit × ℕ) (ℕ × (ℕ → Option EdgeDir))) (e : Sym2 ℕ) :
    Option (ℕ × ℕ) := by
  classical
  exact
    if h : ∃ a ∈ view.ballIds, ∃ b ∈ view.ballIds, e = s(a, b) ∧
        ∃ p, (view.nodeState a = some p ∧ p.2 b = some .out) ∨
             (view.nodeState b = some p ∧ p.2 a = some .in) then
      some (h.choose, h.choose_spec.2.choose)
    else none

/-- Sequentially orient all incident inter-cluster edges of `uId` in `nbList`, reusing existing
orientations for already-processed neighbors and applying the Section 3.1 greedy rules for
unprocessed edges. -/
private noncomputable def interFold
    (view : SlocalView (Unit × ℕ) (ℕ × (ℕ → Option EdgeDir)))
    (d uId cU : ℕ) :
    List ℕ → (Sym2 ℕ → Option (ℕ × ℕ)) × (ℕ → Option EdgeDir) →
      (Sym2 ℕ → Option (ℕ × ℕ)) × (ℕ → Option EdgeDir)
  | [], acc => acc
  | wId :: rest, (emap, myDir) => by
    classical
    exact match emap s(uId, wId) with
    | some (t, _) =>
      let dir := if t = uId then EdgeDir.out else EdgeDir.in
      interFold view d uId cU rest (emap, fun k => if k = wId then some dir else myDir k)
    | none =>
      let cW := (viewCenter view wId).getD wId
      let incU := viewInterEdgesFor view cU
      let incW := viewInterEdgesFor view cW
      let satU := incU.card < d ∨
        ∃ e ∈ incU, ∃ t h, emap e = some (t, h) ∧ viewCenter view t = some cU
      let satW := incW.card < d ∨
        ∃ e ∈ incW, ∃ t h, emap e = some (t, h) ∧ viewCenter view t = some cW
      let cntU := (incU.filter fun e => (emap e).isSome).card
      let cntW := (incW.filter fun e => (emap e).isSome).card
      let choice : ℕ × ℕ :=
        if satU then (wId, uId)
        else if satW then (uId, wId)
        else if cntU ≤ cntW then (wId, uId)
        else (uId, wId)
      let dir := if choice.1 = uId then EdgeDir.out else EdgeDir.in
      let emap' := fun e => if e = s(uId, wId) then some choice else emap e
      let myDir' := fun k => if k = wId then some dir else myDir k
      interFold view d uId cU rest (emap', myDir')

/-- Step 2 (`SLOCAL` locality `4 * clusterParam n + 2`): orient all inter-cluster edges using the
greedy high-degree algorithm on the virtual cluster multigraph, forwarding `(center, interDir)`. -/
noncomputable def interClusterStep :
    SlocalAlgorithm (Unit × ℕ) (ℕ × (ℕ → Option EdgeDir)) (ℕ × (ℕ → Option EdgeDir)) where
  locality n := 4 * clusterParam n + 2
  step view := by
    classical
    let uId := view.centerId
    let cU := (viewCenter view uId).getD uId
    let d := degreeBound view.graphOrder
    let nbList := (view.ballIds.filter fun wId =>
      view.toGraph.Adj uId wId ∧ viewCenter view wId ≠ some cU).sort (· ≤ ·)
    let res := interFold view d uId cU nbList (initEdgeOrient view, fun _ => none)
    exact (cU, res.2)
  output s := s

theorem interClusterStep_locality (n : ℕ) :
    interClusterStep.locality n = 4 * clusterParam n + 2 := by
  simp [interClusterStep]

/-! ### Virtual cluster multigraph and chronological edge order -/

section Proof

private lemma sym2_map_mk {α β : Type*} (f : α → β) (a b : α) :
    Sym2.map f s(a, b) = s(f a, f b) :=
  rfl

variable {V : Type*}

private abbrev ClusterVert (id : V → ℕ) (center : V → ℕ) :=
  { c : V // center c = id c }

private abbrev InterEdge [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (center : V → ℕ) :=
  { e : Sym2 V // e ∈ G.edgeFinset ∧ ∃ a b : V, e = s(a, b) ∧ center a ≠ center b }

private noncomputable def clusterOf {G : SimpleGraph V} {id : V → ℕ} {T : ℕ} {center : V → ℕ}
    (hC : IsValidClustering G id T center) (u : V) : ClusterVert id center :=
  ⟨(hC.exists_center u).choose, (hC.exists_center u).choose_spec.2.1⟩

private lemma id_clusterOf {G : SimpleGraph V} {id : V → ℕ} {T : ℕ} {center : V → ℕ}
    (hC : IsValidClustering G id T center) (u : V) :
    id (clusterOf hC u).val = center u :=
  (hC.exists_center u).choose_spec.1.symm

private lemma clusterOf_eq_iff {G : SimpleGraph V} {id : V → ℕ} (hid : Function.Injective id)
    {T : ℕ} {center : V → ℕ} (hC : IsValidClustering G id T center) (u w : V) :
    clusterOf hC u = clusterOf hC w ↔ center u = center w := by
  constructor
  · intro h
    have := congrArg (fun c : ClusterVert id center => id c.val) h
    simpa only [id_clusterOf hC] using this
  · intro h
    apply Subtype.ext
    apply hid
    rw [id_clusterOf hC, id_clusterOf hC, h]

private lemma clusterOf_center {G : SimpleGraph V} {id : V → ℕ} (hid : Function.Injective id)
    {T : ℕ} {center : V → ℕ} (hC : IsValidClustering G id T center) (c : ClusterVert id center) :
    clusterOf hC c.val = c := by
  apply Subtype.ext
  apply hid
  rw [id_clusterOf hC, c.2]

private noncomputable def clusterMultigraph [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {id : V → ℕ} {T : ℕ} {center : V → ℕ} (hC : IsValidClustering G id T center) :
    Multigraph (ClusterVert id center) (InterEdge G center) where
  ends e := Sym2.map (clusterOf hC) e.val

private lemma clusterMultigraph_no_loops [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {id : V → ℕ} (hid : Function.Injective id) {T : ℕ} {center : V → ℕ}
    (hC : IsValidClustering G id T center) (e : InterEdge G center) (c : ClusterVert id center) :
    (clusterMultigraph G hC).ends e ≠ s(c, c) := by
  obtain ⟨_, a, b, heq, hne⟩ := e.2
  intro hloop
  simp only [clusterMultigraph, heq, sym2_map_mk, Sym2.eq_iff] at hloop
  have hca : clusterOf hC a = clusterOf hC b := by
    rcases hloop with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h1.trans h2.symm
    · exact h1.trans h2.symm
  exact hne ((clusterOf_eq_iff hid hC a b).1 hca)

private lemma clusterMultigraph_vertexDegree_eq [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {id : V → ℕ} (hid : Function.Injective id) {T : ℕ} {center : V → ℕ}
    (hC : IsValidClustering G id T center) [Fintype (InterEdge G center)]
    (c : ClusterVert id center) :
    (clusterMultigraph G hC).vertexDegree c =
      interClusterEdgeCount G (Finset.univ.filter fun x => center x = id c.val) := by
  classical
  set M := clusterMultigraph G hC
  rw [M.vertexDegree_eq_card_nonloop_add_two_mul_card_loop c]
  have hloops : (Finset.univ.filter fun e : InterEdge G center => M.ends e = s(c, c)) = ∅ := by
    ext e
    simp [M, clusterMultigraph_no_loops G hid hC e c]
  rw [hloops, Finset.card_empty, mul_zero, add_zero]
  let C : Finset V := Finset.univ.filter fun x => center x = id c.val
  let s : Finset (Sym2 V) :=
    G.edgeFinset.filter fun e => (∃ a ∈ C, a ∈ e) ∧ (∃ b, b ∉ C ∧ b ∈ e)
  rw [interClusterEdgeCount_eq_card_filter G C s (fun e => by simp [s])]
  refine Finset.card_bij (fun e _ => e.val) ?_ ?_ ?_
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    obtain ⟨heG, a, b, hab, hne⟩ := e.2
    have hmem_c : c ∈ M.ends e := he.1
    simp only [M, clusterMultigraph, hab, sym2_map_mk, Sym2.mem_iff] at hmem_c
    simp only [s, Finset.mem_filter, SimpleGraph.mem_edgeFinset]
    refine ⟨G.mem_edgeFinset.1 heG, ?_, ?_⟩
    · rcases hmem_c with hca | hcb
      · exact ⟨a, by simp [C, ← id_clusterOf hC a, ← hca], hab ▸ Sym2.mem_mk_left a b⟩
      · exact ⟨b, by simp [C, ← id_clusterOf hC b, ← hcb], hab ▸ Sym2.mem_mk_right a b⟩
    · rcases hmem_c with hca | hcb
      · refine ⟨b, ?_, hab ▸ Sym2.mem_mk_right a b⟩
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hcb
        apply hne
        rw [← id_clusterOf hC a, ← hca, hcb]
      · refine ⟨a, ?_, hab ▸ Sym2.mem_mk_left a b⟩
        simp only [C, Finset.mem_filter, Finset.mem_univ, true_and]
        intro hca
        apply hne
        rw [← id_clusterOf hC b, ← hcb, hca]
  · intro e₁ _ e₂ _ h
    exact Subtype.ext h
  · intro e he
    simp only [s, Finset.mem_filter, SimpleGraph.mem_edgeFinset] at he
    obtain ⟨heG, ⟨a, haC, hae⟩, ⟨b, hbC, hbe⟩⟩ := he
    simp only [C, Finset.mem_filter, Finset.mem_univ, true_and] at haC hbC
    induction e using Sym2.ind with
    | _ x y =>
      have hne : center x ≠ center y := by
        rw [Sym2.mem_iff] at hae hbe
        rcases hae with rfl | rfl <;> rcases hbe with rfl | rfl
        · exact absurd haC hbC
        · intro heq; exact hbC (heq.symm.trans haC)
        · intro heq; exact hbC (heq.trans haC)
        · exact absurd haC hbC
      let e' : InterEdge G center := ⟨s(x, y), G.mem_edgeFinset.2 heG, x, y, rfl, hne⟩
      refine ⟨e', ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, clusterMultigraph_no_loops G hid hC e' c⟩
      simp only [M, clusterMultigraph, e', sym2_map_mk, Sym2.mem_iff]
      rw [Sym2.mem_iff] at hae
      rcases hae with rfl | rfl
      · left
        apply Subtype.ext; apply hid; rw [id_clusterOf hC, haC]
      · right
        apply Subtype.ext; apply hid; rw [id_clusterOf hC, haC]

private lemma card_clusterVert_le [Fintype V] (id : V → ℕ) (center : V → ℕ) :
    Fintype.card (ClusterVert id center) ≤ Fintype.card V :=
  Fintype.card_subtype_le _

/-- Sorted list of inter-cluster neighbors of `u`, ordered by increasing vertex ID. -/
private noncomputable def interNbsSorted [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (id : V → ℕ) (center : V → ℕ) (u : V) : List V := by
  classical
  exact ((((G.neighborFinset u).filter fun w => center w ≠ center u).image id).sort (· ≤ ·)).map
    (Function.invFun id)

private lemma interNbsSorted_map_id [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {id : V → ℕ} (hid : Function.Injective id) (center : V → ℕ) (u : V) :
    (interNbsSorted G id center u).map id =
      (((G.neighborFinset u).filter fun w => center w ≠ center u).image id).sort (· ≤ ·) := by
  classical
  simp only [interNbsSorted, List.map_map]
  rw [List.map_congr_left (g := _root_.id) fun k hk => ?_, List.map_id]
  rw [Finset.mem_sort, Finset.mem_image] at hk
  obtain ⟨w, _, rfl⟩ := hk
  exact congrArg id (Function.leftInverse_invFun hid w)

private lemma interNbsSorted_nodup [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {id : V → ℕ} (hid : Function.Injective id) (center : V → ℕ) (u : V) :
    (interNbsSorted G id center u).Nodup := by
  have hmap : ((interNbsSorted G id center u).map id).Nodup := by
    rw [interNbsSorted_map_id G hid center u]
    exact Finset.sort_nodup _ (· ≤ ·)
  exact List.Nodup.of_map id hmap

private lemma mem_interNbsSorted [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {id : V → ℕ} (hid : Function.Injective id) (center : V → ℕ) (u w : V) :
    w ∈ interNbsSorted G id center u ↔ G.Adj u w ∧ center w ≠ center u := by
  classical
  constructor
  · intro hw
    have hmem : id w ∈ (interNbsSorted G id center u).map id := List.mem_map_of_mem hw
    rw [interNbsSorted_map_id G hid center u, Finset.mem_sort, Finset.mem_image] at hmem
    obtain ⟨w', hw', heq⟩ := hmem
    rw [← hid heq]
    obtain ⟨hadj, hne⟩ := Finset.mem_filter.1 hw'
    exact ⟨(G.mem_neighborFinset u w').1 hadj, hne⟩
  · rintro ⟨hadj, hne⟩
    have hmem : id w ∈
        (((G.neighborFinset u).filter fun x => center x ≠ center u).image id).sort (· ≤ ·) := by
      rw [Finset.mem_sort]
      exact Finset.mem_image_of_mem id
        (Finset.mem_filter.2 ⟨(G.mem_neighborFinset u w).2 hadj, hne⟩)
    have hinv : Function.invFun id (id w) = w := Function.leftInverse_invFun hid w
    rw [← hinv]
    exact List.mem_map_of_mem hmem

/-- Construct an `InterEdge` from an adjacent pair `(u, w)` in different clusters. -/
private def mkInterEdge [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {center : V → ℕ}
    {u w : V} (hadj : G.Adj u w) (hne : center u ≠ center w) : InterEdge G center :=
  ⟨s(u, w), G.mem_edgeFinset.2 hadj, u, w, rfl, hne⟩

/-- Unprocessed inter-cluster edges incident to `u = π ⟨k, hk⟩` from a list `rem` of inter-cluster
neighbors of `u`. -/
private def newInterEdgesFrom [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (center : V → ℕ) (π : Fin (Fintype.card V) ≃ V) (k : ℕ) (u : V) :
    (rem : List V) → (∀ w ∈ rem, G.Adj u w ∧ center w ≠ center u) → List (InterEdge G center)
  | [], _ => []
  | w :: rest, hrem =>
    let tail := newInterEdgesFrom G center π k u rest
      (fun x hx => hrem x (List.mem_cons_of_mem w hx))
    if k < (π.symm w).val then
      let hw := hrem w (List.mem_cons_self ..)
      mkInterEdge G hw.1 hw.2.symm :: tail
    else tail

private lemma mem_newInterEdgesFrom [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (center : V → ℕ) (π : Fin (Fintype.card V) ≃ V) (k : ℕ) (u : V) :
    ∀ (rem : List V) (hrem : ∀ w ∈ rem, G.Adj u w ∧ center w ≠ center u) (e : InterEdge G center),
      e ∈ newInterEdgesFrom G center π k u rem hrem ↔
        ∃ w ∈ rem, k < (π.symm w).val ∧ e.val = s(u, w)
  | [], _, e => by simp [newInterEdgesFrom]
  | w :: rest, hrem, e => by
    simp only [newInterEdgesFrom]
    split_ifs with hlt
    · simp only [List.mem_cons, mem_newInterEdgesFrom G center π k u rest]
      constructor
      · rintro (rfl | ⟨w', hw', hlt', heq⟩)
        · exact ⟨w, Or.inl rfl, hlt, rfl⟩
        · exact ⟨w', Or.inr hw', hlt', heq⟩
      · rintro ⟨w', hw', hlt', heq⟩
        rcases hw' with rfl | hrest
        · exact Or.inl (Subtype.ext heq)
        · exact Or.inr ⟨w', hrest, hlt', heq⟩
    · simp only [mem_newInterEdgesFrom G center π k u rest]
      constructor
      · rintro ⟨w', hw', hlt', heq⟩
        exact ⟨w', List.mem_cons_of_mem w hw', hlt', heq⟩
      · rintro ⟨w', hw', hlt', heq⟩
        rcases List.mem_cons.1 hw' with rfl | hrest
        · exact absurd hlt' hlt
        · exact ⟨w', hrest, hlt', heq⟩

private lemma nodup_newInterEdgesFrom [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (center : V → ℕ) (π : Fin (Fintype.card V) ≃ V) (k : ℕ) (u : V) :
    ∀ (rem : List V) (hrem : ∀ w ∈ rem, G.Adj u w ∧ center w ≠ center u),
      rem.Nodup → (newInterEdgesFrom G center π k u rem hrem).Nodup
  | [], _, _ => by simp [newInterEdgesFrom]
  | w :: rest, hrem, hnd => by
    rw [List.nodup_cons] at hnd
    simp only [newInterEdgesFrom]
    split_ifs with hlt
    · rw [List.nodup_cons]
      refine ⟨?_, nodup_newInterEdgesFrom G center π k u rest _ hnd.2⟩
      rw [mem_newInterEdgesFrom]
      rintro ⟨w', hw', _, heq⟩
      change s(u, w) = s(u, w') at heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h1⟩ | ⟨_, h2⟩
      · exact hnd.1 (h1 ▸ hw')
      · exact (hrem w (List.mem_cons_self ..)).1.ne h2.symm
    · exact nodup_newInterEdgesFrom G center π k u rest _ hnd.2

/-- Chronological list of inter-cluster edges oriented during the first `k` node steps of `π`. -/
private noncomputable def interEdgeOrderAt [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {id : V → ℕ} (hid : Function.Injective id) (center : V → ℕ)
    (π : Fin (Fintype.card V) ≃ V) : ℕ → List (InterEdge G center)
  | 0 => []
  | k + 1 =>
    if hk : k < Fintype.card V then
      let u := π ⟨k, hk⟩
      interEdgeOrderAt G hid center π k ++
        newInterEdgesFrom G center π k u (interNbsSorted G id center u)
          (fun w hw => (mem_interNbsSorted G hid center u w).1 hw)
    else
      interEdgeOrderAt G hid center π k

private lemma mem_interEdgeOrderAt [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {id : V → ℕ} (hid : Function.Injective id) (center : V → ℕ)
    (π : Fin (Fintype.card V) ≃ V) :
    ∀ (k : ℕ) (_ : k ≤ Fintype.card V) (e : InterEdge G center),
      e ∈ interEdgeOrderAt G hid center π k ↔
        ∃ a b : V, e.val = s(a, b) ∧ (π.symm a).val < k
  | 0, _, e => by simp [interEdgeOrderAt]
  | k + 1, hk_le, e => by
    have hk : k < Fintype.card V := by omega
    simp only [interEdgeOrderAt, hk, ↓reduceDIte, List.mem_append,
      mem_interEdgeOrderAt G hid center π k (by omega), mem_newInterEdgesFrom]
    constructor
    · rintro (⟨a, b, hab, hlt⟩ | ⟨w, _, _, heq⟩)
      · exact ⟨a, b, hab, by omega⟩
      · exact ⟨π ⟨k, hk⟩, w, heq, by simp⟩
    · rintro ⟨a, b, hab, hlt⟩
      by_cases hprev : (π.symm a).val < k ∨ (π.symm b).val < k
      · left
        rcases hprev with ha | hb
        · exact ⟨a, b, hab, ha⟩
        · exact ⟨b, a, hab.trans Sym2.eq_swap, hb⟩
      · push Not at hprev
        have ha_eq : (π.symm a).val = k := by omega
        have ha_v : a = π ⟨k, hk⟩ := by
          have : π.symm a = ⟨k, hk⟩ := Fin.ext ha_eq
          rw [← this, Equiv.apply_symm_apply]
        have hab_adj : G.Adj a b := by
          have hmem := G.mem_edgeFinset.1 e.2.1
          rw [hab] at hmem
          exact hmem
        have hab_ne : center a ≠ center b := by
          obtain ⟨_, x, y, hxy, hne⟩ := e.2
          rw [hab, Sym2.eq_iff] at hxy
          rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hne
          · exact hne.symm
        have hb_gt : k < (π.symm b).val := by
          have hne_ab : a ≠ b := hab_adj.ne
          have : (π.symm a).val ≠ (π.symm b).val := fun h =>
            hne_ab (π.symm.injective (Fin.ext h))
          omega
        right
        refine ⟨b, (mem_interNbsSorted G hid center _ b).2 ⟨ha_v ▸ hab_adj, ha_v ▸ hab_ne.symm⟩,
          hb_gt, ha_v ▸ hab⟩

private lemma nodup_interEdgeOrderAt [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {id : V → ℕ} (hid : Function.Injective id) (center : V → ℕ)
    (π : Fin (Fintype.card V) ≃ V) :
    ∀ k : ℕ, k ≤ Fintype.card V → (interEdgeOrderAt G hid center π k).Nodup
  | 0, _ => by simp [interEdgeOrderAt]
  | k + 1, hk_le => by
    have hk : k < Fintype.card V := by omega
    simp only [interEdgeOrderAt, hk, ↓reduceDIte, List.nodup_append]
    refine ⟨nodup_interEdgeOrderAt G hid center π k (by omega),
      nodup_newInterEdgesFrom G center π k _ _ _ (interNbsSorted_nodup G hid center _),
      fun e1 h1 e2 h2 => ?_⟩
    rintro rfl
    rw [mem_interEdgeOrderAt G hid center π k (by omega)] at h1
    rw [mem_newInterEdgesFrom] at h2
    obtain ⟨a, b, hab, hlt⟩ := h1
    obtain ⟨w, _, hw_gt, heq⟩ := h2
    rw [hab, Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp at hlt
    · omega

/-- Endpoint-ordering selector `pick` for `greedyOrientFold`: puts the endpoint processed earlier
in `π` first. -/
private noncomputable def clusterPick [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {id : V → ℕ} {T : ℕ} {center : V → ℕ} (hC : IsValidClustering G id T center)
    (π : Fin (Fintype.card V) ≃ V) (e : InterEdge G center) :
    { p : ClusterVert id center × ClusterVert id center //
      (clusterMultigraph G hC).ends e = s(p.1, p.2) } := by
  classical
  have hex : ∃ a b : V, e.val = s(a, b) ∧ (π.symm a).val < (π.symm b).val := by
    obtain ⟨heG, a, b, hab, _⟩ := e.2
    have hne : a ≠ b := by
      have hmem := G.mem_edgeFinset.1 heG
      rw [hab] at hmem
      exact hmem.ne
    have hidx : (π.symm a).val ≠ (π.symm b).val := fun h => hne (π.symm.injective (Fin.ext h))
    rcases lt_or_gt_of_ne hidx with hlt | hgt
    · exact ⟨a, b, hab, hlt⟩
    · exact ⟨b, a, hab.trans Sym2.eq_swap, hgt⟩
  let a := hex.choose
  let b := hex.choose_spec.choose
  refine ⟨(clusterOf hC a, clusterOf hC b), ?_⟩
  change Sym2.map (clusterOf hC) e.val = s(clusterOf hC a, clusterOf hC b)
  rw [hex.choose_spec.choose_spec.1]
  rfl

private lemma clusterPick_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {id : V → ℕ} {T : ℕ} {center : V → ℕ} (hC : IsValidClustering G id T center)
    (π : Fin (Fintype.card V) ≃ V) (e : InterEdge G center) {u w : V}
    (heq : e.val = s(u, w)) (hlt : (π.symm u).val < (π.symm w).val) :
    (clusterPick G hC π e).1 = (clusterOf hC u, clusterOf hC w) := by
  classical
  have hex : ∃ a b : V, e.val = s(a, b) ∧ (π.symm a).val < (π.symm b).val := ⟨u, w, heq, hlt⟩
  change (clusterOf hC hex.choose, clusterOf hC hex.choose_spec.choose) =
    (clusterOf hC u, clusterOf hC w)
  have h1 : s(u, w) = s(hex.choose, hex.choose_spec.choose) :=
    heq.symm.trans hex.choose_spec.choose_spec.1
  have h2 := hex.choose_spec.choose_spec.2
  rw [Sym2.eq_iff] at h1
  rcases h1 with ⟨hu, hw⟩ | ⟨hu, hw⟩
  · exact Prod.ext (congrArg (clusterOf hC) hu.symm) (congrArg (clusterOf hC) hw.symm)
  · rw [hu, hw] at hlt
    omega

/-! ### Local-to-global view lemmas for Step 2 (`radius = 4T + 2`) -/

private lemma edist_to_cluster_neighbor_le {G : SimpleGraph V} {id : V → ℕ}
    (hid : Function.Injective id) {T : ℕ} {center : V → ℕ}
    (hC : IsValidClustering G id T center) {u z x y : V}
    (huz : G.edist u z ≤ 1) (hcz : center x = center z) (hxy : G.Adj x y) :
    G.edist u x ≤ (4 * T + 1 : ℕ) ∧ G.edist u y ≤ (4 * T + 2 : ℕ) := by
  have hzx : G.edist z x ≤ (4 * T : ℕ) := hC.edist_le_four_mul hid hcz.symm
  have hux : G.edist u x ≤ (4 * T + 1 : ℕ) := by
    calc G.edist u x
        ≤ G.edist u z + G.edist z x := G.edist_triangle
      _ ≤ 1 + ((4 * T : ℕ) : ℕ∞) := add_le_add huz hzx
      _ = ((4 * T + 1 : ℕ) : ℕ∞) := by norm_cast; omega
  have huy : G.edist u y ≤ (4 * T + 2 : ℕ) := by
    calc G.edist u y
        ≤ G.edist u x + G.edist x y := G.edist_triangle
      _ ≤ ((4 * T + 1 : ℕ) : ℕ∞) + 1 :=
          add_le_add hux (by rw [G.edist_eq_one_iff_adj.2 hxy])
      _ = ((4 * T + 2 : ℕ) : ℕ∞) := by norm_cast
  exact ⟨hux, huy⟩

private lemma viewInterEdgesFor_eq [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {id : V → ℕ} (hid : Function.Injective id) {T : ℕ} {center : V → ℕ}
    (hC : IsValidClustering G id T center) [Fintype (InterEdge G center)]
    (mem : V → Option (ℕ × (ℕ → Option EdgeDir))) {u z : V} (huz : G.edist u z ≤ 1) :
    let view := mkSlocalView G id (fun x => ((), center x)) mem (4 * T + 2) u
    viewInterEdgesFor view (center z) =
      (Finset.univ.filter fun e : InterEdge G center =>
        clusterOf hC z ∈ (clusterMultigraph G hC).ends e).image
        (fun e => Sym2.map id e.val) := by
  classical
  set inp : V → Unit × ℕ := fun x => ((), center x)
  set view := mkSlocalView G id inp mem (4 * T + 2) u
  ext e
  induction e using Sym2.ind with
  | _ k₁ k₂ =>
    simp only [viewInterEdgesFor, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and,
      view, mkSlocalView_ballEdges, mkSlocalView_ballIds]
    constructor
    · rintro ⟨⟨e₀, he₀, hmap⟩, ⟨a, ⟨x, hxb, rfl⟩, hae, hca⟩, ⟨b, ⟨y, hyb, rfl⟩, hbe, hcb⟩⟩
      induction e₀ using Sym2.ind with
      | _ x₀ y₀ =>
        rw [mem_ballEdgesFinset_mk] at he₀
        rw [viewCenter, mkSlocalView_nodeInput_id hid inp mem _ (mem_ballFinset.1 hxb)] at hca
        rw [viewCenter, mkSlocalView_nodeInput_id hid inp mem _ (mem_ballFinset.1 hyb)] at hcb
        simp only [inp, Option.map_some, Option.some.injEq, ne_eq] at hca hcb
        change s(id x₀, id y₀) = s(k₁, k₂) at hmap
        rw [← hmap, Sym2.mem_iff] at hae hbe
        have hx_eq : x = x₀ ∨ x = y₀ := by
          rcases hae with h | h
          · exact Or.inl (hid h)
          · exact Or.inr (hid h)
        have hy_eq : y = x₀ ∨ y = y₀ := by
          rcases hbe with h | h
          · exact Or.inl (hid h)
          · exact Or.inr (hid h)
        have hne : center x₀ ≠ center y₀ := by
          rcases hx_eq with rfl | rfl <;> rcases hy_eq with rfl | rfl
          · exact absurd hca hcb
          · intro h; exact hcb (h.symm.trans hca)
          · intro h; exact hcb (h.trans hca)
          · exact absurd hca hcb
        let e' : InterEdge G center := ⟨s(x₀, y₀), G.mem_edgeFinset.2 he₀.1, x₀, y₀, rfl, hne⟩
        refine ⟨e', ?_, hmap⟩
        simp only [clusterMultigraph, e', sym2_map_mk, Sym2.mem_iff]
        rcases hx_eq with rfl | rfl
        · exact Or.inl ((clusterOf_eq_iff hid hC z x).2 hca.symm)
        · exact Or.inr ((clusterOf_eq_iff hid hC z x).2 hca.symm)
    · rintro ⟨e', hmem_c, hmap⟩
      obtain ⟨heG, x₀, y₀, heq, hne⟩ := e'.2
      have hxy : G.Adj x₀ y₀ := by
        have := G.mem_edgeFinset.1 heG
        rwa [heq] at this
      simp only [clusterMultigraph, heq, sym2_map_mk, Sym2.mem_iff] at hmem_c
      have hdist : G.edist u x₀ ≤ (4 * T + 2 : ℕ) ∧ G.edist u y₀ ≤ (4 * T + 2 : ℕ) := by
        rcases hmem_c with hcz | hcz
        · have h := edist_to_cluster_neighbor_le hid hC huz
            ((clusterOf_eq_iff hid hC z x₀).1 hcz).symm hxy
          exact ⟨h.1.trans (Nat.cast_le.mpr (by omega)), h.2⟩
        · have h := edist_to_cluster_neighbor_le hid hC huz
            ((clusterOf_eq_iff hid hC z y₀).1 hcz).symm hxy.symm
          exact ⟨h.2, h.1.trans (Nat.cast_le.mpr (by omega))⟩
      refine ⟨⟨s(x₀, y₀), mem_ballEdgesFinset_mk.2 ⟨hxy, hdist.1, hdist.2⟩,
          by simpa [heq] using hmap⟩, ?_, ?_⟩
      · rcases hmem_c with hcz | hcz
        · have hcx : center x₀ = center z := ((clusterOf_eq_iff hid hC z x₀).1 hcz).symm
          refine ⟨id x₀, ⟨x₀, mem_ballFinset.2 hdist.1, rfl⟩, ?_, ?_⟩
          · rw [← hmap, heq]; exact Sym2.mem_mk_left _ _
          · rw [viewCenter, mkSlocalView_nodeInput_id hid inp mem _ hdist.1]; simp [inp, hcx]
        · have hcy : center y₀ = center z := ((clusterOf_eq_iff hid hC z y₀).1 hcz).symm
          refine ⟨id y₀, ⟨y₀, mem_ballFinset.2 hdist.2, rfl⟩, ?_, ?_⟩
          · rw [← hmap, heq]; exact Sym2.mem_mk_right _ _
          · rw [viewCenter, mkSlocalView_nodeInput_id hid inp mem _ hdist.2]; simp [inp, hcy]
      · rcases hmem_c with hcz | hcz
        · have hcx : center x₀ = center z := ((clusterOf_eq_iff hid hC z x₀).1 hcz).symm
          have hcy : center y₀ ≠ center z := fun h => hne (hcx.trans h.symm)
          refine ⟨id y₀, ⟨y₀, mem_ballFinset.2 hdist.2, rfl⟩, ?_, ?_⟩
          · rw [← hmap, heq]; exact Sym2.mem_mk_right _ _
          · rw [viewCenter, mkSlocalView_nodeInput_id hid inp mem _ hdist.2]; simp [inp, hcy]
        · have hcy : center y₀ = center z := ((clusterOf_eq_iff hid hC z y₀).1 hcz).symm
          have hcx : center x₀ ≠ center z := fun h => hne (h.trans hcy.symm)
          refine ⟨id x₀, ⟨x₀, mem_ballFinset.2 hdist.1, rfl⟩, ?_, ?_⟩
          · rw [← hmap, heq]; exact Sym2.mem_mk_left _ _
          · rw [viewCenter, mkSlocalView_nodeInput_id hid inp mem _ hdist.1]; simp [inp, hcx]

/-- Partial edge-orientation correspondence between a local `Sym2 ℕ` map `emap` (viewed from `u`)
and a global multigraph partial orientation `gDir` on `clusterMultigraph G hC`. -/
private def EdgeMapsMatch [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {id : V → ℕ} {T : ℕ} {center : V → ℕ} (hC : IsValidClustering G id T center)
    (u : V) (emap : Sym2 ℕ → Option (ℕ × ℕ))
    (gDir : InterEdge G center → Option (ClusterVert id center × ClusterVert id center)) : Prop :=
  ∀ e : InterEdge G center,
    (∀ x ∈ e.val, G.edist u x ≤ (4 * T + 2 : ℕ)) →
    (emap (Sym2.map id e.val) = none ∧ gDir e = none) ∨
    (∃ t h : V, e.val = s(t, h) ∧
      emap (Sym2.map id e.val) = some (id t, id h) ∧
      gDir e = some (clusterOf hC t, clusterOf hC h))

/-- Inner induction invariant for `interFold` along a suffix `rem` of `interNbsSorted`. -/
private lemma interFold_invariant [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {id : V → ℕ} (hid : Function.Injective id) {T : ℕ} {center : V → ℕ}
    (hC : IsValidClustering G id T center) [Fintype (InterEdge G center)]
    (π : Fin (Fintype.card V) ≃ V) (k : ℕ) (hk : k < Fintype.card V)
    (mem : V → Option (ℕ × (ℕ → Option EdgeDir)))
    (rem : List V) (hrem_nb : ∀ w ∈ rem, G.Adj (π ⟨k, hk⟩) w ∧ center w ≠ center (π ⟨k, hk⟩))
    (hrem_nd : rem.Nodup)
    (emap : Sym2 ℕ → Option (ℕ × ℕ)) (myDir : ℕ → Option EdgeDir)
    (gDir : InterEdge G center → Option (ClusterVert id center × ClusterVert id center))
    (hends_ok : ∀ e c₁ c₂, gDir e = some (c₁, c₂) → (clusterMultigraph G hC).ends e = s(c₁, c₂))
    (hmatch : EdgeMapsMatch G hC (π ⟨k, hk⟩) emap gDir)
    (hstatus : ∀ (w : V) (hw : w ∈ rem),
      (k < (π.symm w).val →
        gDir (mkInterEdge G (hrem_nb w hw).1 (hrem_nb w hw).2.symm) = none) ∧
      ((π.symm w).val < k →
        ∃ t h : V, s(π ⟨k, hk⟩, w) = s(t, h) ∧
          gDir (mkInterEdge G (hrem_nb w hw).1 (hrem_nb w hw).2.symm) =
            some (clusterOf hC t, clusterOf hC h))) :
    let u := π ⟨k, hk⟩
    let d := degreeBound (Fintype.card V)
    let M := clusterMultigraph G hC
    let pick := clusterPick G hC π
    let view := mkSlocalView G id (fun x => ((), center x)) mem (4 * T + 2) u
    let res := interFold view d (id u) (center u) (rem.map id) (emap, myDir)
    let newEs := newInterEdgesFrom G center π k u rem hrem_nb
    let gDirFinal := greedyOrientFold M d pick newEs gDir
    (∀ e c₁ c₂, gDirFinal e = some (c₁, c₂) → M.ends e = s(c₁, c₂)) ∧
    EdgeMapsMatch G hC u res.1 gDirFinal ∧
    (∀ (w : V) (hw : w ∈ rem), ∃ t h : V, s(u, w) = s(t, h) ∧
      gDirFinal (mkInterEdge G (hrem_nb w hw).1 (hrem_nb w hw).2.symm) =
        some (clusterOf hC t, clusterOf hC h) ∧
      res.2 (id w) = some (if t = u then EdgeDir.out else EdgeDir.in)) ∧
    (∀ kId : ℕ, (∀ w ∈ rem, id w ≠ kId) → res.2 kId = myDir kId) := by
  classical
  induction rem generalizing emap myDir gDir with
  | nil =>
    refine ⟨by simpa [newInterEdgesFrom, greedyOrientFold_nil] using hends_ok,
      by simpa [interFold, newInterEdgesFrom, greedyOrientFold_nil] using hmatch,
      fun w hw => by simp at hw, fun _ _ => rfl⟩
  | cons w rest ih =>
    set u := π ⟨k, hk⟩
    set d := degreeBound (Fintype.card V)
    set M := clusterMultigraph G hC
    set pick := clusterPick G hC π
    set inp : V → Unit × ℕ := fun x => ((), center x)
    set view := mkSlocalView G id inp mem (4 * T + 2) u
    have hw_nb := hrem_nb w (List.mem_cons_self ..)
    have hrest_nb : ∀ x ∈ rest, G.Adj u x ∧ center x ≠ center u :=
      fun x hx => hrem_nb x (List.mem_cons_of_mem w hx)
    have hnd_pair := List.nodup_cons.1 hrem_nd
    have hw_not_rest : w ∉ rest := hnd_pair.1
    have hrest_nd : rest.Nodup := hnd_pair.2
    let e0 : InterEdge G center := mkInterEdge G hw_nb.1 hw_nb.2.symm
    have he0_ball : ∀ x ∈ e0.val, G.edist u x ≤ (4 * T + 2 : ℕ) := by
      intro x hx
      dsimp only [e0, mkInterEdge] at hx
      rw [Sym2.mem_iff] at hx
      rcases hx with rfl | rfl
      · simp
      · rw [G.edist_eq_one_iff_adj.2 hw_nb.1]
        exact Nat.cast_le.mpr (by omega)
    have he0_not_rest : e0 ∉ newInterEdgesFrom G center π k u rest hrest_nb := by
      rw [mem_newInterEdgesFrom]
      rintro ⟨w', hw', _, heq⟩
      change s(u, w) = s(u, w') at heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨_, h1⟩ | ⟨_, h2⟩
      · exact hw_not_rest (h1 ▸ hw')
      · exact hw_nb.1.ne h2.symm
    have hne_uw : (π.symm w).val ≠ k := by
      intro h
      have : w = u := (Equiv.symm_apply_eq π).1 (Fin.ext h)
      exact hw_nb.1.ne.symm this
    have hmatch_e0 := hmatch e0 he0_ball
    by_cases hlt_kw : k < (π.symm w).val
    · -- Edge `e0 = s(u, w)` is unprocessed: greedy rule fires!
      have hg_none : gDir e0 = none := (hstatus w (List.mem_cons_self ..)).1 hlt_kw
      have hemap_none : emap s(id u, id w) = none := by
        rcases hmatch_e0 with ⟨hn, _⟩ | ⟨_, _, _, _, hsome⟩
        · simpa [e0, mkInterEdge] using hn
        · rw [hg_none] at hsome; cases hsome
      have hu0 : G.edist u u ≤ 1 := by simp
      have huw1 : G.edist u w ≤ 1 := by rw [G.edist_eq_one_iff_adj.2 hw_nb.1]
      have hmap_inj : Function.Injective (fun e : InterEdge G center => Sym2.map id e.val) :=
        fun e₁ e₂ h => Subtype.ext (Sym2.map.injective hid h)
      have hdeg_eq : ∀ z : V, G.edist u z ≤ 1 →
          (viewInterEdgesFor view (center z)).card = M.vertexDegree (clusterOf hC z) := by
        intro z huz
        rw [viewInterEdgesFor_eq G hid hC mem huz, Finset.card_image_of_injective _ hmap_inj]
        rw [M.vertexDegree_eq_card_nonloop_add_two_mul_card_loop (clusterOf hC z)]
        have hloops : (Finset.univ.filter fun e : InterEdge G center =>
            M.ends e = s(clusterOf hC z, clusterOf hC z)) = ∅ := by
          ext e; simp [M, clusterMultigraph_no_loops G hid hC e]
        rw [hloops, Finset.card_empty, mul_zero, add_zero]
        congr 1; ext e
        simp [M, clusterMultigraph_no_loops G hid hC e]
      have hinc_ball : ∀ z : V, G.edist u z ≤ 1 → ∀ e : InterEdge G center,
          clusterOf hC z ∈ M.ends e → ∀ x ∈ e.val, G.edist u x ≤ (4 * T + 2 : ℕ) := by
        intro z huz e hmem x hx
        obtain ⟨heG, a, b, hab, _⟩ := e.2
        have hab_adj : G.Adj a b := by
          have := G.mem_edgeFinset.1 heG; rwa [hab] at this
        simp only [M, clusterMultigraph, hab, sym2_map_mk, Sym2.mem_iff] at hmem
        rw [hab, Sym2.mem_iff] at hx
        rcases hmem with hca | hcb
        · have hd := edist_to_cluster_neighbor_le hid hC huz
            ((clusterOf_eq_iff hid hC z a).1 hca).symm hab_adj
          rcases hx with rfl | rfl
          · exact hd.1.trans (Nat.cast_le.mpr (by omega))
          · exact hd.2
        · have hd := edist_to_cluster_neighbor_le hid hC huz
            ((clusterOf_eq_iff hid hC z b).1 hcb).symm hab_adj.symm
          rcases hx with rfl | rfl
          · exact hd.2
          · exact hd.1.trans (Nat.cast_le.mpr (by omega))
      have hsat_iff : ∀ z : V, G.edist u z ≤ 1 →
          (((viewInterEdgesFor view (center z)).card < d ∨
            ∃ e ∈ viewInterEdgesFor view (center z), ∃ t h,
              emap e = some (t, h) ∧ viewCenter view t = some (center z)) ↔
          isSatisfied M d gDir (clusterOf hC z)) := by
        intro z huz
        rw [isSatisfied_iff, hdeg_eq z huz]
        apply or_congr Iff.rfl
        constructor
        · rintro ⟨e, he, tId, hId, hemap, hct⟩
          rw [viewInterEdgesFor_eq G hid hC mem huz, Finset.mem_image] at he
          obtain ⟨e', he', rfl⟩ := he
          have he'_inc : clusterOf hC z ∈ M.ends e' := (Finset.mem_filter.1 he').2
          rcases hmatch e' (hinc_ball z huz e' he'_inc) with ⟨hnone, _⟩ |
              ⟨t, h, hth, htmap, hg⟩
          · rw [hnone] at hemap; cases hemap
          · rw [htmap] at hemap
            injection hemap with hp
            injection hp with ht_eq _
            subst ht_eq
            have ht_ball : G.edist u t ≤ (4 * T + 2 : ℕ) :=
              hinc_ball z huz e' he'_inc t (hth ▸ Sym2.mem_mk_left t h)
            rw [viewCenter, mkSlocalView_nodeInput_id hid inp mem _ ht_ball] at hct
            simp only [inp, Option.map_some, Option.some.injEq] at hct
            have hct_eq : clusterOf hC t = clusterOf hC z := (clusterOf_eq_iff hid hC t z).2 hct
            exact ⟨e', clusterOf hC h, hct_eq ▸ hg⟩
        · rintro ⟨e', c', hg⟩
          have he'_inc : clusterOf hC z ∈ M.ends e' := by
            rw [hends_ok e' _ _ hg]
            exact Sym2.mem_mk_left _ _
          have he'_mem : Sym2.map id e'.val ∈ viewInterEdgesFor view (center z) := by
            rw [viewInterEdgesFor_eq G hid hC mem huz]
            exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ e', he'_inc⟩)
          rcases hmatch e' (hinc_ball z huz e' he'_inc) with ⟨_, hnone⟩ |
              ⟨t, h, hth, htmap, hg'⟩
          · rw [hg] at hnone; cases hnone
          · rw [hg] at hg'
            injection hg' with hp
            injection hp with hct_eq _
            have ht_ball : G.edist u t ≤ (4 * T + 2 : ℕ) :=
              hinc_ball z huz e' he'_inc t (hth ▸ Sym2.mem_mk_left t h)
            refine ⟨Sym2.map id e'.val, he'_mem, id t, id h, htmap, ?_⟩
            rw [viewCenter, mkSlocalView_nodeInput_id hid inp mem _ ht_ball]
            simp [inp, (clusterOf_eq_iff hid hC t z).1 hct_eq.symm]
      have hcnt_eq : ∀ z : V, G.edist u z ≤ 1 →
          ((viewInterEdgesFor view (center z)).filter fun e => (emap e).isSome).card =
            processedIncCount M gDir (clusterOf hC z) := by
        intro z huz
        let s : Finset (InterEdge G center) :=
          Finset.univ.filter fun e' : InterEdge G center =>
            (gDir e').isSome ∧ clusterOf hC z ∈ M.ends e'
        rw [processedIncCount_eq_card_filter M gDir (clusterOf hC z) s (fun e' => by simp [s])]
        symm
        refine Finset.card_bij (fun e' _ => Sym2.map id e'.val) ?_ ?_ ?_
        · intro e' he'
          obtain ⟨_, hsome, hinc⟩ := Finset.mem_filter.1 he'
          refine Finset.mem_filter.2 ⟨?_, ?_⟩
          · rw [viewInterEdgesFor_eq G hid hC mem huz]
            exact Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ e', hinc⟩)
          · rcases hmatch e' (hinc_ball z huz e' hinc) with ⟨_, hnone⟩ | ⟨_, _, _, htmap, _⟩
            · rw [hnone] at hsome; simp at hsome
            · simp [htmap]
        · intro e₁ _ e₂ _ h
          exact hmap_inj h
        · intro e he
          obtain ⟨he_v, hsome⟩ := Finset.mem_filter.1 he
          rw [viewInterEdgesFor_eq G hid hC mem huz, Finset.mem_image] at he_v
          obtain ⟨e', he', rfl⟩ := he_v
          have hinc : clusterOf hC z ∈ M.ends e' := (Finset.mem_filter.1 he').2
          refine ⟨e', Finset.mem_filter.2 ⟨Finset.mem_univ e', ?_, hinc⟩, rfl⟩
          rcases hmatch e' (hinc_ball z huz e' hinc) with ⟨hnone, _⟩ | ⟨_, _, _, _, hg⟩
          · rw [hnone] at hsome; simp at hsome
          · simp [hg]
      have hcw_view : (viewCenter view (id w)).getD (id w) = center w := by
        rw [viewCenter, mkSlocalView_nodeInput_id hid inp mem _
          (huw1.trans (Nat.cast_le.mpr (by omega)))]
        simp [inp]
      let satU := (viewInterEdgesFor view (center u)).card < d ∨
        ∃ e ∈ viewInterEdgesFor view (center u), ∃ t h,
          emap e = some (t, h) ∧ viewCenter view t = some (center u)
      let satW := (viewInterEdgesFor view (center w)).card < d ∨
        ∃ e ∈ viewInterEdgesFor view (center w), ∃ t h,
          emap e = some (t, h) ∧ viewCenter view t = some (center w)
      let cntU := ((viewInterEdgesFor view (center u)).filter fun e => (emap e).isSome).card
      let cntW := ((viewInterEdgesFor view (center w)).filter fun e => (emap e).isSome).card
      let choiceV : V × V :=
        if satU then (w, u)
        else if satW then (u, w)
        else if cntU ≤ cntW then (w, u)
        else (u, w)
      let choiceId : ℕ × ℕ := (id choiceV.1, id choiceV.2)
      let dirW := if choiceId.1 = id u then EdgeDir.out else EdgeDir.in
      let emap' := fun e => if e = s(id u, id w) then some choiceId else emap e
      let myDir' := fun m => if m = id w then some dirW else myDir m
      have hpick_e0 : (pick e0).1 = (clusterOf hC u, clusterOf hC w) :=
        clusterPick_eq G hC π e0 rfl (by simpa [u] using hlt_kw)
      let gDir' := greedyOrientStep M d gDir e0 (pick e0).1.1 (pick e0).1.2
      have hgDir'_e0 : gDir' e0 = some (clusterOf hC choiceV.1, clusterOf hC choiceV.2) := by
        dsimp only [gDir']
        rw [hpick_e0]
        by_cases h1 : satU
        · have h1' : isSatisfied M d gDir (clusterOf hC u) := (hsat_iff u hu0).1 h1
          simp only [choiceV, h1, ↓reduceIte]
          exact greedyOrientStep_self_of_sat_left M d gDir e0 h1'
        · have h1' : ¬ isSatisfied M d gDir (clusterOf hC u) := fun h => h1 ((hsat_iff u hu0).2 h)
          by_cases h2 : satW
          · have h2' : isSatisfied M d gDir (clusterOf hC w) := (hsat_iff w huw1).1 h2
            simp only [choiceV, h1, h2, ↓reduceIte]
            exact greedyOrientStep_self_of_sat_right M d gDir e0 h1' h2'
          · have h2' : ¬ isSatisfied M d gDir (clusterOf hC w) :=
              fun h => h2 ((hsat_iff w huw1).2 h)
            by_cases h3 : cntU ≤ cntW
            · have h3' : processedIncCount M gDir (clusterOf hC u) ≤
                  processedIncCount M gDir (clusterOf hC w) := by
                rwa [← hcnt_eq u hu0, ← hcnt_eq w huw1]
              simp only [choiceV, h1, h2, h3, ↓reduceIte]
              exact greedyOrientStep_self_of_count_le M d gDir e0 h1' h2' h3'
            · have h3' : ¬ processedIncCount M gDir (clusterOf hC u) ≤
                  processedIncCount M gDir (clusterOf hC w) := by
                rwa [← hcnt_eq u hu0, ← hcnt_eq w huw1]
              simp only [choiceV, h1, h2, h3, ↓reduceIte]
              exact greedyOrientStep_self_of_count_gt M d gDir e0 h1' h2' h3'
      have hchoice_sym : s(u, w) = s(choiceV.1, choiceV.2) := by
        dsimp only [choiceV]
        split_ifs <;> first | rfl | exact Sym2.eq_swap
      have hends_ok' : ∀ e c₁ c₂, gDir' e = some (c₁, c₂) → M.ends e = s(c₁, c₂) := by
        intro e c₁ c₂ hg
        by_cases he : e = e0
        · subst he
          rw [hgDir'_e0] at hg
          injection hg with hp
          injection hp with hc1 hc2
          rw [← hc1, ← hc2]
          simp only [M, clusterMultigraph, e0, mkInterEdge, hchoice_sym, sym2_map_mk]
        · dsimp only [gDir'] at hg
          rw [greedyOrientStep_ne M d gDir he] at hg
          exact hends_ok e c₁ c₂ hg
      have hmatch' : EdgeMapsMatch G hC u emap' gDir' := by
        intro e he_ball
        by_cases he : e = e0
        · subst he
          right
          refine ⟨choiceV.1, choiceV.2, hchoice_sym, ?_, hgDir'_e0⟩
          simp [emap', e0, mkInterEdge, choiceId]
        · have hmap_ne : Sym2.map id e.val ≠ s(id u, id w) := fun h =>
            he (Subtype.ext (Sym2.map.injective hid (by simpa [e0, mkInterEdge] using h)))
          simp only [emap', hmap_ne, ↓reduceIte, gDir', greedyOrientStep_ne M d gDir he]
          exact hmatch e he_ball
      have hstatus' : ∀ (x : V) (hx : x ∈ rest),
          (k < (π.symm x).val →
            gDir' (mkInterEdge G (hrest_nb x hx).1 (hrest_nb x hx).2.symm) = none) ∧
          ((π.symm x).val < k →
            ∃ t h : V, s(u, x) = s(t, h) ∧
              gDir' (mkInterEdge G (hrest_nb x hx).1 (hrest_nb x hx).2.symm) =
                some (clusterOf hC t, clusterOf hC h)) := by
        intro x hx
        have hne_e : mkInterEdge G (hrest_nb x hx).1 (hrest_nb x hx).2.symm ≠ e0 := by
          intro h
          have hval : s(u, x) = s(u, w) := congrArg Subtype.val h
          rw [Sym2.eq_iff] at hval
          rcases hval with ⟨_, h1⟩ | ⟨h1, _⟩
          · exact hw_not_rest (h1 ▸ hx)
          · exact hw_nb.1.ne h1
        simp only [gDir', greedyOrientStep_ne M d gDir hne_e]
        exact hstatus x (List.mem_cons_of_mem w hx)
      obtain ⟨h0, h1, h2, h3⟩ :=
        ih hrest_nb hrest_nd emap' myDir' gDir' hends_ok' hmatch' hstatus'
      have hnew_eq : newInterEdgesFrom G center π k u (w :: rest) hrem_nb =
          e0 :: newInterEdgesFrom G center π k u rest hrest_nb := by
        simp [newInterEdgesFrom, hlt_kw, e0]
      have hfold_eq : interFold view d (id u) (center u) ((w :: rest).map id) (emap, myDir) =
          interFold view d (id u) (center u) (rest.map id) (emap', myDir') := by
        simp only [List.map_cons, interFold, hemap_none, hcw_view]
        have hchoice_eq :
            (if satU then (id w, id u) else if satW then (id u, id w) else
              if cntU ≤ cntW then (id w, id u) else (id u, id w)) = choiceId := by
          dsimp only [choiceId, choiceV]
          split_ifs <;> rfl
        simp only [satU, satW, cntU, cntW] at hchoice_eq ⊢
        rw [hchoice_eq]
      have hgfold_eq : greedyOrientFold M d pick
          (newInterEdgesFrom G center π k u (w :: rest) hrem_nb) gDir =
          greedyOrientFold M d pick (newInterEdgesFrom G center π k u rest hrest_nb) gDir' := by
        rw [hnew_eq, greedyOrientFold_cons]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hgfold_eq]; exact h0
      · rw [hfold_eq, hgfold_eq]; exact h1
      · intro x hx
        rw [hfold_eq, hgfold_eq]
        rcases List.mem_cons.1 hx with rfl | hx_rest
        · refine ⟨choiceV.1, choiceV.2, hchoice_sym, ?_, ?_⟩
          · rw [greedyOrientFold_preserves_of_not_mem M d pick _ gDir' he0_not_rest]
            exact hgDir'_e0
          · rw [h3 (id x) (fun y hy heq => hw_not_rest (hid heq ▸ hy))]
            simp only [myDir', ↓reduceIte, dirW, choiceId]
            by_cases htu : choiceV.1 = u
            · simp [u, htu]
            · have hid_ne : id choiceV.1 ≠ id u := fun h => htu (hid h)
              simp [u, htu, hid_ne]
        · exact h2 x hx_rest
      · intro kId hkId
        rw [hfold_eq, h3 kId (fun x hx => hkId x (List.mem_cons_of_mem w hx))]
        have hne_w : id w ≠ kId := hkId w (List.mem_cons_self ..)
        simp [myDir', hne_w.symm]
    · -- Edge `e0 = s(u, w)` was already processed at an earlier step `(π.symm w).val < k`!
      have hlt_wk : (π.symm w).val < k := by omega
      obtain ⟨t, h, hth, hg_some⟩ := (hstatus w (List.mem_cons_self ..)).2 hlt_wk
      have hemap_some : emap s(id u, id w) = some (id t, id h) := by
        rcases hmatch_e0 with ⟨_, hnone⟩ | ⟨t', h', hth', htmap, hg'⟩
        · rw [hg_some] at hnone; cases hnone
        · rw [hg_some] at hg'
          injection hg' with hp
          injection hp with ht_c hh_c
          have hceq_t : center t = center t' := (clusterOf_eq_iff hid hC t t').1 ht_c
          have hteq : t' = t ∧ h' = h := by
            have hsym : s(t', h') = s(t, h) := hth'.symm.trans hth
            rw [Sym2.eq_iff] at hsym
            rcases hsym with ⟨ht', hh'⟩ | ⟨ht', hh'⟩
            · exact ⟨ht', hh'⟩
            · exfalso
              have hne_th : center t ≠ center h := by
                rw [Sym2.eq_iff] at hth
                rcases hth with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                · exact hw_nb.2.symm
                · exact hw_nb.2
              exact hne_th (ht' ▸ hceq_t)
          rw [hteq.1, hteq.2] at htmap
          simpa [e0, mkInterEdge] using htmap
      let dirW := if id t = id u then EdgeDir.out else EdgeDir.in
      let myDir' := fun m => if m = id w then some dirW else myDir m
      have hnew_eq : newInterEdgesFrom G center π k u (w :: rest) hrem_nb =
          newInterEdgesFrom G center π k u rest hrest_nb := by
        simp [newInterEdgesFrom, hlt_kw]
      have hstatus_rest : ∀ (x : V) (hx : x ∈ rest),
          (k < (π.symm x).val →
            gDir (mkInterEdge G (hrest_nb x hx).1 (hrest_nb x hx).2.symm) = none) ∧
          ((π.symm x).val < k →
            ∃ t' h' : V, s(u, x) = s(t', h') ∧
              gDir (mkInterEdge G (hrest_nb x hx).1 (hrest_nb x hx).2.symm) =
                some (clusterOf hC t', clusterOf hC h')) :=
        fun x hx => hstatus x (List.mem_cons_of_mem w hx)
      obtain ⟨h0, h1, h2, h3⟩ :=
        ih hrest_nb hrest_nd emap myDir' gDir hends_ok hmatch hstatus_rest
      have hfold_eq : interFold view d (id u) (center u) ((w :: rest).map id) (emap, myDir) =
          interFold view d (id u) (center u) (rest.map id) (emap, myDir') := by
        simp [interFold, hemap_some, myDir', dirW]
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [hnew_eq]; exact h0
      · rw [hfold_eq, hnew_eq]; exact h1
      · intro x hx
        rw [hfold_eq, hnew_eq]
        rcases List.mem_cons.1 hx with rfl | hx_rest
        · refine ⟨t, h, hth, ?_, ?_⟩
          · rw [greedyOrientFold_preserves_of_not_mem M d pick _ gDir he0_not_rest]
            exact hg_some
          · rw [h3 (id x) (fun y hy heq => hw_not_rest (hid heq ▸ hy))]
            simp only [myDir', ↓reduceIte, dirW]
            by_cases htu : t = u
            · subst htu; simp [u]
            · have hid_ne : id t ≠ id u := fun h => htu (hid h)
              simp [u, htu, hid_ne]
        · exact h2 x hx_rest
      · intro kId hkId
        rw [hfold_eq, h3 kId (fun x hx => hkId x (List.mem_cons_of_mem w hx))]
        have hne_w : id w ≠ kId := hkId w (List.mem_cons_self ..)
        simp [myDir', hne_w.symm]

end Proof

/-! ### Correctness of Step 2 (`interClusterStep_valid`) -/

/-- For any valid clustering `center` with parameter `T = clusterParam (Fintype.card V)`, running
`interClusterStep` preserves `center` in the first component and produces a valid high-degree
inter-cluster orientation in the second component. -/
theorem interClusterStep_valid {V : Type*} [Fintype V] (G : SimpleGraph V) (id : V → ℕ)
    (hid : Function.Injective id) {center : V → ℕ}
    (hC : IsValidClustering G id (clusterParam (Fintype.card V)) center)
    (π : Fin (Fintype.card V) ≃ V) :
    let out := interClusterStep.run G id (fun v => ((), center v)) π
    (∀ v : V, (out v).1 = center v) ∧
    IsValidInterClusterOrient G id center (fun v => (out v).2) := by
  classical
  rcases isEmpty_or_nonempty V with hE | hNE
  · refine ⟨fun v => isEmptyElim v, ⟨fun u => isEmptyElim u, fun c => isEmptyElim c⟩⟩
  set T := clusterParam (Fintype.card V)
  set d := degreeBound (Fintype.card V)
  set M := clusterMultigraph G hC
  set pick := clusterPick G hC π
  set inp : V → Unit × ℕ := fun v => ((), center v)
  let gDirAt : ℕ → InterEdge G center → Option (ClusterVert id center × ClusterVert id center) :=
    fun k => greedyOrientFold M d pick (interEdgeOrderAt G hid center π k) (fun _ => none)
  have hinv : ∀ k : ℕ, k ≤ Fintype.card V →
      (∀ e c₁ c₂, gDirAt k e = some (c₁, c₂) → M.ends e = s(c₁, c₂)) ∧
      (∀ x : V, (π.symm x).val < k →
        ∃ dirX : ℕ → Option EdgeDir,
          interClusterStep.memAt G id inp π k x = some (center x, dirX) ∧
          (∀ yId dir, dirX yId = some dir →
            ∃ y : V, id y = yId ∧ G.Adj x y ∧ center x ≠ center y)) ∧
      (∀ e : InterEdge G center,
        (e ∈ interEdgeOrderAt G hid center π k →
          ∃ t h : V, e.val = s(t, h) ∧
            gDirAt k e = some (clusterOf hC t, clusterOf hC h) ∧
            ((π.symm t).val < k ∨ (π.symm h).val < k) ∧
            (∀ p, interClusterStep.memAt G id inp π k t = some p → p.2 (id h) = some .out) ∧
            (∀ p, interClusterStep.memAt G id inp π k h = some p → p.2 (id t) = some .in)) ∧
        (e ∉ interEdgeOrderAt G hid center π k → gDirAt k e = none)) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨fun e c₁ c₂ h => by simp [gDirAt, interEdgeOrderAt, greedyOrientFold_nil] at h,
        fun x hx => by omega,
        fun e => ⟨fun h => by simp [interEdgeOrderAt] at h,
          fun _ => by simp [gDirAt, interEdgeOrderAt, greedyOrientFold_nil]⟩⟩
    | succ k ih =>
      intro hk_le
      have hk : k < Fintype.card V := by omega
      obtain ⟨hends_k, hmem_k, hedge_k⟩ := ih (by omega)
      set u := π ⟨k, hk⟩
      set mem := interClusterStep.memAt G id inp π k
      set view := mkSlocalView G id inp mem (4 * T + 2) u
      have hloc : interClusterStep.locality (Fintype.card V) = 4 * T + 2 :=
        interClusterStep_locality _
      have hinit_match : EdgeMapsMatch G hC u (initEdgeOrient view) (gDirAt k) := by
        intro e he_ball
        by_cases he_in : e ∈ interEdgeOrderAt G hid center π k
        · obtain ⟨t, h, hth, hg, hproc, ht_out, hh_in⟩ := (hedge_k e).1 he_in
          right
          refine ⟨t, h, hth, ?_, hg⟩
          have ht_ball : G.edist u t ≤ (4 * T + 2 : ℕ) := he_ball t (hth ▸ Sym2.mem_mk_left t h)
          have hh_ball : G.edist u h ≤ (4 * T + 2 : ℕ) := he_ball h (hth ▸ Sym2.mem_mk_right t h)
          have ht_v : id t ∈ view.ballIds := by
            rw [mkSlocalView_ballIds]; exact Finset.mem_image_of_mem id (mem_ballFinset.2 ht_ball)
          have hh_v : id h ∈ view.ballIds := by
            rw [mkSlocalView_ballIds]; exact Finset.mem_image_of_mem id (mem_ballFinset.2 hh_ball)
          have hex : ∃ a ∈ view.ballIds, ∃ b ∈ view.ballIds, Sym2.map id e.val = s(a, b) ∧
              ∃ p, (view.nodeState a = some p ∧ p.2 b = some .out) ∨
                   (view.nodeState b = some p ∧ p.2 a = some .in) := by
            refine ⟨id t, ht_v, id h, hh_v, by rw [hth, sym2_map_mk], ?_⟩
            rcases hproc with ht_lt | hh_lt
            · obtain ⟨dirT, hmt, _⟩ := hmem_k t ht_lt
              refine ⟨(center t, dirT), Or.inl ⟨?_, ht_out _ hmt⟩⟩
              rw [mkSlocalView_nodeState_id hid inp mem _ ht_ball, hmt]
            · obtain ⟨dirH, hmh, _⟩ := hmem_k h hh_lt
              refine ⟨(center h, dirH), Or.inr ⟨?_, hh_in _ hmh⟩⟩
              rw [mkSlocalView_nodeState_id hid inp mem _ hh_ball, hmh]
          simp only [initEdgeOrient, hex, ↓reduceDIte]
          have hpair : s(id t, id h) = s(hex.choose, hex.choose_spec.2.choose) := by
            have h1 : s(id t, id h) = Sym2.map id e.val := by rw [hth, sym2_map_mk]
            exact h1.trans hex.choose_spec.2.choose_spec.2.1
          have hdisj := hex.choose_spec.2.choose_spec.2.2
          rw [Sym2.eq_iff] at hpair
          rcases hpair with ⟨ha, hb⟩ | ⟨ha, hb⟩
          · exact congrArg some (Prod.ext ha.symm hb.symm)
          · exfalso
            obtain ⟨p, ⟨hsa, hpa⟩ | ⟨hsb, hpb⟩⟩ := hdisj
            · rw [← ha] at hpa
              rw [← hb] at hsa
              rw [mkSlocalView_nodeState_id hid inp mem _ hh_ball] at hsa
              rw [hh_in p hsa] at hpa
              cases hpa
            · rw [← hb] at hpb
              rw [← ha] at hsb
              rw [mkSlocalView_nodeState_id hid inp mem _ ht_ball] at hsb
              rw [ht_out p hsb] at hpb
              cases hpb
        · left
          refine ⟨?_, (hedge_k e).2 he_in⟩
          have hnex : ¬ ∃ a ∈ view.ballIds, ∃ b ∈ view.ballIds, Sym2.map id e.val = s(a, b) ∧
              ∃ p, (view.nodeState a = some p ∧ p.2 b = some .out) ∨
                   (view.nodeState b = some p ∧ p.2 a = some .in) := by
            rintro ⟨a, ha_v, b, hb_v, hab_eq, p, ⟨hsa, _⟩ | ⟨hsb, _⟩⟩
            · rw [mkSlocalView_ballIds, Finset.mem_image] at ha_v hb_v
              obtain ⟨x, hxb, rfl⟩ := ha_v
              obtain ⟨y, hyb, rfl⟩ := hb_v
              rw [mkSlocalView_nodeState_id hid inp mem _ (mem_ballFinset.1 hxb)] at hsa
              have hlt : (π.symm x).val < k := by
                by_contra hge
                dsimp only [mem] at hsa
                rw [interClusterStep.memAt_eq_none_of_le G id inp π
                  (by omega : k ≤ (π.symm x).val)] at hsa
                cases hsa
              have he_xy : e.val = s(x, y) := Sym2.map.injective hid (by simpa using hab_eq)
              exact he_in
                ((mem_interEdgeOrderAt G hid center π k (by omega) e).2 ⟨x, y, he_xy, hlt⟩)
            · rw [mkSlocalView_ballIds, Finset.mem_image] at ha_v hb_v
              obtain ⟨x, hxb, rfl⟩ := ha_v
              obtain ⟨y, hyb, rfl⟩ := hb_v
              rw [mkSlocalView_nodeState_id hid inp mem _ (mem_ballFinset.1 hyb)] at hsb
              have hlt : (π.symm y).val < k := by
                by_contra hge
                dsimp only [mem] at hsb
                rw [interClusterStep.memAt_eq_none_of_le G id inp π
                  (by omega : k ≤ (π.symm y).val)] at hsb
                cases hsb
              have he_yx : e.val = s(y, x) :=
                Sym2.map.injective hid (by simpa [Sym2.eq_swap] using hab_eq)
              exact he_in
                ((mem_interEdgeOrderAt G hid center π k (by omega) e).2 ⟨y, x, he_yx, hlt⟩)
          simp only [initEdgeOrient, hnex, ↓reduceDIte]
      have hrem_nb : ∀ w ∈ interNbsSorted G id center u, G.Adj u w ∧ center w ≠ center u :=
        fun w hw => (mem_interNbsSorted G hid center u w).1 hw
      have hstatus : ∀ (w : V) (hw : w ∈ interNbsSorted G id center u),
          (k < (π.symm w).val →
            gDirAt k (mkInterEdge G (hrem_nb w hw).1 (hrem_nb w hw).2.symm) = none) ∧
          ((π.symm w).val < k →
            ∃ t h : V, s(u, w) = s(t, h) ∧
              gDirAt k (mkInterEdge G (hrem_nb w hw).1 (hrem_nb w hw).2.symm) =
                some (clusterOf hC t, clusterOf hC h)) := by
        intro w hw
        let ew := mkInterEdge G (hrem_nb w hw).1 (hrem_nb w hw).2.symm
        constructor
        · intro hlt
          apply (hedge_k ew).2
          rw [mem_interEdgeOrderAt G hid center π k (by omega)]
          rintro ⟨a, b, hab, ha_lt⟩
          change s(u, w) = s(a, b) at hab
          rw [Sym2.eq_iff] at hab
          rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [u] at ha_lt
          · omega
        · intro hlt
          have hmem_ew : ew ∈ interEdgeOrderAt G hid center π k :=
            (mem_interEdgeOrderAt G hid center π k (by omega) ew).2 ⟨w, u, Sym2.eq_swap, hlt⟩
          obtain ⟨t, h, hth, hg, _, _, _⟩ := (hedge_k ew).1 hmem_ew
          exact ⟨t, h, hth, hg⟩
      obtain ⟨hends_next, _, hres_nb, hres_other⟩ :=
        interFold_invariant G hid hC π k hk mem (interNbsSorted G id center u) hrem_nb
          (interNbsSorted_nodup G hid center u) (initEdgeOrient view) (fun _ => none) (gDirAt k)
          hends_k hinit_match hstatus
      have hgDir_succ : gDirAt (k + 1) =
          greedyOrientFold M d pick
            (newInterEdgesFrom G center π k u (interNbsSorted G id center u) hrem_nb)
            (gDirAt k) := by
        dsimp only [gDirAt]
        simp only [interEdgeOrderAt, hk, ↓reduceDIte, u]
        rw [greedyOrientFold_append]
      have hnbList_eq :
          (view.ballIds.filter fun wId =>
            view.toGraph.Adj view.centerId wId ∧
              viewCenter view wId ≠ some (center u)).sort (· ≤ ·) =
            (interNbsSorted G id center u).map id := by
        rw [interNbsSorted_map_id G hid center u]
        congr 1
        ext wId
        simp only [Finset.mem_filter, view, mkSlocalView_ballIds, Finset.mem_image,
          mem_ballFinset, mkSlocalView_centerId, SimpleGraph.mem_neighborFinset]
        constructor
        · rintro ⟨⟨w, hdw, rfl⟩, hadj, hcw⟩
          have hu0 : G.edist u u ≤ (4 * T + 2 : ℕ) := by simp
          rw [mkSlocalView_toGraph_adj_id hid inp mem _ hu0 hdw] at hadj
          rw [viewCenter, mkSlocalView_nodeInput_id hid inp mem _ hdw] at hcw
          simp only [inp, Option.map_some, ne_eq, Option.some.injEq] at hcw
          exact ⟨w, ⟨hadj, hcw⟩, rfl⟩
        · rintro ⟨w, ⟨hadj, hcw⟩, rfl⟩
          have hu0 : G.edist u u ≤ (4 * T + 2 : ℕ) := by simp
          have hdw : G.edist u w ≤ (4 * T + 2 : ℕ) := by
            rw [G.edist_eq_one_iff_adj.2 hadj]; exact Nat.cast_le.mpr (by omega)
          refine ⟨⟨w, hdw, rfl⟩, (mkSlocalView_toGraph_adj_id hid inp mem _ hu0 hdw).2 hadj, ?_⟩
          rw [viewCenter, mkSlocalView_nodeInput_id hid inp mem _ hdw]
          simp [inp, hcw]
      set res := interFold view d (id u) (center u) ((interNbsSorted G id center u).map id)
        (initEdgeOrient view, fun _ => none)
      have hstep_eq : interClusterStep.step view = (center u, res.2) := by
        have hord_eq : view.graphOrder = Fintype.card V := mkSlocalView_graphOrder ..
        have hcid_eq : view.centerId = id u := mkSlocalView_centerId ..
        have hcu_eq : (viewCenter view (id u)).getD (id u) = center u := by
          rw [viewCenter, mkSlocalView_nodeInput_id hid inp mem _ (by simp)]
          simp [inp]
        change (let uId := view.centerId; let cU := (viewCenter view uId).getD uId;
          let d' := degreeBound view.graphOrder;
          let nbList := (view.ballIds.filter fun wId =>
            view.toGraph.Adj uId wId ∧ viewCenter view wId ≠ some cU).sort (· ≤ ·);
          let r := interFold view d' uId cU nbList (initEdgeOrient view, fun _ => none);
          (cU, r.2)) = (center u, res.2)
        simp only [hord_eq, hcid_eq, hcu_eq]
        rw [← hcid_eq, hnbList_eq, hcid_eq]
      have hmem_succ : ∀ x : V, interClusterStep.memAt G id inp π (k + 1) x =
          if x = u then some (center u, res.2) else mem x := by
        intro x
        rw [interClusterStep.memAt_succ_of_lt G id inp π hk x]
        have hv_eq : mkSlocalView G id inp mem (interClusterStep.locality (Fintype.card V)) u =
            view := by rw [hloc]
        change (if x = u then some (interClusterStep.step
          (mkSlocalView G id inp mem (interClusterStep.locality (Fintype.card V)) u))
          else mem x) = _
        rw [hv_eq, hstep_eq]
      refine ⟨?_, ?_, ?_⟩
      · rw [hgDir_succ]; exact hends_next
      · intro x hx
        by_cases hxu : x = u
        · subst hxu
          refine ⟨res.2, by rw [hmem_succ u]; simp, fun yId dir hdir => ?_⟩
          by_contra hnone
          have hnot_mem : ∀ w ∈ interNbsSorted G id center u, id w ≠ yId := by
            intro w hw heq
            have hnb := hrem_nb w hw
            exact hnone ⟨w, heq, hnb.1, hnb.2.symm⟩
          rw [hres_other yId hnot_mem] at hdir
          cases hdir
        · have hx_lt : (π.symm x).val < k := by
            have hne_k : (π.symm x).val ≠ k := by
              intro heq
              apply hxu
              exact (Equiv.symm_apply_eq π).1 (Fin.ext heq)
            omega
          obtain ⟨dirX, hmx, hdomX⟩ := hmem_k x hx_lt
          exact ⟨dirX, by rw [hmem_succ x]; simp only [hxu, ↓reduceIte]; exact hmx, hdomX⟩
      · intro e
        constructor
        · intro he_in
          by_cases he_prev : e ∈ interEdgeOrderAt G hid center π k
          · obtain ⟨t, h, hth, hg, hproc, ht_out, hh_in⟩ := (hedge_k e).1 he_prev
            have he_not_new : e ∉ newInterEdgesFrom G center π k u
                (interNbsSorted G id center u) hrem_nb := by
              have hnd := nodup_interEdgeOrderAt G hid center π (k + 1) hk_le
              simp only [interEdgeOrderAt, hk, ↓reduceDIte, List.nodup_append] at hnd
              exact fun hnew => hnd.2.2 e he_prev e hnew rfl
            have hg_eq : gDirAt (k + 1) e = some (clusterOf hC t, clusterOf hC h) := by
              rw [hgDir_succ, greedyOrientFold_preserves_of_not_mem M d pick _ _ he_not_new, hg]
            refine ⟨t, h, hth, hg_eq, hproc.imp (fun h => by omega) (fun h => by omega), ?_, ?_⟩
            · intro p hmt
              rw [hmem_succ t] at hmt
              split_ifs at hmt with htu
              · cases hmt
                have hh_nb : h ∈ interNbsSorted G id center u := by
                  obtain ⟨heG, a, b, hab, hne⟩ := e.2
                  have hadj : G.Adj u h := by
                    have := G.mem_edgeFinset.1 heG; rw [hth, htu] at this; exact this
                  have hne' : center h ≠ center u := by
                    rw [hth, htu, Sym2.eq_iff] at hab
                    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact hne.symm
                    · exact hne
                  exact (mem_interNbsSorted G hid center u h).2 ⟨hadj, hne'⟩
                obtain ⟨t', h', hth', hg', hdir'⟩ := hres_nb h hh_nb
                have heq_e : mkInterEdge G (hrem_nb h hh_nb).1 (hrem_nb h hh_nb).2.symm = e :=
                  Subtype.ext (htu ▸ hth.symm)
                rw [heq_e, ← hgDir_succ, hg_eq] at hg'
                injection hg' with hp; injection hp with hct' _
                have ht'_eq : t' = u := by
                  have hsym : s(t', h') = s(u, h) := hth'.symm
                  rw [Sym2.eq_iff] at hsym
                  rcases hsym with ⟨ht', _⟩ | ⟨ht', _⟩
                  · exact ht'
                  · exfalso
                    exact (hrem_nb h hh_nb).2
                      ((clusterOf_eq_iff hid hC h u).1 (htu ▸ (ht' ▸ hct'.symm)))
                simpa [u, ht'_eq] using hdir'
              · exact ht_out p hmt
            · intro p hmh
              rw [hmem_succ h] at hmh
              split_ifs at hmh with hhu
              · cases hmh
                have ht_nb : t ∈ interNbsSorted G id center u := by
                  obtain ⟨heG, a, b, hab, hne⟩ := e.2
                  have hadj : G.Adj u t := by
                    have := G.mem_edgeFinset.1 heG; rw [hth, hhu] at this; exact this.symm
                  have hne' : center t ≠ center u := by
                    rw [hth, hhu, Sym2.eq_iff] at hab
                    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact hne
                    · exact hne.symm
                  exact (mem_interNbsSorted G hid center u t).2 ⟨hadj, hne'⟩
                obtain ⟨t', h', hth', hg', hdir'⟩ := hres_nb t ht_nb
                have heq_e : mkInterEdge G (hrem_nb t ht_nb).1 (hrem_nb t ht_nb).2.symm = e :=
                  Subtype.ext (Sym2.eq_swap.trans (hhu ▸ hth.symm))
                rw [heq_e, ← hgDir_succ, hg_eq] at hg'
                injection hg' with hp; injection hp with hct' _
                have ht'_ne : t' ≠ u := by
                  intro heq
                  rw [heq] at hct'
                  exact (hrem_nb t ht_nb).2 ((clusterOf_eq_iff hid hC t u).1 hct')
                simpa [u, ht'_ne] using hdir'
              · exact hh_in p hmh
          · -- Newly oriented at step `k`!
            simp only [interEdgeOrderAt, hk, ↓reduceDIte, List.mem_append] at he_in
            have he_new := he_in.resolve_left he_prev
            rw [mem_newInterEdgesFrom] at he_new
            obtain ⟨w, hw_nb, hw_gt, he_eq⟩ := he_new
            obtain ⟨t, h, hth, hg', hdir'⟩ := hres_nb w hw_nb
            have heq_e : mkInterEdge G (hrem_nb w hw_nb).1 (hrem_nb w hw_nb).2.symm = e :=
              Subtype.ext he_eq.symm
            rw [heq_e, ← hgDir_succ] at hg'
            have hth_e : e.val = s(t, h) := he_eq.trans hth
            have hproc : (π.symm t).val < k + 1 ∨ (π.symm h).val < k + 1 := by
              rw [Sym2.eq_iff] at hth
              rcases hth with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · left; simp
              · right; simp
            refine ⟨t, h, hth_e, hg', hproc, ?_, ?_⟩
            · intro p hmt
              rw [hmem_succ t] at hmt
              split_ifs at hmt with htu
              · cases hmt
                have hhw : h = w := by
                  rw [Sym2.eq_iff] at hth
                  rcases hth with ⟨_, rfl⟩ | ⟨_, h2⟩
                  · rfl
                  · exact absurd (htu.symm.trans h2.symm) (hrem_nb w hw_nb).1.ne
                rw [hhw, hdir']
                simp [u, htu]
              · exfalso
                have ht_w : t = w := by
                  rw [Sym2.eq_iff] at hth
                  rcases hth with ⟨h1, _⟩ | ⟨_, h2⟩
                  · exact absurd h1.symm htu
                  · exact h2.symm
                rw [ht_w] at hmt
                dsimp only [mem] at hmt
                rw [interClusterStep.memAt_eq_none_of_le G id inp π
                  (by omega : k ≤ (π.symm w).val)] at hmt
                cases hmt
            · intro p hmh
              rw [hmem_succ h] at hmh
              split_ifs at hmh with hhu
              · cases hmh
                have htw : t = w := by
                  rw [Sym2.eq_iff] at hth
                  rcases hth with ⟨_, h2⟩ | ⟨_, h2⟩
                  · exact absurd (hhu.symm.trans h2.symm) (hrem_nb w hw_nb).1.ne
                  · exact h2.symm
                rw [htw, hdir', ite_eq_right (htw.symm ▸ (hrem_nb w hw_nb).1.ne.symm)]
              · exfalso
                have hh_w : h = w := by
                  rw [Sym2.eq_iff] at hth
                  rcases hth with ⟨_, h2⟩ | ⟨h1, _⟩
                  · exact h2.symm
                  · exact absurd h1.symm hhu
                rw [hh_w] at hmh
                dsimp only [mem] at hmh
                rw [interClusterStep.memAt_eq_none_of_le G id inp π
                  (by omega : k ≤ (π.symm w).val)] at hmh
                cases hmh
        · intro he_not
          have he_prev : e ∉ interEdgeOrderAt G hid center π k := fun h => by
            apply he_not
            simp only [interEdgeOrderAt, hk, ↓reduceDIte, List.mem_append]
            exact Or.inl h
          have he_new : e ∉ newInterEdgesFrom G center π k u
              (interNbsSorted G id center u) hrem_nb := fun h => by
            apply he_not
            simp only [interEdgeOrderAt, hk, ↓reduceDIte, List.mem_append]
            exact Or.inr h
          rw [hgDir_succ, greedyOrientFold_preserves_of_not_mem M d pick _ _ he_new,
            (hedge_k e).2 he_prev]
  -- Extract final properties at `k = Fintype.card V`
  obtain ⟨_, hmem_end, hedge_end⟩ := hinv (Fintype.card V) le_rfl
  have hrun_eq : ∀ v : V, interClusterStep.run G id inp π v =
      interClusterStep.finalState G id inp π v := fun v => by
    rw [interClusterStep.run_eq]; rfl
  have hmem_final : ∀ v : V,
      interClusterStep.memAt G id inp π (Fintype.card V) v =
        some (interClusterStep.run G id inp π v) := fun v => by
    rw [hrun_eq v, interClusterStep.memAt_card_eq_some_finalState]
  have hfst : ∀ v : V, (interClusterStep.run G id inp π v).1 = center v := by
    intro v
    obtain ⟨dirV, hmv, _⟩ := hmem_end v (π.symm v).isLt
    rw [hmem_final v] at hmv
    injection hmv with hp
    exact congrArg Prod.fst hp
  have hmem_all : ∀ e : InterEdge G center,
      e ∈ interEdgeOrderAt G hid center π (Fintype.card V) := by
    intro e
    obtain ⟨_, a, b, hab, _⟩ := e.2
    exact (mem_interEdgeOrderAt G hid center π (Fintype.card V) le_rfl e).2
      ⟨a, b, hab, (π.symm a).isLt⟩
  refine ⟨hfst, ⟨?_, ?_⟩⟩
  · intro u w hadj hne
    let e := mkInterEdge G hadj hne
    obtain ⟨t, h, hth, _, _, ht_out, hh_in⟩ := (hedge_end e).1 (hmem_all e)
    change s(u, w) = s(t, h) at hth
    rw [Sym2.eq_iff] at hth
    rcases hth with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨.out, ht_out _ (hmem_final u), hh_in _ (hmem_final w)⟩
    · exact ⟨.in, hh_in _ (hmem_final u), ht_out _ (hmem_final w)⟩
  · intro c hc hdeg
    let cV : ClusterVert id center := ⟨c, hc⟩
    have hnd := nodup_interEdgeOrderAt G hid center π (Fintype.card V) le_rfl
    have hvalid := greedyHighDegreeOrient_valid_degreeBound M
      (card_clusterVert_le id center) pick
      (interEdgeOrderAt G hid center π (Fintype.card V)) hnd hmem_all
    have hdegM : d ≤ M.vertexDegree cV := by
      rwa [clusterMultigraph_vertexDegree_eq G hid hC cV]
    obtain ⟨e, htail⟩ := (isHighDegreeSinkless_iff M d _).1 hvalid cV hdegM
    obtain ⟨t, h, hth, hg, _, ht_out, _⟩ := (hedge_end e).1 (hmem_all e)
    have htail_eq : (greedyHighDegreeOrient M d pick
        (interEdgeOrderAt G hid center π (Fintype.card V)) hnd hmem_all).tail e =
        clusterOf hC t :=
      greedyHighDegreeOrient_tail_eq M d pick _ hnd hmem_all hg
    have hct : clusterOf hC t = cV := htail_eq.symm.trans htail
    have hcenter_t : center t = id c := by
      rw [← id_clusterOf hC t, hct]
    have hadj_th : G.Adj t h := by
      have := G.mem_edgeFinset.1 e.2.1; rwa [hth] at this
    have hne_th : center t ≠ center h := by
      obtain ⟨_, a, b, hab, hne⟩ := e.2
      rw [hth, Sym2.eq_iff] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hne
      · exact hne.symm
    exact ⟨t, h, hcenter_t, fun hch => hne_th (hcenter_t.trans hch.symm), hadj_th,
      ht_out _ (hmem_final t)⟩

end Papers.arxiv_2108_02655

