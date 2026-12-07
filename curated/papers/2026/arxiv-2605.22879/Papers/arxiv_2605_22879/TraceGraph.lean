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

public import CslibFrontier.Algorithms.Reachability.BreadthFirst
public import CslibFrontier.DataStructure.AVLTree.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Logic.Relation

import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Status-Filtered Trace Graphs and Reachability

This module formalizes the abstract trace-graph model of `arXiv:2605.22879` (*Budgeted Dynamic
Trace Structures for Token-Efficient Sequential Computation*):

- Section 2.1 (`main.tex:167-198`): edge state type `EdgeState`, status-labeled directed edges
  `TraceEdge`, rooted trace graphs `TraceGraph`, Definition 2.1 (`CurrentParentInvariant` and its
  partial-parent-function equivalence), filtered children `children`, least-closed filtered
  descendants `desc`, and the bridge to `Cslib.Reachability.search`.
- Shortest filtered path distance `filteredDist` (for Appendix A.1 frontier ordering), reachable
  filtered edge count `reachableEdgeCount` (`m_P(u)` in §5), and abstract `upsert`/`setState`
  preservation of `CurrentParentInvariant`.
- In-order traversal `avlToList` of `Cslib.DataStructure.AVLTree`, proving canonical shape-free
  equality with `Finset.sort`.
-/

public section

namespace Papers.arxiv_2605_22879

open Cslib.DataStructure

/-! ### Edge states and abstract trace graphs (§2.1) -/

/-- Default binary edge status set `{active, closed}` (§2.1). -/
inductive EdgeState where
  /-- An active trace branch edge. -/
  | active
  /-- A closed trace branch edge. -/
  | closed
  deriving DecidableEq, Repr

/-- `EdgeState` is finite with cardinality `2`. -/
instance instFintypeEdgeState : Fintype EdgeState where
  elems := {.active, .closed}
  complete := fun x => by cases x <;> simp

/-- Linear order on `EdgeState` with `active < closed`. -/
instance instLinearOrderEdgeState : LinearOrder EdgeState where
  le a b := match a, b with
    | .active, _ => True
    | .closed, .active => False
    | .closed, .closed => True
  le_refl a := by cases a <;> trivial
  le_trans a b c := by cases a <;> cases b <;> cases c <;> simp
  le_antisymm a b := by cases a <;> cases b <;> simp
  le_total a b := by cases a <;> cases b <;> simp
  toDecidableLE a b := by
    cases a <;> cases b
    · exact isTrue trivial
    · exact isTrue trivial
    · exact isFalse (fun h => h)
    · exact isTrue trivial

/-- `Fintype.card EdgeState = 2`. -/
@[simp]
theorem card_edgeState : Fintype.card EdgeState = 2 := by
  decide

/-- A directed, status-labeled trace edge `(u, v, σ)` from parent `u` to child `v` (§2.1). -/
@[ext]
structure TraceEdge (V S : Type*) where
  /-- The parent vertex `u`. -/
  parent : V
  /-- The child vertex `v`. -/
  child : V
  /-- The edge state `σ ∈ S`. -/
  state : S
  deriving DecidableEq, Repr

/-- A rooted, status-labeled directed trace graph `G = (V, E)` with distinguished root `r`
(§2.1). -/
@[ext]
structure TraceGraph (V S : Type*) where
  /-- The finite vertex set `V`. -/
  vertices : Finset V
  /-- The distinguished root vertex `r`. -/
  root : V
  /-- The finite set `E` of status-labeled directed edges. -/
  edges : Finset (TraceEdge V S)

namespace TraceGraph

/-- A trace graph is well-formed if its root and all edge endpoints belong to `vertices`. -/
def WellFormed {V S : Type*} (G : TraceGraph V S) : Prop :=
  G.root ∈ G.vertices ∧ ∀ e ∈ G.edges, e.parent ∈ G.vertices ∧ e.child ∈ G.vertices

/-- The root of a well-formed trace graph belongs to `G.vertices`. -/
theorem WellFormed.root_mem {V S : Type*} {G : TraceGraph V S} (h : G.WellFormed) :
    G.root ∈ G.vertices := h.1

/-- The parent of every edge in a well-formed trace graph belongs to `G.vertices`. -/
theorem WellFormed.parent_mem {V S : Type*} {G : TraceGraph V S} (h : G.WellFormed)
    {e : TraceEdge V S} (he : e ∈ G.edges) : e.parent ∈ G.vertices := (h.2 e he).1

/-- The child of every edge in a well-formed trace graph belongs to `G.vertices`. -/
theorem WellFormed.child_mem {V S : Type*} {G : TraceGraph V S} (h : G.WellFormed)
    {e : TraceEdge V S} (he : e ∈ G.edges) : e.child ∈ G.vertices := (h.2 e he).2

/-- The singleton edgeless trace graph on `{r}` is well-formed. -/
theorem wellFormed_singleton {V S : Type*} (r : V) :
    ({ vertices := {r}, root := r, edges := ∅ } : TraceGraph V S).WellFormed :=
  ⟨Finset.mem_singleton_self r, fun _ h => absurd h (Finset.notMem_empty _)⟩

/-- **Definition 2.1 (Current-parent invariant, `main.tex:176-181`)**: each non-root vertex `v`
appears as the child of at most one edge `(u, v, σ) ∈ E`. -/
def CurrentParentInvariant {V S : Type*} (G : TraceGraph V S) : Prop :=
  ∀ v, v ≠ G.root → ∀ u₁ σ₁ u₂ σ₂,
    ⟨u₁, v, σ₁⟩ ∈ G.edges → ⟨u₂, v, σ₂⟩ ∈ G.edges → u₁ = u₂ ∧ σ₁ = σ₂

/-- Constructor lemma for `CurrentParentInvariant`. -/
theorem currentParentInvariant_of_forall {V S : Type*} {G : TraceGraph V S}
    (h : ∀ v, v ≠ G.root → ∀ u₁ σ₁ u₂ σ₂,
      ⟨u₁, v, σ₁⟩ ∈ G.edges → ⟨u₂, v, σ₂⟩ ∈ G.edges → u₁ = u₂ ∧ σ₁ = σ₂) :
    G.CurrentParentInvariant := h

/-- Equivalence in Definition 2.1 (`main.tex:178-180`): the current-parent invariant holds if and
only if there exists a partial parent function `p : V \ {r} ⇀ V` together with a unique edge state
for each parented non-root vertex. -/
theorem currentParentInvariant_iff_exists_parentFun {V S : Type*} (G : TraceGraph V S) :
    G.CurrentParentInvariant ↔
      ∃ (p : {v : V // v ≠ G.root} → Option V) (st : {v : V // v ≠ G.root} → Option S),
        ∀ (v : V) (hv : v ≠ G.root) (u : V) (σ : S),
          ⟨u, v, σ⟩ ∈ G.edges ↔ p ⟨v, hv⟩ = some u ∧ st ⟨v, hv⟩ = some σ := by
  classical
  constructor
  · intro hinv
    refine ⟨fun x => if h : ∃ u σ, ⟨u, x.1, σ⟩ ∈ G.edges then some h.choose else none,
      fun x => if h : ∃ u σ, ⟨u, x.1, σ⟩ ∈ G.edges then some h.choose_spec.choose else none, ?_⟩
    intro v hv u σ
    constructor
    · intro he
      have hex : ∃ u' σ', ⟨u', v, σ'⟩ ∈ G.edges := ⟨u, σ, he⟩
      simp only [dite_eq_left hex, Option.some.injEq]
      have hspec : ⟨hex.choose, v, hex.choose_spec.choose⟩ ∈ G.edges := hex.choose_spec.choose_spec
      exact hinv v hv _ _ _ _ hspec he
    · rintro ⟨hp, hst⟩
      by_cases hex : ∃ u' σ', ⟨u', v, σ'⟩ ∈ G.edges
      · simp only [dite_eq_left hex, Option.some.injEq] at hp hst
        subst hp; subst hst
        exact hex.choose_spec.choose_spec
      · simp [dite_eq_right hex] at hp
  · rintro ⟨p, st, hiff⟩ v hv u₁ σ₁ u₂ σ₂ h₁ h₂
    obtain ⟨hp₁, hs₁⟩ := (hiff v hv u₁ σ₁).mp h₁
    obtain ⟨hp₂, hs₂⟩ := (hiff v hv u₂ σ₂).mp h₂
    exact ⟨Option.some.inj (hp₁.symm.trans hp₂), Option.some.inj (hs₁.symm.trans hs₂)⟩

/-- Filtered children `children_P(u) = {v | ∃ σ, (u, v, σ) ∈ E ∧ P(σ)}` (`main.tex:190-193`). -/
def children {V S : Type*} [DecidableEq V] (G : TraceGraph V S) (P : S → Bool) (u : V) :
    Finset V :=
  (G.edges.filter fun e => e.parent = u ∧ P e.state = true).image TraceEdge.child

/-- Membership characterization of `children`. -/
theorem mem_children_iff {V S : Type*} [DecidableEq V] {G : TraceGraph V S} {P : S → Bool}
    {u v : V} :
    v ∈ G.children P u ↔ ∃ σ, ⟨u, v, σ⟩ ∈ G.edges ∧ P σ = true := by
  simp only [children, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨⟨u', v', σ⟩, ⟨he, hu', hP⟩, hv'⟩
    subst hu'; subst hv'
    exact ⟨σ, he, hP⟩
  · rintro ⟨σ, he, hP⟩
    exact ⟨⟨u, v, σ⟩, ⟨he, rfl, hP⟩, rfl⟩

/-- Filtered child vertices belong to `G.vertices` whenever `G` is well-formed. -/
theorem children_subset_vertices {V S : Type*} [DecidableEq V] {G : TraceGraph V S}
    (hwf : G.WellFormed) (P : S → Bool) (u : V) :
    G.children P u ⊆ G.vertices := by
  intro v hv
  obtain ⟨σ, he, _⟩ := mem_children_iff.mp hv
  exact (hwf.2 _ he).2

/-- Filtered descendant set `desc_P(u)` (`main.tex:194-197`), defined as the transitive closure of
the `P`-filtered child relation. -/
def desc {V S : Type*} [DecidableEq V] (G : TraceGraph V S) (P : S → Bool) (u : V) : Set V :=
  {v | Relation.TransGen (fun x y => y ∈ G.children P x) u v}

/-- `children_P(u) ⊆ desc_P(u)`. -/
theorem children_subset_desc {V S : Type*} [DecidableEq V] (G : TraceGraph V S)
    (P : S → Bool) (u : V) :
    (G.children P u : Set V) ⊆ G.desc P u :=
  fun _ hv => Relation.TransGen.single hv

/-- Every direct filtered child belongs to `desc_P(u)`. -/
theorem mem_desc_of_mem_children {V S : Type*} [DecidableEq V] {G : TraceGraph V S}
    {P : S → Bool} {u v : V} (hv : v ∈ G.children P u) : v ∈ G.desc P u :=
  Relation.TransGen.single hv

/-- `desc_P(u)` is closed under taking `P`-filtered children. -/
theorem desc_closed {V S : Type*} [DecidableEq V] (G : TraceGraph V S)
    (P : S → Bool) (u : V) :
    ∀ x ∈ G.desc P u, (G.children P x : Set V) ⊆ G.desc P u :=
  fun _ hx _ hy => Relation.TransGen.tail hx hy

/-- Extending a descendant by one filtered child stays in `desc_P(u)`. -/
theorem mem_desc_tail {V S : Type*} [DecidableEq V] {G : TraceGraph V S}
    {P : S → Bool} {u x y : V} (hx : x ∈ G.desc P u) (hy : y ∈ G.children P x) :
    y ∈ G.desc P u :=
  Relation.TransGen.tail hx hy

/-- Least-set characterization of `desc_P(u)` (`main.tex:194-196`): `desc_P(u)` is the least set
`D` containing `children_P(u)` and closed under `children_P`. -/
theorem desc_subset_of_closed {V S : Type*} [DecidableEq V] (G : TraceGraph V S)
    (P : S → Bool) (u : V) {D : Set V}
    (hbase : (G.children P u : Set V) ⊆ D)
    (hstep : ∀ x ∈ D, (G.children P x : Set V) ⊆ D) :
    G.desc P u ⊆ D := by
  intro v hv
  induction hv with
  | single h => exact hbase h
  | tail _ hxy ih => exact hstep _ ih hxy

/-- Every filtered descendant belongs to `G.vertices` when `G` is well-formed. -/
theorem desc_subset_vertices {V S : Type*} [DecidableEq V] {G : TraceGraph V S}
    (hwf : G.WellFormed) (P : S → Bool) (u : V) :
    G.desc P u ⊆ (G.vertices : Set V) :=
  G.desc_subset_of_closed P u (G.children_subset_vertices hwf P u)
    fun x _ => G.children_subset_vertices hwf P x

private theorem transGen_of_child_reflTransGen {V S : Type*} [DecidableEq V]
    {G : TraceGraph V S} {P : S → Bool} {u c v : V}
    (hc : c ∈ G.children P u)
    (hr : Relation.ReflTransGen (fun x y => y ∈ G.children P x) c v) :
    v ∈ G.desc P u := by
  induction hr with
  | refl => exact Relation.TransGen.single hc
  | tail _ hstep ih => exact Relation.TransGen.tail ih hstep

/-- Connection between `desc_P(u)` and `Cslib.Reachability.search`: a vertex is in `desc_P(u)` iff
it is reached by `Cslib.Reachability.search` starting from some direct filtered child of `u`. -/
theorem mem_desc_iff_exists_child_mem_search {V S : Type*} [LinearOrder V] {G : TraceGraph V S}
    (hwf : G.WellFormed) (P : S → Bool) (u v : V) :
    v ∈ G.desc P u ↔
      ∃ c ∈ G.children P u,
        v ∈ Cslib.Reachability.search (fun x => (G.children P x).sort (· ≤ ·))
          G.vertices.card c := by
  let succ : V → List V := fun x => (G.children P x).sort (· ≤ ·)
  have hrel : ∀ x y, y ∈ succ x ↔ y ∈ G.children P x := fun x y => Finset.mem_sort (· ≤ ·)
  have hbound : ∀ c ∈ G.children P u,
      ∀ l : List V, l.Nodup →
        (∀ b ∈ l, Relation.ReflTransGen (fun b' c' => c' ∈ succ b') c b) →
          l.length ≤ G.vertices.card := by
    intro c hc l hnodup hreach
    have hsub : l.toFinset ⊆ G.vertices := by
      intro b hb
      have hr : Relation.ReflTransGen (fun x y => y ∈ G.children P x) c b :=
        Relation.ReflTransGen.mono (fun x y hxy => (hrel x y).mp hxy) c b
          (hreach b (List.mem_toFinset.mp hb))
      exact G.desc_subset_vertices hwf P u (transGen_of_child_reflTransGen hc hr)
    calc l.length = l.toFinset.card := (List.toFinset_card_of_nodup hnodup).symm
      _ ≤ G.vertices.card := Finset.card_le_card hsub
  constructor
  · intro hv
    have hhead : ∃ c, c ∈ G.children P u ∧
        Relation.ReflTransGen (fun x y => y ∈ G.children P x) c v := by
      induction hv with
      | single h => exact ⟨_, h, .refl⟩
      | tail _ hstep ih =>
        obtain ⟨c, hc, hr⟩ := ih
        exact ⟨c, hc, hr.tail hstep⟩
    obtain ⟨c, hc, hr⟩ := hhead
    refine ⟨c, hc, (Cslib.Reachability.mem_search_iff (hbound c hc) le_rfl).mpr ?_⟩
    exact Relation.ReflTransGen.mono (fun x y hxy => (hrel x y).mpr hxy) c v hr
  · rintro ⟨c, hc, hmem⟩
    have hr := (Cslib.Reachability.mem_search_iff (hbound c hc) le_rfl).mp hmem
    have hr' : Relation.ReflTransGen (fun x y => y ∈ G.children P x) c v :=
      Relation.ReflTransGen.mono (fun x y hxy => (hrel x y).mp hxy) c v hr
    exact transGen_of_child_reflTransGen hc hr'

/-- Exact-length `P`-filtered path relation of positive length `k ≥ 1` (used for Appendix A.1). -/
inductive HasFilteredPath {V S : Type*} [DecidableEq V] (G : TraceGraph V S) (P : S → Bool) :
    ℕ → V → V → Prop where
  /-- A single `P`-filtered edge has length `1`. -/
  | single {u v : V} : v ∈ G.children P u → HasFilteredPath G P 1 u v
  /-- Extending a length-`k` path by one `P`-filtered edge yields length `k + 1`. -/
  | tail {k : ℕ} {u x v : V} :
      HasFilteredPath G P k u x → v ∈ G.children P x → HasFilteredPath G P (k + 1) u v

/-- A vertex belongs to `desc_P(u)` iff there is a positive-length `P`-filtered path to it. -/
theorem mem_desc_iff_exists_hasFilteredPath {V S : Type*} [DecidableEq V] {G : TraceGraph V S}
    {P : S → Bool} {u v : V} :
    v ∈ G.desc P u ↔ ∃ k, 1 ≤ k ∧ G.HasFilteredPath P k u v := by
  constructor
  · intro hv
    induction hv with
    | single h => exact ⟨1, le_rfl, .single h⟩
    | tail _ hxy ih =>
      obtain ⟨k, hk, hp⟩ := ih
      exact ⟨k + 1, by omega, .tail hp hxy⟩
  · rintro ⟨k, hk, hp⟩
    clear hk
    induction hp with
    | single h => exact Relation.TransGen.single h
    | tail _ hxy ih => exact Relation.TransGen.tail ih hxy

/-- Shortest positive `P`-filtered path distance from `u` to `v` (0 if unreachable). -/
noncomputable def filteredDist {V S : Type*} [DecidableEq V] (G : TraceGraph V S)
    (P : S → Bool) (u v : V) : ℕ :=
  sInf {k : ℕ | 1 ≤ k ∧ G.HasFilteredPath P k u v}

/-- Every `v ∈ desc_P(u)` attains `filteredDist G P u v ≥ 1` via an actual filtered path. -/
theorem filteredDist_spec {V S : Type*} [DecidableEq V] {G : TraceGraph V S}
    {P : S → Bool} {u v : V} (hv : v ∈ G.desc P u) :
    1 ≤ G.filteredDist P u v ∧ G.HasFilteredPath P (G.filteredDist P u v) u v := by
  obtain ⟨k, hk, hp⟩ := mem_desc_iff_exists_hasFilteredPath.mp hv
  exact Nat.sInf_mem (s := {k : ℕ | 1 ≤ k ∧ G.HasFilteredPath P k u v}) ⟨k, hk, hp⟩

/-- `filteredDist` is bounded above by the length of any `P`-filtered path. -/
theorem filteredDist_le_of_hasFilteredPath {V S : Type*} [DecidableEq V] {G : TraceGraph V S}
    {P : S → Bool} {u v : V} {k : ℕ} (hk : 1 ≤ k) (hp : G.HasFilteredPath P k u v) :
    G.filteredDist P u v ≤ k :=
  Nat.sInf_le ⟨hk, hp⟩

/-- Direct filtered children are at shortest-path distance `1`. -/
theorem filteredDist_eq_one_iff {V S : Type*} [DecidableEq V] {G : TraceGraph V S}
    {P : S → Bool} {u v : V} (hv : v ∈ G.desc P u) :
    G.filteredDist P u v = 1 ↔ v ∈ G.children P u := by
  constructor
  · intro h1
    have hp := (G.filteredDist_spec hv).2
    rw [h1] at hp
    cases hp with
    | single h => exact h
    | tail hp0 _ => cases hp0
  · intro hchild
    have hge := (G.filteredDist_spec hv).1
    have hle := G.filteredDist_le_of_hasFilteredPath le_rfl (HasFilteredPath.single hchild)
    omega

/-- Triangle inequality along a single filtered edge. -/
theorem filteredDist_le_succ {V S : Type*} [DecidableEq V] {G : TraceGraph V S}
    {P : S → Bool} {u x y : V} (hx : x ∈ G.desc P u) (hy : y ∈ G.children P x) :
    G.filteredDist P u y ≤ G.filteredDist P u x + 1 := by
  have ⟨_, hpx⟩ := G.filteredDist_spec hx
  exact G.filteredDist_le_of_hasFilteredPath (Nat.succ_pos _) (HasFilteredPath.tail hpx hy)

/-- Any descendant at distance `d + 1` (`d ≥ 1`) has a filtered predecessor at distance `d`. -/
theorem exists_pred_of_filteredDist_eq_succ {V S : Type*} [DecidableEq V] {G : TraceGraph V S}
    {P : S → Bool} {u v : V} {d : ℕ} (hd : 1 ≤ d) (hv : v ∈ G.desc P u)
    (hdist : G.filteredDist P u v = d + 1) :
    ∃ x ∈ G.desc P u, G.filteredDist P u x = d ∧ v ∈ G.children P x := by
  have hp := (G.filteredDist_spec hv).2
  rw [hdist] at hp
  cases hp with
  | single _ => omega
  | @tail _ _ x _ hpx hxv =>
    have hxdesc : x ∈ G.desc P u :=
      mem_desc_iff_exists_hasFilteredPath.mpr ⟨d, hd, hpx⟩
    have hxle : G.filteredDist P u x ≤ d :=
      G.filteredDist_le_of_hasFilteredPath hd hpx
    have hxge : d ≤ G.filteredDist P u x := by
      have htri := G.filteredDist_le_succ hxdesc hxv
      omega
    exact ⟨x, hxdesc, by omega, hxv⟩

/-- Outgoing degree `d(u)` of parent `u` in `G` (summed across all edge states, §5). -/
def parentDegree {V S : Type*} [DecidableEq V] (G : TraceGraph V S) (u : V) : ℕ :=
  (G.edges.filter fun e => e.parent = u).card

/-- Characterization of `parentDegree` as the cardinality of outgoing edges from `u`. -/
theorem parentDegree_eq_card_filter {V S : Type*} [DecidableEq V] (G : TraceGraph V S) (u : V) :
    G.parentDegree u = (G.edges.filter fun e => e.parent = u).card := by rfl

/-- Filtered descendant finset `descFinset_P(u)` for well-formed graphs. -/
noncomputable def descFinset {V S : Type*} [DecidableEq V] (G : TraceGraph V S)
    (P : S → Bool) (u : V) : Finset V := by
  classical
  exact G.vertices.filter fun v => v ∈ G.desc P u

/-- Membership in `descFinset` agrees with `desc` on well-formed trace graphs. -/
theorem mem_descFinset_iff {V S : Type*} [DecidableEq V] {G : TraceGraph V S}
    (hwf : G.WellFormed) {P : S → Bool} {u v : V} :
    v ∈ G.descFinset P u ↔ v ∈ G.desc P u := by
  classical
  simp only [descFinset, Finset.mem_filter, and_iff_right_iff_imp]
  exact fun hv => G.desc_subset_vertices hwf P u hv

/-- The set of `P`-filtered edges reachable from `u` (`m_P(u)` in §5, `main.tex:738`). -/
noncomputable def reachableFilteredEdges {V S : Type*} [DecidableEq V]
    (G : TraceGraph V S) (P : S → Bool) (u : V) : Finset (TraceEdge V S) := by
  classical
  exact G.edges.filter fun e => (e.parent = u ∨ e.parent ∈ G.desc P u) ∧ P e.state = true

/-- Number of edges `m_P(u)` reachable from `u` under predicate `P` (§5, `main.tex:738`). -/
noncomputable def reachableEdgeCount {V S : Type*} [DecidableEq V]
    (G : TraceGraph V S) (P : S → Bool) (u : V) : ℕ :=
  (G.reachableFilteredEdges P u).card

/-- Every filtered descendant has an incoming edge in `reachableFilteredEdges`, so
`|desc_P(u)| ≤ m_P(u)`. -/
theorem card_descFinset_le_reachableEdgeCount {V S : Type*} [DecidableEq V]
    {G : TraceGraph V S} (hwf : G.WellFormed) (P : S → Bool) (u : V) :
    (G.descFinset P u).card ≤ G.reachableEdgeCount P u := by
  classical
  have hsub : G.descFinset P u ⊆ (G.reachableFilteredEdges P u).image TraceEdge.child := by
    intro v hv
    have hv' : v ∈ G.desc P u := (G.mem_descFinset_iff hwf).mp hv
    rw [Finset.mem_image]
    cases hv' with
    | single h =>
      obtain ⟨σ, he, hP⟩ := mem_children_iff.mp h
      exact ⟨⟨u, v, σ⟩, Finset.mem_filter.mpr ⟨he, Or.inl rfl, hP⟩, rfl⟩
    | tail hx hxy =>
      obtain ⟨σ, he, hP⟩ := mem_children_iff.mp hxy
      exact ⟨⟨_, v, σ⟩, Finset.mem_filter.mpr ⟨he, Or.inr hx, hP⟩, rfl⟩
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

/-- Sum of `P`-filtered child counts over `{u} ∪ desc_P(u)` is bounded by `m_P(u)`. -/
theorem sum_children_le_reachableEdgeCount {V S : Type*} [DecidableEq V]
    {G : TraceGraph V S} (hwf : G.WellFormed) (P : S → Bool) (u : V) :
    ∑ x ∈ insert u (G.descFinset P u), (G.children P x).card ≤ G.reachableEdgeCount P u := by
  classical
  let E := G.reachableFilteredEdges P u
  have hle : ∀ x ∈ insert u (G.descFinset P u),
      (G.children P x).card ≤ (E.filter fun e => e.parent = x).card := by
    intro x hx
    have hsub : G.children P x ⊆ (E.filter fun e => e.parent = x).image TraceEdge.child := by
      intro v hv
      obtain ⟨σ, he, hP⟩ := mem_children_iff.mp hv
      rw [Finset.mem_image]
      refine ⟨⟨x, v, σ⟩, Finset.mem_filter.mpr ⟨?_, rfl⟩, rfl⟩
      refine Finset.mem_filter.mpr ⟨he, ?_, hP⟩
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact Or.inl rfl
      · exact Or.inr ((G.mem_descFinset_iff hwf).mp hx')
    exact (Finset.card_le_card hsub).trans Finset.card_image_le
  calc ∑ x ∈ insert u (G.descFinset P u), (G.children P x).card
      ≤ ∑ x ∈ insert u (G.descFinset P u), (E.filter fun e => e.parent = x).card :=
        Finset.sum_le_sum hle
    _ = ((insert u (G.descFinset P u)).biUnion fun x => E.filter fun e => e.parent = x).card := by
        rw [Finset.card_biUnion]
        intro x _ y _ hxy
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro e he₁ he₂
        exact hxy ((Finset.mem_filter.mp he₁).2.symm.trans (Finset.mem_filter.mp he₂).2)
    _ ≤ E.card := Finset.card_le_card fun e he => by
        obtain ⟨_, _, he'⟩ := Finset.mem_biUnion.mp he
        exact (Finset.mem_filter.mp he').1

/-- Abstract edge upsert on `TraceGraph`: moves child `v` to parent `u` with state `σ` (§2.4). -/
def upsert {V S : Type*} [DecidableEq V] [DecidableEq S]
    (G : TraceGraph V S) (u v : V) (σ : S) : TraceGraph V S where
  vertices := insert u (insert v G.vertices)
  root := G.root
  edges := insert ⟨u, v, σ⟩ (G.edges.filter fun e => e.child ≠ v)

/-- `upsert` preserves the root vertex. -/
@[simp]
theorem upsert_root {V S : Type*} [DecidableEq V] [DecidableEq S]
    (G : TraceGraph V S) (u v : V) (σ : S) :
    (G.upsert u v σ).root = G.root := by rfl

/-- `upsert` adds `u` and `v` to `vertices`. -/
@[simp]
theorem upsert_vertices {V S : Type*} [DecidableEq V] [DecidableEq S]
    (G : TraceGraph V S) (u v : V) (σ : S) :
    (G.upsert u v σ).vertices = insert u (insert v G.vertices) := by rfl

/-- Edge membership after `upsert`. -/
theorem mem_upsert_edges_iff {V S : Type*} [DecidableEq V] [DecidableEq S]
    (G : TraceGraph V S) (u v : V) (σ : S) (e : TraceEdge V S) :
    e ∈ (G.upsert u v σ).edges ↔ e = ⟨u, v, σ⟩ ∨ (e ∈ G.edges ∧ e.child ≠ v) := by
  simp [TraceGraph.upsert]

/-- `upsert` preserves `WellFormed`. -/
theorem WellFormed.upsert {V S : Type*} [DecidableEq V] [DecidableEq S]
    {G : TraceGraph V S} (hwf : G.WellFormed) (u v : V) (σ : S) :
    (G.upsert u v σ).WellFormed := by
  refine ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hwf.1), fun e he => ?_⟩
  rcases Finset.mem_insert.mp he with rfl | he'
  · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
  · have hmem := hwf.2 e (Finset.mem_filter.mp he').1
    exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem.1),
      Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hmem.2)⟩

/-- `upsert` preserves `CurrentParentInvariant` (§2.1, `main.tex:183-188`). -/
theorem CurrentParentInvariant.upsert {V S : Type*} [DecidableEq V] [DecidableEq S]
    {G : TraceGraph V S} (hinv : G.CurrentParentInvariant) (u v : V) (σ : S) :
    (G.upsert u v σ).CurrentParentInvariant := by
  intro w hw u₁ σ₁ u₂ σ₂ h₁ h₂
  simp only [TraceGraph.upsert, Finset.mem_insert, Finset.mem_filter, TraceEdge.mk.injEq] at h₁ h₂
  by_cases hwv : w = v
  · subst hwv
    rcases h₁ with ⟨rfl, _, rfl⟩ | ⟨_, hne⟩
    · rcases h₂ with ⟨rfl, _, rfl⟩ | ⟨_, hne⟩
      · exact ⟨rfl, rfl⟩
      · exact absurd rfl hne
    · exact absurd rfl hne
  · rcases h₁ with ⟨_, hEq, _⟩ | ⟨he₁, _⟩
    · exact absurd hEq hwv
    · rcases h₂ with ⟨_, hEq, _⟩ | ⟨he₂, _⟩
      · exact absurd hEq hwv
      · exact hinv w hw u₁ σ₁ u₂ σ₂ he₁ he₂

/-- Abstract state update on `TraceGraph`: replaces the state of `v`'s current edge by `σ`
(§2.4). -/
def setState {V S : Type*} [DecidableEq V] [DecidableEq S]
    (G : TraceGraph V S) (v : V) (σ : S) : TraceGraph V S where
  vertices := G.vertices
  root := G.root
  edges := G.edges.image fun e => if e.child = v then ⟨e.parent, e.child, σ⟩ else e

/-- `setState` preserves the root vertex. -/
@[simp]
theorem setState_root {V S : Type*} [DecidableEq V] [DecidableEq S]
    (G : TraceGraph V S) (v : V) (σ : S) :
    (G.setState v σ).root = G.root := by rfl

/-- `setState` preserves the vertex set. -/
@[simp]
theorem setState_vertices {V S : Type*} [DecidableEq V] [DecidableEq S]
    (G : TraceGraph V S) (v : V) (σ : S) :
    (G.setState v σ).vertices = G.vertices := by rfl

/-- Edge membership after `setState`. -/
theorem mem_setState_edges_iff {V S : Type*} [DecidableEq V] [DecidableEq S]
    (G : TraceGraph V S) (v : V) (σ : S) (e : TraceEdge V S) :
    e ∈ (G.setState v σ).edges ↔
      ∃ e₀ ∈ G.edges, (if e₀.child = v then ⟨e₀.parent, e₀.child, σ⟩ else e₀) = e := by
  simp [TraceGraph.setState]

/-- `setState` preserves `WellFormed`. -/
theorem WellFormed.setState {V S : Type*} [DecidableEq V] [DecidableEq S]
    {G : TraceGraph V S} (hwf : G.WellFormed) (v : V) (σ : S) :
    (G.setState v σ).WellFormed := by
  refine ⟨hwf.1, fun e he => ?_⟩
  obtain ⟨e₀, he₀, rfl⟩ := Finset.mem_image.mp he
  split_ifs
  · exact hwf.2 e₀ he₀
  · exact hwf.2 e₀ he₀

/-- `setState` preserves `CurrentParentInvariant`. -/
theorem CurrentParentInvariant.setState {V S : Type*} [DecidableEq V] [DecidableEq S]
    {G : TraceGraph V S} (hinv : G.CurrentParentInvariant) (v : V) (σ : S) :
    (G.setState v σ).CurrentParentInvariant := by
  intro w hw u₁ σ₁ u₂ σ₂ h₁ h₂
  obtain ⟨e₁, he₁, hEq₁⟩ := Finset.mem_image.mp h₁
  obtain ⟨e₂, he₂, hEq₂⟩ := Finset.mem_image.mp h₂
  by_cases h₁v : e₁.child = v <;> by_cases h₂v : e₂.child = v
  · rw [ite_eq_left h₁v] at hEq₁; rw [ite_eq_left h₂v] at hEq₂
    have h₁' := TraceEdge.mk.inj hEq₁
    have h₂' := TraceEdge.mk.inj hEq₂
    have h1 : ⟨u₁, w, e₁.state⟩ ∈ G.edges := by
      have : e₁ = ⟨u₁, w, e₁.state⟩ := TraceEdge.ext h₁'.1 h₁'.2.1 rfl
      exact this ▸ he₁
    have h2 : ⟨u₂, w, e₂.state⟩ ∈ G.edges := by
      have : e₂ = ⟨u₂, w, e₂.state⟩ := TraceEdge.ext h₂'.1 h₂'.2.1 rfl
      exact this ▸ he₂
    exact ⟨(hinv w hw u₁ e₁.state u₂ e₂.state h1 h2).1, h₁'.2.2.symm.trans h₂'.2.2⟩
  · rw [ite_eq_left h₁v] at hEq₁; rw [ite_eq_right h₂v] at hEq₂
    have h₁' := TraceEdge.mk.inj hEq₁
    have hwv : w = v := h₁'.2.1.symm.trans h₁v
    have hcv : e₂.child = w := congrArg TraceEdge.child hEq₂
    exact absurd (hcv.trans hwv) h₂v
  · rw [ite_eq_right h₁v] at hEq₁; rw [ite_eq_left h₂v] at hEq₂
    have h₂' := TraceEdge.mk.inj hEq₂
    have hwv : w = v := h₂'.2.1.symm.trans h₂v
    have hcv : e₁.child = w := congrArg TraceEdge.child hEq₁
    exact absurd (hcv.trans hwv) h₁v
  · rw [ite_eq_right h₁v] at hEq₁; rw [ite_eq_right h₂v] at hEq₂
    subst hEq₁; subst hEq₂
    exact hinv w hw u₁ σ₁ u₂ σ₂ he₁ he₂

end TraceGraph

/-! ### In-order traversal of `Cslib.DataStructure.AVLTree` -/

/-- In-order traversal of an `AVLTree`, visiting each internal node once. -/
@[expose] def avlToList {V : Type*} : AVLTree V → List V
  | .nil => []
  | .node a _ l r => avlToList l ++ a :: avlToList r

/-- The in-order traversal length equals `numNodes`. -/
@[simp]
theorem length_avlToList {V : Type*} (t : AVLTree V) :
    (avlToList t).length = t.numNodes := by
  induction t with
  | nil => rfl
  | node a h l r ihl ihr =>
    simp only [avlToList, List.length_append, List.length_cons, AVLTree.numNodes_node, ihl, ihr]
    omega

/-- Membership in `avlToList t` matches `AVLTree.elements t`. -/
theorem mem_avlToList_iff {V : Type*} [LinearOrder V] {t : AVLTree V} {x : V} :
    x ∈ avlToList t ↔ x ∈ AVLTree.elements t := by
  induction t with
  | nil => simp [avlToList]
  | node a h l r ihl ihr =>
    simp only [avlToList, List.mem_append, List.mem_cons, AVLTree.mem_elements_node, ihl, ihr]
    tauto

/-- In-order traversal of a strictly ordered `AVLTree` is strictly increasing. -/
theorem pairwise_lt_avlToList {V : Type*} [LinearOrder V] {t : AVLTree V}
    (ht : AVLTree.Ordered t) :
    (avlToList t).Pairwise (· < ·) := by
  induction t with
  | nil => exact List.Pairwise.nil
  | node a h l r ihl ihr =>
    obtain ⟨hol, hor, hl_a, ha_r⟩ := ht
    rw [avlToList, List.pairwise_append]
    refine ⟨ihl hol, List.pairwise_cons.mpr ⟨?_, ihr hor⟩, ?_⟩
    · intro y hy
      exact ha_r y (mem_avlToList_iff.mp hy)
    · intro x hx y hy
      have hxa : x < a := hl_a x (mem_avlToList_iff.mp hx)
      rcases List.mem_cons.mp hy with rfl | hyr
      · exact hxa
      · exact hxa.trans (ha_r y (mem_avlToList_iff.mp hyr))

/-- In-order traversal of any ordered `AVLTree` produces the unique canonical sorted list of its
represented `Finset`, independent of internal tree shape. -/
theorem avlToList_eq_sort {V : Type*} [LinearOrder V] {t : AVLTree V}
    (ht : AVLTree.Ordered t) :
    avlToList t = (AVLTree.elements t).sort (· ≤ ·) := by
  have hlt₁ : (avlToList t).Pairwise (· < ·) := pairwise_lt_avlToList ht
  have hle₁ : (avlToList t).Pairwise (· ≤ ·) := hlt₁.imp le_of_lt
  have hnd₁ : (avlToList t).Nodup := hlt₁.imp ne_of_lt
  have hle₂ : ((AVLTree.elements t).sort (· ≤ ·)).Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
  have hnd₂ : ((AVLTree.elements t).sort (· ≤ ·)).Nodup := Finset.sort_nodup _ _
  have hperm : List.Perm (avlToList t) ((AVLTree.elements t).sort (· ≤ ·)) :=
    (List.perm_ext_iff_of_nodup hnd₁ hnd₂).mpr fun x =>
      mem_avlToList_iff.trans (Finset.mem_sort (· ≤ ·)).symm
  exact hperm.eq_of_pairwise (fun _ _ _ _ h₁ h₂ => le_antisymm h₁ h₂) hle₁ hle₂

end Papers.arxiv_2605_22879
