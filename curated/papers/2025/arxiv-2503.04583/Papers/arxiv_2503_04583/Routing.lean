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

public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Network.Branching

/-!
# Deterministic Routing Schemes, Channel Dependencies, and Deadlock-Free Routing

This module formalizes deterministic routing schemes on finite channel sets
`E : Finset (Σ u v, Q u v)` over arbitrary vertex types `V : Type u` and arrow families
`Q : V → V → Type v` (supporting parallel channels, antiparallel channels, and self-loops) under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Deterministic routing schemes and channel lists** (`Papers.arxiv_2503_04583.Routing`,
   `Papers.arxiv_2503_04583.Routing.directedReachable`,
   `Papers.arxiv_2503_04583.Routing.IsSimple`,
   `Papers.arxiv_2503_04583.restrictedArcEquivChannel`,
   `Papers.arxiv_2503_04583.Routing.routeChannels`).
2. **The channel dependency digraph** (`Papers.arxiv_2503_04583.Routing.dependencyDigraph`),
   characterizing adjacent channel pairs along routes via list infixes and proving endpoint
   incidence (`e₁.1.2.1 = e₂.1.1`).
3. **The operational Dally–Seitz deadlock model and Dally–Seitz theorem**
   (`Papers.arxiv_2503_04583.InTransitPacket`, `Papers.arxiv_2503_04583.Deadlock`,
   `Papers.arxiv_2503_04583.Routing.IsDeadlockFree`,
   `Papers.arxiv_2503_04583.Routing.isDeadlockFree_iff_isAcyclic_dependencyDigraph`), proving
   that a routing scheme admits no nonempty closed waiting configuration of in-transit packets if
   and only if its channel dependency digraph is acyclic.

## Main declarations

* `Papers.arxiv_2503_04583.Routing`, `Papers.arxiv_2503_04583.Routing.directedReachable`,
  `Papers.arxiv_2503_04583.Routing.IsSimple`,
  `Papers.arxiv_2503_04583.restrictedArcEquivChannel`,
  `Papers.arxiv_2503_04583.Routing.routeChannels`
* `Papers.arxiv_2503_04583.Routing.dependencyDigraph`,
  `Papers.arxiv_2503_04583.Routing.dependencyDigraph_adj_iff_isInfix`,
  `Papers.arxiv_2503_04583.Routing.target_eq_source_of_dependencyDigraph_adj`
* `Papers.arxiv_2503_04583.InTransitPacket`, `Papers.arxiv_2503_04583.Deadlock`,
  `Papers.arxiv_2503_04583.Routing.IsDeadlockFree`,
  `Papers.arxiv_2503_04583.Routing.isDeadlockFree_iff_isAcyclic_dependencyDigraph`

## Source correspondence

Source file: `main.tex` (`arXiv:2503.04583v1`):

* Section 1, lines 55–59: deterministic routing (`Routing`), channel
  dependency digraph (`Routing.dependencyDigraph`), operational deadlock (`InTransitPacket`,
  `Deadlock`, `Routing.IsDeadlockFree`), and Dally–Seitz theorem
  (`Routing.isDeadlockFree_iff_isAcyclic_dependencyDigraph`).
* Section 2, line 168: parallel/virtual channels represented as distinct edges in
  `E : Finset (Σ u v, Q u v)`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_04583

open Finset TauCeti

universe u v

/-! ### 1. Deterministic Routing Schemes and Channel Lists -/

section RoutingScheme

/-- A deterministic routing scheme on a finite channel set `E : Finset (Σ u v, Q u v)`, assigning a
directed walk along `E` to every ordered source–target pair `(s, t)`. -/
@[ext]
structure Routing {V : Type u} {Q : V → V → Type v} (E : Finset (Σ u v, Q u v)) where
  /-- The deterministic directed walk chosen from `s` to `t` along channels in `E`. -/
  route : ∀ s t : V, ArrowWalk (ArrowSubgraph.restrictHom E) s t

variable {V : Type u} {Q : V → V → Type v} {E : Finset (Σ u v, Q u v)}

/-- Every deterministic routing scheme on `E` witnesses directed reachability between all pairs of
vertices along `E`. -/
theorem Routing.directedReachable (R : Routing E) (s t : V) : DirectedReachable E s t := by
  let φ : @Prefunctor V ⟨ArrowSubgraph.restrictHom E⟩ V ⟨Q⟩ :=
    @Prefunctor.mk V ⟨ArrowSubgraph.restrictHom E⟩ V ⟨Q⟩ id fun e ↦ e.1
  let q : ArrowWalk Q s t :=
    @Prefunctor.mapPath V ⟨ArrowSubgraph.restrictHom E⟩ V ⟨Q⟩ φ s t (R.route s t)
  refine (reachableWithout_def.mpr ?_)
  refine ⟨q, fun a ha ↦ ?_⟩
  have hmem : ∀ {x y : V} (p : ArrowWalk (ArrowSubgraph.restrictHom E) x y)
      {a : Σ u v, Q u v},
      a ∈ ArrowWalk.arrows (Q := Q)
        (@Prefunctor.mapPath V ⟨ArrowSubgraph.restrictHom E⟩ V ⟨Q⟩ φ x y p) →
      a ∈ E := by
    intro x y p a ha
    induction p with
    | nil => simp at ha
    | @cons w z p e ih =>
      have hmap : @Prefunctor.mapPath V ⟨ArrowSubgraph.restrictHom E⟩ V ⟨Q⟩ φ x z
          (ArrowWalk.cons p e) =
          ArrowWalk.cons (@Prefunctor.mapPath V ⟨ArrowSubgraph.restrictHom E⟩ V ⟨Q⟩ φ x w p)
            (e.1 : Q w z) := rfl
      rw [hmap, ArrowWalk.arrows_cons, List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · exact ih ha
      · exact e.2
  simpa using hmem (R.route s t) ha

/-- A routing scheme is simple if every assigned route is a simple directed path (visits no vertex
twice). -/
def Routing.IsSimple (R : Routing E) : Prop :=
  ∀ s t : V, (R.route s t).IsPath

/-- Definitional unfolding of `Routing.IsSimple`. -/
theorem Routing.isSimple_def (R : Routing E) :
    R.IsSimple = ∀ s t : V, (R.route s t).IsPath :=
  rfl

/-- A routing scheme is simple iff every assigned route is a directed path. -/
@[grind =]
theorem Routing.isSimple_iff {R : Routing E} :
    R.IsSimple ↔ ∀ s t : V, (R.route s t).IsPath :=
  Iff.rfl

/-- Canonical bijection between arrows of the restricted quiver `ArrowSubgraph.restrictHom E` and
channels in the subtype `↥E`. -/
def restrictedArcEquivChannel (E : Finset (Σ u v, Q u v)) :
    (Σ u v, ArrowSubgraph.restrictHom E u v) ≃ ↥E where
  toFun a := ⟨⟨a.1, a.2.1, a.2.2.1⟩, a.2.2.2⟩
  invFun e := ⟨e.1.1, e.1.2.1, e.1.2.2, e.2⟩
  left_inv := by rintro ⟨u, v, e, he⟩; rfl
  right_inv := by rintro ⟨⟨u, v, e⟩, he⟩; rfl

@[simp]
theorem restrictedArcEquivChannel_apply (E : Finset (Σ u v, Q u v))
    (a : Σ u v, ArrowSubgraph.restrictHom E u v) :
    restrictedArcEquivChannel E a = ⟨⟨a.1, a.2.1, a.2.2.1⟩, a.2.2.2⟩ :=
  rfl

@[simp]
theorem restrictedArcEquivChannel_symm_apply (E : Finset (Σ u v, Q u v)) (e : ↥E) :
    (restrictedArcEquivChannel E).symm e = ⟨e.1.1, e.1.2.1, e.1.2.2, e.2⟩ :=
  rfl

/-- The ordered list of channels in `↥E` traversed by the route from `s` to `t`. -/
def Routing.routeChannels (R : Routing E) (s t : V) : List ↥E :=
  (R.route s t).arrows.map (restrictedArcEquivChannel E)

/-- Definitional unfolding of `Routing.routeChannels`. -/
theorem Routing.routeChannels_def (R : Routing E) (s t : V) :
    R.routeChannels s t = (R.route s t).arrows.map (restrictedArcEquivChannel E) :=
  rfl

@[simp]
theorem Routing.length_routeChannels (R : Routing E) (s t : V) :
    (R.routeChannels s t).length = (R.route s t).length := by
  simp [routeChannels_def]

theorem Routing.mem_routeChannels_iff {R : Routing E} {s t : V} {e : ↥E} :
    e ∈ R.routeChannels s t ↔ (restrictedArcEquivChannel E).symm e ∈ (R.route s t).arrows := by
  rw [routeChannels_def, List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro ha
    exact ⟨(restrictedArcEquivChannel E).symm e, ha,
      (restrictedArcEquivChannel E).apply_symm_apply e⟩

private theorem arrowWalk_arrows_endpoint_props {Q' : V → V → Type*} :
    ∀ {s t : V} (p : ArrowWalk Q' s t),
      (∀ (hpos : 0 < (ArrowWalk.arrows (Q := Q') p).length),
        ((ArrowWalk.arrows (Q := Q') p)[0]).1 = s) ∧
      (∀ (hpos : 0 < (ArrowWalk.arrows (Q := Q') p).length),
        ((ArrowWalk.arrows (Q := Q') p)[(ArrowWalk.arrows (Q := Q') p).length - 1]).2.1 = t) ∧
      (∀ (i : ℕ) (hi : i + 1 < (ArrowWalk.arrows (Q := Q') p).length),
        ((ArrowWalk.arrows (Q := Q') p)[i]).2.1 =
          ((ArrowWalk.arrows (Q := Q') p)[i + 1]).1) := by
  intro s t p
  induction p with
  | nil =>
    refine ⟨fun h ↦ by simp at h, fun h ↦ by simp at h, fun _ h ↦ by simp at h⟩
  | @cons x y q e ih =>
    rcases ih with ⟨ih_head, ih_last, ih_chain⟩
    have harrows : ArrowWalk.arrows (Q := Q') (ArrowWalk.cons q e) =
        ArrowWalk.arrows (Q := Q') q ++ [⟨x, y, e⟩] := ArrowWalk.arrows_cons q e
    have hlen : (ArrowWalk.arrows (Q := Q') (ArrowWalk.cons q e)).length =
        (ArrowWalk.arrows (Q := Q') q).length + 1 := by simp [harrows]
    refine ⟨?_, ?_, ?_⟩
    · intro hpos'
      cases hq : ArrowWalk.arrows (Q := Q') q with
      | nil =>
        have hx : s = x := @Quiver.Path.eq_of_length_zero V ⟨Q'⟩ s x q
          ((ArrowWalk.arrows_eq_nil_iff (Q := Q')).mp hq)
        subst hx
        simp [harrows, hq]
      | cons a l =>
        have hpos : 0 < (ArrowWalk.arrows (Q := Q') q).length := by simp [hq]
        have h0 := ih_head hpos
        have hget : (ArrowWalk.arrows (Q := Q') (ArrowWalk.cons q e))[0]'hpos' =
            (ArrowWalk.arrows (Q := Q') q)[0]'hpos := by
          simp only [harrows, List.getElem_append_left hpos]
        rw [hget]
        exact h0
    · intro hpos'
      have hget : (ArrowWalk.arrows (Q := Q') (ArrowWalk.cons q e))[
          (ArrowWalk.arrows (Q := Q') (ArrowWalk.cons q e)).length - 1]'
            (Nat.sub_lt hpos' Nat.zero_lt_one) = ⟨x, y, e⟩ := by
        simp only [harrows, List.length_append, List.length_singleton, Nat.add_sub_cancel,
          List.getElem_append_right (le_refl _), Nat.sub_self, List.getElem_singleton]
      rw [hget]
    · intro i hi
      rw [hlen] at hi
      by_cases hiq : i + 1 < (ArrowWalk.arrows (Q := Q') q).length
      · have hi1 : i < (ArrowWalk.arrows (Q := Q') q).length := Nat.lt_of_succ_lt hiq
        have hget1 : (ArrowWalk.arrows (Q := Q') (ArrowWalk.cons q e))[i]'
            (by rw [hlen]; omega) = (ArrowWalk.arrows (Q := Q') q)[i]'hi1 := by
          simp [harrows, List.getElem_append_left hi1]
        have hget2 : (ArrowWalk.arrows (Q := Q') (ArrowWalk.cons q e))[i + 1]'
            (by rw [hlen]; omega) = (ArrowWalk.arrows (Q := Q') q)[i + 1]'hiq := by
          simp [harrows, List.getElem_append_left hiq]
        rw [hget1, hget2]
        exact ih_chain i hiq
      · have hieq : i = (ArrowWalk.arrows (Q := Q') q).length - 1 := by omega
        have hpos : 0 < (ArrowWalk.arrows (Q := Q') q).length := by omega
        have hi_lt : i < (ArrowWalk.arrows (Q := Q') q).length := by omega
        have hlast_eq := ih_last hpos
        have hget1 : (ArrowWalk.arrows (Q := Q') (ArrowWalk.cons q e))[i]'
            (by rw [hlen]; omega) = (ArrowWalk.arrows (Q := Q') q)[i]'hi_lt := by
          simp [harrows, List.getElem_append_left hi_lt]
        have hget2 : (ArrowWalk.arrows (Q := Q') (ArrowWalk.cons q e))[i + 1]'
            (by rw [hlen]; omega) = ⟨x, y, e⟩ := by
          have hi_succ : i + 1 = (ArrowWalk.arrows (Q := Q') q).length := by omega
          simp [harrows, hi_succ]
        rw [hget1, hget2]
        have hlast_i : ((ArrowWalk.arrows (Q := Q') q)[i]'hi_lt).2.1 = x := by
          have hfin : (ArrowWalk.arrows (Q := Q') q)[i]'hi_lt =
              (ArrowWalk.arrows (Q := Q') q)[(ArrowWalk.arrows (Q := Q') q).length - 1]'
                (Nat.sub_lt hpos Nat.zero_lt_one) := by
            congr 1
          exact (congrArg (fun a ↦ a.2.1) hfin).trans hlast_eq
        exact hlast_i

/-- Consecutive channels along a route share their intermediate vertex: the target of the `i`-th
channel equals the source of the `(i + 1)`-th channel. -/
theorem Routing.routeChannels_target_eq_source (R : Routing E) {s t : V} {i : ℕ}
    (hi : i + 1 < (R.routeChannels s t).length) :
    ((R.routeChannels s t)[i]).1.2.1 = ((R.routeChannels s t)[i + 1]).1.1 := by
  have hi2 : i + 1 < (R.route s t).arrows.length := by
    simpa [routeChannels_def] using hi
  have hi1 : i < (R.route s t).arrows.length := Nat.lt_of_succ_lt hi2
  have hchain := (arrowWalk_arrows_endpoint_props (R.route s t)).2.2 i hi2
  have hget1 : ((R.routeChannels s t)[i]'(Nat.lt_of_succ_lt hi)).1 =
      ⟨((R.route s t).arrows[i]'hi1).1, ((R.route s t).arrows[i]'hi1).2.1,
        ((R.route s t).arrows[i]'hi1).2.2.1⟩ := by
    simp [routeChannels_def, List.getElem_map]
  have hget2 : ((R.routeChannels s t)[i + 1]'hi).1 =
      ⟨((R.route s t).arrows[i + 1]'hi2).1, ((R.route s t).arrows[i + 1]'hi2).2.1,
        ((R.route s t).arrows[i + 1]'hi2).2.2.1⟩ := by
    simp [routeChannels_def, List.getElem_map]
  rw [hget1, hget2]
  exact hchain

/-- When the route from `s` to `t` traverses at least one channel, its first channel starts at
`s`. -/
theorem Routing.routeChannels_head_source (R : Routing E) {s t : V}
    (hpos : 0 < (R.routeChannels s t).length) :
    ((R.routeChannels s t)[0]).1.1 = s := by
  have hpos' : 0 < (R.route s t).arrows.length := by
    simpa [routeChannels_def] using hpos
  have hhead := (arrowWalk_arrows_endpoint_props (R.route s t)).1 hpos'
  have hget : ((R.routeChannels s t)[0]'hpos).1 =
      ⟨((R.route s t).arrows[0]'hpos').1, ((R.route s t).arrows[0]'hpos').2.1,
        ((R.route s t).arrows[0]'hpos').2.2.1⟩ := by
    simp [routeChannels_def, List.getElem_map]
  rw [hget]
  exact hhead

/-- When the route from `s` to `t` traverses at least one channel, its last channel ends at `t`. -/
theorem Routing.routeChannels_last_target (R : Routing E) {s t : V}
    (hpos : 0 < (R.routeChannels s t).length) :
    ((R.routeChannels s t)[(R.routeChannels s t).length - 1]).1.2.1 = t := by
  have hpos' : 0 < (R.route s t).arrows.length := by
    simpa [routeChannels_def] using hpos
  have hlast := (arrowWalk_arrows_endpoint_props (R.route s t)).2.1 hpos'
  have hlen : (R.routeChannels s t).length = (R.route s t).arrows.length := by
    simp [routeChannels_def]
  have hget : ((R.routeChannels s t)[(R.routeChannels s t).length - 1]'
      (Nat.sub_lt hpos Nat.zero_lt_one)).1 =
      ⟨((R.route s t).arrows[(R.route s t).arrows.length - 1]'
          (Nat.sub_lt hpos' Nat.zero_lt_one)).1,
        ((R.route s t).arrows[(R.route s t).arrows.length - 1]'
          (Nat.sub_lt hpos' Nat.zero_lt_one)).2.1,
        ((R.route s t).arrows[(R.route s t).arrows.length - 1]'
          (Nat.sub_lt hpos' Nat.zero_lt_one)).2.2.1⟩ := by
    simp only [routeChannels_def, List.length_map, List.getElem_map,
      restrictedArcEquivChannel_apply]
  rw [hget]
  exact hlast

end RoutingScheme

/-! ### 2. Channel Dependency Digraph -/

section DependencyDigraph

variable {V : Type u} {Q : V → V → Type v} {E : Finset (Σ u v, Q u v)}

/-- The channel dependency digraph `D` of a routing scheme `R`, whose vertices are channels `↥E`
and with a directed arc from `e₁` to `e₂` whenever some route traverses `e₂` immediately after
`e₁`. -/
def Routing.dependencyDigraph (R : Routing E) : Digraph ↥E where
  Adj e₁ e₂ :=
    ∃ (s t : V) (i : ℕ) (hi : i + 1 < (R.routeChannels s t).length),
      (R.routeChannels s t)[i] = e₁ ∧ (R.routeChannels s t)[i + 1] = e₂

/-- Definitional unfolding of `Routing.dependencyDigraph`. -/
theorem Routing.dependencyDigraph_def (R : Routing E) :
    R.dependencyDigraph =
      ⟨fun e₁ e₂ ↦
        ∃ (s t : V) (i : ℕ) (hi : i + 1 < (R.routeChannels s t).length),
          (R.routeChannels s t)[i] = e₁ ∧ (R.routeChannels s t)[i + 1] = e₂⟩ :=
  rfl

/-- Adjacency characterization for `Routing.dependencyDigraph`. -/
@[simp, grind =]
theorem Routing.dependencyDigraph_adj (R : Routing E) (e₁ e₂ : ↥E) :
    R.dependencyDigraph.Adj e₁ e₂ ↔
      ∃ (s t : V) (i : ℕ) (hi : i + 1 < (R.routeChannels s t).length),
        (R.routeChannels s t)[i] = e₁ ∧ (R.routeChannels s t)[i + 1] = e₂ :=
  Iff.rfl

/-- Adjacency in the channel dependency digraph is equivalent to `[e₁, e₂]` occurring as a
contiguous infix of some route's channel list. -/
theorem Routing.dependencyDigraph_adj_iff_isInfix (R : Routing E) {e₁ e₂ : ↥E} :
    R.dependencyDigraph.Adj e₁ e₂ ↔ ∃ s t : V, [e₁, e₂] <:+: R.routeChannels s t := by
  constructor
  · rintro ⟨s, t, i, hi, h1, h2⟩
    refine ⟨s, t, (R.routeChannels s t).take i, (R.routeChannels s t).drop (i + 2), ?_⟩
    have hi_lt : i < (R.routeChannels s t).length := Nat.lt_of_succ_lt hi
    have hsplit : (R.routeChannels s t).take i ++
        ((R.routeChannels s t)[i] :: (R.routeChannels s t)[i + 1] ::
          (R.routeChannels s t).drop (i + 2)) = R.routeChannels s t := by
      have hd1 : (R.routeChannels s t)[i] :: (R.routeChannels s t).drop (i + 1) =
          (R.routeChannels s t).drop i :=
        List.cons_getElem_drop_succ (h := hi_lt)
      have hd2 : (R.routeChannels s t)[i + 1] :: (R.routeChannels s t).drop (i + 2) =
          (R.routeChannels s t).drop (i + 1) :=
        List.cons_getElem_drop_succ (h := hi)
      rw [hd2, hd1, List.take_append_drop]
    simpa [h1, h2, List.append_assoc] using hsplit
  · rintro ⟨s, t, s₁, s₂, h⟩
    refine ⟨s, t, s₁.length, ?_, ?_, ?_⟩
    · have := congrArg List.length h
      simp only [List.length_append, List.length_cons, List.length_nil] at this
      omega
    · have h1 : (s₁ ++ [e₁, e₂] ++ s₂)[s₁.length]'(by simp) = e₁ := by
        simp [List.getElem_append_right]
      exact (List.getElem_of_eq h _).symm.trans h1
    · have h2 : (s₁ ++ [e₁, e₂] ++ s₂)[s₁.length + 1]'(by simp) = e₂ := by
        simp [List.getElem_append_right]
      exact (List.getElem_of_eq h _).symm.trans h2

/-- Every dependency arc `e₁ → e₂` joins channels whose endpoints meet: the target vertex of `e₁`
equals the source vertex of `e₂`. -/
theorem Routing.target_eq_source_of_dependencyDigraph_adj (R : Routing E) {e₁ e₂ : ↥E}
    (h : R.dependencyDigraph.Adj e₁ e₂) : e₁.1.2.1 = e₂.1.1 := by
  obtain ⟨s, t, i, hi, rfl, rfl⟩ := h
  exact R.routeChannels_target_eq_source hi

end DependencyDigraph

/-! ### 3. Operational Dally–Seitz Deadlock Model and Dally–Seitz Theorem -/

section DeadlockModel

variable {V : Type u} {Q : V → V → Type v} {E : Finset (Σ u v, Q u v)}

/-- An in-transit packet on a deterministic routing scheme `R`, occupying channel `step` along the
route from `source` to `target` and requesting channel `step + 1`. -/
@[ext]
structure InTransitPacket (R : Routing E) where
  /-- Source vertex of the packet. -/
  source : V
  /-- Destination vertex of the packet. -/
  target : V
  /-- Index of the channel currently held by the packet along `R.routeChannels source target`. -/
  step : ℕ
  /-- Bound ensuring the next channel `step + 1` exists along the route. -/
  step_add_one_lt : step + 1 < (R.routeChannels source target).length

/-- The channel currently occupied by an in-transit packet. -/
def InTransitPacket.currentChannel {R : Routing E} (p : InTransitPacket R) : ↥E :=
  (R.routeChannels p.source p.target)[p.step]'(Nat.lt_of_succ_lt p.step_add_one_lt)

/-- Definitional unfolding of `InTransitPacket.currentChannel`. -/
theorem InTransitPacket.currentChannel_def {R : Routing E} (p : InTransitPacket R) :
    p.currentChannel =
      (R.routeChannels p.source p.target)[p.step]'(Nat.lt_of_succ_lt p.step_add_one_lt) :=
  rfl

/-- The next channel requested by an in-transit packet. -/
def InTransitPacket.nextChannel {R : Routing E} (p : InTransitPacket R) : ↥E :=
  (R.routeChannels p.source p.target)[p.step + 1]'p.step_add_one_lt

/-- Definitional unfolding of `InTransitPacket.nextChannel`. -/
theorem InTransitPacket.nextChannel_def {R : Routing E} (p : InTransitPacket R) :
    p.nextChannel = (R.routeChannels p.source p.target)[p.step + 1]'p.step_add_one_lt :=
  rfl

/-- An in-transit packet witnesses a dependency arc from its current channel to its next channel. -/
theorem InTransitPacket.dependencyDigraph_adj {R : Routing E} (p : InTransitPacket R) :
    R.dependencyDigraph.Adj p.currentChannel p.nextChannel :=
  ⟨p.source, p.target, p.step, p.step_add_one_lt, rfl, rfl⟩

/-- An arc `e₁ → e₂` exists in the channel dependency digraph iff some in-transit packet currently
holds `e₁` and requests `e₂`. -/
theorem exists_inTransitPacket_iff_dependencyDigraph_adj (R : Routing E) {e₁ e₂ : ↥E} :
    (∃ p : InTransitPacket R, p.currentChannel = e₁ ∧ p.nextChannel = e₂) ↔
      R.dependencyDigraph.Adj e₁ e₂ := by
  constructor
  · rintro ⟨p, rfl, rfl⟩
    exact p.dependencyDigraph_adj
  · rintro ⟨s, t, i, hi, h1, h2⟩
    exact ⟨⟨s, t, i, hi⟩, h1, h2⟩

/-- A deadlock for a routing scheme `R`: a nonempty finite set of occupied channels such that the
packet holding each occupied channel requests a channel that is also occupied. -/
structure Deadlock (R : Routing E) where
  /-- The nonempty finite set of mutually blocked channels. -/
  occupied : Finset ↥E
  /-- At least one channel is involved in the deadlock. -/
  occupied_nonempty : occupied.Nonempty
  /-- Choice of in-transit packet holding each occupied channel. -/
  holder : ∀ e ∈ occupied, InTransitPacket R
  /-- Each assigned packet currently holds its corresponding channel. -/
  currentChannel_holder : ∀ e (he : e ∈ occupied), (holder e he).currentChannel = e
  /-- Every occupied channel's holder requests a next channel that is also occupied. -/
  nextChannel_holder_mem : ∀ e (he : e ∈ occupied), (holder e he).nextChannel ∈ occupied

/-- A routing scheme `R` is deadlock-free if it admits no deadlock. -/
def Routing.IsDeadlockFree (R : Routing E) : Prop :=
  IsEmpty (Deadlock R)

/-- Definitional unfolding of `Routing.IsDeadlockFree`. -/
theorem Routing.isDeadlockFree_def (R : Routing E) :
    R.IsDeadlockFree = IsEmpty (Deadlock R) :=
  rfl

/-- A routing scheme is deadlock-free iff `Deadlock R` is empty. -/
@[grind =]
theorem Routing.isDeadlockFree_iff (R : Routing E) :
    R.IsDeadlockFree ↔ IsEmpty (Deadlock R) :=
  Iff.rfl

/-- A routing scheme fails to be deadlock-free iff it admits a deadlock. -/
theorem Routing.not_isDeadlockFree_iff (R : Routing E) :
    ¬ R.IsDeadlockFree ↔ Nonempty (Deadlock R) :=
  not_isEmpty_iff

private theorem arrowWalk_vertices_dropLast_eq_map_fst {Q' : V → V → Type*} :
    ∀ {s t : V} (p : ArrowWalk Q' s t),
      (ArrowWalk.vertices (Q := Q') p).dropLast =
        (ArrowWalk.arrows (Q := Q') p).map (fun a ↦ a.1) := by
  intro s t p
  induction p with
  | nil => simp
  | @cons x y q e ih =>
    have hq_ne : ArrowWalk.vertices (Q := Q') q ≠ [] :=
      @Quiver.Path.vertices_ne_nil V ⟨Q'⟩ _ _ q
    have hq_last : (ArrowWalk.vertices (Q := Q') q).getLast hq_ne = x :=
      @Quiver.Path.vertices_getLast V ⟨Q'⟩ _ _ q hq_ne
    have hsplit : (ArrowWalk.vertices (Q := Q') q).dropLast ++ [x] =
        ArrowWalk.vertices (Q := Q') q := by
      conv_rhs => rw [← List.dropLast_append_getLast hq_ne, hq_last]
    rw [ArrowWalk.vertices_cons, List.concat_eq_append,
      List.dropLast_append_of_ne_nil (by simp : [y] ≠ []), List.dropLast_singleton,
      List.append_nil, ArrowWalk.arrows_cons, List.map_append, List.map_singleton, ← hsplit, ih]

private theorem arrowWalk_mem_map_fst_of_mem_tail {Q' : V → V → Type*} {e₀ : V}
    (c : ArrowWalk Q' e₀ e₀) (hc : 0 < c.length) {e : V} (he : e ∈ c.vertices.tail) :
    e ∈ c.arrows.map (fun a ↦ a.1) := by
  rw [← arrowWalk_vertices_dropLast_eq_map_fst c]
  have hne : c.vertices ≠ [] := @Quiver.Path.vertices_ne_nil V ⟨Q'⟩ _ _ c
  have hhead : c.vertices.head hne = e₀ := @Quiver.Path.vertices_head_eq V ⟨Q'⟩ _ _ c hne
  have hlast : c.vertices.getLast hne = e₀ := @Quiver.Path.vertices_getLast V ⟨Q'⟩ _ _ c hne
  have hlen : 1 < c.vertices.length := by
    rw [c.vertices_eq_cons_map_target_arrows, List.length_cons, List.length_map, c.length_arrows]
    omega
  by_cases he0 : e = e₀
  · subst he0
    cases hv : c.vertices with
    | nil => exact absurd hv hne
    | cons x xs =>
      cases xs with
      | nil => simp [hv] at hlen
      | cons y ys =>
        have hx : x = e := by simpa [hv] using hhead
        simp [hx]
  · have he_mem : e ∈ c.vertices := List.mem_of_mem_tail he
    have hsplit : c.vertices.dropLast ++ [e₀] = c.vertices := by
      conv_rhs => rw [← List.dropLast_append_getLast hne, hlast]
    rw [← hsplit, List.mem_append, List.mem_singleton] at he_mem
    exact he_mem.resolve_right he0

/-- **Dally–Seitz theorem**: a deterministic routing scheme `R` is deadlock-free if and only if
its channel dependency digraph is acyclic. -/
theorem Routing.isDeadlockFree_iff_isAcyclic_dependencyDigraph (R : Routing E) :
    R.IsDeadlockFree ↔ R.dependencyDigraph.IsAcyclic := by
  classical
  constructor
  · intro hfree
    rw [Digraph.isAcyclic_iff_not_exists_isCycle]
    rintro ⟨e₀, c, hc⟩
    have hpos : 0 < c.length := (ArrowWalk.isCycle_def c).mp hc |>.1
    let occupied : Finset ↥E := c.vertices.tail.toFinset
    have hocc_ne : occupied.Nonempty := by
      have hne_tail : c.vertices.tail ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        have hmap_len : c.vertices.tail.length = c.length := by
          rw [← c.map_target_arrows, List.length_map, c.length_arrows]
        rw [hlen, List.length_nil] at hmap_len
        omega
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ hne_tail
      exact ⟨x, List.mem_toFinset.mpr hx⟩
    have hstep : ∀ e ∈ occupied,
        ∃ p : InTransitPacket R, p.currentChannel = e ∧ p.nextChannel ∈ occupied := by
      intro e he
      have he_tail : e ∈ c.vertices.tail := List.mem_toFinset.mp he
      have he_fst := arrowWalk_mem_map_fst_of_mem_tail c hpos he_tail
      rw [List.mem_map] at he_fst
      obtain ⟨a, ha_mem, ha_fst⟩ := he_fst
      have ha_adj : R.dependencyDigraph.Adj e a.2.1 := ha_fst ▸ a.2.2.down
      obtain ⟨p, hp1, hp2⟩ := (exists_inTransitPacket_iff_dependencyDigraph_adj R).mpr ha_adj
      have ha_tgt : a.2.1 ∈ occupied := by
        rw [List.mem_toFinset, ← c.map_target_arrows, List.mem_map]
        exact ⟨a, ha_mem, rfl⟩
      exact ⟨p, hp1, hp2 ▸ ha_tgt⟩
    let cfg : Deadlock R :=
      { occupied := occupied
        occupied_nonempty := hocc_ne
        holder := fun e he ↦ (hstep e he).choose
        currentChannel_holder := fun e he ↦ (hstep e he).choose_spec.1
        nextChannel_holder_mem := fun e he ↦ (hstep e he).choose_spec.2 }
    exact (hfree.false cfg).elim
  · intro hacyc
    refine ⟨fun cfg ↦ ?_⟩
    let D' := R.dependencyDigraph.induce (cfg.occupied : Set ↥E)
    have hacyc' : D'.IsAcyclic := hacyc.induce (cfg.occupied : Set ↥E)
    have hfin : Finite (cfg.occupied : Set ↥E) := cfg.occupied.finite_toSet.to_subtype
    have hne : Nonempty (cfg.occupied : Set ↥E) := ⟨⟨cfg.occupied_nonempty.choose,
      cfg.occupied_nonempty.choose_spec⟩⟩
    obtain ⟨e, he_sink⟩ := hacyc'.exists_isSink
    let p := cfg.holder e.1 e.2
    have hadj : R.dependencyDigraph.Adj e.1 p.nextChannel := by
      rw [← cfg.currentChannel_holder e.1 e.2]
      exact p.dependencyDigraph_adj
    exact he_sink ⟨p.nextChannel, cfg.nextChannel_holder_mem e.1 e.2⟩
      (Digraph.induce_adj.mpr hadj)

end DeadlockModel

end Papers.arxiv_2503_04583
