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

public import Papers.arxiv_2503_04583.Routing

/-!
# Dependency-Respecting Orders, Loop Erasure, and Diameter-`d` Virtual Channels

This module formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
three further components of `arXiv:2503.04583v1` (`main.tex`):

1. **Dependency-respecting edge total orders and ascending walks**
   (`Papers.arxiv_2503_04583.Routing.RespectsDependencies`,
   `Papers.arxiv_2503_04583.Routing.isDeadlockFree_iff_exists_respectsDependencies`,
   `Papers.arxiv_2503_04583.Routing.isChain_lt_routeChannels`,
   `Papers.arxiv_2503_04583.Routing.lt_routeChannels_of_lt`).
2. **Loop erasure and simple-path refinement**
   (`Papers.arxiv_2503_04583.arrowWalk_exists_isPath_arrows_sublist`,
   `Papers.arxiv_2503_04583.Routing.exists_isSimple_respectsDependencies`,
   `Papers.arxiv_2503_04583.Routing.exists_isSimple_isDeadlockFree_of_isDeadlockFree`), replacing
   every walk by a simple path whose channel list is a sublist, thereby preserving
   dependency-respecting total orders and deadlock-freedom.
3. **Diameter-`d` virtual-channel splitting** (`Papers.arxiv_2503_04583.VirtualHom`,
   `Papers.arxiv_2503_04583.splitVirtualChannels`,
   `Papers.arxiv_2503_04583.projectVirtualWalk`,
   `Papers.arxiv_2503_04583.exists_optimal_isDeadlockFree_routing_splitVirtualChannels`), proving
   that splitting every channel into `d` virtual copies yields a shortest-path deadlock-free routing
   scheme whenever every pair of vertices is joined by a walk of length at most `d`.

## Main declarations

* `Papers.arxiv_2503_04583.Routing.RespectsDependencies`,
  `Papers.arxiv_2503_04583.Routing.isDeadlockFree_iff_exists_respectsDependencies`,
  `Papers.arxiv_2503_04583.Routing.isChain_lt_routeChannels`,
  `Papers.arxiv_2503_04583.Routing.lt_routeChannels_of_lt`
* `Papers.arxiv_2503_04583.arrowWalk_exists_isPath_arrows_sublist`,
  `Papers.arxiv_2503_04583.Routing.exists_isSimple_respectsDependencies`,
  `Papers.arxiv_2503_04583.Routing.exists_isSimple_isDeadlockFree_of_isDeadlockFree`
* `Papers.arxiv_2503_04583.VirtualHom`, `Papers.arxiv_2503_04583.splitVirtualChannels`,
  `Papers.arxiv_2503_04583.projectVirtualWalk`,
  `Papers.arxiv_2503_04583.exists_optimal_isDeadlockFree_routing_splitVirtualChannels`

## Source correspondence

Source file: `main.tex` (`arXiv:2503.04583v1`):

* Section 1, line 165: optimal deadlock-free routing with `d` virtual channels on diameter-`d`
  networks (`VirtualHom`, `splitVirtualChannels`, `projectVirtualWalk`,
  `exists_optimal_isDeadlockFree_routing_splitVirtualChannels`).
* Section 2, line 180: dependency-respecting edge total orders (`Routing.RespectsDependencies`)
  and ascending routed walks (`Routing.isDeadlockFree_iff_exists_respectsDependencies`,
  `Routing.isChain_lt_routeChannels`, `Routing.lt_routeChannels_of_lt`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2503_04583

open Finset TauCeti

universe u v

/-! ### 1. Dependency-Respecting Edge Total Orders and Ascending Walks -/

section RespectsDependencies

variable {V : Type u} {Q : V → V → Type v} {E : Finset (Σ u v, Q u v)}

/-- A linear order `l` on the channel set `↥E` respects the dependencies of `R` if every
dependency arc `a → b` satisfies `a < b` under `l`. -/
def Routing.RespectsDependencies (R : Routing E) (l : LinearOrder ↥E) : Prop :=
  ∀ ⦃a b : ↥E⦄, R.dependencyDigraph.Adj a b → @LT.lt ↥E l.toLT a b

/-- Definitional unfolding of `Routing.RespectsDependencies`. -/
theorem Routing.respectsDependencies_def (R : Routing E) (l : LinearOrder ↥E) :
    R.RespectsDependencies l =
      ∀ ⦃a b : ↥E⦄, R.dependencyDigraph.Adj a b → @LT.lt ↥E l.toLT a b :=
  rfl

/-- Characterization of `Routing.RespectsDependencies`. -/
@[grind =]
theorem Routing.respectsDependencies_iff (R : Routing E) (l : LinearOrder ↥E) :
    R.RespectsDependencies l ↔
      ∀ ⦃a b : ↥E⦄, R.dependencyDigraph.Adj a b → @LT.lt ↥E l.toLT a b :=
  Iff.rfl

/-- A deterministic routing scheme `R` is deadlock-free if and only if there exists a total
ordering of the channels `↥E` respecting all dependencies of `R`. -/
theorem Routing.isDeadlockFree_iff_exists_respectsDependencies (R : Routing E) :
    R.IsDeadlockFree ↔ ∃ l : LinearOrder ↥E, R.RespectsDependencies l :=
  R.isDeadlockFree_iff_isAcyclic_dependencyDigraph.trans Digraph.isAcyclic_iff_exists_linearOrder

/-- Along any route of a routing scheme respecting a linear order `l`, consecutive channels are
strictly increasing with respect to `l`. -/
theorem Routing.isChain_lt_routeChannels {R : Routing E} {l : LinearOrder ↥E}
    (hl : R.RespectsDependencies l) (s t : V) :
    (R.routeChannels s t).IsChain (fun a b ↦ @LT.lt ↥E l.toLT a b) := by
  rw [List.isChain_iff_getElem]
  intro i hi
  exact hl ⟨s, t, i, hi, rfl, rfl⟩

/-- Along any route of a routing scheme respecting a linear order `l`, channels at strictly
increasing indices are strictly increasing with respect to `l`. -/
theorem Routing.lt_routeChannels_of_lt {R : Routing E} {l : LinearOrder ↥E}
    (hl : R.RespectsDependencies l) {s t : V} {i j : ℕ} (hij : i < j)
    (hj : j < (R.routeChannels s t).length) :
    @LT.lt ↥E l.toLT ((R.routeChannels s t)[i]) ((R.routeChannels s t)[j]) := by
  have hchain : (R.routeChannels s t).IsChain (fun a b ↦ @LT.lt ↥E l.toLT a b) :=
    R.isChain_lt_routeChannels hl s t
  have htrans : IsTrans ↥E (fun a b ↦ @LT.lt ↥E l.toLT a b) :=
    ⟨fun _ _ _ h₁ h₂ ↦ @lt_trans ↥E l.toPreorder _ _ _ h₁ h₂⟩
  have hpair : (R.routeChannels s t).Pairwise (fun a b ↦ @LT.lt ↥E l.toLT a b) :=
    hchain.pairwise
  exact (List.pairwise_iff_getElem.mp hpair) i j (hij.trans hj) hj hij

end RespectsDependencies

/-! ### 2. Loop-Erasure Sublist and Simple-Path Refinement -/

section LoopErasure

variable {V : Type u} {Q : V → V → Type v} {E : Finset (Σ u v, Q u v)}

/-- **Loop erasure (sublist form)**: every directed walk `p` from `s` to `t` contains a simple
directed path `q` from `s` to `t` whose arrow list is a sublist of `p.arrows`. -/
theorem arrowWalk_exists_isPath_arrows_sublist {Q' : V → V → Type*} {s t : V}
    (p : ArrowWalk Q' s t) :
    ∃ q : ArrowWalk Q' s t, q.IsPath ∧ q.arrows.Sublist p.arrows := by
  induction p with
  | nil => exact ⟨ArrowWalk.nil s, ArrowWalk.isPath_nil s, List.Sublist.refl _⟩
  | @cons x y p e ih =>
    obtain ⟨p', hp', hsub⟩ := ih
    rw [ArrowWalk.arrows_cons]
    by_cases hy : y ∈ ArrowWalk.vertices (Q := Q') p'
    · obtain ⟨p₁, p₂, hp⟩ := @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨Q'⟩ _ _ p' _ hy
      have hp_eq : p' = ArrowWalk.comp (Q := Q') p₁ p₂ := hp
      subst hp_eq
      refine ⟨p₁, hp'.of_comp_left, ?_⟩
      have hsub₁ : (ArrowWalk.arrows (Q := Q') p₁).Sublist
          (ArrowWalk.arrows (Q := Q') (ArrowWalk.comp (Q := Q') p₁ p₂)) := by
        rw [ArrowWalk.arrows_comp (Q := Q') p₁ p₂]
        exact List.sublist_append_left _ _
      exact hsub₁.trans (hsub.trans (List.sublist_append_left _ _))
    · refine ⟨@Quiver.Path.cons V ⟨Q'⟩ s x y p' e, ?_, ?_⟩
      · have hverts : ArrowWalk.vertices (Q := Q') (@Quiver.Path.cons V ⟨Q'⟩ s x y p' e) =
            (ArrowWalk.vertices (Q := Q') p').concat y :=
          @Quiver.Path.vertices_cons V ⟨Q'⟩ s x y p' e
        rw [ArrowWalk.isPath_def, hverts, List.nodup_concat]
        exact ⟨hy, (ArrowWalk.isPath_def p').mp hp'⟩
      · rw [ArrowWalk.arrows_cons]
        exact List.Sublist.append hsub (List.Sublist.refl _)

/-- Every routing scheme respecting a channel linear order `l` can be refined by loop erasure to a
simple routing scheme still respecting `l`. -/
theorem Routing.exists_isSimple_respectsDependencies {R : Routing E} {l : LinearOrder ↥E}
    (hl : R.RespectsDependencies l) :
    ∃ R' : Routing E, R'.IsSimple ∧ R'.RespectsDependencies l := by
  classical
  let hsub (s t : V) := arrowWalk_exists_isPath_arrows_sublist (R.route s t)
  let R' : Routing E := ⟨fun s t ↦ (hsub s t).choose⟩
  refine ⟨R', fun s t ↦ (hsub s t).choose_spec.1, fun a b hab ↦ ?_⟩
  obtain ⟨s, t, i, hi, rfl, rfl⟩ := hab
  have hchain : (R.routeChannels s t).IsChain (fun x y ↦ @LT.lt ↥E l.toLT x y) :=
    R.isChain_lt_routeChannels hl s t
  have htrans : IsTrans ↥E (fun x y ↦ @LT.lt ↥E l.toLT x y) :=
    ⟨fun _ _ _ h₁ h₂ ↦ @lt_trans ↥E l.toPreorder _ _ _ h₁ h₂⟩
  have hpair : (R.routeChannels s t).Pairwise (fun x y ↦ @LT.lt ↥E l.toLT x y) :=
    hchain.pairwise
  have hsub_ch : (R'.routeChannels s t).Sublist (R.routeChannels s t) := by
    simpa [Routing.routeChannels_def] using
      ((hsub s t).choose_spec.2).map (restrictedArcEquivChannel E)
  have hpair' : (R'.routeChannels s t).Pairwise (fun x y ↦ @LT.lt ↥E l.toLT x y) :=
    hpair.sublist hsub_ch
  exact (List.pairwise_iff_getElem.mp hpair') i (i + 1)
    (Nat.lt_of_succ_lt hi) hi (Nat.lt_succ_self i)

/-- Every deadlock-free routing scheme can be refined to a simple deadlock-free routing scheme. -/
theorem Routing.exists_isSimple_isDeadlockFree_of_isDeadlockFree {R : Routing E}
    (hR : R.IsDeadlockFree) :
    ∃ R' : Routing E, R'.IsSimple ∧ R'.IsDeadlockFree := by
  obtain ⟨l, hl⟩ := R.isDeadlockFree_iff_exists_respectsDependencies.mp hR
  obtain ⟨R', hsimp, hl'⟩ := R.exists_isSimple_respectsDependencies hl
  exact ⟨R', hsimp, R'.isDeadlockFree_iff_exists_respectsDependencies.mpr ⟨l, hl'⟩⟩

end LoopErasure

/-! ### 3. Diameter-`d` Virtual-Channel Splitting -/

section VirtualChannels

variable {V : Type u} {Q : V → V → Type v}

/-- The arrow family obtained by splitting each channel in `Q` into `k` independent virtual
channels indexed by `Fin k`. -/
abbrev VirtualHom (Q : V → V → Type v) (k : ℕ) (u v : V) : Type v :=
  Q u v × Fin k

/-- Splitting every channel in `E : Finset (Σ u v, Q u v)` into `k` virtual channels indexed by
`Fin k`, constructed without `DecidableEq`. -/
def splitVirtualChannels (E : Finset (Σ u v, Q u v)) (k : ℕ) :
    Finset (Σ u v, VirtualHom Q k u v) :=
  (E ×ˢ (Finset.univ : Finset (Fin k))).map
    ⟨fun p ↦ ⟨p.1.1, p.1.2.1, (p.1.2.2, p.2)⟩, by
      rintro ⟨⟨u₁, v₁, e₁⟩, i₁⟩ ⟨⟨u₂, v₂, e₂⟩, i₂⟩ h
      cases h
      rfl⟩

/-- Definitional unfolding of `splitVirtualChannels`. -/
theorem splitVirtualChannels_def (E : Finset (Σ u v, Q u v)) (k : ℕ) :
    splitVirtualChannels E k =
      (E ×ˢ (Finset.univ : Finset (Fin k))).map
        ⟨fun p ↦ ⟨p.1.1, p.1.2.1, (p.1.2.2, p.2)⟩, by
          rintro ⟨⟨u₁, v₁, e₁⟩, i₁⟩ ⟨⟨u₂, v₂, e₂⟩, i₂⟩ h
          cases h
          rfl⟩ :=
  rfl

@[simp, grind =]
theorem mem_splitVirtualChannels {E : Finset (Σ u v, Q u v)} {k : ℕ}
    {a : Σ u v, VirtualHom Q k u v} :
    a ∈ splitVirtualChannels E k ↔ ⟨a.1, a.2.1, a.2.2.1⟩ ∈ E := by
  simp only [splitVirtualChannels_def, Finset.mem_map, Finset.mem_product, Finset.mem_univ,
    and_true, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨⟨u, v, e⟩, i⟩, hE, hEq⟩
    cases hEq
    exact hE
  · intro hE
    exact ⟨⟨⟨a.1, a.2.1, a.2.2.1⟩, a.2.2.2⟩, hE, rfl⟩

/-- Project a directed walk on `splitVirtualChannels E k` down to the physical channel set `E` by
forgetting the virtual channel index. -/
def projectVirtualWalk {E : Finset (Σ u v, Q u v)} {k : ℕ} {s t : V}
    (p : ArrowWalk (ArrowSubgraph.restrictHom (splitVirtualChannels E k)) s t) :
    ArrowWalk (ArrowSubgraph.restrictHom E) s t :=
  @Prefunctor.mapPath V ⟨ArrowSubgraph.restrictHom (splitVirtualChannels E k)⟩
    V ⟨ArrowSubgraph.restrictHom E⟩
    (@Prefunctor.mk V ⟨ArrowSubgraph.restrictHom (splitVirtualChannels E k)⟩
      V ⟨ArrowSubgraph.restrictHom E⟩ id fun e ↦ ⟨e.1.1, mem_splitVirtualChannels.mp e.2⟩)
    s t p

/-- Definitional unfolding of `projectVirtualWalk`. -/
theorem projectVirtualWalk_def {E : Finset (Σ u v, Q u v)} {k : ℕ} {s t : V}
    (p : ArrowWalk (ArrowSubgraph.restrictHom (splitVirtualChannels E k)) s t) :
    projectVirtualWalk p =
      @Prefunctor.mapPath V ⟨ArrowSubgraph.restrictHom (splitVirtualChannels E k)⟩
        V ⟨ArrowSubgraph.restrictHom E⟩
        (@Prefunctor.mk V ⟨ArrowSubgraph.restrictHom (splitVirtualChannels E k)⟩
          V ⟨ArrowSubgraph.restrictHom E⟩ id fun e ↦ ⟨e.1.1, mem_splitVirtualChannels.mp e.2⟩)
        s t p :=
  rfl

@[simp]
theorem projectVirtualWalk_nil {E : Finset (Σ u v, Q u v)} {k : ℕ} (s : V) :
    projectVirtualWalk (ArrowWalk.nil s :
      ArrowWalk (ArrowSubgraph.restrictHom (splitVirtualChannels E k)) s s) =
      ArrowWalk.nil s :=
  rfl

@[simp]
theorem projectVirtualWalk_cons {E : Finset (Σ u v, Q u v)} {k : ℕ} {s t x : V}
    (p : ArrowWalk (ArrowSubgraph.restrictHom (splitVirtualChannels E k)) s t)
    (e : ArrowSubgraph.restrictHom (splitVirtualChannels E k) t x) :
    projectVirtualWalk (p.cons e) =
      (projectVirtualWalk p).cons ⟨e.1.1, mem_splitVirtualChannels.mp e.2⟩ :=
  rfl

@[simp]
theorem length_projectVirtualWalk {E : Finset (Σ u v, Q u v)} {k : ℕ} {s t : V}
    (p : ArrowWalk (ArrowSubgraph.restrictHom (splitVirtualChannels E k)) s t) :
    (projectVirtualWalk p).length = p.length :=
  @Prefunctor.length_mapPath V V
    ⟨ArrowSubgraph.restrictHom (splitVirtualChannels E k)⟩
    ⟨ArrowSubgraph.restrictHom E⟩ _ s t p

private noncomputable def liftVirtualWalk {E : Finset (Σ u v, Q u v)} (d : ℕ) :
    ∀ {s t : V} (p : ArrowWalk (ArrowSubgraph.restrictHom E) s t), p.length ≤ d →
      ArrowWalk (ArrowSubgraph.restrictHom (splitVirtualChannels E d)) s t :=
  fun {s t} p ↦ by
    induction p with
    | nil =>
      intro _
      exact ArrowWalk.nil s
    | @cons x y q e ih =>
      intro hp
      have hq_le : ArrowWalk.length (Q := ArrowSubgraph.restrictHom E) q ≤ d :=
        Nat.le_of_succ_le hp
      let idx : Fin d := ⟨ArrowWalk.length (Q := ArrowSubgraph.restrictHom E) q, hp⟩
      exact (ih hq_le).cons ⟨(e.1, idx), mem_splitVirtualChannels.mpr e.2⟩

private theorem length_liftVirtualWalk {E : Finset (Σ u v, Q u v)} (d : ℕ) :
    ∀ {s t : V} (p : ArrowWalk (ArrowSubgraph.restrictHom E) s t) (hp : p.length ≤ d),
      (liftVirtualWalk d p hp).length = p.length := by
  intro s t p
  induction p with
  | nil =>
    intro _
    rfl
  | @cons x y q e ih =>
    intro hp
    have hq_le : ArrowWalk.length (Q := ArrowSubgraph.restrictHom E) q ≤ d :=
      Nat.le_of_succ_le hp
    have h_rec : liftVirtualWalk d (ArrowWalk.cons q e) hp =
        (liftVirtualWalk d q hq_le).cons
          ⟨(e.1, ⟨ArrowWalk.length (Q := ArrowSubgraph.restrictHom E) q, hp⟩),
            mem_splitVirtualChannels.mpr e.2⟩ :=
      rfl
    rw [h_rec]
    change (liftVirtualWalk d q hq_le).length + 1 =
      ArrowWalk.length (Q := ArrowSubgraph.restrictHom E) q + 1
    rw [ih hq_le]

private theorem virtualIndex_getElem_liftVirtualWalk {E : Finset (Σ u v, Q u v)} (d : ℕ) :
    ∀ {s t : V} (p : ArrowWalk (ArrowSubgraph.restrictHom E) s t) (hp : p.length ≤ d)
      (i : ℕ) (hi : i < (liftVirtualWalk d p hp).arrows.length),
      ((liftVirtualWalk d p hp).arrows[i]).2.2.1.2.val = i := by
  intro s t p
  induction p with
  | nil =>
    intro _ i hi
    simp [liftVirtualWalk] at hi
  | @cons x y q e ih =>
    intro hp i hi
    have hq_le : ArrowWalk.length (Q := ArrowSubgraph.restrictHom E) q ≤ d :=
      Nat.le_of_succ_le hp
    let idx : Fin d := ⟨ArrowWalk.length (Q := ArrowSubgraph.restrictHom E) q, hp⟩
    have hcons_walk : liftVirtualWalk d (ArrowWalk.cons q e) hp =
        (liftVirtualWalk d q hq_le).cons ⟨(e.1, idx), mem_splitVirtualChannels.mpr e.2⟩ := rfl
    have hq_len : (liftVirtualWalk d q hq_le).arrows.length =
        ArrowWalk.length (Q := ArrowSubgraph.restrictHom E) q := by
      rw [ArrowWalk.length_arrows, length_liftVirtualWalk]
    have hcons : (liftVirtualWalk d (ArrowWalk.cons q e) hp).arrows =
        (liftVirtualWalk d q hq_le).arrows ++
          [⟨x, y, ⟨(e.1, idx), mem_splitVirtualChannels.mpr e.2⟩⟩] := by
      rw [hcons_walk, ArrowWalk.arrows_cons]
    have hi_lt : i < ArrowWalk.length (Q := ArrowSubgraph.restrictHom E) q + 1 := by
      simpa [hcons, hq_len] using hi
    by_cases hiq : i < ArrowWalk.length (Q := ArrowSubgraph.restrictHom E) q
    · have hi_arr : i < (liftVirtualWalk d q hq_le).arrows.length := hq_len.symm ▸ hiq
      have hget : (liftVirtualWalk d (ArrowWalk.cons q e) hp).arrows[i]'hi =
          (liftVirtualWalk d q hq_le).arrows[i]'hi_arr := by
        simp [hcons, List.getElem_append_left hi_arr]
      rw [hget]
      exact ih hq_le i hi_arr
    · have hieq : i = ArrowWalk.length (Q := ArrowSubgraph.restrictHom E) q := by omega
      have hget : (liftVirtualWalk d (ArrowWalk.cons q e) hp).arrows[i]'hi =
          ⟨x, y, ⟨(e.1, idx), mem_splitVirtualChannels.mpr e.2⟩⟩ := by
        simp [hcons, hieq, hq_len]
      rw [hget]
      simp [idx, hieq]

/-- **Diameter-`d` virtual-channel splitting**: if every ordered pair `(s, t)` is joined by a
directed walk along `E` of length at most `d`, then splitting each channel of `E` into `d` virtual
channels admits a deadlock-free routing scheme whose route lengths are minimum among all walks in
`E`. -/
theorem exists_optimal_isDeadlockFree_routing_splitVirtualChannels
    {E : Finset (Σ u v, Q u v)} (d : ℕ)
    (hdiam : ∀ s t : V, ∃ p : ArrowWalk (ArrowSubgraph.restrictHom E) s t, p.length ≤ d) :
    ∃ R : Routing (splitVirtualChannels E d), R.IsDeadlockFree ∧
      ∀ (s t : V) (p : ArrowWalk (ArrowSubgraph.restrictHom E) s t),
        (R.route s t).length ≤ p.length := by
  classical
  have hex : ∀ s t : V, ∃ n : ℕ,
      ∃ p : ArrowWalk (ArrowSubgraph.restrictHom E) s t, p.length = n := by
    intro s t
    obtain ⟨p, _⟩ := hdiam s t
    exact ⟨p.length, p, rfl⟩
  let optLen (s t : V) : ℕ := Nat.find (hex s t)
  have hopt_le_d : ∀ s t : V, optLen s t ≤ d := by
    intro s t
    obtain ⟨p, hp⟩ := hdiam s t
    exact (Nat.find_min' (hex s t) ⟨p, rfl⟩).trans hp
  have hopt_le : ∀ (s t : V) (p : ArrowWalk (ArrowSubgraph.restrictHom E) s t),
      optLen s t ≤ p.length := by
    intro s t p
    exact Nat.find_min' (hex s t) ⟨p, rfl⟩
  let optWalk (s t : V) : ArrowWalk (ArrowSubgraph.restrictHom E) s t :=
    (Nat.find_spec (hex s t)).choose
  have hopt_len : ∀ s t : V, (optWalk s t).length = optLen s t :=
    fun s t ↦ (Nat.find_spec (hex s t)).choose_spec
  let R : Routing (splitVirtualChannels E d) :=
    ⟨fun s t ↦ liftVirtualWalk d (optWalk s t) ((hopt_len s t).symm ▸ hopt_le_d s t)⟩
  refine ⟨R, ?_, fun s t p ↦ ?_⟩
  · rw [R.isDeadlockFree_iff_isAcyclic_dependencyDigraph, Digraph.isAcyclic_iff_exists_linearOrder]
    have hstep : ∀ {e₁ e₂ : ↥(splitVirtualChannels E d)},
        R.dependencyDigraph.Adj e₁ e₂ → e₁.1.2.2.2.1 < e₂.1.2.2.2.1 := by
      intro e₁ e₂ ⟨s, t, i, hi, h1, h2⟩
      have hi1 : i < (R.route s t).arrows.length := by
        simpa [Routing.routeChannels_def] using Nat.lt_of_succ_lt hi
      have hi2 : i + 1 < (R.route s t).arrows.length := by
        simpa [Routing.routeChannels_def] using hi
      have hidx1 : ((R.route s t).arrows[i]'hi1).2.2.1.2.val = i :=
        virtualIndex_getElem_liftVirtualWalk d (optWalk s t) _ i hi1
      have hidx2 : ((R.route s t).arrows[i + 1]'hi2).2.2.1.2.val = i + 1 :=
        virtualIndex_getElem_liftVirtualWalk d (optWalk s t) _ (i + 1) hi2
      have hget1 : (restrictedArcEquivChannel (splitVirtualChannels E d)
          ((R.route s t).arrows[i]'hi1)).1.2.2.2.val = i := hidx1
      have hget2 : (restrictedArcEquivChannel (splitVirtualChannels E d)
          ((R.route s t).arrows[i + 1]'hi2)).1.2.2.2.val = i + 1 := hidx2
      have he1_eq : (R.routeChannels s t)[i]'(Nat.lt_of_succ_lt hi) =
          restrictedArcEquivChannel (splitVirtualChannels E d) ((R.route s t).arrows[i]'hi1) := by
        simp [Routing.routeChannels_def, List.getElem_map]
      have he2_eq : (R.routeChannels s t)[i + 1]'hi =
          restrictedArcEquivChannel (splitVirtualChannels E d)
            ((R.route s t).arrows[i + 1]'hi2) := by
        simp [Routing.routeChannels_def, List.getElem_map]
      have he1 : e₁.1.2.2.2.1 = i := by
        rw [← h1, he1_eq]
        exact hget1
      have he2 : e₂.1.2.2.2.1 = i + 1 := by
        rw [← h2, he2_eq]
        exact hget2
      omega
    have hacyc : R.dependencyDigraph.IsAcyclic := by
      have htrans : ∀ {a b : ↥(splitVirtualChannels E d)},
          Relation.TransGen R.dependencyDigraph.Adj a b → a.1.2.2.2.1 < b.1.2.2.2.1 := by
        intro a b hab
        induction hab with
        | single hadj => exact hstep hadj
        | tail _ hadj ih => exact ih.trans (hstep hadj)
      intro a haa
      exact Nat.lt_irrefl _ (htrans haa)
    exact Digraph.isAcyclic_iff_exists_linearOrder.mp hacyc
  · change (liftVirtualWalk d (optWalk s t) _).length ≤ p.length
    rw [length_liftVirtualWalk, hopt_len]
    exact hopt_le s t p

end VirtualChannels

end Papers.arxiv_2503_04583
