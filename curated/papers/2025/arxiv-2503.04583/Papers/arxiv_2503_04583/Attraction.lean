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

public import PaperLib.Combinatorics.Network.Branching
public import Mathlib.Data.Finset.Sort

import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Prod.Lex.Basic

/-!
# Global Attractors, Attraction Number, and Edge-Order Reduction (`arXiv:2503.04583`)

This module formalizes under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`)
the attractor and edge-order modification machinery of Section 2 of Uri Mendlovic and Yossi Matias,
*Existence of Deadlock-Free Routing for Arbitrary Networks*, `arXiv:2503.04583v1`
(`main.tex`).

Networks are modeled as finite spanning arrow subsets `E : Finset (Σ u v, Q u v)` of an ambient
directed arrow family `Q : V → V → Type v`, supporting parallel arcs, antiparallel arcs, and
self-loops without discarding individual arrow identities and without requiring `[Fintype V]`,
`[Finite V]`, or `[DecidableEq V]` on public signatures.

## Main declarations

* `Papers.arxiv_2503_04583.IsStronglyConnected`,
  `Papers.arxiv_2503_04583.IsStronglyConnected.finite_vertex`: strong connectivity via
  `TauCeti.DirectedReachable` and finiteness of any nonempty strongly connected vertex type.
* `Papers.arxiv_2503_04583.IsGlobalAttractor`,
  `Papers.arxiv_2503_04583.isGlobalAttractor_iff_forall`,
  `Papers.arxiv_2503_04583.IsGlobalAttractor.mono`,
  `Papers.arxiv_2503_04583.IsGlobalAttractor.of_mem`,
  `Papers.arxiv_2503_04583.IsGlobalAttractor.erase_of_source_eq`: global attractors and
  preservation after deleting outbound arcs of the attractor.
* `Papers.arxiv_2503_04583.edgeRank`, `Papers.arxiv_2503_04583.edgeOrderIsoFin`,
  `Papers.arxiv_2503_04583.prefixEdges`: enumeration of a finite edge set `E` under a linear
  order `l : LinearOrder ↥E`, ranks, and edge prefixes.
* `Papers.arxiv_2503_04583.attractionNumber`, `Papers.arxiv_2503_04583.attractionSubgraph`,
  `Papers.arxiv_2503_04583.exists_isGlobalAttractor_attractionSubgraph`: attraction number `s`
  and attraction subgraph `G_s = (V, E_s)`.
* `Papers.arxiv_2503_04583.edgeTier`, `Papers.arxiv_2503_04583.modifyEdgeOrder`,
  `Papers.arxiv_2503_04583.lt_modifyEdgeOrder_of_lt_of_target_eq_source`,
  `Papers.arxiv_2503_04583.prefixEdges_modifyEdgeOrder_attractionNumber`,
  `Papers.arxiv_2503_04583.attractionNumber_modifyEdgeOrder_lt`: reordering `E_s` by pushing
  `C_{R \to R}` to the end of `E_s`, preserving consecutive-arc dependencies and strictly
  decreasing the attraction number when multiple global attractors exist.

## Source correspondence

* `main.tex`, Section 1–2 (lines 56, 185–187): `IsStronglyConnected`, `IsGlobalAttractor`.
* `main.tex`, Section 2 (lines 189–199): `edgeRank`, `edgeOrderIsoFin`, `prefixEdges`,
  `attractionNumber`, `attractionSubgraph`, `exists_isGlobalAttractor_attractionSubgraph`.
* `main.tex`, Section 2 (`\label{lemma:multiple}`, lines 212–229): `edgeTier`, `modifyEdgeOrder`,
  `lt_modifyEdgeOrder_of_lt_of_target_eq_source`, `prefixEdges_modifyEdgeOrder_attractionNumber`,
  `attractionNumber_modifyEdgeOrder_lt`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_04583

open Finset TauCeti

universe u v

/-! ### Strong Connectivity and Global Attractors -/

section Attractors

variable {V : Type u} {Q : V → V → Type v}

private theorem exists_mem_arrows_fst_eq :
    ∀ {u v : V} (p : ArrowWalk Q u v), u ≠ v → ∃ a ∈ p.arrows, a.1 = u
  | u, _, .nil _, huv => (huv rfl).elim
  | u, _, .cons (t := w) q e, huv => by
    classical
    by_cases huw : u = w
    · exact ⟨⟨w, _, e⟩, by simp, huw.symm⟩
    · obtain ⟨a, ha, hau⟩ := exists_mem_arrows_fst_eq q huw
      exact ⟨a, by simp [ha], hau⟩

/-- A directed graph `(V, E)` is *strongly connected* when every vertex is directed-reachable from
every vertex along arrows in `E`. -/
def IsStronglyConnected (E : Finset (Σ u v, Q u v)) : Prop :=
  ∀ u v : V, DirectedReachable E u v

/-- Definitional unfolding of `IsStronglyConnected`. -/
theorem isStronglyConnected_def (E : Finset (Σ u v, Q u v)) :
    IsStronglyConnected E = ∀ u v : V, DirectedReachable E u v := by
  rw [IsStronglyConnected]

@[grind =]
theorem isStronglyConnected_iff (E : Finset (Σ u v, Q u v)) :
    IsStronglyConnected E ↔ ∀ u v : V, DirectedReachable E u v := Iff.rfl

/-- Any nonempty strongly connected directed graph with finitely many arrows has finitely many
vertices. -/
theorem IsStronglyConnected.finite_vertex [Nonempty V] {E : Finset (Σ u v, Q u v)}
    (hG : IsStronglyConnected E) : Finite V := by
  let v₀ : V := Classical.arbitrary V
  let S : Set V := insert v₀ ((fun a : Σ x y, Q x y ↦ a.1) '' (E : Set (Σ x y, Q x y)))
  have hSfin : S.Finite := (E.finite_toSet.image _).insert v₀
  have huniv : (Set.univ : Set V).Finite := hSfin.subset fun u _ ↦ by
    rcases eq_or_ne u v₀ with rfl | huv
    · exact Set.mem_insert v₀ _
    · obtain ⟨p, hp⟩ := reachableWithout_def.mp (hG u v₀)
      obtain ⟨a, ha, hau⟩ := exists_mem_arrows_fst_eq p huv
      have haE : a ∈ (E : Set (Σ x y, Q x y)) := by
        simpa using hp a ha
      exact Set.mem_insert_of_mem v₀ ⟨a, haE, hau⟩
  exact Set.finite_univ_iff.mp huniv

/-- A vertex `v` is a *global attractor* of `F` when `v` is directed-reachable along `F` from every
other vertex `u ≠ v`. -/
def IsGlobalAttractor (F : Finset (Σ u v, Q u v)) (v : V) : Prop :=
  ∀ u : V, u ≠ v → DirectedReachable F u v

/-- Definitional unfolding of `IsGlobalAttractor`. -/
theorem isGlobalAttractor_def (F : Finset (Σ u v, Q u v)) (v : V) :
    IsGlobalAttractor F v = ∀ u : V, u ≠ v → DirectedReachable F u v := by
  rw [IsGlobalAttractor]

@[simp, grind =]
theorem isGlobalAttractor_iff_forall {F : Finset (Σ u v, Q u v)} {v : V} :
    IsGlobalAttractor F v ↔ ∀ u : V, DirectedReachable F u v := by
  refine ⟨fun hv u ↦ ?_, fun h u _ ↦ h u⟩
  rcases eq_or_ne u v with rfl | hne
  · exact ReachableWithout.refl _ u
  · exact hv u hne

/-- Adding arrows preserves global attractors. -/
theorem IsGlobalAttractor.mono {F₁ F₂ : Finset (Σ u v, Q u v)} (h : F₁ ⊆ F₂) {v : V}
    (hv : IsGlobalAttractor F₁ v) : IsGlobalAttractor F₂ v :=
  fun u hu ↦ (hv u hu).mono (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr h))

/-- If an arrow `a ∈ F` starts at a global attractor of `F`, then its target is also a global
attractor of `F`. -/
theorem IsGlobalAttractor.of_mem {F : Finset (Σ u v, Q u v)} {a : Σ u v, Q u v} (ha : a ∈ F)
    (hsrc : IsGlobalAttractor F a.1) : IsGlobalAttractor F a.2.1 := by
  rw [isGlobalAttractor_iff_forall] at hsrc ⊢
  intro u
  rcases a with ⟨x, y, e⟩
  exact (hsrc u).tail e (by simpa using ha)

/-- Removing any subset of outbound arrows of a global attractor `v` leaves `v` a global attractor:
every simple directed path to `v` traverses no arrow whose source is `v`. -/
theorem IsGlobalAttractor.erase_of_source_eq {F : Finset (Σ u v, Q u v)} {v : V}
    (hv : IsGlobalAttractor F v) (F' : Finset (Σ u v, Q u v))
    (hsub : ∀ a ∈ F, a.1 ≠ v → a ∈ F') : IsGlobalAttractor F' v := by
  rw [isGlobalAttractor_iff_forall] at hv ⊢
  intro u
  obtain ⟨p, hp⟩ := reachableWithout_def.mp (hv u)
  obtain ⟨q, hq_path, hq_sub⟩ := p.exists_isPath_arrows_subset
  refine reachableWithout_def.mpr ⟨q, fun a ha hnot ↦ hnot ?_⟩
  have haF : a ∈ F := by simpa using hp a (hq_sub ha)
  exact hsub a haF (hq_path.fst_ne_of_mem_arrows ha)

end Attractors

/-! ### Edge Total Orderings, Ranks, and Prefixes -/

section EdgeOrder

variable {V : Type u} {Q : V → V → Type v}

private theorem card_filter_fin_lt {n k : ℕ} (hk : k ≤ n) :
    ((Finset.univ : Finset (Fin n)).filter (fun j : Fin n ↦ j.1 < k)).card = k := by
  have hmap : (Finset.univ : Finset (Fin n)).filter (fun j : Fin n ↦ j.1 < k) =
      (Finset.univ : Finset (Fin k)).map
        ⟨Fin.castLE hk, Fin.castLE_injective hk⟩ := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_map]
    exact ⟨fun hj ↦ ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
  rw [hmap, card_map, card_univ, Fintype.card_fin]

/-- The 0-based position `edgeRank l e` of an edge `e : ↥E` under a linear order `l` on `↥E`. -/
noncomputable def edgeRank {E : Finset (Σ u v, Q u v)} (l : LinearOrder ↥E) (e : ↥E) : ℕ :=
  (@Finset.filter _ (fun x ↦ @LT.lt ↥E l.toLT x e) (Classical.decPred _)
    (@Finset.univ ↥E _)).card

/-- Definitional unfolding of `edgeRank`. -/
theorem edgeRank_def {E : Finset (Σ u v, Q u v)} (l : LinearOrder ↥E) (e : ↥E) :
    edgeRank l e = (@Finset.filter _ (fun x ↦ @LT.lt ↥E l.toLT x e) (Classical.decPred _)
      (@Finset.univ ↥E _)).card := by
  rw [edgeRank]

private theorem edgeRank_eq_card_filter {E : Finset (Σ u v, Q u v)} (l : LinearOrder ↥E)
    (e : ↥E) :
    edgeRank l e =
      (@Finset.filter _ (fun x ↦ @LT.lt ↥E l.toLT x e) (fun x ↦ l.toDecidableLT x e)
        (@Finset.univ ↥E _)).card := by
  rw [edgeRank_def]
  congr 1
  ext x
  simp

/-- Every edge rank in `E` is strictly less than `E.card`. -/
theorem edgeRank_lt_card {E : Finset (Σ u v, Q u v)} (l : LinearOrder ↥E) (e : ↥E) :
    edgeRank l e < E.card := by
  let _ := l
  rw [edgeRank_eq_card_filter, ← Fintype.card_coe E, ← Finset.card_univ]
  refine Finset.card_lt_card ?_
  rw [Finset.ssubset_iff_subset_ne]
  refine ⟨Finset.filter_subset _ _, fun h ↦ ?_⟩
  have he : e ∈ (@Finset.univ ↥E _).filter (fun x : ↥E ↦ x < e) := by
    rw [h]; exact Finset.mem_univ e
  rw [Finset.mem_filter] at he
  exact lt_irrefl e he.2

/-- `edgeRank l` strictly reflects and preserves the linear order `l`. -/
theorem edgeRank_lt_iff {E : Finset (Σ u v, Q u v)} {l : LinearOrder ↥E} {a b : ↥E} :
    edgeRank l a < edgeRank l b ↔ @LT.lt ↥E l.toLT a b := by
  let _ := l
  have hmono : ∀ {x y : ↥E}, x < y → edgeRank l x < edgeRank l y := by
    intro x y hxy
    rw [edgeRank_eq_card_filter, edgeRank_eq_card_filter]
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ?_)
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact lt_trans hz hxy
    · exact ⟨x, by simp [hxy], by simp⟩
  constructor
  · intro hlt
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact hab
    · exact (Nat.lt_irrefl _ hlt).elim
    · exact (Nat.lt_asymm hlt (hmono hba)).elim
  · exact fun hab ↦ hmono hab

/-- `edgeRank l` preserves and reflects `≤` for `l`. -/
theorem edgeRank_le_iff {E : Finset (Σ u v, Q u v)} {l : LinearOrder ↥E} {a b : ↥E} :
    edgeRank l a ≤ edgeRank l b ↔ @LE.le ↥E l.toLE a b := by
  let _ := l
  rw [← not_lt, edgeRank_lt_iff, not_lt]

/-- `edgeRank l` is injective on `↥E`. -/
theorem edgeRank_injective {E : Finset (Σ u v, Q u v)} (l : LinearOrder ↥E) :
    Function.Injective (edgeRank l) := by
  let _ := l
  intro a b hab
  exact le_antisymm (edgeRank_le_iff.mp hab.le) (edgeRank_le_iff.mp hab.ge)

/-- The canonical order isomorphism `Fin E.card ≃o ↥E` determined by `l : LinearOrder ↥E`. -/
noncomputable def edgeOrderIsoFin (E : Finset (Σ u v, Q u v)) (l : LinearOrder ↥E) :
    @OrderIso (Fin E.card) ↥E _ l.toLE :=
  let _ := l
  Fintype.orderIsoFinOfCardEq ↥E (Fintype.card_coe E)

@[simp]
theorem edgeRank_edgeOrderIsoFin {E : Finset (Σ u v, Q u v)} {l : LinearOrder ↥E}
    (i : Fin E.card) : edgeRank l (edgeOrderIsoFin E l i) = i.1 := by
  let _ := l
  let φ : Fin E.card ≃o ↥E := edgeOrderIsoFin E l
  have hfilt : (@Finset.univ ↥E _).filter (fun x : ↥E ↦ x < φ i) =
      ((Finset.univ : Finset (Fin E.card)).filter (fun j : Fin E.card ↦ j.1 < i.1)).map
        φ.toEquiv.toEmbedding := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
      Equiv.coe_toEmbedding, RelIso.coe_fn_toEquiv]
    constructor
    · intro hx
      refine ⟨φ.symm x, ?_, φ.apply_symm_apply x⟩
      change φ.symm x < i
      rw [← φ.lt_iff_lt, φ.apply_symm_apply]
      exact hx
    · rintro ⟨j, hj, rfl⟩
      exact φ.lt_iff_lt.mpr hj
  rw [edgeRank_eq_card_filter]
  change ((@Finset.univ ↥E _).filter (fun x : ↥E ↦ x < φ i)).card = i.1
  rw [hfilt, Finset.card_map, card_filter_fin_lt (Nat.le_of_lt i.2)]

/-- The finite set of the first `k` edges of `E` under `l : LinearOrder ↥E`. -/
noncomputable def prefixEdges (E : Finset (Σ u v, Q u v)) (l : LinearOrder ↥E) (k : ℕ) :
    Finset (Σ u v, Q u v) :=
  (E.attach.filter (fun e : ↥E ↦ edgeRank l e < k)).map ⟨Subtype.val, Subtype.val_injective⟩

/-- Definitional unfolding of `prefixEdges`. -/
theorem prefixEdges_def (E : Finset (Σ u v, Q u v)) (l : LinearOrder ↥E) (k : ℕ) :
    prefixEdges E l k =
      (E.attach.filter (fun e : ↥E ↦ edgeRank l e < k)).map
        ⟨Subtype.val, Subtype.val_injective⟩ := by
  rw [prefixEdges]

/-- Every prefix `prefixEdges E l k` is a subset of `E`. -/
theorem prefixEdges_subset (E : Finset (Σ u v, Q u v)) (l : LinearOrder ↥E) (k : ℕ) :
    prefixEdges E l k ⊆ E := by
  intro a ha
  rw [prefixEdges_def, Finset.mem_map] at ha
  obtain ⟨e, _, rfl⟩ := ha
  exact e.2

@[simp, grind =]
theorem mem_prefixEdges_coe {E : Finset (Σ u v, Q u v)} {l : LinearOrder ↥E} {k : ℕ} {e : ↥E} :
    e.1 ∈ prefixEdges E l k ↔ edgeRank l e < k := by
  rw [prefixEdges_def, Finset.mem_map]
  constructor
  · rintro ⟨x, hx, hxval⟩
    have hx' : x = e := Subtype.ext hxval
    subst hx'
    exact (Finset.mem_filter.mp hx).2
  · intro hk
    exact ⟨e, Finset.mem_filter.mpr ⟨E.mem_attach e, hk⟩, rfl⟩

/-- Membership characterization for `prefixEdges E l k`. -/
theorem mem_prefixEdges_iff {E : Finset (Σ u v, Q u v)} {l : LinearOrder ↥E} {k : ℕ}
    {a : Σ u v, Q u v} :
    a ∈ prefixEdges E l k ↔ ∃ ha : a ∈ E, edgeRank l ⟨a, ha⟩ < k := by
  refine ⟨fun ha ↦ ?_, fun ⟨ha, hrank⟩ ↦ (mem_prefixEdges_coe (e := ⟨a, ha⟩)).mpr hrank⟩
  have haE : a ∈ E := prefixEdges_subset E l k ha
  exact ⟨haE, (mem_prefixEdges_coe (e := ⟨a, haE⟩)).mp ha⟩

@[simp]
theorem prefixEdges_zero (E : Finset (Σ u v, Q u v)) (l : LinearOrder ↥E) :
    prefixEdges E l 0 = ∅ := by
  ext a
  simp only [mem_prefixEdges_iff, Nat.not_lt_zero, exists_false, notMem_empty]

/-- For `k ≥ E.card`, `prefixEdges E l k` equals all of `E`. -/
theorem prefixEdges_of_card_le (E : Finset (Σ u v, Q u v)) (l : LinearOrder ↥E) {k : ℕ}
    (hk : E.card ≤ k) : prefixEdges E l k = E := by
  refine Finset.Subset.antisymm (prefixEdges_subset E l k) fun a ha ↦ ?_
  exact mem_prefixEdges_iff.mpr ⟨ha, (edgeRank_lt_card l ⟨a, ha⟩).trans_le hk⟩

@[simp]
theorem prefixEdges_card (E : Finset (Σ u v, Q u v)) (l : LinearOrder ↥E) :
    prefixEdges E l E.card = E :=
  prefixEdges_of_card_le E l le_rfl

/-- Explicit enumeration of `prefixEdges E l k` via `edgeOrderIsoFin E l`. -/
theorem prefixEdges_eq_image_edgeOrderIsoFin (E : Finset (Σ u v, Q u v)) (l : LinearOrder ↥E)
    (k : ℕ) :
    prefixEdges E l k =
      ((Finset.univ : Finset (Fin E.card)).filter (fun i : Fin E.card ↦ i.1 < k)).map
        ⟨fun i ↦ (edgeOrderIsoFin E l i).1,
          Subtype.val_injective.comp (edgeOrderIsoFin E l).injective⟩ := by
  let _ := l
  ext a
  rw [mem_prefixEdges_iff, Finset.mem_map]
  constructor
  · rintro ⟨ha, hrank⟩
    let φ : Fin E.card ≃o ↥E := edgeOrderIsoFin E l
    refine ⟨φ.symm ⟨a, ha⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · have hval : (φ.symm ⟨a, ha⟩).1 = edgeRank l ⟨a, ha⟩ := by
        have h1 := edgeRank_edgeOrderIsoFin (E := E) (l := l) (φ.symm ⟨a, ha⟩)
        change edgeRank l (φ (φ.symm ⟨a, ha⟩)) = (φ.symm ⟨a, ha⟩).1 at h1
        rw [φ.apply_symm_apply] at h1
        exact h1.symm
      rwa [hval]
    · change (φ (φ.symm ⟨a, ha⟩)).1 = a
      rw [φ.apply_symm_apply]
  · rintro ⟨i, hi, rfl⟩
    refine ⟨(edgeOrderIsoFin E l i).2, ?_⟩
    simpa [edgeRank_edgeOrderIsoFin] using (Finset.mem_filter.mp hi).2

/-- For `k ≤ E.card`, `prefixEdges E l k` has cardinality `k`. -/
theorem card_prefixEdges (E : Finset (Σ u v, Q u v)) (l : LinearOrder ↥E) {k : ℕ}
    (hk : k ≤ E.card) : (prefixEdges E l k).card = k := by
  rw [prefixEdges_eq_image_edgeOrderIsoFin, Finset.card_map, card_filter_fin_lt hk]

/-- Prefix edge sets are monotone in the prefix length `k`. -/
theorem prefixEdges_mono (E : Finset (Σ u v, Q u v)) (l : LinearOrder ↥E) {k₁ k₂ : ℕ}
    (h : k₁ ≤ k₂) : prefixEdges E l k₁ ⊆ prefixEdges E l k₂ := by
  intro a ha
  obtain ⟨haE, hr⟩ := mem_prefixEdges_iff.mp ha
  exact mem_prefixEdges_iff.mpr ⟨haE, hr.trans_le h⟩

/-- Every prefix `prefixEdges E l k` is downward-closed under `l`. -/
theorem mem_prefixEdges_of_lt {E : Finset (Σ u v, Q u v)} {l : LinearOrder ↥E} {k : ℕ}
    {a b : ↥E} (hab : @LT.lt ↥E l.toLT a b) (hb : b.1 ∈ prefixEdges E l k) :
    a.1 ∈ prefixEdges E l k :=
  mem_prefixEdges_coe.mpr ((edgeRank_lt_iff.mpr hab).trans (mem_prefixEdges_coe.mp hb))

end EdgeOrder

/-! ### Attraction Number and Attraction Subgraph -/

section AttractionSubgraph

variable {V : Type u} {Q : V → V → Type v}

/-- The *attraction number* `s` of `(E, l)`: the smallest prefix length `k` such that
`prefixEdges E l k` admits a global attractor. -/
noncomputable def attractionNumber (E : Finset (Σ u v, Q u v)) (l : LinearOrder ↥E) : ℕ :=
  sInf {k : ℕ | ∃ v : V, IsGlobalAttractor (prefixEdges E l k) v}

/-- Definitional unfolding of `attractionNumber`. -/
theorem attractionNumber_def (E : Finset (Σ u v, Q u v)) (l : LinearOrder ↥E) :
    attractionNumber E l =
      sInf {k : ℕ | ∃ v : V, IsGlobalAttractor (prefixEdges E l k) v} := by
  rw [attractionNumber]

/-- The *attraction subgraph* `E_s` of `(E, l)`: the prefix of the first `attractionNumber E l`
edges under `l`. -/
noncomputable def attractionSubgraph (E : Finset (Σ u v, Q u v)) (l : LinearOrder ↥E) :
    Finset (Σ u v, Q u v) :=
  prefixEdges E l (attractionNumber E l)

/-- Definitional unfolding of `attractionSubgraph`. -/
theorem attractionSubgraph_def (E : Finset (Σ u v, Q u v)) (l : LinearOrder ↥E) :
    attractionSubgraph E l = prefixEdges E l (attractionNumber E l) := by
  rw [attractionSubgraph]

/-- The attraction subgraph is a subset of `E`. -/
theorem attractionSubgraph_subset (E : Finset (Σ u v, Q u v)) (l : LinearOrder ↥E) :
    attractionSubgraph E l ⊆ E :=
  prefixEdges_subset E l (attractionNumber E l)

/-- In a nonempty strongly connected graph, the full prefix `prefixEdges E l E.card = E` admits
a global attractor. -/
theorem exists_isGlobalAttractor_prefixEdges_card [Nonempty V] {E : Finset (Σ u v, Q u v)}
    (hG : IsStronglyConnected E) (l : LinearOrder ↥E) :
    ∃ v : V, IsGlobalAttractor (prefixEdges E l E.card) v := by
  let v : V := Classical.arbitrary V
  refine ⟨v, fun u _ ↦ ?_⟩
  rw [prefixEdges_card]
  exact hG u v

/-- In a nonempty strongly connected graph, `attractionNumber E l ≤ E.card`. -/
theorem attractionNumber_le_card [Nonempty V] {E : Finset (Σ u v, Q u v)}
    (hG : IsStronglyConnected E) (l : LinearOrder ↥E) : attractionNumber E l ≤ E.card :=
  Nat.sInf_le (exists_isGlobalAttractor_prefixEdges_card hG l)

/-- In a nonempty strongly connected graph, `(attractionSubgraph E l).card = attractionNumber E l`.
-/
theorem card_attractionSubgraph [Nonempty V] {E : Finset (Σ u v, Q u v)}
    (hG : IsStronglyConnected E) (l : LinearOrder ↥E) :
    (attractionSubgraph E l).card = attractionNumber E l :=
  card_prefixEdges E l (attractionNumber_le_card hG l)

/-- By minimality of `attractionNumber E l`, the attraction subgraph admits at least one global
attractor. -/
theorem exists_isGlobalAttractor_attractionSubgraph [Nonempty V] {E : Finset (Σ u v, Q u v)}
    (hG : IsStronglyConnected E) (l : LinearOrder ↥E) :
    ∃ v : V, IsGlobalAttractor (attractionSubgraph E l) v := by
  rw [attractionSubgraph_def, attractionNumber_def]
  exact Nat.sInf_mem (s := {k : ℕ | ∃ v : V, IsGlobalAttractor (prefixEdges E l k) v})
    ⟨E.card, exists_isGlobalAttractor_prefixEdges_card hG l⟩

/-- A prefix length `k` is at least `attractionNumber E l` if and only if `prefixEdges E l k`
admits a global attractor. -/
theorem attractionNumber_le_iff [Nonempty V] {E : Finset (Σ u v, Q u v)}
    (hG : IsStronglyConnected E) (l : LinearOrder ↥E) {k : ℕ} :
    attractionNumber E l ≤ k ↔ ∃ v : V, IsGlobalAttractor (prefixEdges E l k) v := by
  refine ⟨fun hle ↦ ?_, fun hk ↦ Nat.sInf_le hk⟩
  obtain ⟨v, hv⟩ := exists_isGlobalAttractor_attractionSubgraph hG l
  exact ⟨v, hv.mono (prefixEdges_mono E l hle)⟩

/-- No proper prefix strictly shorter than `attractionNumber E l` has a global attractor. -/
theorem not_isGlobalAttractor_prefixEdges_of_lt [Nonempty V] {E : Finset (Σ u v, Q u v)}
    (hG : IsStronglyConnected E) (l : LinearOrder ↥E) {k : ℕ}
    (hk : k < attractionNumber E l) (v : V) : ¬ IsGlobalAttractor (prefixEdges E l k) v :=
  fun hv ↦ Nat.not_le_of_lt hk ((attractionNumber_le_iff hG l).mpr ⟨v, hv⟩)

end AttractionSubgraph

/-! ### Reordering `E_s` to Push `C_{R \to R}` to the End -/

section ModifyOrder

variable {V : Type u} {Q : V → V → Type v}

/-- Three-tier partition of `↥E` induced by `(E, l)`:
- tier `0`: edges in `attractionSubgraph E l` outside `C_{R \to R}` (`C_{R \not\to R}`);
- tier `1`: edges in `attractionSubgraph E l` between global attractors (`C_{R \to R}`);
- tier `2`: edges outside `attractionSubgraph E l`. -/
noncomputable def edgeTier (E : Finset (Σ u v, Q u v)) (l : LinearOrder ↥E) (e : ↥E) : Fin 3 :=
  @ite _ (e.1 ∈ attractionSubgraph E l) (Classical.propDecidable _)
    (@ite _ (IsGlobalAttractor (attractionSubgraph E l) e.1.1 ∧
        IsGlobalAttractor (attractionSubgraph E l) e.1.2.1) (Classical.propDecidable _) 1 0)
    2

/-- Definitional unfolding of `edgeTier`. -/
theorem edgeTier_def (E : Finset (Σ u v, Q u v)) (l : LinearOrder ↥E) (e : ↥E) :
    edgeTier E l e =
      @ite _ (e.1 ∈ attractionSubgraph E l) (Classical.propDecidable _)
        (@ite _ (IsGlobalAttractor (attractionSubgraph E l) e.1.1 ∧
            IsGlobalAttractor (attractionSubgraph E l) e.1.2.1) (Classical.propDecidable _) 1 0)
        2 := by
  rw [edgeTier]

theorem edgeTier_lt_two_iff {E : Finset (Σ u v, Q u v)} {l : LinearOrder ↥E} {e : ↥E} :
    edgeTier E l e < 2 ↔ e.1 ∈ attractionSubgraph E l := by
  classical
  rw [edgeTier_def]
  split_ifs <;> simp_all

theorem edgeTier_eq_two_iff {E : Finset (Σ u v, Q u v)} {l : LinearOrder ↥E} {e : ↥E} :
    edgeTier E l e = 2 ↔ e.1 ∉ attractionSubgraph E l := by
  classical
  rw [edgeTier_def]
  split_ifs <;> simp_all

theorem edgeTier_eq_one_iff {E : Finset (Σ u v, Q u v)} {l : LinearOrder ↥E} {e : ↥E} :
    edgeTier E l e = 1 ↔ e.1 ∈ attractionSubgraph E l ∧
      IsGlobalAttractor (attractionSubgraph E l) e.1.1 ∧
      IsGlobalAttractor (attractionSubgraph E l) e.1.2.1 := by
  classical
  rw [edgeTier_def]
  split_ifs <;> simp_all

theorem edgeTier_eq_zero_iff {E : Finset (Σ u v, Q u v)} {l : LinearOrder ↥E} {e : ↥E} :
    edgeTier E l e = 0 ↔ e.1 ∈ attractionSubgraph E l ∧
      ¬ (IsGlobalAttractor (attractionSubgraph E l) e.1.1 ∧
         IsGlobalAttractor (attractionSubgraph E l) e.1.2.1) := by
  classical
  rw [edgeTier_def]
  split_ifs <;> simp_all

/-- Modified total ordering on `↥E`: edges are ordered lexicographically by `(edgeTier E l e, e)`,
placing `C_{R \not\to R}` (tier `0`) before `C_{R \to R}` (tier `1`), followed by the remaining
edges (tier `2`), while preserving the relative `l`-order within each tier. -/
@[instance_reducible]
noncomputable def modifyEdgeOrder (E : Finset (Σ u v, Q u v)) (l : LinearOrder ↥E) :
    LinearOrder ↥E :=
  let _ := l
  LinearOrder.lift' (fun e : ↥E ↦ toLex (edgeTier E l e, e)) fun _ _ hab ↦
    congrArg Prod.snd (ofLex.injective hab)

/-- Strict inequality in `modifyEdgeOrder E l` expressed via `edgeTier` and `l`. -/
theorem lt_modifyEdgeOrder_iff {E : Finset (Σ u v, Q u v)} {l : LinearOrder ↥E} {a b : ↥E} :
    @LT.lt ↥E (modifyEdgeOrder E l).toLT a b ↔
      edgeTier E l a < edgeTier E l b ∨
        (edgeTier E l a = edgeTier E l b ∧ @LT.lt ↥E l.toLT a b) := by
  let _ := l
  exact Prod.Lex.toLex_lt_toLex

/-- Any ascending pair of consecutive edges `a < b` (with `a.target = b.source`) remains ascending
under `modifyEdgeOrder E l`. -/
theorem lt_modifyEdgeOrder_of_lt_of_target_eq_source {E : Finset (Σ u v, Q u v)}
    {l : LinearOrder ↥E} {a b : ↥E} (hab : @LT.lt ↥E l.toLT a b) (hinc : a.1.2.1 = b.1.1) :
    @LT.lt ↥E (modifyEdgeOrder E l).toLT a b := by
  rw [lt_modifyEdgeOrder_iff]
  by_cases hb : b.1 ∈ attractionSubgraph E l
  · have ha : a.1 ∈ attractionSubgraph E l :=
      mem_prefixEdges_of_lt hab (by rwa [← attractionSubgraph_def])
    have hta : edgeTier E l a < 2 := edgeTier_lt_two_iff.mpr ha
    have htb : edgeTier E l b < 2 := edgeTier_lt_two_iff.mpr hb
    by_cases h1 : edgeTier E l a = 1
    · obtain ⟨_, _, ha_tgt⟩ := edgeTier_eq_one_iff.mp h1
      have hb_src : IsGlobalAttractor (attractionSubgraph E l) b.1.1 := hinc ▸ ha_tgt
      have hb_tgt : IsGlobalAttractor (attractionSubgraph E l) b.1.2.1 :=
        IsGlobalAttractor.of_mem hb hb_src
      have htb1 : edgeTier E l b = 1 := edgeTier_eq_one_iff.mpr ⟨hb, hb_src, hb_tgt⟩
      exact Or.inr ⟨h1.trans htb1.symm, hab⟩
    · have hta0 : edgeTier E l a = 0 := by omega
      rcases lt_or_eq_of_le (Fin.zero_le (edgeTier E l b)) with hlt | heq
      · exact Or.inl (hta0 ▸ hlt)
      · exact Or.inr ⟨hta0.trans heq, hab⟩
  · have htb2 : edgeTier E l b = 2 := edgeTier_eq_two_iff.mpr hb
    by_cases ha : a.1 ∈ attractionSubgraph E l
    · exact Or.inl ((edgeTier_lt_two_iff.mpr ha).trans_eq htb2.symm)
    · exact Or.inr ⟨(edgeTier_eq_two_iff.mpr ha).trans htb2.symm, hab⟩

/-- Reordering `E` by `modifyEdgeOrder E l` preserves the set of the first `attractionNumber E l`
edges. -/
theorem prefixEdges_modifyEdgeOrder_attractionNumber [Nonempty V] {E : Finset (Σ u v, Q u v)}
    (hG : IsStronglyConnected E) (l : LinearOrder ↥E) :
    prefixEdges E (modifyEdgeOrder E l) (attractionNumber E l) = attractionSubgraph E l := by
  let s : ℕ := attractionNumber E l
  let l' : LinearOrder ↥E := modifyEdgeOrder E l
  have hs_le : s ≤ E.card := attractionNumber_le_card hG l
  have hsub : attractionSubgraph E l ⊆ prefixEdges E l' s := by
    intro a ha
    have haE : a ∈ E := attractionSubgraph_subset E l ha
    let e : ↥E := ⟨a, haE⟩
    have he_mem : e.1 ∈ attractionSubgraph E l := ha
    have he_rank : edgeRank l e < s := by
      rw [attractionSubgraph_def] at he_mem
      exact mem_prefixEdges_coe.mp he_mem
    let filt' : Finset ↥E :=
      @Finset.filter _ (fun x ↦ @LT.lt ↥E l'.toLT x e) (fun x ↦ l'.toDecidableLT x e)
        (@Finset.univ ↥E _)
    have hfilt_sub : filt' ⊂ E.attach.filter (fun x : ↥E ↦ edgeRank l x < s) := by
      rw [Finset.ssubset_iff_of_subset]
      · refine ⟨e, Finset.mem_filter.mpr ⟨E.mem_attach e, he_rank⟩, ?_⟩
        intro hmem
        let _ := l'
        exact lt_irrefl e (Finset.mem_filter.mp hmem).2
      · intro x hx
        have hlt : @LT.lt ↥E l'.toLT x e := (Finset.mem_filter.mp hx).2
        rw [lt_modifyEdgeOrder_iff] at hlt
        have hx_tier : edgeTier E l x < 2 := by
          have hle : edgeTier E l x ≤ edgeTier E l e := by
            rcases hlt with h1 | ⟨h1, _⟩
            · exact h1.le
            · exact h1.le
          exact hle.trans_lt (edgeTier_lt_two_iff.mpr he_mem)
        have hx_mem : x.1 ∈ prefixEdges E l s := by
          rw [← attractionSubgraph_def]
          exact edgeTier_lt_two_iff.mp hx_tier
        exact Finset.mem_filter.mpr ⟨E.mem_attach x, mem_prefixEdges_coe.mp hx_mem⟩
    have hcard_lt : edgeRank l' e < s := by
      rw [edgeRank_eq_card_filter]
      calc
        filt'.card
            < (E.attach.filter (fun x : ↥E ↦ edgeRank l x < s)).card :=
          Finset.card_lt_card hfilt_sub
        _ = (prefixEdges E l s).card := by
          rw [prefixEdges_def, Finset.card_map]
        _ = s := card_prefixEdges E l hs_le
    exact mem_prefixEdges_coe.mpr hcard_lt
  refine (Finset.eq_of_subset_of_card_le hsub ?_).symm
  rw [card_prefixEdges E l' hs_le, card_attractionSubgraph hG l]

/-- If the attraction subgraph `E_s` admits two distinct global attractors, then
`modifyEdgeOrder E l` strictly reduces the attraction number. -/
theorem attractionNumber_modifyEdgeOrder_lt [Nonempty V] {E : Finset (Σ u v, Q u v)}
    (hG : IsStronglyConnected E) (l : LinearOrder ↥E)
    (hmult : ∃ u v : V, u ≠ v ∧
      IsGlobalAttractor (attractionSubgraph E l) u ∧
      IsGlobalAttractor (attractionSubgraph E l) v) :
    attractionNumber E (modifyEdgeOrder E l) < attractionNumber E l := by
  classical
  obtain ⟨u, v, huv, hu, hv⟩ := hmult
  obtain ⟨p, hp⟩ := reachableWithout_def.mp ((isGlobalAttractor_iff_forall.mp hv) u)
  obtain ⟨a₀, ha₀_arrows, ha₀_src⟩ := exists_mem_arrows_fst_eq p huv
  have ha₀_Es : a₀ ∈ attractionSubgraph E l := by simpa using hp a₀ ha₀_arrows
  have ha₀_E : a₀ ∈ E := attractionSubgraph_subset E l ha₀_Es
  let e₀ : ↥E := ⟨a₀, ha₀_E⟩
  have htier_e₀ : edgeTier E l e₀ = 1 := by
    have hsrc : IsGlobalAttractor (attractionSubgraph E l) e₀.1.1 := ha₀_src ▸ hu
    exact edgeTier_eq_one_iff.mpr ⟨ha₀_Es, hsrc, IsGlobalAttractor.of_mem ha₀_Es hsrc⟩
  have hs_pos : 0 < attractionNumber E l := by
    by_contra hs0
    have hs_eq : attractionNumber E l = 0 := by omega
    have hmem0 : a₀ ∈ prefixEdges E l 0 := by
      rw [← hs_eq, ← attractionSubgraph_def]
      exact ha₀_Es
    simp at hmem0
  have hs_le : attractionNumber E l ≤ E.card := attractionNumber_le_card hG l
  let i_max : Fin E.card := ⟨attractionNumber E l - 1, by omega⟩
  let e_max : ↥E := edgeOrderIsoFin E (modifyEdgeOrder E l) i_max
  have hrank_max : edgeRank (modifyEdgeOrder E l) e_max = attractionNumber E l - 1 :=
    edgeRank_edgeOrderIsoFin (E := E) (l := modifyEdgeOrder E l) i_max
  have he_max_Es : e_max.1 ∈ attractionSubgraph E l := by
    rw [← prefixEdges_modifyEdgeOrder_attractionNumber hG l]
    exact mem_prefixEdges_coe.mpr (by rw [hrank_max]; omega)
  have hle_max : ∀ e : ↥E, e.1 ∈ attractionSubgraph E l →
      @LE.le ↥E (modifyEdgeOrder E l).toLE e e_max := by
    intro e he
    have hr : edgeRank (modifyEdgeOrder E l) e < attractionNumber E l := by
      have hmem : e.1 ∈ prefixEdges E (modifyEdgeOrder E l) (attractionNumber E l) := by
        rw [prefixEdges_modifyEdgeOrder_attractionNumber hG l]; exact he
      exact mem_prefixEdges_coe.mp hmem
    exact (edgeRank_le_iff (l := modifyEdgeOrder E l)).mp (by rw [hrank_max]; omega)
  have htier_max : edgeTier E l e_max = 1 := by
    have hlt2 : edgeTier E l e_max < 2 := edgeTier_lt_two_iff.mpr he_max_Es
    have hle1 : edgeTier E l e₀ ≤ edgeTier E l e_max := by
      have hle' := hle_max e₀ ha₀_Es
      let _ := modifyEdgeOrder E l
      rcases lt_or_eq_of_le hle' with hlt | heq
      · rw [lt_modifyEdgeOrder_iff] at hlt
        rcases hlt with h1 | ⟨h1, _⟩
        · exact h1.le
        · exact h1.le
      · rw [heq]
    have h1 : (1 : Fin 3) ≤ edgeTier E l e_max := htier_e₀ ▸ hle1
    omega
  have hn₁ : IsGlobalAttractor (attractionSubgraph E l) e_max.1.1 :=
    (edgeTier_eq_one_iff.mp htier_max).2.1
  have hsub_erase : ∀ a ∈ attractionSubgraph E l, a.1 ≠ e_max.1.1 →
      a ∈ prefixEdges E (modifyEdgeOrder E l) (attractionNumber E l - 1) := by
    intro a haEs hane
    have haE : a ∈ E := attractionSubgraph_subset E l haEs
    let e : ↥E := ⟨a, haE⟩
    have hle : @LE.le ↥E (modifyEdgeOrder E l).toLE e e_max := hle_max e haEs
    have hne : e ≠ e_max := fun heq ↦ hane (congrArg (fun x : ↥E ↦ x.1.1) heq)
    have hlt : @LT.lt ↥E (modifyEdgeOrder E l).toLT e e_max := by
      let _ := modifyEdgeOrder E l
      exact lt_of_le_of_ne hle hne
    have hrank_lt : edgeRank (modifyEdgeOrder E l) e < attractionNumber E l - 1 := by
      rw [← hrank_max]
      exact (edgeRank_lt_iff (l := modifyEdgeOrder E l)).mpr hlt
    exact mem_prefixEdges_coe.mpr hrank_lt
  have hga_prev :
      IsGlobalAttractor (prefixEdges E (modifyEdgeOrder E l) (attractionNumber E l - 1))
        e_max.1.1 :=
    hn₁.erase_of_source_eq (prefixEdges E (modifyEdgeOrder E l) (attractionNumber E l - 1))
      hsub_erase
  have hattr_le : attractionNumber E (modifyEdgeOrder E l) ≤ attractionNumber E l - 1 := by
    rw [attractionNumber_def]
    exact Nat.sInf_le ⟨e_max.1.1, hga_prev⟩
  omega

end ModifyOrder

end Papers.arxiv_2503_04583
