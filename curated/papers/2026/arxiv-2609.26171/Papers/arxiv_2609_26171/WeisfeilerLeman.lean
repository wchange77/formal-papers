module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Bingham, "When Concealed Links
   Cannot Be Recovered: A Structural Identifiability Bound and Evaluation Pitfalls in Offshore
   Leak Networks", arXiv:2609.26171 (v1), https://arxiv.org/abs/2609.26171v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Classification.RocAuc
public import Mathlib.Data.Multiset.Basic
public import Papers.arxiv_2609_26171.Basic

/-!
# 1-Weisfeiler--Leman Hierarchy, MPNN Collapse, and Reachability Fraction

Formalization of the 1-Weisfeiler--Leman (1-WL) colour refinement hierarchy, its coarsening
relationship to stabilizer orbits, message-passing graph neural network (MPNN) collapse on
isolated vertices, and the separation between observed footprint degree and bounded-radius
reachability in Bingham (arXiv:2609.26171v1).

## Main declarations
- `WLColor`, `wlColor`, and `wlColorClass`: inductive $k$-round 1-WL colour spaces, node colour
  refinement on finite typed graphs, and $k$-round WL colour classes $[o]_{\mathrm{WL}}^{(k)}$.
- `wlColor_refines_prev`, `wlColor_invariant_of_typedIso`, `autOrbit_subset_wlColorClass`, and
  `indistClass_subset_wlColorClass`: monotone refinement across rounds, isomorphism invariance,
  and the hierarchy $\mathrm{Stab}(e)\cdot o \subseteq \mathrm{Aut}(G,\tau)\cdot o \subseteq
  [o]_{\mathrm{WL}}^{(k)}$ giving
  $1 / |[o]_{\mathrm{WL}}^{(k)}| \le 1 / |\mathrm{Stab}(e)\cdot o|$.
- `isolated_wlColor_eq`, `isolatedClass_subset_wlColorClass`, and `wlMatched_isolated_auc_eq_half`:
  all isolated vertices of type $t$ share one WL colour at every round, so WL-matched decoy
  evaluation on isolated owners yields exact empirical ROC-AUC $1 / 2$.
- `MPNNLayer`, `MPNNModel`, `mpnnEmbed`, `mpnn_factors_through_wlColor`, `mpnn_const_on_isolated`,
  and `mpnn_isolated_auc_eq_half`: factorization of $L$-layer MPNN embeddings through $L$-round
  1-WL colours, collapse of isolated vertices to a type-dependent vector $h_\emptyset(t)$, and
  exact empirical ROC-AUC $1 / 2$ under faithful vary-owner evaluation.
- `reachFrac`, `reachFrac_mem_Icc`, `reachFrac_mono_radius`, `reachFrac_eq_zero_of_isolated`, and
  `exists_nonzero_footprint_zero_reach`: bounded-radius target reachability fraction and a concrete
  Pandora-type witness where every target endpoint has positive footprint degree yet reachability
  is $0$ at every radius $L$.

## Source correspondence
- `main.tex`, Section 2.1 (`Preliminaries`, lines 146–155): 1-WL colour refinement and MPNN
  expressivity.
- `main.tex`, Section 4.3 (`Necessary, not sufficient`, lines 340–346) & Section 6.2
  (`Per-leak replication and a natural experiment`, lines 447–459): reachability fraction at
  radius $L$ and Pandora separation between footprint degree and reach.
- `main.tex`, Section 4.4 (`From orbits to a computable proxy`, lines 347–356) & Section 9
  (`Orbits via a proxy`, lines 733–742): WL colour classes as coarser computable surrogates for
  $\mathrm{Stab}(e)$-orbits.
- `main.tex`, Section 6.3 (`A trained GNN obeys the floor`, lines 375–380, 502–520), Section 7
  (`Trap 4`, lines 622–626), Section 6.4 (`WL-matched decoys`, lines 563–574), and Section 6.5
  (`Stronger expressivity does not lift the floor`, lines 585–599): MPNN collapse and exact
  $1/2$ ROC-AUC floor on isolated owners.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_26171

universe u u₁ u₂ v w

/-! ### 1-Weisfeiler--Leman colour refinement -/

/-- The colour space $\mathcal{C}_k(\mathcal{T})$ after $k$ rounds of 1-Weisfeiler--Leman
colour refinement, starting from initial vertex types $\mathcal{T}$ at $k = 0$ and pairing
the previous colour with the multiset of neighbour colours at each round. -/
@[expose] def WLColor (T : Type v) : ℕ → Type v
  | 0 => T
  | k + 1 => WLColor T k × Multiset (WLColor T k)

/-- The $k$-round 1-Weisfeiler--Leman colour $c^{(k)}_G(w)$ of a vertex $w$ in a finite typed
graph $G = (V, E, \tau)$, initialized at $c^{(0)}_G(w) = \tau(w)$ and updated via
$c^{(k+1)}_G(w) = \bigl(c^{(k)}_G(w), \{\!\{c^{(k)}_G(z) : z \in N_G(w)\}\!\}\bigr)$. -/
@[expose] def wlColor {V : Type u} {T : Type v} [Fintype V]
    (G : TypedGraph V T) [DecidableRel G.graph.Adj] : (k : ℕ) → V → WLColor T k
  | 0, w => G.nodeType w
  | k + 1, w => (wlColor G k w, (G.graph.neighborFinset w).val.map (wlColor G k))

@[simp]
theorem wlColor_zero {V : Type u} {T : Type v} [Fintype V] (G : TypedGraph V T)
    [DecidableRel G.graph.Adj] (w : V) :
    wlColor G 0 w = G.nodeType w :=
  rfl

@[simp]
theorem wlColor_succ {V : Type u} {T : Type v} [Fintype V] (G : TypedGraph V T)
    [DecidableRel G.graph.Adj] (k : ℕ) (w : V) :
    wlColor G (k + 1) w = (wlColor G k w, (G.graph.neighborFinset w).val.map (wlColor G k)) :=
  rfl

/-- The $k$-round 1-Weisfeiler--Leman colour class $[o]_{\mathrm{WL}}^{(k)}$ of all vertices
sharing the same $k$-round WL colour as $o$. -/
@[expose] def wlColorClass {V : Type u} {T : Type v} [Fintype V]
    (G : TypedGraph V T) [DecidableRel G.graph.Adj] (k : ℕ) (o : V) : Set V :=
  {w : V | wlColor G k w = wlColor G k o}

@[simp]
theorem mem_wlColorClass_iff {V : Type u} {T : Type v} [Fintype V] {G : TypedGraph V T}
    [DecidableRel G.graph.Adj] {k : ℕ} {o w : V} :
    w ∈ wlColorClass G k o ↔ wlColor G k w = wlColor G k o :=
  Iff.rfl

theorem self_mem_wlColorClass {V : Type u} {T : Type v} [Fintype V] (G : TypedGraph V T)
    [DecidableRel G.graph.Adj] (k : ℕ) (o : V) :
    o ∈ wlColorClass G k o :=
  rfl

/-! ### Orbit--WL hierarchy and computable upper bound -/

/-- Round $k + 1$ of 1-WL refines round $k$: equal $(k + 1)$-round colours imply equal
$k$-round colours. -/
theorem wlColor_refines_prev {V : Type u} {T : Type v} [Fintype V] {G : TypedGraph V T}
    [DecidableRel G.graph.Adj] {k : ℕ} {a b : V}
    (h : wlColor G (k + 1) a = wlColor G (k + 1) b) :
    wlColor G k a = wlColor G k b :=
  (Prod.mk.inj h).1

/-- Monotonicity of 1-WL colour agreement across rounds $k_1 \le k_2$. -/
theorem wlColor_eq_of_le {V : Type u} {T : Type v} [Fintype V] {G : TypedGraph V T}
    [DecidableRel G.graph.Adj] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {a b : V}
    (h : wlColor G k₂ a = wlColor G k₂ b) :
    wlColor G k₁ a = wlColor G k₁ b := by
  induction hk with
  | refl => exact h
  | @step m _ ih => exact ih (wlColor_refines_prev h)

/-- Equal $k$-round 1-WL colours imply equal initial vertex types. -/
theorem wlColor_nodeType_eq {V : Type u} {T : Type v} [Fintype V] {G : TypedGraph V T}
    [DecidableRel G.graph.Adj] {k : ℕ} {a b : V} (h : wlColor G k a = wlColor G k b) :
    G.nodeType a = G.nodeType b :=
  wlColor_eq_of_le (Nat.zero_le k) h

/-- Each 1-WL refinement step shrinks colour classes:
$[o]_{\mathrm{WL}}^{(k+1)} \subseteq [o]_{\mathrm{WL}}^{(k)}$. -/
theorem wlColorClass_succ_subset {V : Type u} {T : Type v} [Fintype V]
    (G : TypedGraph V T) [DecidableRel G.graph.Adj] (k : ℕ) (o : V) :
    wlColorClass G (k + 1) o ⊆ wlColorClass G k o :=
  fun _ hw ↦ wlColor_refines_prev (G := G) hw

/-- For $k_1 \le k_2$, $[o]_{\mathrm{WL}}^{(k_2)} \subseteq [o]_{\mathrm{WL}}^{(k_1)}$. -/
theorem wlColorClass_subset_of_le {V : Type u} {T : Type v} [Fintype V]
    (G : TypedGraph V T) [DecidableRel G.graph.Adj] {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) (o : V) :
    wlColorClass G k₂ o ⊆ wlColorClass G k₁ o :=
  fun _ hw ↦ wlColor_eq_of_le (G := G) hk hw

private theorem map_neighborFinset_eq_of_typedIso {V₁ : Type u₁} {V₂ : Type u₂} {T : Type v}
    [Fintype V₁] [Fintype V₂] {G₁ : TypedGraph V₁ T} {G₂ : TypedGraph V₂ T}
    [DecidableRel G₁.graph.Adj] [DecidableRel G₂.graph.Adj]
    (φ : TypedIso G₁ G₂) (w : V₁) :
    (G₁.graph.neighborFinset w).map φ.toIso.toEquiv.toEmbedding =
      G₂.graph.neighborFinset (φ w) := by
  ext y
  rw [Finset.mem_map, SimpleGraph.mem_neighborFinset]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [SimpleGraph.mem_neighborFinset] at hz
    exact φ.map_adj_iff.mpr hz
  · intro hadj
    refine ⟨φ.symm y, ?_, φ.apply_symm_apply y⟩
    rw [SimpleGraph.mem_neighborFinset, ← φ.map_adj_iff, φ.apply_symm_apply]
    exact hadj

/-- 1-WL colours are invariant under typed graph isomorphisms:
$c^{(k)}_{G_2}(\varphi(w)) = c^{(k)}_{G_1}(w)$. -/
theorem wlColor_invariant_of_typedIso {V₁ : Type u₁} {V₂ : Type u₂} {T : Type v}
    [Fintype V₁] [Fintype V₂] {G₁ : TypedGraph V₁ T} {G₂ : TypedGraph V₂ T}
    [DecidableRel G₁.graph.Adj] [DecidableRel G₂.graph.Adj]
    (φ : TypedIso G₁ G₂) (k : ℕ) (w : V₁) :
    wlColor G₂ k (φ w) = wlColor G₁ k w := by
  induction k generalizing w with
  | zero =>
    rw [wlColor_zero, wlColor_zero]
    exact φ.type_eq w
  | succ k ih =>
    rw [wlColor_succ, wlColor_succ, ih w, ← map_neighborFinset_eq_of_typedIso φ w,
      Finset.map_val, Multiset.map_map]
    congr 1
    exact Multiset.map_congr rfl fun z _ ↦ ih z

/-- Every global $\mathrm{Aut}(G, \tau)$-orbit is contained in its $k$-round 1-WL colour class. -/
theorem autOrbit_subset_wlColorClass {V : Type u} {T : Type v} [Fintype V]
    (G : TypedGraph V T) [DecidableRel G.graph.Adj] (k : ℕ) (o : V) :
    MulAction.orbit (TypedAut G) o ⊆ wlColorClass G k o := by
  rintro w ⟨φ, rfl⟩
  exact wlColor_invariant_of_typedIso φ k o

/-- Every $\mathrm{Stab}(e)$-indistinguishability class is contained in its $k$-round 1-WL
colour class: $\mathrm{Stab}(e) \cdot o \subseteq [o]_{\mathrm{WL}}^{(k)}$. -/
theorem indistClass_subset_wlColorClass {V : Type u} {T : Type v} [Fintype V]
    (G : TypedGraph V T) [DecidableRel G.graph.Adj] (e o : V) (k : ℕ) :
    indistClass G e o ⊆ wlColorClass G k o :=
  (indistClass_subset_autOrbit G e o).trans (autOrbit_subset_wlColorClass G k o)

/-- Cardinality upper bound for the computable 1-WL surrogate:
$|\mathrm{Stab}(e) \cdot o| \le |[o]_{\mathrm{WL}}^{(k)}|$. -/
theorem card_indistClass_le_card_wlColorClass {V : Type u} {T : Type v} [Fintype V]
    (G : TypedGraph V T) [DecidableRel G.graph.Adj] (e o : V) (k : ℕ)
    [Fintype (indistClass G e o)] [Fintype (wlColorClass G k o)] :
    Fintype.card (indistClass G e o) ≤ Fintype.card (wlColorClass G k o) := by
  have hsub := indistClass_subset_wlColorClass G e o k
  exact Fintype.card_le_of_injective (Set.inclusion hsub) (Set.inclusion_injective hsub)

/-- Computable 1-WL proxy lower bound on the Theorem 1(ii) top-1 recovery ceiling:
$1 / |[o]_{\mathrm{WL}}^{(k)}| \le 1 / |\mathrm{Stab}(e) \cdot o|$. -/
theorem inv_card_wlColorClass_le_inv_card_indistClass {V : Type u} {T : Type v} [Fintype V]
    (G : TypedGraph V T) [DecidableRel G.graph.Adj] (e o : V) (k : ℕ)
    [Fintype (indistClass G e o)] [Fintype (wlColorClass G k o)] :
    (1 : ℝ) / (Fintype.card (wlColorClass G k o) : ℝ) ≤
      (1 : ℝ) / (Fintype.card (indistClass G e o) : ℝ) := by
  have hpos : 0 < Fintype.card (indistClass G e o) :=
    Fintype.card_pos_iff.mpr ⟨⟨o, self_mem_indistClass G e o⟩⟩
  have hle : (Fintype.card (indistClass G e o) : ℝ) ≤
      (Fintype.card (wlColorClass G k o) : ℝ) :=
    Nat.cast_le.mpr (card_indistClass_le_card_wlColorClass G e o k)
  exact one_div_le_one_div_of_le (Nat.cast_pos.mpr hpos) hle

/-! ### Isolated vertices share a single 1-WL colour -/

/-- An isolated vertex has empty observed neighbour finset. -/
theorem neighborFinset_eq_empty_of_isIsolated {V : Type u} {T : Type v} [Fintype V]
    {G : TypedGraph V T} [DecidableRel G.graph.Adj] {w : V} (hiso : IsIsolated G w) :
    G.graph.neighborFinset w = ∅ := by
  ext z
  simp [SimpleGraph.mem_neighborFinset, hiso z]

/-- All isolated vertices of a common type $t$ receive the exact same $k$-round 1-WL colour
for every $k \in \mathbb{N}$. -/
theorem isolated_wlColor_eq {V : Type u} {T : Type v} [Fintype V] {G : TypedGraph V T}
    [DecidableRel G.graph.Adj] {t : T} {a b : V}
    (ha : a ∈ isolatedClass G t) (hb : b ∈ isolatedClass G t) (k : ℕ) :
    wlColor G k a = wlColor G k b := by
  induction k with
  | zero =>
    rw [wlColor_zero, wlColor_zero]
    exact ha.1.trans hb.1.symm
  | succ k ih =>
    simp only [wlColor_succ, ih, neighborFinset_eq_empty_of_isIsolated ha.2,
      neighborFinset_eq_empty_of_isIsolated hb.2]
    rfl

/-- Every isolated vertex of type $t$ lies in the $k$-round 1-WL colour class of any
isolated vertex $o \in I_t(G)$. -/
theorem isolatedClass_subset_wlColorClass {V : Type u} {T : Type v} [Fintype V]
    (G : TypedGraph V T) [DecidableRel G.graph.Adj] {t : T} {o : V}
    (ho : o ∈ isolatedClass G t) (k : ℕ) :
    isolatedClass G t ⊆ wlColorClass G k o :=
  fun _ hw ↦ isolated_wlColor_eq (G := G) hw ho k

/-- After at least one round ($k + 1 \ge 1$), the 1-WL colour class of any isolated vertex
$o \in I_t(G)$ coincides with $I_t(G)$. -/
theorem wlColorClass_succ_eq_isolatedClass {V : Type u} {T : Type v} [Fintype V]
    (G : TypedGraph V T) [DecidableRel G.graph.Adj] {t : T} {o : V}
    (ho : o ∈ isolatedClass G t) (k : ℕ) :
    wlColorClass G (k + 1) o = isolatedClass G t := by
  refine Set.Subset.antisymm ?_ (isolatedClass_subset_wlColorClass G ho (k + 1))
  intro w hw
  rw [mem_wlColorClass_iff, wlColor_succ, wlColor_succ,
    neighborFinset_eq_empty_of_isIsolated ho.2] at hw
  obtain ⟨hprev, hmult⟩ := Prod.mk.inj hw
  refine ⟨(wlColor_nodeType_eq hprev).trans ho.1, fun z hadj ↦ ?_⟩
  have hmem : z ∈ G.graph.neighborFinset w :=
    (SimpleGraph.mem_neighborFinset G.graph w z).mpr hadj
  have hmap : wlColor G k z ∈ (G.graph.neighborFinset w).val.map (wlColor G k) :=
    Multiset.mem_map.mpr ⟨z, hmem, rfl⟩
  rw [hmult] at hmap
  simp at hmap

private noncomputable def swapIsolatedAut {V : Type u} {T : Type v} (G : TypedGraph V T)
    {t : T} {a b : V} (ha : a ∈ isolatedClass G t) (hb : b ∈ isolatedClass G t) :
    TypedAut G where
  toIso :=
    { toEquiv := by
        classical
        exact Equiv.swap a b
      map_rel_iff' := by
        intro x y
        classical
        change G.graph.Adj (Equiv.swap a b x) (Equiv.swap a b y) ↔ G.graph.Adj x y
        by_cases hxa : x = a
        · subst hxa
          rw [Equiv.swap_apply_left]
          exact ⟨fun h ↦ False.elim (hb.2 _ h), fun h ↦ False.elim (ha.2 _ h)⟩
        · by_cases hxb : x = b
          · subst hxb
            rw [Equiv.swap_apply_right]
            exact ⟨fun h ↦ False.elim (ha.2 _ h), fun h ↦ False.elim (hb.2 _ h)⟩
          · by_cases hya : y = a
            · subst hya
              rw [Equiv.swap_apply_left]
              exact ⟨fun h ↦ False.elim (hb.2 _ h.symm), fun h ↦ False.elim (ha.2 _ h.symm)⟩
            · by_cases hyb : y = b
              · subst hyb
                rw [Equiv.swap_apply_right]
                exact ⟨fun h ↦ False.elim (ha.2 _ h.symm),
                  fun h ↦ False.elim (hb.2 _ h.symm)⟩
              · rw [Equiv.swap_apply_of_ne_of_ne hxa hxb,
                  Equiv.swap_apply_of_ne_of_ne hya hyb] }
  type_eq w := by
    classical
    change G.nodeType (Equiv.swap a b w) = G.nodeType w
    by_cases hwa : w = a
    · subst hwa
      rw [Equiv.swap_apply_left]
      exact hb.1.trans ha.1.symm
    · by_cases hwb : w = b
      · subst hwb
        rw [Equiv.swap_apply_right]
        exact ha.1.trans hb.1.symm
      · rw [Equiv.swap_apply_of_ne_of_ne hwa hwb]

/-- Any automorphism-invariant scoring rule assigns identical scores to all isolated candidate
owners of the same type $t$ relative to any distinct target entity $e$. -/
theorem autInvariant_eq_on_isolatedClass {V : Type u} {T : Type v} {G : TypedGraph V T}
    {s : V → V → ℝ} (hs : IsAutInvariant G s) {t : T} {e o d : V}
    (ho : o ∈ isolatedClass G t) (hd : d ∈ isolatedClass G t)
    (hoe : o ≠ e) (hde : d ≠ e) :
    s d e = s o e := by
  classical
  let φ := swapIsolatedAut G ho hd
  have hφo : φ o = d := Equiv.swap_apply_left o d
  have hφe : φ e = e := Equiv.swap_apply_of_ne_of_ne hoe.symm hde.symm
  have hinv : s (φ o) (φ e) = s o e := hs φ o e
  rwa [hφo, hφe] at hinv

private theorem empiricalAuc_const_eq_half {ι : Type*} [Fintype ι] [Nonempty ι]
    (c : ℝ) (pos : Unit → ℝ) (neg : ι → ℝ)
    (hpos : ∀ i, pos i = c) (hneg : ∀ j, neg j = c) :
    ProbabilityTheory.empiricalAuc pos neg = 1 / 2 := by
  rw [ProbabilityTheory.empiricalAuc_def]
  simp only [hpos, hneg, ProbabilityTheory.rocIndicator_self, Finset.sum_const,
    Finset.card_univ, Fintype.card_unique, one_smul, nsmul_eq_mul, Nat.cast_one, one_mul]
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hcard]

/-- WL-matched decoy evaluation on isolated owners yields exact empirical ROC-AUC $1 / 2$
for any automorphism-invariant scoring rule (Section 6.4). -/
theorem wlMatched_isolated_auc_eq_half {V : Type u} {T : Type v} [Fintype V]
    {G : TypedGraph V T} [DecidableRel G.graph.Adj] {s : V → V → ℝ}
    (hs : IsAutInvariant G s) {t : T} {e o : V}
    (ho : o ∈ isolatedClass G t) (hoe : o ≠ e) (k : ℕ)
    (D : Finset V) (hD_ne : D.Nonempty)
    (hD_wl : ∀ d ∈ D, d ∈ wlColorClass G (k + 1) o)
    (hD_entity : ∀ d ∈ D, d ≠ e) :
    ProbabilityTheory.empiricalAuc
        (fun _ : Unit ↦ s o e) (fun d : D ↦ s d.1 e) = 1 / 2 := by
  have : Nonempty D := hD_ne.to_subtype
  refine empiricalAuc_const_eq_half (s o e) _ _ (fun _ ↦ rfl) (fun d ↦ ?_)
  have hd_iso : d.1 ∈ isolatedClass G t := by
    rw [← wlColorClass_succ_eq_isolatedClass G ho k]
    exact hD_wl d.1 d.2
  exact autInvariant_eq_on_isolatedClass hs ho hd_iso hoe (hD_entity d.1 d.2)

/-! ### Message-passing GNN (`MPNN`) collapse on isolated nodes -/

/-- One message-passing layer aggregating a vertex's current representation $h_v^{(k)}$ with the
multiset $\{\!\{h_z^{(k)} : z \in N_G(v)\}\!\}$ of neighbour representations. -/
structure MPNNLayer (H : Type w) where
  /-- Permutation-invariant neighbour-multiset update. -/
  update : H → Multiset H → H

/-- An $L$-layer message-passing graph neural network (MPNN) encoder initialized from vertex
types via $\mathrm{init} : \mathcal{T} \to \mathcal{H}$ and updated across $L$ layers. -/
structure MPNNModel (T : Type v) (H : Type w) (L : ℕ) where
  /-- Initial node feature map determined by vertex type $\tau(v)$. -/
  init : T → H
  /-- Sequence of $L$ message-passing layers. -/
  layers : Fin L → MPNNLayer H

/-- Intermediate node representation $h_w^{(k)}$ after $k \le L$ message-passing layers. -/
@[expose] def mpnnLayerEmbed {V : Type u} {T : Type v} {H : Type w}
    [Fintype V] (G : TypedGraph V T) [DecidableRel G.graph.Adj] {L : ℕ}
    (model : MPNNModel T H L) : (k : ℕ) → k ≤ L → V → H
  | 0, _, w => model.init (G.nodeType w)
  | k + 1, hk, w =>
      (model.layers ⟨k, Nat.lt_of_succ_le hk⟩).update
        (mpnnLayerEmbed G model k (Nat.le_of_succ_le hk) w)
        ((G.graph.neighborFinset w).val.map (mpnnLayerEmbed G model k (Nat.le_of_succ_le hk)))

/-- Final $L$-layer MPNN node embedding $h_w^{(L)}$. -/
@[expose] def mpnnEmbed {V : Type u} {T : Type v} {H : Type w}
    [Fintype V] (G : TypedGraph V T) [DecidableRel G.graph.Adj] {L : ℕ}
    (model : MPNNModel T H L) (w : V) : H :=
  mpnnLayerEmbed G model L (le_refl L) w

/-- Augmenting a finite typed graph's vertex types with observed footprint degrees
$w \mapsto (\tau(w), d_{\mathrm{obs}}(w))$, capturing degree-initialized MPNN features. -/
@[expose] def TypedGraph.withDegreeType {V : Type u} {T : Type v}
    [Fintype V] (G : TypedGraph V T) [DecidableRel G.graph.Adj] : TypedGraph V (T × ℕ) where
  graph := G.graph
  nodeType w := (G.nodeType w, footprintDeg G w)

@[simp]
theorem TypedGraph.withDegreeType_graph {V : Type u} {T : Type v} [Fintype V]
    (G : TypedGraph V T) [DecidableRel G.graph.Adj] :
    G.withDegreeType.graph = G.graph :=
  rfl

/-- Decidable adjacency instance for `TypedGraph.withDegreeType`. -/
scoped instance instDecidableRelWithDegreeType {V : Type u} {T : Type v} [Fintype V]
    (G : TypedGraph V T) [DecidableRel G.graph.Adj] :
    DecidableRel G.withDegreeType.graph.Adj :=
  inferInstanceAs (DecidableRel G.graph.Adj)

private theorem mpnnLayerEmbed_factors_through_wlColor {V : Type u} {T : Type v} {H : Type w}
    [Fintype V] (G : TypedGraph V T) [DecidableRel G.graph.Adj] {L : ℕ}
    (model : MPNNModel T H L) (k : ℕ) (hk : k ≤ L) :
    ∃ g : WLColor T k → H, ∀ w : V, mpnnLayerEmbed G model k hk w = g (wlColor G k w) := by
  induction k with
  | zero =>
    exact ⟨model.init, fun _ ↦ rfl⟩
  | succ k ih =>
    obtain ⟨g₀, hg₀⟩ := ih (Nat.le_of_succ_le hk)
    refine ⟨fun c ↦ (model.layers ⟨k, Nat.lt_of_succ_le hk⟩).update (g₀ c.1) (c.2.map g₀),
      fun w ↦ ?_⟩
    simp only [mpnnLayerEmbed, wlColor_succ, hg₀ w, Multiset.map_map, Function.comp_def]
    congr 1
    exact Multiset.map_congr rfl fun z _ ↦ hg₀ z

/-- Every $L$-layer MPNN node embedding factors through the $L$-round 1-Weisfeiler--Leman
colour: $h_w^{(L)} = g\bigl(c^{(L)}_G(w)\bigr)$ for a map $g : \mathcal{C}_L(\mathcal{T}) \to
\mathcal{H}$ independent of $w$. -/
theorem mpnn_factors_through_wlColor {V : Type u} {T : Type v} {H : Type w} [Fintype V]
    (G : TypedGraph V T) [DecidableRel G.graph.Adj] {L : ℕ}
    (model : MPNNModel T H L) :
    ∃ g : WLColor T L → H, ∀ w : V, mpnnEmbed G model w = g (wlColor G L w) :=
  mpnnLayerEmbed_factors_through_wlColor G model L (le_refl L)

/-- Canonical isolated-node embedding $h_\emptyset(t)$ computed by an $L$-layer MPNN on an
isolated vertex of type $t$. -/
@[expose] def mpnnIsolatedEmbed {T : Type v} {H : Type w} {L : ℕ}
    (model : MPNNModel T H L) (t : T) : H :=
  mpnnEmbed (V := Unit) ⟨⊥, fun _ ↦ t⟩ model ()

/-- Every isolated vertex $w \in I_t(G)$ collapses to the single type-dependent embedding
$h_\emptyset(t)$. -/
theorem mpnnEmbed_eq_mpnnIsolatedEmbed {V : Type u} {T : Type v} {H : Type w} [Fintype V]
    {G : TypedGraph V T} [DecidableRel G.graph.Adj] {L : ℕ}
    (model : MPNNModel T H L) {t : T} {w : V} (hw : w ∈ isolatedClass G t) :
    mpnnEmbed G model w = mpnnIsolatedEmbed model t := by
  let G₀ : TypedGraph Unit T := ⟨⊥, fun _ ↦ t⟩
  have hlayer : ∀ k : ℕ, ∀ hk : k ≤ L,
      mpnnLayerEmbed G model k hk w = mpnnLayerEmbed G₀ model k hk () := by
    intro k hk
    induction k with
    | zero =>
      simp only [mpnnLayerEmbed]
      exact congrArg model.init hw.1
    | succ k ih =>
      simp only [mpnnLayerEmbed, ih (Nat.le_of_succ_le hk),
        neighborFinset_eq_empty_of_isIsolated hw.2]
      rfl
  exact hlayer L (le_refl L)

/-- All isolated vertices of a common type $t$ collapse to the exact same $L$-layer MPNN
embedding: $h_a^{(L)} = h_b^{(L)}$ for all $a, b \in I_t(G)$. -/
theorem mpnn_const_on_isolated {V : Type u} {T : Type v} {H : Type w} [Fintype V]
    {G : TypedGraph V T} [DecidableRel G.graph.Adj] {L : ℕ}
    (model : MPNNModel T H L) {t : T} {a b : V}
    (ha : a ∈ isolatedClass G t) (hb : b ∈ isolatedClass G t) :
    mpnnEmbed G model a = mpnnEmbed G model b := by
  obtain ⟨g, hg⟩ := mpnn_factors_through_wlColor G model
  rw [hg a, hg b, isolated_wlColor_eq ha hb L]

/-- Any GNN link predictor $s(u, v) = \mathrm{decoder}(h_u^{(L)}, h_v^{(L)})$ achieves exact
empirical ROC-AUC $1 / 2$ under faithful vary-owner evaluation against isolated decoys in
$I_t(G) \setminus \{e\}$ (Sections 6.3 and 7). -/
theorem mpnn_isolated_auc_eq_half {V : Type u} {T : Type v} {H : Type w} [Fintype V]
    {G : TypedGraph V T} [DecidableRel G.graph.Adj] {L : ℕ}
    (model : MPNNModel T H L) (decoder : H → H → ℝ) {t : T} {e o : V}
    (ho : o ∈ isolatedClass G t)
    (D : Finset V) (hD_ne : D.Nonempty)
    (hD_sub : ∀ d ∈ D, d ∈ isolatedClass G t \ {e}) :
    ProbabilityTheory.empiricalAuc
        (fun _ : Unit ↦ decoder (mpnnEmbed G model o) (mpnnEmbed G model e))
        (fun d : D ↦ decoder (mpnnEmbed G model d.1) (mpnnEmbed G model e)) = 1 / 2 := by
  have : Nonempty D := hD_ne.to_subtype
  refine empiricalAuc_const_eq_half
    (decoder (mpnnEmbed G model o) (mpnnEmbed G model e)) _ _ (fun _ ↦ rfl) (fun d ↦ ?_)
  rw [mpnn_const_on_isolated model (hD_sub d.1 d.2).1 ho]

/-- Every isolated vertex of type $t$ has footprint degree $0$, hence belongs to the isolated
class of type $(t, 0)$ in `G.withDegreeType`. -/
theorem mem_isolatedClass_withDegreeType {V : Type u} {T : Type v} [Fintype V]
    {G : TypedGraph V T} [DecidableRel G.graph.Adj] {t : T} {w : V}
    (hw : w ∈ isolatedClass G t) :
    w ∈ isolatedClass G.withDegreeType (t, 0) :=
  ⟨Prod.ext hw.1 ((footprintDeg_eq_zero_iff_isIsolated G w).mpr hw.2), hw.2⟩

/-- Degree-augmented $L$-layer MPNNs initialized from $(\tau(w), d_{\mathrm{obs}}(w))$ also
collapse to a single embedding on all isolated vertices of type $t$. -/
theorem mpnnWithDegree_const_on_isolated {V : Type u} {T : Type v} {H : Type w} [Fintype V]
    {G : TypedGraph V T} [DecidableRel G.graph.Adj] {L : ℕ}
    (model : MPNNModel (T × ℕ) H L) {t : T} {a b : V}
    (ha : a ∈ isolatedClass G t) (hb : b ∈ isolatedClass G t) :
    mpnnEmbed G.withDegreeType model a = mpnnEmbed G.withDegreeType model b :=
  mpnn_const_on_isolated model
    (mem_isolatedClass_withDegreeType ha) (mem_isolatedClass_withDegreeType hb)

/-- Any degree-initialized GNN link predictor achieves exact empirical ROC-AUC $1 / 2$ under
faithful vary-owner evaluation against isolated decoys in $I_t(G) \setminus \{e\}$. -/
theorem mpnnWithDegree_isolated_auc_eq_half {V : Type u} {T : Type v} {H : Type w} [Fintype V]
    {G : TypedGraph V T} [DecidableRel G.graph.Adj] {L : ℕ}
    (model : MPNNModel (T × ℕ) H L) (decoder : H → H → ℝ) {t : T} {e o : V}
    (ho : o ∈ isolatedClass G t)
    (D : Finset V) (hD_ne : D.Nonempty)
    (hD_sub : ∀ d ∈ D, d ∈ isolatedClass G t \ {e}) :
    ProbabilityTheory.empiricalAuc
        (fun _ : Unit ↦
          decoder (mpnnEmbed G.withDegreeType model o) (mpnnEmbed G.withDegreeType model e))
        (fun d : D ↦
          decoder (mpnnEmbed G.withDegreeType model d.1) (mpnnEmbed G.withDegreeType model e)) =
      1 / 2 :=
  mpnn_isolated_auc_eq_half model decoder (mem_isolatedClass_withDegreeType ho) D hD_ne
    (fun d hd ↦ ⟨mem_isolatedClass_withDegreeType (hD_sub d hd).1, (hD_sub d hd).2⟩)

/-! ### Bounded-radius reachability fraction and Pandora separation -/

/-- The reachability fraction at radius $L$: the share of concealed target pairs $(o, e) \in R$
joined by an observed walk of length at most $L$ (Section 6.2). -/
@[expose] noncomputable def reachFrac {V : Type u} {T : Type v}
    (G : TypedGraph V T) (R : Finset (V × V)) (L : ℕ) : ℝ :=
  ((@Finset.filter (V × V) (fun p ↦ ReachableWithin G L p.1 p.2)
    (Classical.decPred _) R).card : ℝ) / (R.card : ℝ)

theorem reachFrac_def {V : Type u} {T : Type v} (G : TypedGraph V T)
    (R : Finset (V × V)) (L : ℕ) :
    reachFrac G R L =
      ((@Finset.filter (V × V) (fun p ↦ ReachableWithin G L p.1 p.2)
        (Classical.decPred _) R).card : ℝ) / (R.card : ℝ) :=
  rfl

/-- The reachability fraction always lies in $[0, 1]$. -/
theorem reachFrac_mem_Icc {V : Type u} {T : Type v} (G : TypedGraph V T)
    (R : Finset (V × V)) (L : ℕ) :
    reachFrac G R L ∈ Set.Icc (0 : ℝ) 1 := by
  classical
  rw [reachFrac_def]
  refine ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), ?_⟩
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (Finset.card_filter_le _ _)) (Nat.cast_nonneg _)

/-- Increasing the walk radius $L_1 \le L_2$ monotonically increases the reachability fraction. -/
theorem reachFrac_mono_radius {V : Type u} {T : Type v} (G : TypedGraph V T)
    (R : Finset (V × V)) {L₁ L₂ : ℕ} (hL : L₁ ≤ L₂) :
    reachFrac G R L₁ ≤ reachFrac G R L₂ := by
  classical
  rw [reachFrac_def, reachFrac_def]
  refine div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card ?_))
    (Nat.cast_nonneg _)
  intro p hp
  rw [Finset.mem_filter] at hp ⊢
  exact ⟨hp.1, reachableWithin_mono hL hp.2⟩

/-- When every target pair $(o, e) \in R$ has an isolated owner $o \neq e$, the reachability
fraction is $0$ at every radius $L$. -/
theorem reachFrac_eq_zero_of_isolated {V : Type u} {T : Type v} (G : TypedGraph V T)
    (R : Finset (V × V)) (L : ℕ)
    (hiso : ∀ p ∈ R, IsIsolated G p.1 ∧ p.1 ≠ p.2) :
    reachFrac G R L = 0 := by
  classical
  rw [reachFrac_def]
  have hempty : R.filter (fun p ↦ ReachableWithin G L p.1 p.2) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro p hp
    exact not_reachableWithin_of_isIsolated (hiso p hp).1 (hiso p hp).2
  simp [hempty]

private def pandoraGraph : TypedGraph (Fin 4) (Fin 3) where
  graph :=
    { Adj := fun a b ↦ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)
      symm := ⟨by
        intro a b h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
      loopless := ⟨by
        intro a h
        rcases h with ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ | ⟨rfl, h1⟩ <;> simp at h1⟩ }
  nodeType
    | 0 => 0
    | 1 => 1
    | 2 => 1
    | 3 => 2

private instance : DecidableRel pandoraGraph.graph.Adj := fun a b ↦
  inferInstanceAs (Decidable ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨
    (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2)))

private theorem pandoraGraph_not_reachable : ¬ pandoraGraph.graph.Reachable 0 2 := by
  rintro ⟨p⟩
  have hlt : ∀ {a b : Fin 4}, pandoraGraph.graph.Walk a b → a.val < 2 → b.val < 2 := by
    intro a b w
    induction w with
    | nil => exact id
    | @cons x y z hadj _ ih =>
      intro hx
      have hy : y.val < 2 := by
        rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp at hx ⊢
      exact ih hy
  have h02 := hlt p (by decide)
  simp at h02

/-- Concrete Pandora-type separation witness (Sections 4.3 and 6.2): there exists a finite typed
graph and a nonempty target edge set $R$ in which every target owner and entity has positive
observed footprint degree $d_{\mathrm{obs}} \ge 1$, yet the observed neighbourhood scaffolding of
owner and entity never meets, so $\mathrm{reachFrac}(G, R, L) = 0$ for every radius $L \in
\mathbb{N}$. -/
theorem exists_nonzero_footprint_zero_reach :
    ∃ (G : TypedGraph (Fin 4) (Fin 3)) (_ : DecidableRel G.graph.Adj)
      (R : Finset (Fin 4 × Fin 4)),
      R.Nonempty ∧
      (∀ p ∈ R, 1 ≤ footprintDeg G p.1 ∧ 1 ≤ footprintDeg G p.2) ∧
      ∀ L : ℕ, reachFrac G R L = 0 := by
  classical
  refine ⟨pandoraGraph, inferInstance, {(0, 2)}, Finset.singleton_nonempty _, ?_, ?_⟩
  · intro p hp
    rw [Finset.mem_singleton] at hp
    subst hp
    refine ⟨?_, ?_⟩
    · rw [footprintDeg_def]
      exact Finset.card_pos.mpr
        ⟨1, (SimpleGraph.mem_neighborFinset pandoraGraph.graph 0 1).mpr (by simp [pandoraGraph])⟩
    · rw [footprintDeg_def]
      exact Finset.card_pos.mpr
        ⟨3, (SimpleGraph.mem_neighborFinset pandoraGraph.graph 2 3).mpr (by simp [pandoraGraph])⟩
  · intro L
    rw [reachFrac_def]
    have hempty : ({(0, 2)} : Finset (Fin 4 × Fin 4)).filter
        (fun p ↦ ReachableWithin pandoraGraph L p.1 p.2) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro p hp
      rw [Finset.mem_singleton] at hp
      subst hp
      exact fun h ↦ pandoraGraph_not_reachable (reachableWithin_reachable h)
    simp [hempty]

end Papers.arxiv_2609_26171
