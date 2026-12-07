module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pachara Sawettamalya, Huacheng Yu, "A
   (Very) Nearly Optimal Sketch for $k$-Edge Connectivity Certificates", arXiv:2510.16336,
   https://arxiv.org/abs/2510.16336. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Streaming.Basic
public import CslibFrontier.Foundations.Combinatorics.WeightedCut
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.EdgeConnectivity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith

/-!
# Core Definitions for $k$-Edge Connectivity Certificate Sketching

Core mathematical definitions and graph-cut bridges for `arXiv:2510.16336`
("A (Very) Nearly Optimal Sketch for $k$-Edge Connectivity Certificates" by Pachara Sawettamalya
and Huacheng Yu):

* `OrderedPair`: ordered vertex pairs `(a, b)` with `a < b` indexing the `C(n, 2)` potential
  undirected edges on `Fin n`.
* `cutEdges` and `adjWeight`: cut edges crossing `(S, Sᶜ)` and the 0-1 adjacency weight matrix,
  bridging Mathlib's `SimpleGraph.IsEdgeConnected` to `Cslib.WeightedCut.cutWeight` and
  `Cslib.WeightedCut.minCut`.
* `ConnectivityCertificate` and `IsConnectivityCertificate` (Definition 1.1, `main.tex:136-142`):
  positive certificates (a `k`-edge-connected spanning subgraph `H ≤ G`) and negative certificates
  (a non-trivial cut `S` of size `< k` together with its exact crossing edge set `E(S, Sᶜ)`).
* `GraphStreamUpdate`, `IsValidGraphStream`, `streamGraph`, and `DynamicConnectivityProblem`
  (Problem 1.2, `main.tex:147-149`): single-pass dynamic graph streams over edge insertions and
  deletions.
* `vertexIncidence` (`main.tex:293-301`): signed vertex-edge incidence vectors `x_v ∈ ℤ^{C(n, 2)}`
  whose subset sum `∑ v ∈ S, x_v` has support equal to `cutEdges G S` and entries in `{-1, 0, 1}`.
* `VectorUpdate`, `applyVectorUpdates`, `vectorSupport`, and `IsSupportFindAnswer`
  (Definition 2.1, `main.tex:204-208`): the `SupportFind(k, n, m, δ)` dynamic streaming problem.
* `DistributedSketchingProtocol` (Corollary 1.4, `main.tex:165-170`): simultaneous-message
  distributed sketching where each player holds one vertex and its incident edges.
-/

public section

namespace Papers.arxiv_2510_16336

open Cslib.WeightedCut

/-! ### Ordered vertex pairs -/

/-- An ordered pair of vertices `(fst, snd)` in `Fin n` with `fst < snd`, canonically representing
an undirected potential edge on `n` vertices (`main.tex:293`). -/
@[ext]
structure OrderedPair (n : ℕ) where
  /-- The smaller endpoint of the pair. -/
  fst : Fin n
  /-- The larger endpoint of the pair. -/
  snd : Fin n
  /-- Strict ordering `fst < snd`. -/
  lt : fst < snd
  deriving DecidableEq

/-- Equivalence between `OrderedPair n` and the subtype `{ p : Fin n × Fin n // p.1 < p.2 }`. -/
def orderedPairEquivSubtype (n : ℕ) :
    OrderedPair n ≃ { p : Fin n × Fin n // p.1 < p.2 } where
  toFun e := ⟨(e.fst, e.snd), e.lt⟩
  invFun p := ⟨p.1.1, p.1.2, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintypeOrderedPair (n : ℕ) : Fintype (OrderedPair n) :=
  Fintype.ofEquiv _ (orderedPairEquivSubtype n).symm

/-- Construct an ordered pair from two distinct vertices `u ≠ v`. -/
def OrderedPair.ofNe {n : ℕ} {u v : Fin n} (h : u ≠ v) : OrderedPair n :=
  if hlt : u < v then ⟨u, v, hlt⟩ else ⟨v, u, lt_of_le_of_ne (not_lt.mp hlt) h.symm⟩

/-- The unordered pair `s(e.fst, e.snd)` associated to an ordered pair `e`. -/
def OrderedPair.toSym2 {n : ℕ} (e : OrderedPair n) : Sym2 (Fin n) :=
  s(e.fst, e.snd)

/-- `OrderedPair.toSym2` is injective. -/
theorem OrderedPair.toSym2_injective (n : ℕ) :
    Function.Injective (OrderedPair.toSym2 (n := n)) := by
  intro e₁ e₂ h
  rw [toSym2, toSym2, Sym2.eq_iff] at h
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact OrderedPair.ext h1 h2
  · have := e₁.lt
    have := e₂.lt
    rw [h1, h2] at *
    exact False.elim (lt_asymm ‹_› ‹_›)

/-- `OrderedPair.ofNe` maps `u ≠ v` to the same unordered pair `s(u, v)`. -/
theorem OrderedPair.toSym2_ofNe {n : ℕ} {u v : Fin n} (h : u ≠ v) :
    (OrderedPair.ofNe h).toSym2 = s(u, v) := by
  unfold OrderedPair.ofNe OrderedPair.toSym2
  split_ifs
  · rfl
  · exact Sym2.eq_swap

/-- There are `n.choose 2` ordered pairs on `Fin n`. -/
theorem card_orderedPair (n : ℕ) : Fintype.card (OrderedPair n) = n.choose 2 := by
  classical
  rw [Fintype.card_congr (orderedPairEquivSubtype n), Fintype.card_subtype]
  have hbij :
      (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card =
        (Finset.powersetCard 2 (Finset.univ : Finset (Fin n))).card := by
    refine Finset.card_bij
      (fun p _ ↦ ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair hlt.ne⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      have hlt₁ : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
      have hlt₂ : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
      have hmem1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
      have hmem2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hmem1 hmem2
      rcases hmem1 with h1 | h1 <;> rcases hmem2 with h2 | h2
      · exact False.elim (hlt₁.ne (h1.trans h2.symm))
      · exact Prod.ext h1 h2
      · have : p₂.2 < p₂.1 := h1 ▸ h2 ▸ hlt₁
        exact False.elim (lt_asymm hlt₂ this)
      · exact False.elim (hlt₁.ne (h1.trans h2.symm))
    · intro s hs
      obtain ⟨_, hcard⟩ := Finset.mem_powersetCard.mp hs
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
      · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm b a⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Canonical equivalence `OrderedPair n ≃ Fin (n.choose 2)`. -/
noncomputable def orderedPairEquivFin (n : ℕ) : OrderedPair n ≃ Fin (n.choose 2) :=
  (Fintype.equivFin (OrderedPair n)).trans (finCongr (card_orderedPair n))

/-! ### Graph cuts, 0-1 adjacency weights, and edge-connectivity characterization -/

/-- The 0-1 adjacency weight matrix of a `SimpleGraph` on `Fin n`. -/
def adjWeight {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Fin n → Fin n → ℕ :=
  fun u v ↦ if G.Adj u v then 1 else 0

/-- `adjWeight G` is a `Cslib.WeightedCut.IsMultigraph`. -/
theorem isMultigraph_adjWeight {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    IsMultigraph (adjWeight G) := by
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · simp [adjWeight, G.adj_comm]
  · simp [adjWeight]

/-- The finite set of ordered pairs corresponding to edges of `G` crossing the cut `(S, Sᶜ)`. -/
noncomputable def cutEdges {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    Finset (OrderedPair n) := by
  classical
  exact Finset.univ.filter fun e ↦ G.Adj e.fst e.snd ∧ (e.fst ∈ S ↔ e.snd ∉ S)

/-- Membership criterion for `cutEdges G S`. -/
theorem mem_cutEdges {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (e : OrderedPair n) :
    e ∈ cutEdges G S ↔ G.Adj e.fst e.snd ∧ (e.fst ∈ S ↔ e.snd ∉ S) := by
  classical
  simp [cutEdges]

/-- `cutEdges` is monotone in the graph `G`. -/
theorem cutEdges_mono {n : ℕ} {G H : SimpleGraph (Fin n)} (hGH : G ≤ H)
    (S : Finset (Fin n)) :
    cutEdges G S ⊆ cutEdges H S := by
  intro e he
  rw [mem_cutEdges] at he ⊢
  exact ⟨hGH he.1, he.2⟩

/-- `cutEdges` is invariant under taking the complement cut. -/
theorem cutEdges_compl {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    cutEdges G (Finset.univ \ S) = cutEdges G S := by
  ext e
  simp only [mem_cutEdges, Finset.mem_sdiff, Finset.mem_univ, true_and]
  tauto

/-- The cardinality of `cutEdges G S` equals `Cslib.WeightedCut.cutWeight (adjWeight G) S`. -/
theorem card_cutEdges_eq_cutWeight {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (S : Finset (Fin n)) :
    (cutEdges G S).card = cutWeight (adjWeight G) S := by
  classical
  have hcw :
      cutWeight (adjWeight G) S =
        ((S ×ˢ (Finset.univ \ S)).filter fun p : Fin n × Fin n ↦ G.Adj p.1 p.2).card := by
    rw [cutWeight, Finset.card_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun v _ ↦ ?_
    simp [adjWeight]
  rw [hcw]
  refine Finset.card_bij
    (fun e _ ↦ if e.fst ∈ S then (e.fst, e.snd) else (e.snd, e.fst)) ?_ ?_ ?_
  · intro e he
    rw [mem_cutEdges] at he
    split_ifs with h1
    · have h2 : e.snd ∉ S := he.2.mp h1
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨h1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h2⟩⟩, he.1⟩
    · have h2 : e.snd ∈ S := not_not.mp fun hns ↦ h1 (he.2.mpr hns)
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_product.mpr ⟨h2, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, h1⟩⟩, he.1.symm⟩
  · intro e₁ he₁ e₂ he₂ heq
    rw [mem_cutEdges] at he₁ he₂
    split_ifs at heq with h1 h2 h2
    · exact OrderedPair.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)
    · have ha : e₁.fst = e₂.snd := congrArg Prod.fst heq
      have hb : e₁.snd = e₂.fst := congrArg Prod.snd heq
      exact False.elim (lt_asymm e₁.lt (ha ▸ hb ▸ e₂.lt))
    · have ha : e₁.snd = e₂.fst := congrArg Prod.fst heq
      have hb : e₁.fst = e₂.snd := congrArg Prod.snd heq
      exact False.elim (lt_asymm e₁.lt (ha ▸ hb ▸ e₂.lt))
    · exact OrderedPair.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
  · intro p hp
    obtain ⟨hprod, hadj⟩ := Finset.mem_filter.mp hp
    obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hprod
    have hp2' : p.2 ∉ S := (Finset.mem_sdiff.mp hp2).2
    have hne : p.1 ≠ p.2 := fun h ↦ hp2' (h ▸ hp1)
    refine ⟨OrderedPair.ofNe hne, ?_, ?_⟩
    · rw [mem_cutEdges]
      unfold OrderedPair.ofNe
      split_ifs with hlt
      · exact ⟨hadj, ⟨fun _ ↦ hp2', fun _ ↦ hp1⟩⟩
      · exact ⟨hadj.symm, ⟨fun h ↦ False.elim (hp2' h), fun h ↦ False.elim (h hp1)⟩⟩
    · unfold OrderedPair.ofNe
      split_ifs with hlt
      · simp
      · simp

/-- Build a `SimpleGraph (Fin n)` from a finite set of `OrderedPair n`. -/
def graphOfPairs {n : ℕ} (E : Finset (OrderedPair n)) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : u ≠ v, OrderedPair.ofNe h ∈ E
  symm := ⟨by
    intro u v ⟨h, he⟩
    refine ⟨h.symm, ?_⟩
    have heq : OrderedPair.ofNe h.symm = OrderedPair.ofNe h := by
      apply OrderedPair.toSym2_injective
      rw [OrderedPair.toSym2_ofNe, OrderedPair.toSym2_ofNe, Sym2.eq_swap]
    rwa [heq]⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Adjacency characterization for `graphOfPairs`. -/
theorem graphOfPairs_adj_iff {n : ℕ} (E : Finset (OrderedPair n)) (e : OrderedPair n) :
    (graphOfPairs E).Adj e.fst e.snd ↔ e ∈ E := by
  constructor
  · rintro ⟨h, he⟩
    have : OrderedPair.ofNe h = e := by
      apply OrderedPair.toSym2_injective
      rw [OrderedPair.toSym2_ofNe]
      rfl
    rwa [← this]
  · intro he
    refine ⟨e.lt.ne, ?_⟩
    have : OrderedPair.ofNe e.lt.ne = e := by
      apply OrderedPair.toSym2_injective
      rw [OrderedPair.toSym2_ofNe]
      rfl
    rwa [this]

/-- `graphOfPairs E ≤ G` whenever every pair in `E` is an edge of `G`. -/
theorem graphOfPairs_le_iff {n : ℕ} (E : Finset (OrderedPair n)) (G : SimpleGraph (Fin n)) :
    graphOfPairs E ≤ G ↔ ∀ e ∈ E, G.Adj e.fst e.snd := by
  constructor
  · intro hle e he
    exact hle ((graphOfPairs_adj_iff E e).mpr he)
  · intro h u v ⟨hne, he⟩
    have := h _ he
    unfold OrderedPair.ofNe at this
    split_ifs at this
    · exact this
    · exact this.symm

/-- Crossing edges of `G` match Mathlib's `SimpleGraph.IsEdgeConnected`: a graph on `Fin n` is
`k`-edge-connected iff every non-trivial cut has at least `k` crossing edges. -/
theorem isEdgeConnected_iff_forall_cutEdges {n k : ℕ} (G : SimpleGraph (Fin n)) :
    G.IsEdgeConnected k ↔
      ∀ S : Finset (Fin n), IsNonTrivialCut S → k ≤ (cutEdges G S).card := by
  classical
  rw [SimpleGraph.isEdgeConnected_iff]
  constructor
  · intro hconn S ⟨⟨u, hu⟩, hnu⟩
    obtain ⟨v, hv⟩ : ∃ v : Fin n, v ∉ S := by
      by_contra hall
      push Not at hall
      exact hnu (Finset.eq_univ_of_forall hall)
    by_contra hlt
    push Not at hlt
    let s : Set (Sym2 (Fin n)) := (cutEdges G S).image OrderedPair.toSym2
    have hs_card : s.encard < (k : ℕ∞) := by
      rw [show s = (((cutEdges G S).image OrderedPair.toSym2 : Finset (Sym2 (Fin n))) :
        Set (Sym2 (Fin n))) by simp [s]]
      rw [Set.encard_coe_eq_coe_finsetCard]
      calc ((((cutEdges G S).image OrderedPair.toSym2).card : ℕ) : ℕ∞)
          ≤ ((cutEdges G S).card : ℕ∞) := by
            exact_mod_cast Finset.card_image_le
        _ < (k : ℕ∞) := by exact_mod_cast hlt
    have hreach : (G.deleteEdges s).Reachable u v := hconn hs_card u v
    obtain ⟨w⟩ := hreach
    have hcross : ∀ {a b : Fin n} (p : (G.deleteEdges s).Walk a b),
        a ∈ S → b ∉ S → False := by
      intro a b p ha hb
      induction p with
      | nil => exact hb ha
      | @cons x y z hxy tail ih =>
        by_cases hy : y ∈ S
        · exact ih hy hb
        · have hne : x ≠ y := hxy.1.ne
          have he_mem : OrderedPair.ofNe hne ∈ cutEdges G S := by
            rw [mem_cutEdges]
            unfold OrderedPair.ofNe
            split_ifs
            · exact ⟨hxy.1, ⟨fun _ ↦ hy, fun _ ↦ ha⟩⟩
            · exact ⟨hxy.1.symm, ⟨fun h ↦ False.elim (hy h), fun h ↦ False.elim (h ha)⟩⟩
          have hs_mem : s(x, y) ∈ s := by
            simp only [s, Finset.coe_image, Set.mem_image, Finset.mem_coe]
            exact ⟨OrderedPair.ofNe hne, he_mem, OrderedPair.toSym2_ofNe hne⟩
          exact hxy.2 ⟨hs_mem, hne⟩
    exact hcross w hu hv
  · intro hcut s hs_card u v
    by_contra hnr
    let S : Finset (Fin n) := Finset.univ.filter fun w ↦ (G.deleteEdges s).Reachable u w
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl u⟩
    have hvS : v ∉ S := fun hv ↦ hnr (Finset.mem_filter.mp hv).2
    have hnt : IsNonTrivialCut S :=
      ⟨⟨u, huS⟩, fun h ↦ hvS (h ▸ Finset.mem_univ v)⟩
    have hk_le : k ≤ (cutEdges G S).card := hcut S hnt
    have hsub : (((cutEdges G S).image OrderedPair.toSym2 : Finset (Sym2 (Fin n))) :
        Set (Sym2 (Fin n))) ⊆ s := by
      intro x hx
      simp only [Finset.mem_coe, Finset.mem_image] at hx
      obtain ⟨e, he, rfl⟩ := hx
      rw [mem_cutEdges] at he
      by_contra hns
      have hadj : (G.deleteEdges s).Adj e.fst e.snd := ⟨he.1, fun h ↦ hns h.1⟩
      by_cases h1 : e.fst ∈ S
      · have h2 : e.snd ∉ S := he.2.mp h1
        have hreach1 : (G.deleteEdges s).Reachable u e.fst := (Finset.mem_filter.mp h1).2
        have hreach2 : (G.deleteEdges s).Reachable u e.snd :=
          hreach1.trans (SimpleGraph.Adj.reachable hadj)
        exact h2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach2⟩)
      · have h2 : e.snd ∈ S := not_not.mp fun hns2 ↦ h1 (he.2.mpr hns2)
        have hreach2 : (G.deleteEdges s).Reachable u e.snd := (Finset.mem_filter.mp h2).2
        have hreach1 : (G.deleteEdges s).Reachable u e.fst :=
          hreach2.trans (SimpleGraph.Adj.reachable hadj.symm)
        exact h1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hreach1⟩)
    have hcard_img : ((cutEdges G S).image OrderedPair.toSym2).card = (cutEdges G S).card :=
      Finset.card_image_of_injective _ (OrderedPair.toSym2_injective n)
    have hle_encard : ((cutEdges G S).card : ℕ∞) ≤ s.encard := by
      rw [← hcard_img, ← Set.encard_coe_eq_coe_finsetCard]
      exact Set.encard_le_encard hsub
    exact not_lt_of_ge ((Nat.cast_le.mpr hk_le).trans hle_encard) hs_card

/-- On `n ≥ 2` vertices, `G.IsEdgeConnected k` holds iff
`k ≤ Cslib.WeightedCut.minCut (adjWeight G)`. -/
theorem isEdgeConnected_iff_le_minCut {n k : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    G.IsEdgeConnected k ↔ k ≤ minCut (adjWeight G) := by
  rw [isEdgeConnected_iff_forall_cutEdges, le_minCut_iff (by simpa using hn)]
  refine ⟨fun h C hC ↦ ?_, fun h C hC ↦ ?_⟩
  · rw [← card_cutEdges_eq_cutWeight]; exact h C hC
  · rw [card_cutEdges_eq_cutWeight]; exact h C hC

/-- Every `k`-edge-connected simple graph on `n ≥ 2` vertices satisfies `k < n`. -/
theorem lt_of_isEdgeConnected {n k : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    (hconn : G.IsEdgeConnected k) : k < n := by
  classical
  have hnt : IsNonTrivialCut ({⟨0, by omega⟩} : Finset (Fin n)) :=
    isNonTrivialCut_singleton (V := Fin n) (by simpa using hn) ⟨0, by omega⟩
  have hk := (isEdgeConnected_iff_forall_cutEdges G).mp hconn _ hnt
  have hcard : (cutEdges G {⟨0, by omega⟩}).card ≤ n - 1 := by
    rw [card_cutEdges_eq_cutWeight, cutWeight_singleton (isMultigraph_adjWeight G)]
    have hdeg : rowDeg (adjWeight G) ⟨0, by omega⟩ =
        ∑ v ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), adjWeight G ⟨0, by omega⟩ v := by
      unfold rowDeg
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ _), (isMultigraph_adjWeight G).2, zero_add]
    rw [hdeg]
    calc ∑ v ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), adjWeight G ⟨0, by omega⟩ v
        ≤ ∑ _v ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), 1 := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          unfold adjWeight; split_ifs <;> omega
      _ = n - 1 := by simp
  omega

/-- On `n ≥ 2` vertices, `minCut (adjWeight G) < n`. -/
theorem minCut_adjWeight_lt {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    minCut (adjWeight G) < n :=
  lt_of_isEdgeConnected hn G ((isEdgeConnected_iff_le_minCut hn G).mpr le_rfl)

/-! ### Definition 1.1: $k$-Connectivity Certificate (`main.tex:136-142`) -/

/-- A candidate **$k$-connectivity certificate** (`main.tex:136-142`): either a positive witness
consisting of a subgraph `H` on `Fin n`, or a negative witness consisting of a vertex subset `S`
and a set of crossing edges `E`. -/
inductive ConnectivityCertificate (n : ℕ) where
  /-- Positive certificate: a spanning subgraph `H` of `G` intended to be `k`-edge-connected. -/
  | pos (H : SimpleGraph (Fin n))
  /-- Negative certificate: a cut `(S, Sᶜ)` of size `< k` and its crossing edge set `E`. -/
  | neg (S : Finset (Fin n)) (E : Finset (OrderedPair n))

/-- Validity predicate for a **$k$-connectivity certificate** of `G` (Definition 1.1,
`main.tex:136-142`):
* `pos H` certifies that `G` is `k`-edge-connected via a `k`-edge-connected spanning subgraph
  `H ≤ G`;
* `neg S E` certifies that `G` is not `k`-edge-connected via a non-trivial cut `(S, Sᶜ)` with
  `|E_G(S, Sᶜ)| < k` together with the exact crossing edge set `E = E_G(S, Sᶜ)`. -/
def IsConnectivityCertificate {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) :
    ConnectivityCertificate n → Prop
  | .pos H => G.IsEdgeConnected k ∧ H ≤ G ∧ H.IsEdgeConnected k
  | .neg S E =>
    ¬ G.IsEdgeConnected k ∧ IsNonTrivialCut S ∧ (cutEdges G S).card < k ∧ E = cutEdges G S

/-- Characterization of a valid positive `k`-connectivity certificate. -/
theorem isConnectivityCertificate_pos_iff {n : ℕ} (G H : SimpleGraph (Fin n)) (k : ℕ) :
    IsConnectivityCertificate G k (.pos H) ↔
      G.IsEdgeConnected k ∧ H ≤ G ∧ H.IsEdgeConnected k :=
  Iff.rfl

/-- Characterization of a valid negative `k`-connectivity certificate. -/
theorem isConnectivityCertificate_neg_iff {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ)
    (S : Finset (Fin n)) (E : Finset (OrderedPair n)) :
    IsConnectivityCertificate G k (.neg S E) ↔
      ¬ G.IsEdgeConnected k ∧ IsNonTrivialCut S ∧ (cutEdges G S).card < k ∧ E = cutEdges G S :=
  Iff.rfl

/-! ### Problem 1.2: Dynamic Graph Streams (`main.tex:147-149`) -/

/-- A single dynamic graph stream update: inserting (`isInsert = true`) or deleting
(`isInsert = false`) an undirected edge represented by `pair : OrderedPair n`. -/
@[ext]
structure GraphStreamUpdate (n : ℕ) where
  /-- The ordered vertex pair being inserted or deleted. -/
  pair : OrderedPair n
  /-- `true` for an edge insertion (`+1`), `false` for an edge deletion (`-1`). -/
  isInsert : Bool
  deriving DecidableEq

/-- The signed multiplicity contributed by a single graph stream update. -/
def GraphStreamUpdate.sign {n : ℕ} (u : GraphStreamUpdate n) : ℤ :=
  if u.isInsert then 1 else -1

/-- An insertion update has sign `+1`. -/
@[simp]
theorem GraphStreamUpdate.sign_true {n : ℕ} (e : OrderedPair n) :
    (GraphStreamUpdate.mk e true).sign = 1 := by
  simp [GraphStreamUpdate.sign]

/-- A deletion update has sign `-1`. -/
@[simp]
theorem GraphStreamUpdate.sign_false {n : ℕ} (e : OrderedPair n) :
    (GraphStreamUpdate.mk e false).sign = -1 := by
  simp [GraphStreamUpdate.sign]

/-- Net multiplicity of edge `e` after processing a dynamic graph stream `s`. -/
def edgeCount {n : ℕ} (s : List (GraphStreamUpdate n)) (e : OrderedPair n) : ℤ :=
  (s.map fun u ↦ if u.pair = e then u.sign else 0).sum

/-- `edgeCount` on the empty stream is zero. -/
@[simp]
theorem edgeCount_nil {n : ℕ} (e : OrderedPair n) :
    edgeCount ([] : List (GraphStreamUpdate n)) e = 0 := by
  simp [edgeCount]

/-- `edgeCount` splits additively across stream concatenation. -/
theorem edgeCount_append {n : ℕ} (s t : List (GraphStreamUpdate n)) (e : OrderedPair n) :
    edgeCount (s ++ t) e = edgeCount s e + edgeCount t e := by
  simp [edgeCount]

/-- `edgeCount` on a single-update stream. -/
@[simp]
theorem edgeCount_cons {n : ℕ} (u : GraphStreamUpdate n) (s : List (GraphStreamUpdate n))
    (e : OrderedPair n) :
    edgeCount (u :: s) e = (if u.pair = e then u.sign else 0) + edgeCount s e := by
  simp [edgeCount]

/-- A dynamic graph stream is **valid** when every edge ends with net multiplicity `0` or `1`,
so the stream defines a simple graph. -/
@[expose] def IsValidGraphStream {n : ℕ} (s : List (GraphStreamUpdate n)) : Prop :=
  ∀ e : OrderedPair n, edgeCount s e = 0 ∨ edgeCount s e = 1

/-- The simple graph determined by a dynamic graph stream `s`: edge `{u, v}` is present iff the
net multiplicity of its ordered pair is `1`. -/
def streamGraph {n : ℕ} (s : List (GraphStreamUpdate n)) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : u ≠ v, edgeCount s (OrderedPair.ofNe h) = 1
  symm := ⟨by
    intro u v ⟨h, hc⟩
    refine ⟨h.symm, ?_⟩
    have heq : OrderedPair.ofNe h.symm = OrderedPair.ofNe h := by
      apply OrderedPair.toSym2_injective
      rw [OrderedPair.toSym2_ofNe, OrderedPair.toSym2_ofNe, Sym2.eq_swap]
    rwa [heq]⟩
  loopless := ⟨fun _ ⟨h, _⟩ ↦ h rfl⟩

/-- Adjacency in `streamGraph s` for an ordered pair `e`. -/
theorem streamGraph_adj_iff {n : ℕ} (s : List (GraphStreamUpdate n)) (e : OrderedPair n) :
    (streamGraph s).Adj e.fst e.snd ↔ edgeCount s e = 1 := by
  constructor
  · rintro ⟨h, hc⟩
    have : OrderedPair.ofNe h = e := by
      apply OrderedPair.toSym2_injective
      rw [OrderedPair.toSym2_ofNe]
      rfl
    rwa [← this]
  · intro hc
    refine ⟨e.lt.ne, ?_⟩
    have : OrderedPair.ofNe e.lt.ne = e := by
      apply OrderedPair.toSym2_injective
      rw [OrderedPair.toSym2_ofNe]
      rfl
    rwa [this]

/-- Relation specifying **Problem 1.2** ($k$-Connectivity Certificate in Dynamic Streams,
`main.tex:147-149`): on any valid dynamic graph stream `s`, the output must be a valid
`k`-connectivity certificate of `streamGraph s`. -/
def DynamicConnectivityProblem (n k : ℕ) (s : List (GraphStreamUpdate n))
    (cert : ConnectivityCertificate n) : Prop :=
  IsValidGraphStream s → IsConnectivityCertificate (streamGraph s) k cert

/-- Characterization of `DynamicConnectivityProblem` on a valid graph stream `s`. -/
theorem dynamicConnectivityProblem_of_valid {n k : ℕ} {s : List (GraphStreamUpdate n)}
    (hs : IsValidGraphStream s) (cert : ConnectivityCertificate n) :
    DynamicConnectivityProblem n k s cert ↔ IsConnectivityCertificate (streamGraph s) k cert :=
  ⟨fun h ↦ h hs, fun h _ ↦ h⟩

/-- `DynamicConnectivityProblem` holds vacuously on any invalid graph stream `s`. -/
theorem dynamicConnectivityProblem_of_not_valid {n k : ℕ} {s : List (GraphStreamUpdate n)}
    (hs : ¬ IsValidGraphStream s) (cert : ConnectivityCertificate n) :
    DynamicConnectivityProblem n k s cert :=
  fun h ↦ False.elim (hs h)

/-! ### Signed vertex-edge incidence vectors (`main.tex:293-301`) -/

/-- The signed vertex-edge incidence vector `x_v ∈ ℤ^{OrderedPair n}` of vertex `v` in `G`
(`main.tex:295-299`): `+1` if `v = e.fst` and `e ∈ E(G)`, `-1` if `v = e.snd` and `e ∈ E(G)`, and
`0` otherwise. -/
noncomputable def vertexIncidence {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n)
    (e : OrderedPair n) : ℤ := by
  classical
  exact if G.Adj e.fst e.snd then
    if e.fst = v then 1 else if e.snd = v then -1 else 0
  else 0

/-- Evaluation of `vertexIncidence G v e` when `e.fst = v`. -/
theorem vertexIncidence_of_fst {n : ℕ} (G : SimpleGraph (Fin n)) {v : Fin n}
    {e : OrderedPair n} (h : e.fst = v) [Decidable (G.Adj e.fst e.snd)] :
    vertexIncidence G v e = if G.Adj e.fst e.snd then 1 else 0 := by
  classical
  unfold vertexIncidence
  by_cases hadj : G.Adj e.fst e.snd <;> simp [h]

/-- Evaluation of `vertexIncidence G v e` when `e.snd = v`. -/
theorem vertexIncidence_of_snd {n : ℕ} (G : SimpleGraph (Fin n)) {v : Fin n}
    {e : OrderedPair n} (h : e.snd = v) [Decidable (G.Adj e.fst e.snd)] :
    vertexIncidence G v e = if G.Adj e.fst e.snd then -1 else 0 := by
  classical
  unfold vertexIncidence
  have hne : e.fst ≠ v := fun hf ↦ e.lt.ne (hf.trans h.symm)
  by_cases hadj : G.Adj e.fst e.snd <;> simp [h, hne]

/-- Evaluation of `vertexIncidence G v e` when `v` is neither endpoint of `e`. -/
theorem vertexIncidence_of_ne {n : ℕ} (G : SimpleGraph (Fin n)) {v : Fin n}
    {e : OrderedPair n} (h1 : e.fst ≠ v) (h2 : e.snd ≠ v) :
    vertexIncidence G v e = 0 := by
  classical
  unfold vertexIncidence
  by_cases hadj : G.Adj e.fst e.snd <;> simp [hadj, h1, h2]

/-- Exact formula for the subset sum `x_S = ∑ v ∈ S, x_v` (`main.tex:301`). -/
theorem sum_vertexIncidence_eq {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (e : OrderedPair n) :
    ∑ v ∈ S, vertexIncidence G v e =
      by
        classical
        exact if G.Adj e.fst e.snd then
          (if e.fst ∈ S then (1 : ℤ) else 0) + (if e.snd ∈ S then -1 else 0)
        else 0 := by
  classical
  unfold vertexIncidence
  by_cases hadj : G.Adj e.fst e.snd
  · simp only [hadj, ↓reduceIte]
    have hsplit : ∀ v : Fin n,
        (if e.fst = v then (1 : ℤ) else if e.snd = v then -1 else 0) =
        (if e.fst = v then (1 : ℤ) else 0) + (if e.snd = v then -1 else 0) := by
      intro v
      by_cases h1 : e.fst = v
      · have h2 : e.snd ≠ v := fun h2 ↦ e.lt.ne (h1.trans h2.symm)
        simp [h1, h2]
      · simp [h1]
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    · simp [Finset.sum_ite_eq]
    · simp [Finset.sum_ite_eq]
  · simp [hadj]

/-- Every coordinate of `x_S = ∑ v ∈ S, x_v` lies in `{-1, 0, 1}`. -/
theorem sum_vertexIncidence_abs_le_one {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (e : OrderedPair n) :
    |∑ v ∈ S, vertexIncidence G v e| ≤ 1 := by
  classical
  rw [sum_vertexIncidence_eq]
  split_ifs <;> norm_num

/-- Key observation (`main.tex:301`): the support of `x_S = ∑ v ∈ S, x_v` is exactly `cutEdges G S`.
-/
theorem sum_vertexIncidence_ne_zero_iff {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n))
    (e : OrderedPair n) :
    (∑ v ∈ S, vertexIncidence G v e) ≠ 0 ↔ e ∈ cutEdges G S := by
  classical
  rw [sum_vertexIncidence_eq, mem_cutEdges]
  by_cases hadj : G.Adj e.fst e.snd <;>
    by_cases h1 : e.fst ∈ S <;> by_cases h2 : e.snd ∈ S <;> simp [hadj, h1, h2]

/-- Single-update signed contribution to vertex `v` at coordinate `e` (`main.tex:322-324`). -/
def updateVertexDelta {n : ℕ} (u : GraphStreamUpdate n) (v : Fin n) (e : OrderedPair n) : ℤ :=
  if u.pair = e then
    if e.fst = v then u.sign else if e.snd = v then -u.sign else 0
  else 0

/-- `updateVertexDelta u v e` vanishes whenever `v` is neither endpoint of `u.pair`. -/
theorem updateVertexDelta_eq_zero_of_ne {n : ℕ} (u : GraphStreamUpdate n) {v : Fin n}
    (h1 : v ≠ u.pair.fst) (h2 : v ≠ u.pair.snd) (e : OrderedPair n) :
    updateVertexDelta u v e = 0 := by
  unfold updateVertexDelta
  by_cases hp : u.pair = e
  · rw [← hp]; simp [h1.symm, h2.symm]
  · simp [hp]

/-- Accumulating `updateVertexDelta` over a valid stream `s` reproduces `vertexIncidence` of
`streamGraph s` exactly (`main.tex:322-324`). -/
theorem sum_updateVertexDelta_eq_vertexIncidence {n : ℕ} {s : List (GraphStreamUpdate n)}
    (hs : IsValidGraphStream s) (v : Fin n) (e : OrderedPair n) :
    (s.map fun u ↦ updateVertexDelta u v e).sum = vertexIncidence (streamGraph s) v e := by
  classical
  have hsum : ∀ s' : List (GraphStreamUpdate n),
      (s'.map fun u ↦ updateVertexDelta u v e).sum =
        edgeCount s' e * (if e.fst = v then 1 else if e.snd = v then -1 else 0) := by
    intro s'
    induction s' with
    | nil => simp [edgeCount]
    | cons u rest ih =>
      rw [List.map_cons, List.sum_cons, ih, edgeCount_cons, add_mul]
      congr 1
      unfold updateVertexDelta
      by_cases hp : u.pair = e
      · simp only [hp, ↓reduceIte]
        by_cases h1 : e.fst = v
        · simp [h1]
        · by_cases h2 : e.snd = v <;> simp [h1, h2]
      · simp [hp]
  rw [hsum s]
  unfold vertexIncidence
  rcases hs e with h0 | h1
  · have hna : ¬ (streamGraph s).Adj e.fst e.snd := by
      rw [streamGraph_adj_iff]; omega
    simp [h0, hna]
  · have ha : (streamGraph s).Adj e.fst e.snd := (streamGraph_adj_iff s e).mpr h1
    simp [h1, ha]

/-! ### Definition 2.1: `SupportFind` (`main.tex:204-208`) -/

/-- A dynamic stream update `(idx, delta)` adding `delta : Fin m → ℤ` to vector `x_{idx}`
(Definition 2.1, `main.tex:204-208`). -/
@[ext]
structure VectorUpdate (n m : ℕ) where
  /-- The index of the updated vector in `Fin n`. -/
  idx : Fin n
  /-- The additive update vector in `ℤ^m`. -/
  delta : Fin m → ℤ

/-- The `i`-th vector `x_i ∈ ℤ^m` after applying a sequence of vector updates `s` starting from
zero (`main.tex:207`). -/
def applyVectorUpdates {n m : ℕ} (s : List (VectorUpdate n m)) (i : Fin n) (j : Fin m) : ℤ :=
  (s.map fun u ↦ if u.idx = i then u.delta j else 0).sum

/-- `applyVectorUpdates` on the empty stream is the zero vector. -/
@[simp]
theorem applyVectorUpdates_nil {n m : ℕ} (i : Fin n) :
    applyVectorUpdates ([] : List (VectorUpdate n m)) i = 0 := by
  ext j; simp [applyVectorUpdates]

/-- `applyVectorUpdates` on a cons stream adds the head delta to vector `u.idx`. -/
@[simp]
theorem applyVectorUpdates_cons {n m : ℕ} (u : VectorUpdate n m) (s : List (VectorUpdate n m))
    (i : Fin n) :
    applyVectorUpdates (u :: s) i =
      (if u.idx = i then u.delta else 0) + applyVectorUpdates s i := by
  ext j
  simp only [applyVectorUpdates, List.map_cons, List.sum_cons, Pi.add_apply]
  by_cases h : u.idx = i <;> simp [h]

/-- The support `{ j : Fin m | x j ≠ 0 }` of an integer vector `x : Fin m → ℤ`. -/
def vectorSupport {m : ℕ} (x : Fin m → ℤ) : Finset (Fin m) :=
  Finset.univ.filter fun j ↦ x j ≠ 0

/-- Membership characterization for `vectorSupport`. -/
@[simp]
theorem mem_vectorSupport {m : ℕ} (x : Fin m → ℤ) (j : Fin m) :
    j ∈ vectorSupport x ↔ x j ≠ 0 := by
  simp [vectorSupport]

/-- Correctness predicate for **`SupportFind`** (Definition 2.1, `main.tex:204-208`): `ans`
consists of `min k ‖x‖₀` distinct coordinates from the support of `x`. -/
def IsSupportFindAnswer {m : ℕ} (k : ℕ) (x : Fin m → ℤ) (ans : Finset (Fin m)) : Prop :=
  ans ⊆ vectorSupport x ∧ ans.card = min k (vectorSupport x).card

/-- Characterization of `IsSupportFindAnswer`. -/
theorem isSupportFindAnswer_iff {m : ℕ} (k : ℕ) (x : Fin m → ℤ) (ans : Finset (Fin m)) :
    IsSupportFindAnswer k x ans ↔
      ans ⊆ vectorSupport x ∧ ans.card = min k (vectorSupport x).card :=
  Iff.rfl

instance instDecidableIsSupportFindAnswer {m : ℕ} (k : ℕ) (x : Fin m → ℤ) (ans : Finset (Fin m)) :
    Decidable (IsSupportFindAnswer k x ans) :=
  inferInstanceAs (Decidable (ans ⊆ vectorSupport x ∧ ans.card = min k (vectorSupport x).card))

/-! ### Distributed Sketching Model (Corollary 1.4, `main.tex:165-170`) -/

/-- The neighborhood incidence indicator of vertex `v` in `G`: `true` at `u` iff `G.Adj v u`. -/
noncomputable def incidentEdges {n : ℕ} (G : SimpleGraph (Fin n)) (v : Fin n) : Fin n → Bool := by
  classical
  exact fun u ↦ decide (G.Adj v u)

/-- `incidentEdges G v u = true` iff `G.Adj v u`. -/
theorem incidentEdges_eq_true_iff {n : ℕ} (G : SimpleGraph (Fin n)) (v u : Fin n) :
    incidentEdges G v u = true ↔ G.Adj v u := by
  classical
  simp [incidentEdges]

/-- A randomized simultaneous-message **distributed sketching protocol** on `n` vertices
(Corollary 1.4, `main.tex:165-170`): with shared randomness `ω : Ω`, each player `v : Fin n`
observes only `ω`, its identity `v`, and its own incident edges `incidentEdges G v`, sends a
`b`-bit message (`BitString b`) to a central referee, and the referee outputs an answer in `Out`.
-/
structure DistributedSketchingProtocol (n b : ℕ) (Ω Out : Type*) where
  /-- Message function of player `v`, depending only on shared randomness and `v`'s incident
  edges. -/
  playerMsg : Ω → Fin n → (Fin n → Bool) → Cslib.BitString b
  /-- Central referee decoding the `n` received messages (with shared randomness `ω`). -/
  referee : Ω → (Fin n → Cslib.BitString b) → Out

/-- Execute a `DistributedSketchingProtocol` on graph `G` with shared randomness `ω`. -/
@[expose] noncomputable def DistributedSketchingProtocol.run {n b : ℕ} {Ω Out : Type*}
    (P : DistributedSketchingProtocol n b Ω Out) (ω : Ω) (G : SimpleGraph (Fin n)) : Out :=
  P.referee ω fun v ↦ P.playerMsg ω v (incidentEdges G v)

end Papers.arxiv_2510_16336
