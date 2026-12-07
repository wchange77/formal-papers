module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammadreza Doostmohammadian, Themistoklis
   Charalambous, Miadreza Shafie-khah, Hamid R. Rabiee, Usman A. Khan, "Analysis of Contractions
   in System Graphs: Application to State Estimation", arXiv:2105.10641 (v1),
   https://arxiv.org/abs/2105.10641. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Connectivity
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Order.SymmDiff

/-!
# Contractions in System Graphs, Bipartite Matchings, and Auxiliary Graphs

This module formalizes the foundational graph-theoretic definitions of Section 2 and Algorithm 1
of Doostmohammadian et al., *Analysis of
Contractions in System Graphs: Application to State Estimation* (`arXiv:2105.10641v1`), under
standard Lean axioms:

1. **Bipartite system graph** $\Gamma = (\mathcal{V}^+, \mathcal{V}^-, \mathcal{E}_\Gamma)$:
   `bipartiteSystemGraph`, `isBipartiteWith_bipartiteSystemGraph`, `bipartiteEdgeSet`, and
   `bipartiteEdgeFinset`. Each directed arc $(u, v) \in \mathcal{E}$ ($u \to v$) is represented as
   an edge between the tail copy $u^+ \in \mathcal{V}^+$ (`Sum.inl u`) and the head copy
   $v^- \in \mathcal{V}^-$ (`Sum.inr v`), which agrees with $\mathcal{G}_A$ on all undirected graphs
   and repairs the bipartite-orientation discrepancy on asymmetric strongly connected digraphs (see
   `README.md#formalization-notes`).
2. **Matchings, incident/unmatched nodes, maximum matchings, and Hall upper bound**:
   `IsSystemMatching`, `toBipartiteSubgraph`, `IsSystemMatching.isMatching_toBipartiteSubgraph`,
   `matchedPlus`, `matchedMinus`, `unmatchedPlus`, `unmatchedMinus`, `IsMaxSystemMatching`,
   `exists_isMaxSystemMatching`, and `IsSystemMatching.card_le_of_outAdj_mem`.
3. **Auxiliary graph $\Gamma^{\mathcal{M}}$, XOR $\oplus$, and alternating 2-edge swaps**:
   `auxBipartiteDigraph` (holding non-matching edges $\mathcal{V}^+ \to \mathcal{V}^-$ and reversing
   matching edges $\mathcal{V}^- \to \mathcal{V}^+$), `xorMatching`, `swapMatching`, and
   `reflTransGen_auxBipartiteDigraph_swapMatching_iff`.
4. **Contractions $\mathcal{C}_j$ and structural properties**: `contractionSet`,
   `contractionFinset`, `contractionFamily`, `sdiff_singleton_subset_matchedPlus`,
   `contractionFinset_inter_unmatchedPlus`, `card_contractionFamily`, and
   `contractionFinset_subset_of_closed`.

## Main declarations

- `Papers.arxiv_2105_10641.bipartiteSystemGraph`, `Papers.arxiv_2105_10641.bipartiteEdgeSet`,
  `Papers.arxiv_2105_10641.bipartiteEdgeFinset`, `Papers.arxiv_2105_10641.IsSystemMatching`,
  `Papers.arxiv_2105_10641.IsMaxSystemMatching`, `Papers.arxiv_2105_10641.matchedPlus`,
  `Papers.arxiv_2105_10641.matchedMinus`, `Papers.arxiv_2105_10641.unmatchedPlus`,
  `Papers.arxiv_2105_10641.unmatchedMinus`, `Papers.arxiv_2105_10641.auxBipartiteDigraph`,
  `Papers.arxiv_2105_10641.xorMatching`, `Papers.arxiv_2105_10641.swapMatching`,
  `Papers.arxiv_2105_10641.contractionSet`, `Papers.arxiv_2105_10641.contractionFinset`,
  `Papers.arxiv_2105_10641.contractionFamily`

## Source correspondence

- `Contraction_conf2.tex`: Section 2 (`\label{sec_cont}`, lines
  92–97), Algorithm 1 (`\label{alg_cont}`, lines 99–119), and Section 3 (`\label{sec_sys}`, line
  146).

## Formalization Notes

See `README.md#formalization-notes` for the bipartite orientation repair (`\mathcal{E}_\Gamma`)
on asymmetric strongly connected digraphs.
-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2105_10641

/-! ### 1. Bipartite System Graph $\Gamma = (\mathcal{V}^+, \mathcal{V}^-, \mathcal{E}_\Gamma)$ -/

section BipartiteSystemGraph
variable {V : Type*}

/-- The undirected bipartite system graph $\Gamma = (\mathcal{V}^+, \mathcal{V}^-, \mathcal{E})$
associated to `D : Digraph V` on `V ⊕ V`, pairing tail `Sum.inl u` ($\mathcal{V}^+$) with head
`Sum.inr v` ($\mathcal{V}^-$) whenever `D.Adj u v`. -/
def bipartiteSystemGraph (D : Digraph V) : SimpleGraph (V ⊕ V) where
  Adj x y := match x, y with
    | .inl u, .inr v => D.Adj u v | .inr v, .inl u => D.Adj u v
    | .inl _, .inl _ => False | .inr _, .inr _ => False
  symm := ⟨fun x y ↦ by cases x <;> cases y <;> exact id⟩
  loopless := ⟨fun x ↦ by cases x <;> exact id⟩

/-- Definitional unfolding of `bipartiteSystemGraph`. -/
lemma bipartiteSystemGraph_def (D : Digraph V) :
    bipartiteSystemGraph D =
      { Adj := fun x y ↦ match x, y with
          | .inl u, .inr v => D.Adj u v | .inr v, .inl u => D.Adj u v
          | .inl _, .inl _ => False | .inr _, .inr _ => False
        symm := ⟨fun x y ↦ by cases x <;> cases y <;> exact id⟩
        loopless := ⟨fun x ↦ by cases x <;> exact id⟩ } := rfl

/-- Adjacency characterization for `bipartiteSystemGraph`. -/
@[simp, grind =] theorem bipartiteSystemGraph_adj (D : Digraph V) (x y : V ⊕ V) :
    (bipartiteSystemGraph D).Adj x y ↔ match x, y with
      | .inl u, .inr v => D.Adj u v | .inr v, .inl u => D.Adj u v
      | .inl _, .inl _ => False | .inr _, .inr _ => False := .rfl

/-- Adjacency in `bipartiteSystemGraph D` between `Sum.inl u` and `Sum.inr v` is `D.Adj u v`. -/
theorem bipartiteSystemGraph_adj_inl_inr (D : Digraph V) (u v : V) :
    (bipartiteSystemGraph D).Adj (Sum.inl u) (Sum.inr v) ↔ D.Adj u v := .rfl

/-- Adjacency in `bipartiteSystemGraph D` between `Sum.inr v` and `Sum.inl u` is `D.Adj u v`. -/
theorem bipartiteSystemGraph_adj_inr_inl (D : Digraph V) (v u : V) :
    (bipartiteSystemGraph D).Adj (Sum.inr v) (Sum.inl u) ↔ D.Adj u v := .rfl

/-- No two nodes in $\mathcal{V}^+$ are adjacent in `bipartiteSystemGraph D`. -/
theorem not_bipartiteSystemGraph_adj_inl_inl (D : Digraph V) (u₁ u₂ : V) :
    ¬ (bipartiteSystemGraph D).Adj (Sum.inl u₁) (Sum.inl u₂) := id

/-- No two nodes in $\mathcal{V}^-$ are adjacent in `bipartiteSystemGraph D`. -/
theorem not_bipartiteSystemGraph_adj_inr_inr (D : Digraph V) (v₁ v₂ : V) :
    ¬ (bipartiteSystemGraph D).Adj (Sum.inr v₁) (Sum.inr v₂) := id

/-- Decidability of adjacency in `bipartiteSystemGraph D` when `D.Adj` is decidable. -/
instance instDecidableRelBipartiteSystemGraphAdj (D : Digraph V) [DecidableRel D.Adj] :
    DecidableRel (bipartiteSystemGraph D).Adj
  | .inl u, .inr v => inferInstanceAs (Decidable (D.Adj u v))
  | .inr v, .inl u => inferInstanceAs (Decidable (D.Adj u v))
  | .inl _, .inl _ => isFalse id
  | .inr _, .inr _ => isFalse id

/-- `bipartiteSystemGraph D` is bipartite with parts $\mathrm{range}(\mathrm{inl})$
($\mathcal{V}^+$) and $\mathrm{range}(\mathrm{inr})$ ($\mathcal{V}^-$). -/
theorem isBipartiteWith_bipartiteSystemGraph (D : Digraph V) :
    (bipartiteSystemGraph D).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) where
  disjoint := Set.disjoint_left.mpr fun _ ⟨u, hu⟩ ⟨v, hv⟩ ↦ Sum.inl_ne_inr (hu.trans hv.symm)
  mem_of_adj {x y} h := by
    cases x <;> cases y
    exacts [False.elim h, .inl ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, .inr ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, False.elim h]

/-- The set of bipartite edges $\mathcal{E}_\Gamma$ represented as ordered pairs `(u, v)` with
`D.Adj u v`. -/
def bipartiteEdgeSet (D : Digraph V) : Set (V × V) := D.arcSet

/-- Definitional unfolding of `bipartiteEdgeSet`. -/
lemma bipartiteEdgeSet_def (D : Digraph V) : bipartiteEdgeSet D = D.arcSet := rfl

/-- Membership characterization for `bipartiteEdgeSet`. -/
@[simp, grind =] theorem mem_bipartiteEdgeSet (D : Digraph V) (e : V × V) :
    e ∈ bipartiteEdgeSet D ↔ D.Adj e.1 e.2 := .rfl

/-- The finite set of bipartite edges $\mathcal{E}_\Gamma$ on a finite vertex type. -/
def bipartiteEdgeFinset [Fintype V] (D : Digraph V) [DecidableRel D.Adj] : Finset (V × V) :=
  Finset.univ.filter fun e ↦ D.Adj e.1 e.2

/-- Definitional unfolding of `bipartiteEdgeFinset`. -/
lemma bipartiteEdgeFinset_def [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    bipartiteEdgeFinset D = Finset.univ.filter fun e ↦ D.Adj e.1 e.2 := rfl

/-- Membership characterization for `bipartiteEdgeFinset`. -/
@[simp, grind =] theorem mem_bipartiteEdgeFinset [Fintype V] (D : Digraph V) [DecidableRel D.Adj]
    (e : V × V) : e ∈ bipartiteEdgeFinset D ↔ D.Adj e.1 e.2 := by simp [bipartiteEdgeFinset]

/-- Coercion of `bipartiteEdgeFinset D` to `Set (V × V)` recovers `bipartiteEdgeSet D`. -/
@[simp] theorem coe_bipartiteEdgeFinset [Fintype V] (D : Digraph V) [DecidableRel D.Adj] :
    (bipartiteEdgeFinset D : Set (V × V)) = bipartiteEdgeSet D := by ext e; simp

end BipartiteSystemGraph

/-! ### 2. Matchings $\underline{\mathcal{M}}$, Incident Nodes, Unmatched Nodes & Max Matchings -/

section Matchings
variable {V : Type*}

/-- A finite set of directed edges `M : Finset (V × V)` is a system matching of `D : Digraph V` if
every `(u, v) ∈ M` satisfies `D.Adj u v`, no two edges share a tail in $\mathcal{V}^+$, and no two
edges share a head in $\mathcal{V}^-$. -/
def IsSystemMatching (D : Digraph V) (M : Finset (V × V)) : Prop :=
  (∀ e ∈ M, D.Adj e.1 e.2) ∧ (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂) ∧
    (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂)

/-- Definitional unfolding of `IsSystemMatching`. -/
lemma isSystemMatching_def (D : Digraph V) (M : Finset (V × V)) :
    IsSystemMatching D M =
      ((∀ e ∈ M, D.Adj e.1 e.2) ∧ (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂) ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂)) := rfl

/-- Logical equivalence unfolding `IsSystemMatching`. -/
@[simp, grind =] theorem isSystemMatching_iff {D : Digraph V} {M : Finset (V × V)} :
    IsSystemMatching D M ↔
      (∀ e ∈ M, D.Adj e.1 e.2) ∧ (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.1 = e₂.1 → e₁ = e₂) ∧
        (∀ e₁ ∈ M, ∀ e₂ ∈ M, e₁.2 = e₂.2 → e₁ = e₂) := .rfl

/-- Decidability of `IsSystemMatching D M` when `V` has decidable equality and `D.Adj` is
decidable. -/
instance instDecidableIsSystemMatching [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (M : Finset (V × V)) : Decidable (IsSystemMatching D M) :=
  decidable_of_iff' _ isSystemMatching_iff

/-- Every edge `e` in a system matching `M` of `D` satisfies `D.Adj e.1 e.2`. -/
theorem IsSystemMatching.adj {D : Digraph V} {M : Finset (V × V)}
    (hM : IsSystemMatching D M) {e : V × V} (he : e ∈ M) : D.Adj e.1 e.2 := hM.1 e he

/-- Every pair `(u, v)` in a system matching `M` of `D` satisfies `D.Adj u v`. -/
theorem IsSystemMatching.adj_of_mem {D : Digraph V} {M : Finset (V × V)}
    (hM : IsSystemMatching D M) {u v : V} (h : (u, v) ∈ M) : D.Adj u v := hM.1 (u, v) h

/-- Edges in a system matching are uniquely determined by their first coordinate (tail). -/
theorem IsSystemMatching.eq_of_fst_eq {D : Digraph V} {M : Finset (V × V)}
    (hM : IsSystemMatching D M) {e₁ e₂ : V × V} (h₁ : e₁ ∈ M) (h₂ : e₂ ∈ M) (h : e₁.1 = e₂.1) :
    e₁ = e₂ := hM.2.1 e₁ h₁ e₂ h₂ h

/-- Edges in a system matching are uniquely determined by their second coordinate (head). -/
theorem IsSystemMatching.eq_of_snd_eq {D : Digraph V} {M : Finset (V × V)}
    (hM : IsSystemMatching D M) {e₁ e₂ : V × V} (h₁ : e₁ ∈ M) (h₂ : e₂ ∈ M) (h : e₁.2 = e₂.2) :
    e₁ = e₂ := hM.2.2 e₁ h₁ e₂ h₂ h

/-- If `(u, v₁) ∈ M` and `(u, v₂) ∈ M` for a system matching `M`, then `v₁ = v₂`. -/
theorem IsSystemMatching.snd_eq_of_mem {D : Digraph V} {M : Finset (V × V)}
    (hM : IsSystemMatching D M) {u v₁ v₂ : V} (h₁ : (u, v₁) ∈ M) (h₂ : (u, v₂) ∈ M) :
    v₁ = v₂ := (Prod.ext_iff.mp (hM.eq_of_fst_eq h₁ h₂ rfl)).2

/-- If `(u₁, v) ∈ M` and `(u₂, v) ∈ M` for a system matching `M`, then `u₁ = u₂`. -/
theorem IsSystemMatching.fst_eq_of_mem {D : Digraph V} {M : Finset (V × V)}
    (hM : IsSystemMatching D M) {u₁ u₂ v : V} (h₁ : (u₁, v) ∈ M) (h₂ : (u₂, v) ∈ M) :
    u₁ = u₂ := (Prod.ext_iff.mp (hM.eq_of_snd_eq h₁ h₂ rfl)).1

/-- The empty edge set is a system matching of any digraph. -/
theorem isSystemMatching_empty (D : Digraph V) : IsSystemMatching D ∅ :=
  ⟨by simp, by simp, by simp⟩

/-- Any subset of a system matching is a system matching. -/
theorem IsSystemMatching.subset {D : Digraph V} {M M' : Finset (V × V)}
    (hM : IsSystemMatching D M) (hsub : M' ⊆ M) : IsSystemMatching D M' :=
  ⟨fun e he ↦ hM.1 e (hsub he), fun e₁ h₁ e₂ h₂ ↦ hM.2.1 e₁ (hsub h₁) e₂ (hsub h₂),
   fun e₁ h₁ e₂ h₂ ↦ hM.2.2 e₁ (hsub h₁) e₂ (hsub h₂)⟩

/-- System matchings are preserved under spanning subdigraph inclusion `D₁ ≤ D₂`. -/
theorem IsSystemMatching.mono {D₁ D₂ : Digraph V} (hle : D₁ ≤ D₂) {M : Finset (V × V)}
    (hM : IsSystemMatching D₁ M) : IsSystemMatching D₂ M :=
  ⟨fun e he ↦ hle (hM.1 e he), hM.2.1, hM.2.2⟩

/-- The subgraph of `bipartiteSystemGraph D` spanned by the edges in `M` that are valid arcs. -/
def toBipartiteSubgraph (D : Digraph V) (M : Finset (V × V)) :
    (bipartiteSystemGraph D).Subgraph where
  verts := {x | match x with
    | .inl u => ∃ v, (u, v) ∈ M ∧ D.Adj u v | .inr v => ∃ u, (u, v) ∈ M ∧ D.Adj u v}
  Adj x y := match x, y with
    | .inl u, .inr v => (u, v) ∈ M ∧ D.Adj u v | .inr v, .inl u => (u, v) ∈ M ∧ D.Adj u v
    | .inl _, .inl _ => False | .inr _, .inr _ => False
  adj_sub {x y} h := by cases x <;> cases y <;> first | exact False.elim h | exact h.2
  edge_vert {x y} h := by cases x <;> cases y <;> first | exact False.elim h | exact ⟨_, h⟩
  symm := ⟨fun x y ↦ by cases x <;> cases y <;> exact id⟩

/-- Every `IsSystemMatching D M` induces a matching subgraph `(toBipartiteSubgraph D M).IsMatching`
of `bipartiteSystemGraph D`. -/
theorem IsSystemMatching.isMatching_toBipartiteSubgraph {D : Digraph V} {M : Finset (V × V)}
    (hM : IsSystemMatching D M) : (toBipartiteSubgraph D M).IsMatching := by
  intro x hx; cases x with
  | inl u =>
    obtain ⟨v, huv, hadj⟩ := hx; refine ⟨Sum.inr v, ⟨huv, hadj⟩, ?_⟩
    rintro (w | v') h; exacts [False.elim h, congrArg Sum.inr (hM.snd_eq_of_mem h.1 huv)]
  | inr v =>
    obtain ⟨u, huv, hadj⟩ := hx; refine ⟨Sum.inl u, ⟨huv, hadj⟩, ?_⟩
    rintro (u' | w) h; exacts [congrArg Sum.inl (hM.fst_eq_of_mem h.1 huv), False.elim h]

/-- The set of matched tail/state nodes $\partial \mathcal{M}^+ \subseteq \mathcal{V}^+$ incident
to `M`. -/
def matchedPlus [DecidableEq V] (M : Finset (V × V)) : Finset V := M.image Prod.fst

/-- Definitional unfolding of `matchedPlus`. -/
lemma matchedPlus_def [DecidableEq V] (M : Finset (V × V)) :
    matchedPlus M = M.image Prod.fst := rfl

/-- Membership characterization for `matchedPlus`. -/
@[simp, grind =] theorem mem_matchedPlus [DecidableEq V] {M : Finset (V × V)} {u : V} :
    u ∈ matchedPlus M ↔ ∃ v, (u, v) ∈ M := by simp [matchedPlus, Prod.exists]

/-- The set of matched head nodes $\partial \mathcal{M}^- \subseteq \mathcal{V}^-$ incident
to `M`. -/
def matchedMinus [DecidableEq V] (M : Finset (V × V)) : Finset V := M.image Prod.snd

/-- Definitional unfolding of `matchedMinus`. -/
lemma matchedMinus_def [DecidableEq V] (M : Finset (V × V)) :
    matchedMinus M = M.image Prod.snd := rfl

/-- Membership characterization for `matchedMinus`. -/
@[simp, grind =] theorem mem_matchedMinus [DecidableEq V] {M : Finset (V × V)} {v : V} :
    v ∈ matchedMinus M ↔ ∃ u, (u, v) ∈ M := by simp [matchedMinus, Prod.exists]

/-- The set of unmatched state nodes $\delta \mathcal{M} = \mathcal{V}^+ \setminus
\partial \mathcal{M}^+$ in $\mathcal{V}^+$. -/
def unmatchedPlus [Fintype V] [DecidableEq V] (M : Finset (V × V)) : Finset V :=
  Finset.univ \ matchedPlus M

/-- Definitional unfolding of `unmatchedPlus`. -/
lemma unmatchedPlus_def [Fintype V] [DecidableEq V] (M : Finset (V × V)) :
    unmatchedPlus M = Finset.univ \ matchedPlus M := rfl

/-- Membership characterization for `unmatchedPlus`. -/
@[simp, grind =] theorem mem_unmatchedPlus [Fintype V] [DecidableEq V] {M : Finset (V × V)}
    {u : V} : u ∈ unmatchedPlus M ↔ u ∉ matchedPlus M := by
  simp [unmatchedPlus, matchedPlus, Prod.exists]

/-- The set of unmatched head nodes $\mathcal{V}^- \setminus \partial \mathcal{M}^-$. -/
def unmatchedMinus [Fintype V] [DecidableEq V] (M : Finset (V × V)) : Finset V :=
  Finset.univ \ matchedMinus M

/-- Definitional unfolding of `unmatchedMinus`. -/
lemma unmatchedMinus_def [Fintype V] [DecidableEq V] (M : Finset (V × V)) :
    unmatchedMinus M = Finset.univ \ matchedMinus M := rfl

/-- Membership characterization for `unmatchedMinus`. -/
@[simp, grind =] theorem mem_unmatchedMinus [Fintype V] [DecidableEq V] {M : Finset (V × V)}
    {v : V} : v ∈ unmatchedMinus M ↔ v ∉ matchedMinus M := by
  simp [unmatchedMinus, matchedMinus, Prod.exists]

/-- For a system matching `M`, $|\partial \mathcal{M}^+| = |M|$. -/
theorem IsSystemMatching.card_matchedPlus [DecidableEq V] {D : Digraph V} {M : Finset (V × V)}
    (hM : IsSystemMatching D M) : (matchedPlus M).card = M.card :=
  Finset.card_image_of_injOn fun _ h₁ _ h₂ h ↦ hM.eq_of_fst_eq h₁ h₂ h

/-- For a system matching `M`, $|\partial \mathcal{M}^-| = |M|$. -/
theorem IsSystemMatching.card_matchedMinus [DecidableEq V] {D : Digraph V} {M : Finset (V × V)}
    (hM : IsSystemMatching D M) : (matchedMinus M).card = M.card :=
  Finset.card_image_of_injOn fun _ h₁ _ h₂ h ↦ hM.eq_of_snd_eq h₁ h₂ h

/-- The cardinality of any system matching on a finite vertex type is at most $|V|$. -/
theorem IsSystemMatching.card_le_card_univ [Fintype V] {D : Digraph V} {M : Finset (V × V)}
    (hM : IsSystemMatching D M) : M.card ≤ Fintype.card V := by
  classical rw [← hM.card_matchedPlus]; exact Finset.card_le_univ _

/-- For a system matching `M`, $|\delta \mathcal{M}| = |V| - |M|$. -/
theorem IsSystemMatching.card_unmatchedPlus [Fintype V] [DecidableEq V] {D : Digraph V}
    {M : Finset (V × V)} (hM : IsSystemMatching D M) :
    (unmatchedPlus M).card = Fintype.card V - M.card := by
  rw [unmatchedPlus_def, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    hM.card_matchedPlus]

/-- For a system matching `M`, $|\mathcal{V}^- \setminus \partial \mathcal{M}^-| = |V| - |M|$. -/
theorem IsSystemMatching.card_unmatchedMinus [Fintype V] [DecidableEq V] {D : Digraph V}
    {M : Finset (V × V)} (hM : IsSystemMatching D M) :
    (unmatchedMinus M).card = Fintype.card V - M.card := by
  rw [unmatchedMinus_def, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    hM.card_matchedMinus]

/-- For any system matching `M`, `(unmatchedPlus M).card = (unmatchedMinus M).card`. -/
theorem IsSystemMatching.card_unmatchedPlus_eq_card_unmatchedMinus [Fintype V] [DecidableEq V]
    {D : Digraph V} {M : Finset (V × V)} (hM : IsSystemMatching D M) :
    (unmatchedPlus M).card = (unmatchedMinus M).card := by
  rw [hM.card_unmatchedPlus, hM.card_unmatchedMinus]

/-- Hall-type upper bound on system matching cardinality: if every out-neighbor of $S \subseteq V$
lies in $T \subseteq V$, then any system matching `M` of `D` has $|M| \le |V \setminus S| + |T|$. -/
theorem IsSystemMatching.card_le_of_outAdj_mem [Fintype V] [DecidableEq V] {D : Digraph V}
    {M : Finset (V × V)} (hM : IsSystemMatching D M) (S T : Finset V)
    (hST : ∀ u ∈ S, ∀ v, D.Adj u v → v ∈ T) :
    M.card ≤ (Finset.univ \ S).card + T.card := by
  let M₁ := M.filter fun e ↦ e.1 ∈ S
  let M₂ := M.filter fun e ↦ e.1 ∉ S
  have hM₁ : IsSystemMatching D M₁ := hM.subset (Finset.filter_subset _ M)
  have hM₂ : IsSystemMatching D M₂ := hM.subset (Finset.filter_subset _ M)
  have hsplit : M.card = M₂.card + M₁.card := by
    rw [add_comm]; exact (Finset.card_filter_add_card_filter_not _).symm
  have h₁ : M₁.card ≤ T.card := by
    rw [← hM₁.card_matchedMinus]
    refine Finset.card_le_card fun v hv ↦ ?_
    obtain ⟨u, huv⟩ := mem_matchedMinus.mp hv
    rw [Finset.mem_filter] at huv
    exact hST u huv.2 v (hM.adj huv.1)
  have h₂ : M₂.card ≤ (Finset.univ \ S).card := by
    rw [← hM₂.card_matchedPlus]
    refine Finset.card_le_card fun u hu ↦ ?_
    obtain ⟨v, huv⟩ := mem_matchedPlus.mp hu
    rw [Finset.mem_filter] at huv
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huv.2⟩
  omega

/-- Inserting an arc `(u, v)` from an unmatched tail `u ∈ unmatchedPlus M` to an unmatched head
`v ∈ unmatchedMinus M` produces a valid system matching of size `M.card + 1` with strictly smaller
unmatched sets. -/
theorem IsSystemMatching.insert_of_mem_unmatchedPlus_of_mem_unmatchedMinus [Fintype V]
    [DecidableEq V] {D : Digraph V} {M : Finset (V × V)} (hM : IsSystemMatching D M)
    {u v : V} (hu : u ∈ unmatchedPlus M) (hv : v ∈ unmatchedMinus M) (hadj : D.Adj u v) :
    IsSystemMatching D (insert (u, v) M) ∧ (insert (u, v) M).card = M.card + 1 := by
  rw [mem_unmatchedPlus, mem_matchedPlus, not_exists] at hu
  rw [mem_unmatchedMinus, mem_matchedMinus, not_exists] at hv
  refine ⟨⟨?_, ?_, ?_⟩, Finset.card_insert_of_notMem (hu v)⟩
  · intro e he; rcases Finset.mem_insert.mp he with rfl | he; exacts [hadj, hM.adj he]
  · intro e₁ h₁ e₂ h₂ hfst
    rcases Finset.mem_insert.mp h₁ with rfl | h₁ <;> rcases Finset.mem_insert.mp h₂ with rfl | h₂
    · rfl
    · exact False.elim (hu e₂.2 (by change ((u, v).1, e₂.2) ∈ M; rw [hfst]; exact h₂))
    · exact False.elim (hu e₁.2 (by change ((u, v).1, e₁.2) ∈ M; rw [← hfst]; exact h₁))
    · exact hM.eq_of_fst_eq h₁ h₂ hfst
  · intro e₁ h₁ e₂ h₂ hsnd
    rcases Finset.mem_insert.mp h₁ with rfl | h₁ <;> rcases Finset.mem_insert.mp h₂ with rfl | h₂
    · rfl
    · exact False.elim (hv e₂.1 (by change (e₂.1, (u, v).2) ∈ M; rw [hsnd]; exact h₂))
    · exact False.elim (hv e₁.1 (by change (e₁.1, (u, v).2) ∈ M; rw [← hsnd]; exact h₁))
    · exact hM.eq_of_snd_eq h₁ h₂ hsnd

/-- Inserting `(u, v)` into `M` erases `u` from `unmatchedPlus M`. -/
theorem unmatchedPlus_insert [Fintype V] [DecidableEq V] (M : Finset (V × V)) (u v : V) :
    unmatchedPlus (insert (u, v) M) = (unmatchedPlus M).erase u := by
  ext x
  simp only [mem_unmatchedPlus, mem_matchedPlus, Finset.mem_insert, Finset.mem_erase,
    Prod.mk.injEq, not_exists, not_or, not_and]
  refine ⟨fun h ↦ ⟨fun hxu ↦ h v |>.1 hxu rfl, fun w hw ↦ (h w).2 hw⟩,
    fun ⟨hne, h⟩ w ↦ ⟨fun hxu _ ↦ hne hxu, h w⟩⟩

/-- Inserting `(u, v)` into `M` erases `v` from `unmatchedMinus M`. -/
theorem unmatchedMinus_insert [Fintype V] [DecidableEq V] (M : Finset (V × V)) (u v : V) :
    unmatchedMinus (insert (u, v) M) = (unmatchedMinus M).erase v := by
  ext x
  simp only [mem_unmatchedMinus, mem_matchedMinus, Finset.mem_insert, Finset.mem_erase,
    Prod.mk.injEq, not_exists, not_or, not_and]
  refine ⟨fun h ↦ ⟨fun hxv ↦ (h u).1 rfl hxv, fun w hw ↦ (h w).2 hw⟩,
    fun ⟨hne, h⟩ w ↦ ⟨fun _ hxv ↦ hne hxv, h w⟩⟩

/-- A system matching `M` of `D` is a maximum (cardinality) system matching $\mathcal{M}$ if no
system matching of `D` has strictly larger cardinality. -/
def IsMaxSystemMatching (D : Digraph V) (M : Finset (V × V)) : Prop :=
  IsSystemMatching D M ∧ ∀ M', IsSystemMatching D M' → M'.card ≤ M.card

/-- Definitional unfolding of `IsMaxSystemMatching`. -/
lemma isMaxSystemMatching_def (D : Digraph V) (M : Finset (V × V)) :
    IsMaxSystemMatching D M =
      (IsSystemMatching D M ∧ ∀ M', IsSystemMatching D M' → M'.card ≤ M.card) := rfl

/-- Logical equivalence unfolding `IsMaxSystemMatching`. -/
@[simp, grind =] theorem isMaxSystemMatching_iff {D : Digraph V} {M : Finset (V × V)} :
    IsMaxSystemMatching D M ↔
      IsSystemMatching D M ∧ ∀ M', IsSystemMatching D M' → M'.card ≤ M.card := .rfl

/-- Every maximum system matching is a system matching. -/
theorem IsMaxSystemMatching.isSystemMatching {D : Digraph V} {M : Finset (V × V)}
    (hM : IsMaxSystemMatching D M) : IsSystemMatching D M := hM.1

/-- Every system matching has cardinality at most that of any maximum system matching. -/
theorem IsMaxSystemMatching.card_le {D : Digraph V} {M M' : Finset (V × V)}
    (hM : IsMaxSystemMatching D M) (hM' : IsSystemMatching D M') : M'.card ≤ M.card := hM.2 M' hM'

/-- Every finite digraph admits a maximum system matching. -/
theorem exists_isMaxSystemMatching [Finite V] (D : Digraph V) :
    ∃ M : Finset (V × V), IsMaxSystemMatching D M := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S : Finset (Finset (V × V)) := Finset.univ.filter (IsSystemMatching D)
  have hS : S.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, isSystemMatching_empty D⟩⟩
  obtain ⟨M, hMS, hmax⟩ := S.exists_max_image Finset.card hS
  exact ⟨M, (Finset.mem_filter.mp hMS).2,
    fun M' hM' ↦ hmax M' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hM'⟩)⟩

/-- Any two maximum system matchings of `D` have the same cardinality. -/
theorem IsMaxSystemMatching.card_eq_of_isMaxSystemMatching {D : Digraph V}
    {M₁ M₂ : Finset (V × V)} (h₁ : IsMaxSystemMatching D M₁) (h₂ : IsMaxSystemMatching D M₂) :
    M₁.card = M₂.card := le_antisymm (h₂.2 M₁ h₁.1) (h₁.2 M₂ h₂.1)

/-- Any system matching of the same cardinality as a maximum system matching is also maximum. -/
theorem IsMaxSystemMatching.of_isSystemMatching_of_card_eq {D : Digraph V}
    {M M' : Finset (V × V)} (hM : IsMaxSystemMatching D M) (hM' : IsSystemMatching D M')
    (hcard : M'.card = M.card) : IsMaxSystemMatching D M' :=
  ⟨hM', fun M'' hM'' ↦ hcard ▸ hM.2 M'' hM''⟩

/-- A maximum system matching is not a strict subset of any other system matching. -/
theorem IsMaxSystemMatching.not_ssubset_of_isSystemMatching {D : Digraph V}
    {M M' : Finset (V × V)} (hM : IsMaxSystemMatching D M) (hM' : IsSystemMatching D M') :
    ¬ M ⊂ M' := fun hss ↦ Nat.not_lt.mpr (hM.2 M' hM') (Finset.card_lt_card hss)

end Matchings

/-! ### 3. Auxiliary Graph $\Gamma^{\mathcal{M}}$, Alternating Swaps, and XOR Operator $\oplus$ -/

section AuxBipartiteDigraph
variable {V : Type*}

/-- The auxiliary directed bipartite graph $\Gamma^{\mathcal{M}}$ associated to `D` and `M`:
non-matching edges $\mathcal{E}_\Gamma \setminus \mathcal{M}$ keep their orientation
$\mathcal{V}^+ \to \mathcal{V}^-$ (`Sum.inl u → Sum.inr v` for `D.Adj u v ∧ (u, v) ∉ M`), and
matching edges in `M` are reversed to point $\mathcal{V}^- \to \mathcal{V}^+$
(`Sum.inr v → Sum.inl u` for `(u, v) ∈ M`). -/
def auxBipartiteDigraph (D : Digraph V) (M : Finset (V × V)) : Digraph (V ⊕ V) where
  Adj x y := match x, y with
    | .inl u, .inr v => D.Adj u v ∧ (u, v) ∉ M | .inr v, .inl u => (u, v) ∈ M
    | .inl _, .inl _ => False | .inr _, .inr _ => False

/-- Definitional unfolding of `auxBipartiteDigraph`. -/
lemma auxBipartiteDigraph_def (D : Digraph V) (M : Finset (V × V)) :
    auxBipartiteDigraph D M =
      { Adj := fun x y ↦ match x, y with
          | .inl u, .inr v => D.Adj u v ∧ (u, v) ∉ M | .inr v, .inl u => (u, v) ∈ M
          | .inl _, .inl _ => False | .inr _, .inr _ => False } := rfl

/-- Adjacency characterization for `auxBipartiteDigraph`. -/
@[simp, grind =] theorem auxBipartiteDigraph_adj (D : Digraph V) (M : Finset (V × V))
    (x y : V ⊕ V) :
    (auxBipartiteDigraph D M).Adj x y ↔ match x, y with
      | .inl u, .inr v => D.Adj u v ∧ (u, v) ∉ M | .inr v, .inl u => (u, v) ∈ M
      | .inl _, .inl _ => False | .inr _, .inr _ => False := .rfl

/-- Forward non-matching arc in `auxBipartiteDigraph D M` from `Sum.inl u` to `Sum.inr v`. -/
theorem auxBipartiteDigraph_adj_inl_inr (D : Digraph V) (M : Finset (V × V)) (u v : V) :
    (auxBipartiteDigraph D M).Adj (Sum.inl u) (Sum.inr v) ↔ D.Adj u v ∧ (u, v) ∉ M := .rfl

/-- Reversed matching arc in `auxBipartiteDigraph D M` from `Sum.inr v` to `Sum.inl u`. -/
theorem auxBipartiteDigraph_adj_inr_inl (D : Digraph V) (M : Finset (V × V)) (v u : V) :
    (auxBipartiteDigraph D M).Adj (Sum.inr v) (Sum.inl u) ↔ (u, v) ∈ M := .rfl

/-- Decidability of adjacency in `auxBipartiteDigraph D M`. -/
instance instDecidableRelAuxBipartiteDigraphAdj [DecidableEq V] (D : Digraph V)
    [DecidableRel D.Adj] (M : Finset (V × V)) :
    DecidableRel (auxBipartiteDigraph D M).Adj
  | .inl u, .inr v => inferInstanceAs (Decidable (D.Adj u v ∧ (u, v) ∉ M))
  | .inr v, .inl u => inferInstanceAs (Decidable ((u, v) ∈ M))
  | .inl _, .inl _ => isFalse id
  | .inr _, .inr _ => isFalse id

/-- The symmetric-difference (XOR) operator $\underline{\mathcal{M}} \oplus \mathcal{P}$. -/
def xorMatching [DecidableEq V] (M P : Finset (V × V)) : Finset (V × V) := symmDiff M P

/-- Definitional unfolding of `xorMatching`. -/
lemma xorMatching_def [DecidableEq V] (M P : Finset (V × V)) :
    xorMatching M P = symmDiff M P := rfl

/-- Membership characterization for `xorMatching`. -/
@[simp, grind =] theorem mem_xorMatching [DecidableEq V] {M P : Finset (V × V)} {e : V × V} :
    e ∈ xorMatching M P ↔ (e ∈ M ∧ e ∉ P) ∨ (e ∈ P ∧ e ∉ M) := by
  simp [xorMatching, Finset.mem_symmDiff]

/-- Applying `xorMatching M` twice cancels on the left. -/
@[simp] theorem xorMatching_xorMatching_cancel_left [DecidableEq V] (M P : Finset (V × V)) :
    xorMatching M (xorMatching M P) = P := symmDiff_symmDiff_cancel_left M P

/-- The elementary 2-edge alternating swap along `Sum.inl u₀ → Sum.inr v → Sum.inl u₁` in
$\Gamma^{\mathcal{M}}$, replacing `(u₁, v)` by `(u₀, v)`. -/
def swapMatching [DecidableEq V] (M : Finset (V × V)) (v u₀ u₁ : V) : Finset (V × V) :=
  insert (u₀, v) (M.erase (u₁, v))

/-- Definitional unfolding of `swapMatching`. -/
lemma swapMatching_def [DecidableEq V] (M : Finset (V × V)) (v u₀ u₁ : V) :
    swapMatching M v u₀ u₁ = insert (u₀, v) (M.erase (u₁, v)) := rfl

/-- If `u₀` is unmatched in $\mathcal{V}^+$ and `(u₁, v) ∈ M`, then `u₀ ≠ u₁`. -/
theorem ne_of_mem_unmatchedPlus_of_mem [Fintype V] [DecidableEq V] {M : Finset (V × V)}
    {v u₀ u₁ : V} (hu₀ : u₀ ∈ unmatchedPlus M) (hmem : (u₁, v) ∈ M) : u₀ ≠ u₁ := by
  rintro rfl; rw [mem_unmatchedPlus, mem_matchedPlus] at hu₀; exact hu₀ ⟨v, hmem⟩

/-- If `u₀` is unmatched in $\mathcal{V}^+$, then `(u₀, v) ∉ M` for every `v`. -/
theorem notMem_of_mem_unmatchedPlus [Fintype V] [DecidableEq V] {M : Finset (V × V)}
    {u₀ : V} (hu₀ : u₀ ∈ unmatchedPlus M) (v : V) : (u₀, v) ∉ M := by
  rw [mem_unmatchedPlus, mem_matchedPlus, not_exists] at hu₀; exact hu₀ v

/-- The 2-edge alternating swap `swapMatching M v u₀ u₁` coincides with
`xorMatching M {(u₁, v), (u₀, v)}`. -/
theorem swapMatching_eq_xorMatching [Fintype V] [DecidableEq V] {M : Finset (V × V)}
    {v u₀ u₁ : V} (hu₀ : u₀ ∈ unmatchedPlus M) (hmem : (u₁, v) ∈ M) :
    swapMatching M v u₀ u₁ = xorMatching M {(u₁, v), (u₀, v)} := by
  have hnotMem : (u₀, v) ∉ M := notMem_of_mem_unmatchedPlus hu₀ v
  ext e; simp only [swapMatching, Finset.mem_insert, Finset.mem_erase, mem_xorMatching,
    Finset.mem_singleton]; grind

/-- Performing a 2-edge alternating swap from `u₀ ∈ unmatchedPlus M` along `D.Adj u₀ v` and
`(u₁, v) ∈ M` produces a valid system matching. -/
theorem isSystemMatching_swapMatching [Fintype V] [DecidableEq V] {D : Digraph V}
    {M : Finset (V × V)} (hM : IsSystemMatching D M) {v u₀ u₁ : V}
    (hu₀ : u₀ ∈ unmatchedPlus M) (hadj : D.Adj u₀ v) (hmem : (u₁, v) ∈ M) :
    IsSystemMatching D (swapMatching M v u₀ u₁) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he; rcases Finset.mem_insert.mp he with rfl | he
    exacts [hadj, hM.adj (Finset.mem_of_mem_erase he)]
  · intro e₁ h₁ e₂ h₂ hfst
    rcases Finset.mem_insert.mp h₁ with rfl | h₁ <;> rcases Finset.mem_insert.mp h₂ with rfl | h₂
    · rfl
    · exact False.elim (notMem_of_mem_unmatchedPlus hu₀ e₂.2
        (by change ((u₀, v).1, e₂.2) ∈ M; rw [hfst]; exact Finset.mem_of_mem_erase h₂))
    · exact False.elim (notMem_of_mem_unmatchedPlus hu₀ e₁.2
        (by change ((u₀, v).1, e₁.2) ∈ M; rw [← hfst]; exact Finset.mem_of_mem_erase h₁))
    · exact hM.eq_of_fst_eq (Finset.mem_of_mem_erase h₁) (Finset.mem_of_mem_erase h₂) hfst
  · intro e₁ h₁ e₂ h₂ hsnd
    rcases Finset.mem_insert.mp h₁ with rfl | h₁ <;> rcases Finset.mem_insert.mp h₂ with rfl | h₂
    · rfl
    · exact False.elim ((Finset.mem_erase.mp h₂).1
        (hM.eq_of_snd_eq (Finset.mem_of_mem_erase h₂) hmem hsnd.symm))
    · exact False.elim ((Finset.mem_erase.mp h₁).1
        (hM.eq_of_snd_eq (Finset.mem_of_mem_erase h₁) hmem hsnd))
    · exact hM.eq_of_snd_eq (Finset.mem_of_mem_erase h₁) (Finset.mem_of_mem_erase h₂) hsnd

/-- A 2-edge alternating swap preserves the cardinality of the matching. -/
theorem card_swapMatching [Fintype V] [DecidableEq V] {M : Finset (V × V)} {v u₀ u₁ : V}
    (hu₀ : u₀ ∈ unmatchedPlus M) (hmem : (u₁, v) ∈ M) :
    (swapMatching M v u₀ u₁).card = M.card := by
  have hnotMem : (u₀, v) ∉ M.erase (u₁, v) :=
    fun h ↦ notMem_of_mem_unmatchedPlus hu₀ v (Finset.mem_of_mem_erase h)
  rw [swapMatching, Finset.card_insert_of_notMem hnotMem, Finset.card_erase_of_mem hmem,
    Nat.sub_add_cancel (Finset.card_pos.mpr ⟨(u₁, v), hmem⟩)]

/-- A 2-edge alternating swap preserves the set of matched head nodes $\partial \mathcal{M}^-$. -/
theorem matchedMinus_swapMatching [DecidableEq V] {M : Finset (V × V)} {v u₀ u₁ : V}
    (hmem : (u₁, v) ∈ M) : matchedMinus (swapMatching M v u₀ u₁) = matchedMinus M := by
  ext y; simp only [mem_matchedMinus, swapMatching, Finset.mem_insert, Finset.mem_erase]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, h | ⟨_, huy⟩⟩
    · injection h with _ hyv; exact hyv ▸ ⟨u₁, hmem⟩
    · exact ⟨u, huy⟩
  · rintro ⟨u, huy⟩
    by_cases hyv : y = v
    · exact hyv ▸ ⟨u₀, .inl rfl⟩
    · exact ⟨u, .inr ⟨fun h ↦ hyv (Prod.ext_iff.mp h).2, huy⟩⟩

/-- A 2-edge alternating swap preserves the set of unmatched head nodes in $\mathcal{V}^-$. -/
theorem unmatchedMinus_swapMatching [Fintype V] [DecidableEq V] {M : Finset (V × V)}
    {v u₀ u₁ : V} (hmem : (u₁, v) ∈ M) :
    unmatchedMinus (swapMatching M v u₀ u₁) = unmatchedMinus M := by
  rw [unmatchedMinus_def, unmatchedMinus_def, matchedMinus_swapMatching hmem]

/-- A 2-edge alternating swap replaces `u₁` by `u₀` in $\partial \mathcal{M}^+$. -/
theorem matchedPlus_swapMatching [DecidableEq V] {D : Digraph V} {M : Finset (V × V)}
    (hM : IsSystemMatching D M) {v u₀ u₁ : V} (hmem : (u₁, v) ∈ M) :
    matchedPlus (swapMatching M v u₀ u₁) = insert u₀ ((matchedPlus M).erase u₁) := by
  ext u; simp only [mem_matchedPlus, swapMatching, Finset.mem_insert, Finset.mem_erase]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, h | ⟨hne, huy⟩⟩
    · injection h with huu₀ _; exact .inl huu₀
    · refine .inr ⟨?_, ⟨y, huy⟩⟩
      rintro rfl; exact hne (Prod.ext rfl (hM.snd_eq_of_mem huy hmem))
  · rintro (rfl | ⟨hne, ⟨y, huy⟩⟩)
    · exact ⟨v, .inl rfl⟩
    · exact ⟨y, .inr ⟨fun h ↦ hne (Prod.ext_iff.mp h).1, huy⟩⟩

/-- A 2-edge alternating swap replaces `u₀` by `u₁` in $\delta \mathcal{M}$. -/
theorem unmatchedPlus_swapMatching [Fintype V] [DecidableEq V] {D : Digraph V}
    {M : Finset (V × V)} (hM : IsSystemMatching D M) {v u₀ u₁ : V}
    (hu₀ : u₀ ∈ unmatchedPlus M) (hmem : (u₁, v) ∈ M) :
    unmatchedPlus (swapMatching M v u₀ u₁) = insert u₁ ((unmatchedPlus M).erase u₀) := by
  have hu₁ : u₁ ∈ matchedPlus M := mem_matchedPlus.mpr ⟨v, hmem⟩
  have hu₀' : u₀ ∉ matchedPlus M := mem_unmatchedPlus.mp hu₀
  ext u; simp only [Finset.mem_insert, Finset.mem_erase, mem_unmatchedPlus,
    matchedPlus_swapMatching hM hmem]; grind

/-- Performing the inverse 2-edge alternating swap recovers the original matching `M`. -/
theorem swapMatching_swapMatching [Fintype V] [DecidableEq V] {M : Finset (V × V)}
    {v u₀ u₁ : V} (hu₀ : u₀ ∈ unmatchedPlus M) (hmem : (u₁, v) ∈ M) :
    swapMatching (swapMatching M v u₀ u₁) v u₁ u₀ = M := by
  have hnotMem : (u₀, v) ∉ M.erase (u₁, v) :=
    fun h ↦ notMem_of_mem_unmatchedPlus hu₀ v (Finset.mem_of_mem_erase h)
  rw [swapMatching, swapMatching, Finset.erase_insert hnotMem, Finset.insert_erase hmem]

private lemma reflTransGen_auxBipartiteDigraph_swapMatching_of_reflTransGen [Fintype V]
    [DecidableEq V] {D : Digraph V} {M : Finset (V × V)} (hM : IsSystemMatching D M)
    {v u₀ u₁ : V} (hu₀ : u₀ ∈ unmatchedPlus M) (hmem : (u₁, v) ∈ M)
    {x : V ⊕ V} (h : ReflTransGen (auxBipartiteDigraph D M).Adj (Sum.inl u₀) x) :
    ReflTransGen (auxBipartiteDigraph D (swapMatching M v u₀ u₁)).Adj (Sum.inl u₁) x := by
  have hne : u₀ ≠ u₁ := ne_of_mem_unmatchedPlus_of_mem hu₀ hmem
  have hu₁v_notMem : (u₁, v) ∉ swapMatching M v u₀ u₁ := by simp [swapMatching, hne.symm]
  have hstep₁ : (auxBipartiteDigraph D (swapMatching M v u₀ u₁)).Adj (Sum.inl u₁) (Sum.inr v) :=
    ⟨hM.adj_of_mem hmem, hu₁v_notMem⟩
  have hstep₂ : (auxBipartiteDigraph D (swapMatching M v u₀ u₁)).Adj (Sum.inr v) (Sum.inl u₀) := by
    simp [swapMatching]
  have hreach_v := ReflTransGen.single hstep₁
  have hreach_u₀ := hreach_v.tail hstep₂
  induction h with
  | refl => exact hreach_u₀
  | @tail y z _ hyz ih =>
    cases y with
    | inl a =>
      cases z with
      | inl b => exact False.elim hyz
      | inr b =>
        by_cases hab : (a, b) = (u₀, v)
        · injection hab with _ hbv; exact hbv ▸ hreach_v
        · exact ih.tail (show (auxBipartiteDigraph D _).Adj (.inl a) (.inr b) from
            ⟨hyz.1, by simp [swapMatching, hab, hyz.2]⟩)
    | inr b =>
      cases z with
      | inl a =>
        by_cases hab : (a, b) = (u₁, v)
        · injection hab with hau₁ _; exact hau₁ ▸ .refl
        · exact ih.tail (show (auxBipartiteDigraph D _).Adj (.inr b) (.inl a) from
            Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hab, hyz⟩))
      | inr a => exact False.elim hyz

/-- Reachability invariance under a 2-edge alternating swap: in the auxiliary graph of
`swapMatching M v u₀ u₁`, `Sum.inl u₁` reaches the exact same set of vertices in `V ⊕ V` as
`Sum.inl u₀` reaches in `auxBipartiteDigraph D M`. -/
theorem reflTransGen_auxBipartiteDigraph_swapMatching_iff [Fintype V] [DecidableEq V]
    {D : Digraph V} {M : Finset (V × V)} (hM : IsSystemMatching D M) {v u₀ u₁ : V}
    (hu₀ : u₀ ∈ unmatchedPlus M) (hadj : D.Adj u₀ v) (hmem : (u₁, v) ∈ M) (x : V ⊕ V) :
    ReflTransGen (auxBipartiteDigraph D (swapMatching M v u₀ u₁)).Adj (Sum.inl u₁) x ↔
      ReflTransGen (auxBipartiteDigraph D M).Adj (Sum.inl u₀) x := by
  refine ⟨fun h ↦ ?_,
    reflTransGen_auxBipartiteDigraph_swapMatching_of_reflTransGen hM hu₀ hmem⟩
  have hM' := isSystemMatching_swapMatching hM hu₀ hadj hmem
  have hu₁' : u₁ ∈ unmatchedPlus (swapMatching M v u₀ u₁) := by
    rw [unmatchedPlus_swapMatching hM hu₀ hmem]; exact Finset.mem_insert_self u₁ _
  have hmem₀ : (u₀, v) ∈ swapMatching M v u₀ u₁ := Finset.mem_insert_self (u₀, v) _
  have h' := reflTransGen_auxBipartiteDigraph_swapMatching_of_reflTransGen hM' hu₁' hmem₀ h
  rwa [swapMatching_swapMatching hu₀ hmem] at h'

end AuxBipartiteDigraph

/-! ### 4. Contractions $\mathcal{C}_j$ and Closure Properties -/

section Contractions
variable {V : Type*}

/-- The contraction $\mathcal{C}_j \subseteq \mathcal{V}^+$ associated to `u : V`, defined as the
set of state nodes $w \in \mathcal{V}^+$ reachable from `Sum.inl u` in `auxBipartiteDigraph D M`. -/
def contractionSet (D : Digraph V) (M : Finset (V × V)) (u : V) : Set V :=
  {w : V | ReflTransGen (auxBipartiteDigraph D M).Adj (Sum.inl u) (Sum.inl w)}

/-- Definitional unfolding of `contractionSet`. -/
lemma contractionSet_def (D : Digraph V) (M : Finset (V × V)) (u : V) :
    contractionSet D M u =
      {w : V | ReflTransGen (auxBipartiteDigraph D M).Adj (Sum.inl u) (Sum.inl w)} := rfl

/-- Membership characterization for `contractionSet`. -/
@[simp, grind =] theorem mem_contractionSet {D : Digraph V} {M : Finset (V × V)} {u w : V} :
    w ∈ contractionSet D M u ↔
      ReflTransGen (auxBipartiteDigraph D M).Adj (Sum.inl u) (Sum.inl w) := .rfl

/-- Every vertex belongs to its own contraction set. -/
theorem self_mem_contractionSet (D : Digraph V) (M : Finset (V × V)) (u : V) :
    u ∈ contractionSet D M u := .refl

/-- The contraction $\mathcal{C}_j$ as a `Finset V` on a finite vertex type. -/
noncomputable def contractionFinset [Fintype V] (D : Digraph V) (M : Finset (V × V)) (u : V) :
    Finset V := by classical exact Finset.univ.filter fun w ↦ w ∈ contractionSet D M u

/-- Definitional unfolding of `contractionFinset`. -/
lemma contractionFinset_def [Fintype V] (D : Digraph V) (M : Finset (V × V)) (u : V) :
    contractionFinset D M u =
      by classical exact Finset.univ.filter fun w ↦ w ∈ contractionSet D M u := rfl

/-- Membership characterization for `contractionFinset`. -/
@[simp, grind =] theorem mem_contractionFinset [Fintype V] {D : Digraph V} {M : Finset (V × V)}
    {u w : V} : w ∈ contractionFinset D M u ↔
      ReflTransGen (auxBipartiteDigraph D M).Adj (Sum.inl u) (Sum.inl w) := by
  classical simp [contractionFinset]

/-- Coercion of `contractionFinset D M u` to `Set V` is `contractionSet D M u`. -/
@[simp] theorem coe_contractionFinset [Fintype V] (D : Digraph V) (M : Finset (V × V)) (u : V) :
    (contractionFinset D M u : Set V) = contractionSet D M u := by ext w; simp

/-- Every vertex belongs to its own contraction finset. -/
theorem self_mem_contractionFinset [Fintype V] (D : Digraph V) (M : Finset (V × V)) (u : V) :
    u ∈ contractionFinset D M u := mem_contractionFinset.mpr .refl

/-- Every contraction finset is nonempty. -/
theorem contractionFinset_nonempty [Fintype V] (D : Digraph V) (M : Finset (V × V)) (u : V) :
    (contractionFinset D M u).Nonempty := ⟨u, self_mem_contractionFinset D M u⟩

/-- Every contraction finset has cardinality at least `1`. -/
theorem one_le_card_contractionFinset [Fintype V] (D : Digraph V) (M : Finset (V × V)) (u : V) :
    1 ≤ (contractionFinset D M u).card := (contractionFinset_nonempty D M u).card_pos

/-- The family of contractions $\{\mathcal{C}_1, \dots, \mathcal{C}_l\}$ indexed by
$u \in \delta \mathcal{M}$. -/
noncomputable def contractionFamily [Fintype V] [DecidableEq V] (D : Digraph V)
    (M : Finset (V × V)) : Finset (Finset V) := (unmatchedPlus M).image (contractionFinset D M)

/-- Definitional unfolding of `contractionFamily`. -/
lemma contractionFamily_def [Fintype V] [DecidableEq V] (D : Digraph V) (M : Finset (V × V)) :
    contractionFamily D M = (unmatchedPlus M).image (contractionFinset D M) := rfl

/-- Membership characterization for `contractionFamily`. -/
@[simp, grind =] theorem mem_contractionFamily [Fintype V] [DecidableEq V] {D : Digraph V}
    {M : Finset (V × V)} {C : Finset V} :
    C ∈ contractionFamily D M ↔ ∃ u ∈ unmatchedPlus M, contractionFinset D M u = C := by
  simp [contractionFamily]

/-- Reachability from `Sum.inl u` to `Sum.inr v` in `auxBipartiteDigraph D M` factors through a
contraction vertex `w ∈ contractionSet D M u` with `D.Adj w v ∧ (w, v) ∉ M`. -/
theorem reflTransGen_auxBipartiteDigraph_inl_inr_iff {D : Digraph V} {M : Finset (V × V)}
    {u v : V} :
    ReflTransGen (auxBipartiteDigraph D M).Adj (Sum.inl u) (Sum.inr v) ↔
      ∃ w ∈ contractionSet D M u, D.Adj w v ∧ (w, v) ∉ M := by
  refine ⟨fun h ↦ ?_, fun ⟨w, hw, hadj, hnotMem⟩ ↦ ?_⟩
  · cases h with
    | @tail y _ huy hyv =>
      cases y with
      | inl w => exact ⟨w, huy, hyv⟩
      | inr w => exact False.elim hyv
  · have hstep : (auxBipartiteDigraph D M).Adj (Sum.inl w) (Sum.inr v) := ⟨hadj, hnotMem⟩
    exact hw.tail hstep

/-- A node `w` belongs to `contractionSet D M u` iff either `w = u` or `w` is reached from some
`z ∈ contractionSet D M u` via `D.Adj z v ∧ (z, v) ∉ M` and `(w, v) ∈ M`. -/
theorem mem_contractionSet_iff_eq_or_exists {D : Digraph V} {M : Finset (V × V)} {u w : V} :
    w ∈ contractionSet D M u ↔
      w = u ∨ ∃ z ∈ contractionSet D M u, ∃ v, D.Adj z v ∧ (z, v) ∉ M ∧ (w, v) ∈ M := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · cases h with
    | refl => exact .inl rfl
    | @tail y _ huy hyw =>
      cases y with
      | inl v => exact False.elim hyw
      | inr v =>
        obtain ⟨z, hz, hadj, hnotMem⟩ := reflTransGen_auxBipartiteDigraph_inl_inr_iff.mp huy
        exact .inr ⟨z, hz, v, hadj, hnotMem, hyw⟩
  · rintro (rfl | ⟨z, hz, v, hadj, hnotMem, hmem⟩)
    · exact .refl
    · have hstep₁ : (auxBipartiteDigraph D M).Adj (Sum.inl z) (Sum.inr v) := ⟨hadj, hnotMem⟩
      have hstep₂ : (auxBipartiteDigraph D M).Adj (Sum.inr v) (Sum.inl w) := hmem
      exact (hz.tail hstep₁).tail hstep₂

/-- Two-step alternating-path closure rule for `contractionFinset D M u`. -/
theorem mem_contractionFinset_of_mem [Fintype V] {D : Digraph V} {M : Finset (V × V)}
    {u z v w : V} (hz : z ∈ contractionFinset D M u) (hadj : D.Adj z v)
    (hnotMem : (z, v) ∉ M) (hmem : (w, v) ∈ M) : w ∈ contractionFinset D M u :=
  mem_contractionFinset.mpr
    (mem_contractionSet_iff_eq_or_exists.mpr
      (.inr ⟨z, mem_contractionFinset.mp hz, v, hadj, hnotMem, hmem⟩))

/-- If $u \in C$ and $C$ is closed under two-step alternating transitions
$z \xrightarrow{\text{non-matching}} v \xrightarrow{\text{matching}} w$, then
$\mathcal{C}_u \subseteq C$. -/
theorem contractionFinset_subset_of_closed [Fintype V] {D : Digraph V} {M : Finset (V × V)}
    {u : V} {C : Finset V} (hu : u ∈ C)
    (hclosed : ∀ z ∈ C, ∀ v w, D.Adj z v → (z, v) ∉ M → (w, v) ∈ M → w ∈ C) :
    contractionFinset D M u ⊆ C := by
  intro w hw
  have hreach := mem_contractionFinset.mp hw
  suffices ∀ x : V ⊕ V, ReflTransGen (auxBipartiteDigraph D M).Adj (Sum.inl u) x →
      match x with
      | .inl a => a ∈ C
      | .inr v => ∃ z ∈ C, D.Adj z v ∧ (z, v) ∉ M from
    this (Sum.inl w) hreach
  intro x hx
  induction hx with
  | refl => exact hu
  | @tail y z _ hyz ih =>
    cases y with
    | inl a =>
      cases z with
      | inl b => exact False.elim hyz
      | inr v => exact ⟨a, ih, hyz.1, hyz.2⟩
    | inr v =>
      cases z with
      | inl b =>
        obtain ⟨a, ha, hadj, hnotMem⟩ := ih
        exact hclosed a ha v b hadj hnotMem hyz
      | inr b => exact False.elim hyz

/-- Every node `w ≠ u` in `contractionFinset D M u` is matched in $\partial \mathcal{M}^+$. -/
theorem mem_matchedPlus_of_mem_contractionFinset_of_ne [Fintype V] [DecidableEq V]
    {D : Digraph V} {M : Finset (V × V)} {u w : V}
    (hw : w ∈ contractionFinset D M u) (hne : w ≠ u) : w ∈ matchedPlus M := by
  rcases mem_contractionSet_iff_eq_or_exists.mp (mem_contractionFinset.mp hw) with
    rfl | ⟨_, _, v, _, _, hmem⟩
  exacts [False.elim (hne rfl), mem_matchedPlus.mpr ⟨v, hmem⟩]

/-- For any vertex `u`, all nodes in $\mathcal{C}_u \setminus \{u\}$ are matched in
$\partial \mathcal{M}^+$. -/
theorem sdiff_singleton_subset_matchedPlus [Fintype V] [DecidableEq V] (D : Digraph V)
    (M : Finset (V × V)) (u : V) : contractionFinset D M u \ {u} ⊆ matchedPlus M := by
  intro w hw; rw [Finset.mem_sdiff, Finset.mem_singleton] at hw
  exact mem_matchedPlus_of_mem_contractionFinset_of_ne hw.1 hw.2

/-- For any unmatched node $u \in \delta \mathcal{M}$,
$\mathcal{C}_u \cap \delta \mathcal{M} = \{u\}$. -/
theorem contractionFinset_inter_unmatchedPlus [Fintype V] [DecidableEq V] (D : Digraph V)
    (M : Finset (V × V)) {u : V} (hu : u ∈ unmatchedPlus M) :
    contractionFinset D M u ∩ unmatchedPlus M = {u} := by
  ext w; simp only [Finset.mem_inter, Finset.mem_singleton]
  refine ⟨fun ⟨hw, hw_unm⟩ ↦ ?_, ?_⟩
  · by_contra hne
    exact mem_unmatchedPlus.mp hw_unm (mem_matchedPlus_of_mem_contractionFinset_of_ne hw hne)
  · rintro rfl; exact ⟨self_mem_contractionFinset D M w, hu⟩

/-- Distinct unmatched nodes in $\delta \mathcal{M}$ generate distinct contractions. -/
theorem contractionFinset_injOn_unmatchedPlus [Fintype V] [DecidableEq V] (D : Digraph V)
    (M : Finset (V × V)) {u₁ u₂ : V} (hu₁ : u₁ ∈ unmatchedPlus M) (hu₂ : u₂ ∈ unmatchedPlus M)
    (h : contractionFinset D M u₁ = contractionFinset D M u₂) : u₁ = u₂ := by
  have h₁ := contractionFinset_inter_unmatchedPlus D M hu₁
  rw [h, contractionFinset_inter_unmatchedPlus D M hu₂] at h₁
  exact Finset.singleton_inj.mp h₁.symm

/-- The number of contractions in `contractionFamily D M` equals $|\delta \mathcal{M}|$. -/
theorem card_contractionFamily [Fintype V] [DecidableEq V] (D : Digraph V)
    (M : Finset (V × V)) : (contractionFamily D M).card = (unmatchedPlus M).card :=
  Finset.card_image_of_injOn fun _ hu₁ _ hu₂ h ↦
    contractionFinset_injOn_unmatchedPlus D M hu₁ hu₂ h

end Contractions

end Papers.arxiv_2105_10641
