module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yashar Talebirad, Ali Parsaee, Csongor Y.
   Szepesvari, Amirhossein Nadiri, Osmar Zaiane, "Toward a Theory of Hierarchical Memory for
   Language Agents", arXiv:2603.21564 (v1), https://arxiv.org/abs/2603.21564v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_21564.Defs
public import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Traversal Algorithms, Partition Coherence, Task Routing, and System Instantiations

Formalizes:

1. **Budget-constrained traversal algorithms** (Section 2.4 & Appendix D): Top-$k$ candidate
   selection (`topK`), greedy token-budget truncation (`budgetTruncate`), and all four traversal
   strategies—top-down refinement (`topDownRefinement`, Algorithm 1), collapsed search
   (`collapsedSearch`, Algorithm 2), reasoning-based navigation (`reasoningNavigation`,
   Algorithm 3), and multi-view parallel retrieval (`multiViewRetrieval`, Algorithm 4)—together
   with atom containment ($S \subseteq V_0$), strict token-budget compliance
   ($\sum_{u \in S} |\phi_c(u)| \le B$), and multi-hierarchy recall/precision laws.
2. **Affinity and $W$-coherence** (Appendix C): Partition decomposition of within-group and
   between-group pairs and the global mean sandwich $\mathbb{E}[W_{\mathrm{between}}] <
   \overline{W} < \mathbb{E}[W_{\mathrm{within}}]$ for $W$-coherent partitions.
3. **Task and agent hierarchy routing** (Appendix E): Local edge antitonicity criterion and
   composition invariance for capability-monotone routing $R : V_{\mathrm{task}} \to A$.
4. **Concrete non-vacuous system instantiations** (Section 3): Explicit 4-atom, 2-level
   hierarchical memory system with verified strict layer reduction, budget-compliant traversals,
   high-SS and low-SS representative distributions, $W$-coherent partition, and acyclic monotone
   task routing.

## Main declarations

- `budgetTruncate`, `budgetTruncate_subset`, and `budgetTruncate_sum_le`: greedy token-budget
  enforcement.
- `topK`, `topK_subset`, `topK_card_le`, `topK_card_eq_min`, and `topK_mem_score_le`:
  score-ranked top-$k$ candidate selection and optimality.
- `topDownRefinement`, `collapsedSearch`, `reasoningNavLoop`, `reasoningNavigation`, and
  `multiViewRetrieval`: Algorithms 1–4 of Appendix D with `*_subset_atoms` and `*_budget_le`
  guarantees.
- `multiView_union_recall`, `multiView_inter_falsePositives_le`, `multiView_inter_topK_score`,
  and `dualCoarsening_mispartition_iff`: multi-view recall/precision and dual-coarsening laws.
- `within_add_between_card`, `within_add_between_sum`, and `wCoherent_mean_sandwich`: affinity
  decomposition and coherence gap bounds.
- `IsMonotoneRouting.iff_edge_antitone`, `IsMonotoneRouting.comp`, `isAncestor_isPartialOrder`,
  and `exists_monotoneRouting_of_isAcyclic`: task-agent routing monotonicity theorems.
- `sampleHierarchy`, `exists_wCoherent_partition`, `exists_dualCoarsening_recovered_pair`, and
  `exists_acyclic_monotone_routing`: non-degenerate constructive system witnesses.

## Source correspondence

- `workshop_paper.tex` Section 2.4 (Traversal, lines 99–102)
- `workshop_paper.tex` Section 3 (Instantiation, lines 103–131)
- `workshop_paper.tex` Appendix C (Affinity and Coherence, lines 194–234)
- `workshop_paper.tex` Appendix D (Traversal Algorithms, lines 235–252)
- `workshop_paper.tex` Appendix E (Task and Agent Hierarchies, lines 253–261)

## Formalization Notes

- None in this module.
-/

public section

namespace Papers.arxiv_2603_21564

open scoped Papers.arxiv_2603_21564

section TraversalAlgorithms

universe u v w

/-- Greedily selects units from a ranked list `xs` while the cumulative token cost stays within
budget `B`. -/
def budgetTruncate {U : Type u} [DecidableEq U] (cost : U → ℕ) : List U → ℕ → Finset U
  | [], _ => ∅
  | u :: us, rem =>
      if cost u ≤ rem then
        insert u (budgetTruncate cost us (rem - cost u))
      else
        budgetTruncate cost us rem

/-- Every unit returned by `budgetTruncate` belongs to the input candidate list. -/
theorem budgetTruncate_subset {U : Type u} [DecidableEq U] (cost : U → ℕ) :
    ∀ (xs : List U) (B : ℕ), budgetTruncate cost xs B ⊆ xs.toFinset
  | [], _ => Finset.empty_subset _
  | u :: us, B => by
      simp only [budgetTruncate, List.toFinset_cons]
      split_ifs
      · exact Finset.insert_subset_insert u (budgetTruncate_subset cost us (B - cost u))
      · exact (budgetTruncate_subset cost us B).trans (Finset.subset_insert u _)

/-- **Token budget guarantee**: the sum of token costs of units selected by `budgetTruncate`
never exceeds `B`. -/
theorem budgetTruncate_sum_le {U : Type u} [DecidableEq U] (cost : U → ℕ) :
    ∀ (xs : List U) (B : ℕ), ∑ u ∈ budgetTruncate cost xs B, cost u ≤ B
  | [], B => by simp [budgetTruncate]
  | u :: us, B => by
      simp only [budgetTruncate]
      split_ifs with hcost
      · set S := budgetTruncate cost us (B - cost u)
        by_cases hu : u ∈ S
        · rw [Finset.insert_eq_of_mem hu]
          exact (budgetTruncate_sum_le cost us (B - cost u)).trans (Nat.sub_le B (cost u))
        · rw [Finset.sum_insert hu]
          have hih : ∑ x ∈ S, cost x ≤ B - cost u := budgetTruncate_sum_le cost us (B - cost u)
          omega
      · exact budgetTruncate_sum_le cost us B

/-- Top-$k$ candidate selection from a finite set `S` ordered by descending score `score`. -/
noncomputable def topK {α : Type u} [DecidableEq α] (S : Finset α) (score : α → ℝ) (k : ℕ) :
    Finset α := by
  classical
  exact ((S.toList.mergeSort fun a b ↦ decide (score b ≤ score a)).take k).toFinset

/-- Every element selected by `topK` belongs to `S`. -/
theorem topK_subset {α : Type u} [DecidableEq α] (S : Finset α) (score : α → ℝ) (k : ℕ) :
    topK S score k ⊆ S := by
  classical
  intro x hx
  rw [topK, List.mem_toFinset] at hx
  have hmem : x ∈ S.toList.mergeSort fun a b ↦ decide (score b ≤ score a) :=
    List.mem_of_mem_take hx
  rw [(List.mergeSort_perm S.toList _).mem_iff, Finset.mem_toList] at hmem
  exact hmem

/-- `topK` returns at most `k` elements. -/
theorem topK_card_le {α : Type u} [DecidableEq α] (S : Finset α) (score : α → ℝ) (k : ℕ) :
    (topK S score k).card ≤ k := by
  classical
  rw [topK]
  exact (List.toFinset_card_le _).trans (List.length_take_le k _)

/-- `topK` returns exact cardinality `min k S.card` (preserving deduplication). -/
theorem topK_card_eq_min {α : Type u} [DecidableEq α] (S : Finset α) (score : α → ℝ) (k : ℕ) :
    (topK S score k).card = min k S.card := by
  classical
  let xs := S.toList.mergeSort fun a b ↦ decide (score b ≤ score a)
  have hnodup_xs : xs.Nodup :=
    (List.mergeSort_perm S.toList _).nodup_iff.mpr (Finset.nodup_toList S)
  have hnodup_take : (xs.take k).Nodup := hnodup_xs.sublist (List.take_sublist k xs)
  rw [topK]
  change (xs.take k).toFinset.card = min k S.card
  rw [List.toFinset_card_of_nodup hnodup_take, List.length_take,
    (List.mergeSort_perm S.toList _).length_eq, Finset.length_toList]

/-- **Score dominance of `topK`**: every selected element in `topK S score k` has score at
least as high as every unselected element in `S \ topK S score k`. -/
theorem topK_mem_score_le {α : Type u} [DecidableEq α] (S : Finset α) (score : α → ℝ) (k : ℕ)
    {x y : α} (hx : x ∈ topK S score k) (hy : y ∈ S \ topK S score k) :
    score y ≤ score x := by
  classical
  let xs := S.toList.mergeSort fun a b ↦ decide (score b ≤ score a)
  have hpair : List.Pairwise (fun a b ↦ decide (score b ≤ score a) = true) xs :=
    List.pairwise_mergeSort
      (fun a b c hab hbc ↦ by
        simp only [decide_eq_true_eq] at hab hbc ⊢
        exact hbc.trans hab)
      (fun a b ↦ by
        simp only [Bool.or_eq_true, decide_eq_true_eq]
        exact le_total (score b) (score a))
      S.toList
  rw [← List.take_append_drop k xs, List.pairwise_append] at hpair
  rw [topK, List.mem_toFinset] at hx
  have hys := Finset.mem_sdiff.1 hy
  have hy_mem : y ∈ xs := by
    rw [(List.mergeSort_perm S.toList _).mem_iff, Finset.mem_toList]
    exact hys.1
  have hy_not_take : y ∉ xs.take k := fun hyk ↦ hys.2 (by rw [topK, List.mem_toFinset]; exact hyk)
  have hy_drop : y ∈ xs.drop k := by
    have hy_app : y ∈ xs.take k ++ xs.drop k := by rwa [List.take_append_drop]
    exact (List.mem_append.1 hy_app).resolve_left hy_not_take
  simpa only [decide_eq_true_eq] using hpair.2.2 x hx y hy_drop

/-- Helper performing the downward beam expansion loop of Algorithm 1 from level `ℓ` down to
level `0`. -/
noncomputable def topDownLoop {U : Type u} [DecidableEq U] {L : ℕ}
    (H : MemoryHierarchy U L) (score : U → ℝ) (beam : Fin (L + 1) → ℕ) :
    (ℓ : ℕ) → ℓ ≤ L → Finset U → Finset U
  | 0, _, S => S
  | ℓ + 1, hℓ, S =>
      let cand := S.biUnion fun v ↦ H.children ⟨ℓ, hℓ⟩ v
      let Snext := topK cand score (beam ⟨ℓ, by omega⟩)
      topDownLoop H score beam ℓ (by omega) Snext

/-- Every node maintained during `topDownLoop` at level `ℓ` belongs to `V_ℓ`. -/
theorem topDownLoop_subset_layer {U : Type u} [DecidableEq U] {L : ℕ}
    (H : MemoryHierarchy U L) (score : U → ℝ) (beam : Fin (L + 1) → ℕ) :
    ∀ (ℓ : ℕ) (hℓ : ℓ ≤ L) {S : Finset U},
      S ⊆ H.layerVertices ⟨ℓ, Nat.lt_succ_of_le hℓ⟩ →
      topDownLoop H score beam ℓ hℓ S ⊆ H.layerVertices 0
  | 0, _, _, hS => hS
  | ℓ + 1, hℓ, _, _ => by
      simp only [topDownLoop]
      refine topDownLoop_subset_layer H score beam ℓ (by omega) ?_
      refine (topK_subset _ _ _).trans ?_
      intro u hu
      rw [Finset.mem_biUnion] at hu
      obtain ⟨v, _, huv⟩ := hu
      exact H.children_subset ⟨ℓ, hℓ⟩ v huv

/-- **Algorithm 1: Top-down refinement** (H-MEM, xMemory). Initializes beam `S_L = Top-k_L(V_L)`
at the coarsest layer, iteratively expands children and prunes to `Top-k_ℓ`, and truncates `S_0`
to token budget `B`. -/
noncomputable def topDownRefinement {ι : Type u} {F : ι → Type v} {Tok : Type w}
    [DecidableEq (InfoUnit ι F Tok)] {L : ℕ}
    (H : MemoryHierarchy (InfoUnit ι F Tok) L) (score : InfoUnit ι F Tok → ℝ)
    (beam : Fin (L + 1) → ℕ) (B : ℕ) : Finset (InfoUnit ι F Tok) := by
  classical
  let sTop := topK (H.layerVertices (Fin.last L)) score (beam (Fin.last L))
  let sBase := topDownLoop H score beam L le_rfl sTop
  exact budgetTruncate (fun u ↦ u.tokenLen) sBase.toList B

/-- Top-down refinement returns a subset of base atoms $V_0$. -/
theorem topDownRefinement_subset_atoms {ι : Type u} {F : ι → Type v} {Tok : Type w}
    [DecidableEq (InfoUnit ι F Tok)] {L : ℕ}
    (H : MemoryHierarchy (InfoUnit ι F Tok) L) (score : InfoUnit ι F Tok → ℝ)
    (beam : Fin (L + 1) → ℕ) (B : ℕ) :
    topDownRefinement H score beam B ⊆ H.layerVertices 0 := by
  classical
  rw [topDownRefinement]
  refine (budgetTruncate_subset _ _ _).trans ?_
  intro u hu
  rw [List.mem_toFinset, Finset.mem_toList] at hu
  exact topDownLoop_subset_layer H score beam L le_rfl (topK_subset _ _ _) hu

/-- Top-down refinement satisfies the token budget $\sum_{u \in S} |\phi_c(u)| \le B$. -/
theorem topDownRefinement_budget_le {ι : Type u} {F : ι → Type v} {Tok : Type w}
    [DecidableEq (InfoUnit ι F Tok)] {L : ℕ}
    (H : MemoryHierarchy (InfoUnit ι F Tok) L) (score : InfoUnit ι F Tok → ℝ)
    (beam : Fin (L + 1) → ℕ) (B : ℕ) :
    ∑ u ∈ topDownRefinement H score beam B, u.tokenLen ≤ B := by
  classical
  rw [topDownRefinement]
  exact budgetTruncate_sum_le (fun u ↦ u.tokenLen)
    (topDownLoop H score beam L le_rfl
      (topK (H.layerVertices (Fin.last L)) score (beam (Fin.last L)))).toList B

/-- **Algorithm 2: Collapsed search** (RAPTOR). Pools all nodes across levels `0 .. L`, selects
the top-`k` nodes globally, expands non-leaves to their base atoms in $V_0$, and truncates to
token budget `B`. -/
noncomputable def collapsedSearch {ι : Type u} {F : ι → Type v} {Tok : Type w}
    [DecidableEq (InfoUnit ι F Tok)] {L : ℕ}
    (H : MemoryHierarchy (InfoUnit ι F Tok) L) (score : InfoUnit ι F Tok → ℝ)
    (k : ℕ) (B : ℕ) : Finset (InfoUnit ι F Tok) := by
  classical
  let pool : Finset (Fin (L + 1) × InfoUnit ι F Tok) :=
    Finset.univ.biUnion fun ℓ : Fin (L + 1) ↦ (H.layerVertices ℓ).image fun v ↦ (ℓ, v)
  let topNodes := topK pool (fun p ↦ score p.2) k
  let expanded := topNodes.biUnion fun p ↦ H.leafAtoms p.1.val (Nat.le_of_lt_succ p.1.isLt) p.2
  exact budgetTruncate (fun u ↦ u.tokenLen) expanded.toList B

/-- Collapsed search returns a subset of base atoms $V_0$. -/
theorem collapsedSearch_subset_atoms {ι : Type u} {F : ι → Type v} {Tok : Type w}
    [DecidableEq (InfoUnit ι F Tok)] {L : ℕ}
    (H : MemoryHierarchy (InfoUnit ι F Tok) L) (score : InfoUnit ι F Tok → ℝ)
    (k : ℕ) (B : ℕ) :
    collapsedSearch H score k B ⊆ H.layerVertices 0 := by
  classical
  rw [collapsedSearch]
  refine (budgetTruncate_subset _ _ _).trans ?_
  intro u hu
  rw [List.mem_toFinset, Finset.mem_toList, Finset.mem_biUnion] at hu
  obtain ⟨p, _, hup⟩ := hu
  exact H.leafAtoms_subset_base p.1.val (Nat.le_of_lt_succ p.1.isLt) p.2 hup

/-- Collapsed search satisfies the token budget $\sum_{u \in S} |\phi_c(u)| \le B$. -/
theorem collapsedSearch_budget_le {ι : Type u} {F : ι → Type v} {Tok : Type w}
    [DecidableEq (InfoUnit ι F Tok)] {L : ℕ}
    (H : MemoryHierarchy (InfoUnit ι F Tok) L) (score : InfoUnit ι F Tok → ℝ)
    (k : ℕ) (B : ℕ) :
    ∑ u ∈ collapsedSearch H score k B, u.tokenLen ≤ B := by
  classical
  rw [collapsedSearch]
  exact budgetTruncate_sum_le (fun u ↦ u.tokenLen)
    ((topK (Finset.univ.biUnion fun ℓ : Fin (L + 1) ↦
        (H.layerVertices ℓ).image fun v ↦ (ℓ, v)) (fun p ↦ score p.2) k).biUnion
      fun p ↦ H.leafAtoms p.1.val (Nat.le_of_lt_succ p.1.isLt) p.2).toList B

/-- Iterative navigation loop for Algorithm 3: while budget remains and fuel is positive, selects
a node from the active context via `select`; collects leaf atoms (`ℓ = 0`) if within remaining
token budget, or expands internal nodes into their child layer vertices. -/
def reasoningNavLoop {ι : Type u} {F : ι → Type v} {Tok : Type w}
    [DecidableEq (InfoUnit ι F Tok)] {L : ℕ}
    (H : MemoryHierarchy (InfoUnit ι F Tok) L)
    (select : Finset (Fin (L + 1) × InfoUnit ι F Tok) →
      Option (Fin (L + 1) × InfoUnit ι F Tok)) :
    ℕ → Finset (Fin (L + 1) × InfoUnit ι F Tok) →
      Finset (InfoUnit ι F Tok) → ℕ → Finset (InfoUnit ι F Tok)
  | 0, _, collected, _ => collected
  | fuel + 1, context, collected, rem =>
      if rem = 0 then collected
      else
        match select context with
        | none => collected
        | some p =>
            if hp : p ∈ context then
              let rest := context.erase p
              if h0 : p.1.val = 0 then
                if p.2.tokenLen ≤ rem ∧ p.2 ∉ collected then
                  reasoningNavLoop H select fuel rest
                    (insert p.2 collected) (rem - p.2.tokenLen)
                else
                  reasoningNavLoop H select fuel rest collected rem
              else
                let childIdx : Fin L := ⟨p.1.val - 1, by have := p.1.isLt; omega⟩
                let expanded := (H.children childIdx p.2).image fun w ↦ (childIdx.castSucc, w)
                reasoningNavLoop H select fuel (rest ∪ expanded) collected rem
            else collected

/-- Loop invariant for `reasoningNavLoop`: preserves atom containment in $V_0$ and cumulative
token budget $B$. -/
private lemma reasoningNavLoop_inv {ι : Type u} {F : ι → Type v} {Tok : Type w}
    [DecidableEq (InfoUnit ι F Tok)] {L : ℕ}
    (H : MemoryHierarchy (InfoUnit ι F Tok) L)
    (select : Finset (Fin (L + 1) × InfoUnit ι F Tok) →
      Option (Fin (L + 1) × InfoUnit ι F Tok)) (B : ℕ) :
    ∀ (fuel : ℕ) (context : Finset (Fin (L + 1) × InfoUnit ι F Tok))
      (collected : Finset (InfoUnit ι F Tok)) (rem : ℕ),
      (∀ p ∈ context, p.2 ∈ H.layerVertices p.1) →
      collected ⊆ H.layerVertices 0 →
      (∑ u ∈ collected, u.tokenLen) + rem ≤ B →
      let res := reasoningNavLoop H select fuel context collected rem
      res ⊆ H.layerVertices 0 ∧ ∑ u ∈ res, u.tokenLen ≤ B
  | 0, _, collected, _, _, hcol, hbud => by
      dsimp only [reasoningNavLoop]
      exact ⟨hcol, by omega⟩
  | fuel + 1, context, collected, rem, hctx, hcol, hbud => by
      dsimp only [reasoningNavLoop]
      split_ifs with hrem
      · exact ⟨hcol, by omega⟩
      · cases hsel : select context with
        | none =>
            dsimp only
            exact ⟨hcol, by omega⟩
        | some p =>
            dsimp only
            split_ifs with hp hp0 hfit
            · refine reasoningNavLoop_inv H select B fuel (context.erase p)
                (insert p.2 collected) (rem - p.2.tokenLen)
                (fun q hq ↦ hctx q (Finset.mem_of_mem_erase hq)) ?_ ?_
              · refine Finset.insert_subset_iff.2 ⟨?_, hcol⟩
                have hp_mem := hctx p hp
                have hp1 : p.1 = 0 := Fin.ext hp0
                rwa [← hp1]
              · rw [Finset.sum_insert hfit.2]
                omega
            · exact reasoningNavLoop_inv H select B fuel (context.erase p)
                collected rem (fun q hq ↦ hctx q (Finset.mem_of_mem_erase hq)) hcol hbud
            · refine reasoningNavLoop_inv H select B fuel
                (context.erase p ∪
                  (H.children ⟨p.1.val - 1, by have := p.1.isLt; omega⟩ p.2).image
                    fun w ↦ (Fin.castSucc ⟨p.1.val - 1, by have := p.1.isLt; omega⟩, w))
                collected rem ?_ hcol hbud
              intro q hq
              rw [Finset.mem_union] at hq
              rcases hq with hq_rest | hq_exp
              · exact hctx q (Finset.mem_of_mem_erase hq_rest)
              · rw [Finset.mem_image] at hq_exp
                obtain ⟨w, hw, rfl⟩ := hq_exp
                exact H.children_subset ⟨p.1.val - 1, by have := p.1.isLt; omega⟩ p.2 hw
            · exact ⟨hcol, by omega⟩

/-- **Algorithm 3: Reasoning-based navigation** (PageIndex, MemWalker). Initializes the active
context from valid top-level roots in `roots ∩ V_L`, iteratively lets `select` expand
non-leaf nodes into children or collect leaf atoms under budget `B`, with fuel equal to total
hierarchy node count. -/
def reasoningNavigation {ι : Type u} {F : ι → Type v} {Tok : Type w}
    [DecidableEq (InfoUnit ι F Tok)] {L : ℕ}
    (H : MemoryHierarchy (InfoUnit ι F Tok) L)
    (select : Finset (Fin (L + 1) × InfoUnit ι F Tok) →
      Option (Fin (L + 1) × InfoUnit ι F Tok))
    (roots : Finset (InfoUnit ι F Tok)) (B : ℕ) : Finset (InfoUnit ι F Tok) :=
  let initCtx := (H.layerVertices (Fin.last L) ∩ roots).image fun v ↦ (Fin.last L, v)
  let fuel := ∑ ℓ : Fin (L + 1), (H.layerVertices ℓ).card
  reasoningNavLoop H select fuel initCtx ∅ B

/-- Reasoning-based navigation returns a subset of base atoms $V_0$. -/
theorem reasoningNavigation_subset_atoms {ι : Type u} {F : ι → Type v} {Tok : Type w}
    [DecidableEq (InfoUnit ι F Tok)] {L : ℕ}
    (H : MemoryHierarchy (InfoUnit ι F Tok) L)
    (select : Finset (Fin (L + 1) × InfoUnit ι F Tok) →
      Option (Fin (L + 1) × InfoUnit ι F Tok))
    (roots : Finset (InfoUnit ι F Tok)) (B : ℕ) :
    reasoningNavigation H select roots B ⊆ H.layerVertices 0 := by
  refine (reasoningNavLoop_inv H select B _ _ ∅ B ?_ (Finset.empty_subset _) (by simp)).1
  intro p hp
  rw [Finset.mem_image] at hp
  obtain ⟨v, hv, rfl⟩ := hp
  exact (Finset.mem_inter.1 hv).1

/-- Reasoning-based navigation satisfies the token budget $\sum_{u \in S} |\phi_c(u)| \le B$. -/
theorem reasoningNavigation_budget_le {ι : Type u} {F : ι → Type v} {Tok : Type w}
    [DecidableEq (InfoUnit ι F Tok)] {L : ℕ}
    (H : MemoryHierarchy (InfoUnit ι F Tok) L)
    (select : Finset (Fin (L + 1) × InfoUnit ι F Tok) →
      Option (Fin (L + 1) × InfoUnit ι F Tok))
    (roots : Finset (InfoUnit ι F Tok)) (B : ℕ) :
    ∑ u ∈ reasoningNavigation H select roots B, u.tokenLen ≤ B := by
  refine (reasoningNavLoop_inv H select B _ _ ∅ B ?_ (Finset.empty_subset _) (by simp)).2
  intro p hp
  rw [Finset.mem_image] at hp
  obtain ⟨v, hv, rfl⟩ := hp
  exact (Finset.mem_inter.1 hv).1

/-- **Algorithm 4: Multi-view parallel retrieval** (SimpleMem). Retrieves top-`n` atoms from $V_0$
in parallel under semantic, lexical, and symbolic scorers, takes their union, and truncates to
token budget `B`. -/
noncomputable def multiViewRetrieval {ι : Type u} {F : ι → Type v} {Tok : Type w}
    [DecidableEq (InfoUnit ι F Tok)]
    (V₀ : Finset (InfoUnit ι F Tok))
    (scoreSem scoreLex scoreSym : InfoUnit ι F Tok → ℝ)
    (n : ℕ) (B : ℕ) : Finset (InfoUnit ι F Tok) := by
  classical
  let rSem := topK V₀ scoreSem n
  let rLex := topK V₀ scoreLex n
  let rSym := topK V₀ scoreSym n
  let unionViews := rSem ∪ rLex ∪ rSym
  exact budgetTruncate (fun u ↦ u.tokenLen) unionViews.toList B

/-- Multi-view parallel retrieval returns a subset of base atoms $V_0$. -/
theorem multiViewRetrieval_subset_atoms {ι : Type u} {F : ι → Type v} {Tok : Type w}
    [DecidableEq (InfoUnit ι F Tok)]
    (V₀ : Finset (InfoUnit ι F Tok))
    (scoreSem scoreLex scoreSym : InfoUnit ι F Tok → ℝ)
    (n : ℕ) (B : ℕ) :
    multiViewRetrieval V₀ scoreSem scoreLex scoreSym n B ⊆ V₀ := by
  classical
  rw [multiViewRetrieval]
  refine (budgetTruncate_subset _ _ _).trans ?_
  intro u hu
  rw [List.mem_toFinset, Finset.mem_toList, Finset.mem_union, Finset.mem_union] at hu
  rcases hu with (h1 | h2) | h3
  · exact topK_subset V₀ scoreSem n h1
  · exact topK_subset V₀ scoreLex n h2
  · exact topK_subset V₀ scoreSym n h3

/-- Multi-view parallel retrieval satisfies the token budget
$\sum_{u \in S} |\phi_c(u)| \le B$. -/
theorem multiViewRetrieval_budget_le {ι : Type u} {F : ι → Type v} {Tok : Type w}
    [DecidableEq (InfoUnit ι F Tok)]
    (V₀ : Finset (InfoUnit ι F Tok))
    (scoreSem scoreLex scoreSym : InfoUnit ι F Tok → ℝ)
    (n : ℕ) (B : ℕ) :
    ∑ u ∈ multiViewRetrieval V₀ scoreSem scoreLex scoreSym n B, u.tokenLen ≤ B :=
  budgetTruncate_sum_le _ _ _

/-- **Union recall dominance** (Appendix D): combining two views `R₁` and `R₂` via union
preserves or increases recall against any target relevant atom set `T` relative to `V₀`. -/
theorem multiView_union_recall {U : Type u} [DecidableEq U] (R₁ R₂ T : Finset U) :
    (R₁ ∩ T).card ≤ ((R₁ ∪ R₂) ∩ T).card := by
  refine Finset.card_le_card ?_
  intro u hu
  rw [Finset.mem_inter] at hu ⊢
  rw [Finset.mem_union]
  exact ⟨Or.inl hu.1, hu.2⟩

/-- **Intersection false-positive reduction** (Appendix D): intersecting two view retrievals `R₁`
and `R₂` yields at most as many false positives outside a target set `T` as either view alone. -/
theorem multiView_inter_falsePositives_le {U : Type u} [DecidableEq U] (R₁ R₂ T : Finset U) :
    ((R₁ ∩ R₂) \ T).card ≤ (R₁ \ T).card ∧ ((R₁ ∩ R₂) \ T).card ≤ (R₂ \ T).card := by
  refine ⟨Finset.card_le_card ?_, Finset.card_le_card ?_⟩
  · intro u hu
    rw [Finset.mem_sdiff, Finset.mem_inter] at hu
    exact Finset.mem_sdiff.2 ⟨hu.1.1, hu.2⟩
  · intro u hu
    rw [Finset.mem_sdiff, Finset.mem_inter] at hu
    exact Finset.mem_sdiff.2 ⟨hu.1.2, hu.2⟩

/-- **Multi-view top-$k$ intersection dominance** (Appendix D): any atom surviving intersection of
two `topK` views over `V₀` achieves top-`n` dominance in both scoring criteria simultaneously. -/
theorem multiView_inter_topK_score {U : Type u} [DecidableEq U] (V₀ : Finset U)
    (s₁ s₂ : U → ℝ) (n : ℕ) {u : U} (hu : u ∈ topK V₀ s₁ n ∩ topK V₀ s₂ n) :
    u ∈ V₀ ∧
      (∀ v ∈ V₀ \ topK V₀ s₁ n, s₁ v ≤ s₁ u) ∧
      (∀ v ∈ V₀ \ topK V₀ s₂ n, s₂ v ≤ s₂ u) := by
  rw [Finset.mem_inter] at hu
  exact ⟨topK_subset V₀ s₁ n hu.1,
    fun v hv ↦ topK_mem_score_le V₀ s₁ n hu.1 hv,
    fun v hv ↦ topK_mem_score_le V₀ s₂ n hu.2 hv⟩

/-- **Dual-coarsening mis-partition characterization** (Appendix D): two units $u, v$ fail to
share a group fiber in *either* coarsening `C₁` or `C₂` if and only if their fibers are disjoint
in both coarsenings simultaneously. -/
theorem dualCoarsening_mispartition_iff {U : Type u} {G : UnitGraph U}
    (C₁ C₂ : Coarsening G) (u v : U) :
    ¬ (C₁.groupFiber (C₁.group u) = C₁.groupFiber (C₁.group v) ∨
        C₂.groupFiber (C₂.group u) = C₂.groupFiber (C₂.group v)) ↔
      Disjoint (C₁.groupFiber (C₁.group u)) (C₁.groupFiber (C₁.group v)) ∧
        Disjoint (C₂.groupFiber (C₂.group u)) (C₂.groupFiber (C₂.group v)) := by
  have aux : ∀ (C : Coarsening G),
      C.groupFiber (C.group u) = C.groupFiber (C.group v) ↔
        ¬ Disjoint (C.groupFiber (C.group u)) (C.groupFiber (C.group v)) := fun C ↦ by
    constructor
    · intro heq hdisj
      obtain ⟨w, hw⟩ := C.groupFiber_nonempty (C.group u)
      exact Finset.disjoint_left.1 hdisj hw (heq ▸ hw)
    · intro hndisj
      obtain ⟨w, hw1, hw2⟩ := Finset.not_disjoint_iff.1 hndisj
      have hgu : C.group u = C.group v :=
        ((C.mem_groupFiber_iff _ w).1 hw1).2.symm.trans ((C.mem_groupFiber_iff _ w).1 hw2).2
      rw [hgu]
  simp only [not_or, aux, not_not]

end TraversalAlgorithms

section CoherenceProperties

universe u

/-- Within-group and between-group pairs partition $V \times V$ into disjoint sets whose
cardinalities sum to $|V|^2$. -/
theorem within_add_between_card {U : Type u} {m : ℕ}
    (V : Finset U) (π : U → Fin m) :
    (withinPairs V π).card + (betweenPairs V π).card = V.card * V.card := by
  have hsum := Finset.sum_filter_add_sum_filter_not (V ×ˢ V) (fun p ↦ π p.1 = π p.2) (fun _ ↦ 1)
  simpa [withinPairs_def, betweenPairs_def, Finset.card_product] using hsum

/-- Total pairwise affinity over $V \times V$ decomposes into within-group and between-group
sums. -/
theorem within_add_between_sum {U : Type u} {m : ℕ} {G : UnitGraph U}
    (V : Finset U) (π : U → Fin m) (W : Affinity G) :
    (∑ p ∈ withinPairs V π, W.weight p.1 p.2) +
      (∑ p ∈ betweenPairs V π, W.weight p.1 p.2) =
      ∑ p ∈ V ×ˢ V, W.weight p.1 p.2 := by
  rw [withinPairs_def, betweenPairs_def]
  exact Finset.sum_filter_add_sum_filter_not (V ×ˢ V) (fun p ↦ π p.1 = π p.2)
    (fun p ↦ W.weight p.1 p.2)

/-- **Coherence mean sandwich** (Appendix C): for any $W$-coherent partition $\pi$, the
overall mean pairwise affinity $\overline{W}$ on $V \times V$ lies strictly between the
between-group mean and the within-group mean:
$\mathbb{E}[W_{\mathrm{between}}] < \overline{W} < \mathbb{E}[W_{\mathrm{within}}]$. -/
theorem wCoherent_mean_sandwich {U : Type u} {m : ℕ} {G : UnitGraph U}
    (V : Finset U) (π : U → Fin m) (W : Affinity G) (hcoh : IsWCoherent V π W) :
    betweenAffinityMean V π W <
        (∑ p ∈ V ×ˢ V, W.weight p.1 p.2) / ((V ×ˢ V).card : ℝ) ∧
      (∑ p ∈ V ×ˢ V, W.weight p.1 p.2) / ((V ×ˢ V).card : ℝ) <
        withinAffinityMean V π W := by
  obtain ⟨hw_ne, hb_ne, hgap⟩ := hcoh
  have hw_pos : (0 : ℝ) < (withinPairs V π).card := Nat.cast_pos.2 hw_ne.card_pos
  have hb_pos : (0 : ℝ) < (betweenPairs V π).card := Nat.cast_pos.2 hb_ne.card_pos
  have htot_card : ((V ×ˢ V).card : ℝ) =
      ((withinPairs V π).card : ℝ) + ((betweenPairs V π).card : ℝ) := by
    rw [Finset.card_product, ← within_add_between_card V π, Nat.cast_add]
  have htot_pos : (0 : ℝ) < ((V ×ˢ V).card : ℝ) := by linarith
  have hmean_lt : betweenAffinityMean V π W < withinAffinityMean V π W := by
    rw [coherenceGap_def] at hgap
    linarith
  have hw_sum : ∑ p ∈ withinPairs V π, W.weight p.1 p.2 =
      withinAffinityMean V π W * ((withinPairs V π).card : ℝ) :=
    (div_eq_iff hw_pos.ne').1 rfl
  have hb_sum : ∑ p ∈ betweenPairs V π, W.weight p.1 p.2 =
      betweenAffinityMean V π W * ((betweenPairs V π).card : ℝ) :=
    (div_eq_iff hb_pos.ne').1 rfl
  have htot_sum : ∑ p ∈ V ×ˢ V, W.weight p.1 p.2 =
      withinAffinityMean V π W * ((withinPairs V π).card : ℝ) +
        betweenAffinityMean V π W * ((betweenPairs V π).card : ℝ) := by
    rw [← within_add_between_sum V π W, hw_sum, hb_sum]
  constructor
  · rw [lt_div_iff₀ htot_pos, htot_sum, htot_card]
    nlinarith
  · rw [div_lt_iff₀ htot_pos, htot_sum, htot_card]
    nlinarith

end CoherenceProperties

section TaskRoutingProperties

universe u v w

/-- **Local-to-global monotonicity criterion** (Appendix E): a routing map
$R : V_{\mathrm{task}} \to A$ is monotone across all ancestor pairs in $\mathcal{G}_{\mathrm{task}}$
if and only if every direct dependency edge $t \to t'$ satisfies $R(t') \le_A R(t)$. -/
theorem IsMonotoneRouting.iff_edge_antitone {V : Type u} {A : Type v} [Preorder A]
    (G : Digraph V) (R : V → A) :
    IsMonotoneRouting G R ↔ ∀ ⦃t t' : V⦄, G.Adj t t' → R t' ≤ R t := by
  constructor
  · intro hmon t t' hadj
    exact hmon (Relation.ReflTransGen.single hadj)
  · intro hedge t t' hanc
    induction hanc with
    | refl => exact le_rfl
    | tail _ hadj ih => exact (hedge hadj).trans ih

/-- **Composition with monotone capability/cost scalings** (Appendix E): composing a monotone
routing $R : V_{\mathrm{task}} \to A$ with any order-preserving map $c : A \to B$ yields a
monotone assignment $c \circ R : V_{\mathrm{task}} \to B$. -/
theorem IsMonotoneRouting.comp {V : Type u} {A : Type v} {B : Type w}
    [Preorder A] [Preorder B] {G : Digraph V} {R : V → A} (hR : IsMonotoneRouting G R)
    {c : A → B} (hc : Monotone c) :
    IsMonotoneRouting G (c ∘ R) := by
  intro t t' hanc
  exact hc (hR hanc)

/-- On any acyclic task dependency DAG `G`, `IsAncestor G` defines a partial order on tasks
(`Digraph.IsAcyclic.isPartialOrder_reflTransGen`). -/
theorem isAncestor_isPartialOrder {V : Type u} {G : Digraph V} (hG : G.IsAcyclic) :
    IsPartialOrder V (IsAncestor G) :=
  hG.isPartialOrder_reflTransGen

/-- **Existence of monotone routing on every finite acyclic task DAG**: by topological
numbering (`Digraph.isAcyclic_iff_exists_equiv_fin`), every finite acyclic task graph `G`
admits a strictly capability-monotone routing $R : V \to \mathrm{Fin}|V|$ sending every directed
edge $u \to v$ to $R(v) < R(u)$. -/
theorem exists_monotoneRouting_of_isAcyclic {V : Type u} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) :
    ∃ R : V → Fin (Fintype.card V),
      IsMonotoneRouting G R ∧ ∀ ⦃u v : V⦄, G.Adj u v → R v < R u := by
  obtain ⟨σ, hσ⟩ := Digraph.isAcyclic_iff_exists_equiv_fin.mp hG
  refine ⟨fun v ↦ Fin.rev (σ v), ?_, fun u v huv ↦ Fin.rev_lt_rev.2 (hσ huv)⟩
  rw [IsMonotoneRouting.iff_edge_antitone]
  intro u v huv
  exact (Fin.rev_lt_rev.2 (hσ huv)).le

end TaskRoutingProperties

section ConcreteInstantiations

/-- Concrete unit representation on `Fin 8` identifiers with natural token lengths. -/
abbrev SampleUnit := InfoUnit (Fin 1) (fun _ ↦ ℕ) (Fin 8)

private def mkAtom (id : Fin 8) (toks : List (Fin 8)) : SampleUnit where
  phi _ := id.val
  phiC := toks

private def atom0 : SampleUnit := mkAtom 0 [0, 1]
private def atom1 : SampleUnit := mkAtom 1 [2, 3, 4]
private def atom2 : SampleUnit := mkAtom 2 [5]
private def atom3 : SampleUnit := mkAtom 3 [6, 7]
private def mid0 : SampleUnit := mkAtom 4 [0, 2]
private def mid1 : SampleUnit := mkAtom 5 [5, 6]

/-- Root summary unit at level 2 of `sampleHierarchy`. -/
def sampleRootUnit : SampleUnit := mkAtom 6 [0, 5]

/-- Base atom graph $G_0$ on 4 concrete information units. -/
def sampleBaseGraph : UnitGraph SampleUnit where
  vertices := {atom0, atom1, atom2, atom3}
  edges := {(atom0, atom1), (atom2, atom3)}
  edges_subset := by decide

private def sampleC1 : Coarsening sampleBaseGraph where
  numGroups := 2
  group u := if u = atom0 ∨ u = atom1 then 0 else 1
  group_surj j := by
    fin_cases j
    · exact ⟨atom0, by decide, by decide⟩
    · exact ⟨atom2, by decide, by decide⟩
  rep S := if atom0 ∈ S then mid0 else mid1
  rep_inj j₁ j₂ h := by
    fin_cases j₁ <;> fin_cases j₂
    · rfl
    · exfalso
      revert h
      decide
    · exfalso
      revert h
      decide
    · rfl
  strict_coarsening := by decide

private def sampleC1Alt : Coarsening sampleBaseGraph where
  numGroups := 2
  group u := if u = atom0 ∨ u = atom2 then 0 else 1
  group_surj j := by
    fin_cases j
    · exact ⟨atom0, by decide, by decide⟩
    · exact ⟨atom1, by decide, by decide⟩
  rep S := if atom0 ∈ S then mid0 else mid1
  rep_inj j₁ j₂ h := by
    fin_cases j₁ <;> fin_cases j₂
    · rfl
    · exfalso
      revert h
      decide
    · exfalso
      revert h
      decide
    · rfl
  strict_coarsening := by decide

private noncomputable def sampleG1 : UnitGraph SampleUnit := sampleC1.apply

private noncomputable def sampleC2 : Coarsening sampleG1 where
  numGroups := 1
  group _ := 0
  group_surj j := by
    fin_cases j
    refine ⟨mid0, ?_, rfl⟩
    rw [sampleG1, Coarsening.apply_vertices, Coarsening.mem_coarsenedVertices_iff]
    exact ⟨⟨0, by decide⟩, by decide⟩
  rep _ := sampleRootUnit
  rep_inj j₁ j₂ _ := Subsingleton.elim j₁ j₂
  strict_coarsening := by
    rw [sampleG1, Coarsening.apply_vertices, Coarsening.card_coarsenedVertices]
    decide

/-- Constructive 2-level, 4-atom hierarchical memory instance
($|V_0| = 4 > |V_1| = 2 > |V_2| = 1$). -/
noncomputable def sampleHierarchy : MemoryHierarchy SampleUnit 2 where
  layers ℓ := match ℓ with
    | ⟨0, _⟩ => sampleBaseGraph
    | ⟨1, _⟩ => sampleG1
    | ⟨2, _⟩ => sampleC2.apply
  coarsenings ℓ := match ℓ with
    | ⟨0, _⟩ => sampleC1
    | ⟨1, _⟩ => sampleC2
  layer_succ ℓ := by
    fin_cases ℓ <;> rfl

/-- Deterministic priority selector on `sampleHierarchy` prioritizing root-to-leaf descent. -/
def sampleNavSelect :
    Finset (Fin 3 × SampleUnit) → Option (Fin 3 × SampleUnit) :=
  fun ctx ↦
    [(⟨2, by decide⟩, sampleRootUnit),
     (⟨1, by decide⟩, mid0), (⟨1, by decide⟩, mid1),
     (⟨0, by decide⟩, atom0), (⟨0, by decide⟩, atom1),
     (⟨0, by decide⟩, atom2), (⟨0, by decide⟩, atom3)].find? (· ∈ ctx)

/-- In `sampleHierarchy`, layer cardinalities strictly decrease across all 3 levels:
$|V_2| < |V_1| < |V_0|$. -/
theorem sampleHierarchy_strictAnti :
    StrictAnti fun ℓ : Fin 3 ↦ (sampleHierarchy.layerVertices ℓ).card :=
  sampleHierarchy.card_layerVertices_strictAnti

/-- In `sampleHierarchy`, all four traversal algorithms execute within a token budget of `4`. -/
theorem sampleHierarchy_traversals_budget_four :
    (∑ u ∈ topDownRefinement sampleHierarchy (fun _ ↦ 1) (fun _ ↦ 2) 4, u.tokenLen ≤ 4) ∧
    (∑ u ∈ collapsedSearch sampleHierarchy (fun _ ↦ 1) 2 4, u.tokenLen ≤ 4) ∧
    (∑ u ∈ reasoningNavigation sampleHierarchy sampleNavSelect {sampleRootUnit} 4,
      u.tokenLen ≤ 4) ∧
    (∑ u ∈ multiViewRetrieval sampleBaseGraph.vertices (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 2 4,
      u.tokenLen ≤ 4) :=
  ⟨topDownRefinement_budget_le _ _ _ 4,
   collapsedSearch_budget_le _ _ 2 4,
   reasoningNavigation_budget_le _ _ _ 4,
   multiViewRetrieval_budget_le _ _ _ _ 2 4⟩

private lemma sampleG1_vertices_eq :
    (sampleHierarchy.layerVertices ⟨1, by decide⟩) = {mid0, mid1} := by
  rw [MemoryHierarchy.layerVertices_def]
  change sampleG1.vertices = {mid0, mid1}
  rw [sampleG1, Coarsening.apply_vertices, Coarsening.coarsenedVertices_def]
  ext u
  rw [Finset.mem_image]
  have h0 : sampleC1.rep (sampleC1.groupFiber ⟨0, by decide⟩) = mid0 := by decide
  have h1 : sampleC1.rep (sampleC1.groupFiber ⟨1, by decide⟩) = mid1 := by decide
  constructor
  · rintro ⟨j, _, rfl⟩
    fin_cases j
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      exact Or.inl h0
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr h1
  · intro hu
    rcases Finset.mem_insert.1 hu with rfl | hu'
    · exact ⟨⟨0, by decide⟩, Finset.mem_univ _, h0⟩
    · rw [Finset.mem_singleton] at hu'
      subst hu'
      exact ⟨⟨1, by decide⟩, Finset.mem_univ _, h1⟩

private lemma sampleG2_vertices_eq :
    (sampleHierarchy.layerVertices (Fin.last 2)) = {sampleRootUnit} := by
  rw [MemoryHierarchy.layerVertices_def]
  change sampleC2.apply.vertices = {sampleRootUnit}
  rw [Coarsening.apply_vertices, Coarsening.coarsenedVertices_def]
  ext u
  rw [Finset.mem_image]
  constructor
  · rintro ⟨j, _, rfl⟩
    simp [sampleC2]
  · intro hu
    rw [Finset.mem_singleton] at hu
    subst hu
    exact ⟨⟨0, by decide⟩, Finset.mem_univ _, rfl⟩

private lemma sampleChildren_root_eq :
    sampleHierarchy.children ⟨1, by decide⟩ sampleRootUnit = {mid0, mid1} := by
  ext u
  rw [MemoryHierarchy.children_def]
  change u ∈ (sampleHierarchy.layerVertices ⟨1, by decide⟩).filter
    (fun x ↦ sampleC2.rep (sampleC2.groupFiber (sampleC2.group x)) = sampleRootUnit) ↔
    u ∈ ({mid0, mid1} : Finset SampleUnit)
  rw [Finset.mem_filter, sampleG1_vertices_eq]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, rfl⟩⟩

private lemma sampleChildren_mid0_eq :
    sampleHierarchy.children ⟨0, by decide⟩ mid0 = {atom0, atom1} := by
  ext u
  rw [MemoryHierarchy.children_def]
  change u ∈ sampleBaseGraph.vertices.filter
    (fun x ↦ sampleC1.rep (sampleC1.groupFiber (sampleC1.group x)) = mid0) ↔
    u ∈ ({atom0, atom1} : Finset SampleUnit)
  rw [Finset.mem_filter]
  simp only [sampleBaseGraph, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, hrep⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exfalso; revert hrep; decide
    · exfalso; revert hrep; decide
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, by decide⟩
    · exact ⟨Or.inr (Or.inl rfl), by decide⟩

private lemma sampleChildren_mid1_eq :
    sampleHierarchy.children ⟨0, by decide⟩ mid1 = {atom2, atom3} := by
  ext u
  rw [MemoryHierarchy.children_def]
  change u ∈ sampleBaseGraph.vertices.filter
    (fun x ↦ sampleC1.rep (sampleC1.groupFiber (sampleC1.group x)) = mid1) ↔
    u ∈ ({atom2, atom3} : Finset SampleUnit)
  rw [Finset.mem_filter]
  simp only [sampleBaseGraph, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, hrep⟩
    · exfalso; revert hrep; decide
    · exfalso; revert hrep; decide
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (Or.inr (Or.inl rfl)), by decide⟩
    · exact ⟨Or.inr (Or.inr (Or.inr rfl)), by decide⟩

private lemma reasoningNavLoop_step_leaf_accept {ι : Type*} {F : ι → Type*} {Tok : Type*}
    [DecidableEq (InfoUnit ι F Tok)] {L : ℕ}
    (H : MemoryHierarchy (InfoUnit ι F Tok) L)
    (select : Finset (Fin (L + 1) × InfoUnit ι F Tok) →
      Option (Fin (L + 1) × InfoUnit ι F Tok))
    {fuel : ℕ} {ctx : Finset (Fin (L + 1) × InfoUnit ι F Tok)}
    {col : Finset (InfoUnit ι F Tok)} {rem : ℕ} {v : InfoUnit ι F Tok}
    (hrem : rem ≠ 0) (hsel : select ctx = some (0, v)) (hp : (0, v) ∈ ctx)
    (hle : v.tokenLen ≤ rem) (hnotin : v ∉ col) :
    reasoningNavLoop H select (fuel + 1) ctx col rem =
      reasoningNavLoop H select fuel (ctx.erase (0, v)) (insert v col) (rem - v.tokenLen) := by
  dsimp only [reasoningNavLoop]
  rw [ite_eq_right (fun h ↦ absurd h hrem), hsel]
  dsimp only
  have hz : (0 : Fin (L + 1)).val = 0 := rfl
  rw [dite_eq_left_of_eq_true (eq_true hp),
    dite_eq_left_of_eq_true (eq_true hz)]
  simp only [hle, hnotin, not_false_eq_true, and_self, ↓reduceIte]

private lemma reasoningNavLoop_step_leaf_skip {ι : Type*} {F : ι → Type*} {Tok : Type*}
    [DecidableEq (InfoUnit ι F Tok)] {L : ℕ}
    (H : MemoryHierarchy (InfoUnit ι F Tok) L)
    (select : Finset (Fin (L + 1) × InfoUnit ι F Tok) →
      Option (Fin (L + 1) × InfoUnit ι F Tok))
    {fuel : ℕ} {ctx : Finset (Fin (L + 1) × InfoUnit ι F Tok)}
    {col : Finset (InfoUnit ι F Tok)} {rem : ℕ} {v : InfoUnit ι F Tok}
    (hrem : rem ≠ 0) (hsel : select ctx = some (0, v)) (hp : (0, v) ∈ ctx)
    (hnot : ¬ (v.tokenLen ≤ rem ∧ v ∉ col)) :
    reasoningNavLoop H select (fuel + 1) ctx col rem =
      reasoningNavLoop H select fuel (ctx.erase (0, v)) col rem := by
  dsimp only [reasoningNavLoop]
  rw [ite_eq_right (fun h ↦ absurd h hrem), hsel]
  dsimp only
  have hz : (0 : Fin (L + 1)).val = 0 := rfl
  rw [dite_eq_left_of_eq_true (eq_true hp),
    dite_eq_left_of_eq_true (eq_true hz),
    ite_eq_right (fun h ↦ absurd h hnot)]

private lemma reasoningNavLoop_step_expand {ι : Type*} {F : ι → Type*} {Tok : Type*}
    [DecidableEq (InfoUnit ι F Tok)] {L : ℕ}
    (H : MemoryHierarchy (InfoUnit ι F Tok) L)
    (select : Finset (Fin (L + 1) × InfoUnit ι F Tok) →
      Option (Fin (L + 1) × InfoUnit ι F Tok))
    {fuel : ℕ} {ctx : Finset (Fin (L + 1) × InfoUnit ι F Tok)}
    {col : Finset (InfoUnit ι F Tok)} {rem : ℕ} {ℓ : Fin L} {v : InfoUnit ι F Tok}
    (hrem : rem ≠ 0) (hsel : select ctx = some (ℓ.succ, v)) (hp : (ℓ.succ, v) ∈ ctx) :
    reasoningNavLoop H select (fuel + 1) ctx col rem =
      reasoningNavLoop H select fuel
        (ctx.erase (ℓ.succ, v) ∪ (H.children ℓ v).image fun w ↦ (ℓ.castSucc, w)) col rem := by
  dsimp only [reasoningNavLoop]
  rw [ite_eq_right (fun h ↦ absurd h hrem), hsel]
  dsimp only
  have hs : ℓ.succ.val ≠ 0 := by simp
  rw [dite_eq_left_of_eq_true (eq_true hp), dite_eq_right_of_eq_false (eq_false hs)]
  have hidx : (⟨ℓ.succ.val - 1, by have := ℓ.succ.isLt; omega⟩ : Fin L) = ℓ := by
    ext
    simp
  simp only [hidx]

/-- On `sampleHierarchy` with budget `4`, `reasoningNavigation` descends from `sampleRootUnit`
through level `1` to collect the non-empty atom subset `{atom0, atom2}` (total length `3 ≤ 4`). -/
theorem sampleHierarchy_reasoningNavigation_nonempty :
    (reasoningNavigation sampleHierarchy sampleNavSelect {sampleRootUnit} 4).Nonempty := by
  have hfuel : (∑ ℓ : Fin 3, (sampleHierarchy.layerVertices ℓ).card) = 7 := by
    rw [Fin.sum_univ_three]
    have h0 : (sampleHierarchy.layerVertices 0).card = 4 := by decide
    have h1 : (sampleHierarchy.layerVertices 1).card = 2 := by
      rw [show (1 : Fin 3) = ⟨1, by decide⟩ from rfl, sampleG1_vertices_eq]
      decide
    have h2 : (sampleHierarchy.layerVertices 2).card = 1 := by
      rw [show (2 : Fin 3) = Fin.last 2 from rfl, sampleG2_vertices_eq]
      decide
    rw [h0, h1, h2]
  have hctx0 :
      (sampleHierarchy.layerVertices (Fin.last 2) ∩ {sampleRootUnit}).image
        (fun v ↦ (Fin.last 2, v)) = {(Fin.last 2, sampleRootUnit)} := by
    rw [sampleG2_vertices_eq]
    decide
  have hstep1 :
      reasoningNavigation sampleHierarchy sampleNavSelect {sampleRootUnit} 4 =
        {atom0, atom2} := by
    rw [reasoningNavigation, hfuel, hctx0]
    rw [reasoningNavLoop_step_expand sampleHierarchy sampleNavSelect
      (rem := 4) (ℓ := (⟨1, by decide⟩ : Fin 2)) (v := sampleRootUnit)
      (by decide) (by decide) (by decide),
      sampleChildren_root_eq]
    have hc1 : ({(Fin.last 2, sampleRootUnit)} : Finset _).erase
          ((⟨1, by decide⟩ : Fin 2).succ, sampleRootUnit) ∪
        ({mid0, mid1} : Finset _).image (fun w ↦ ((⟨1, by decide⟩ : Fin 2).castSucc, w)) =
        {(⟨1, by decide⟩, mid0), (⟨1, by decide⟩, mid1)} := by decide
    rw [hc1]
    rw [reasoningNavLoop_step_expand sampleHierarchy sampleNavSelect
      (rem := 4) (ℓ := (⟨0, by decide⟩ : Fin 2)) (v := mid0)
      (by decide) (by decide) (by decide),
      sampleChildren_mid0_eq]
    have hc2 :
        ({(⟨1, by decide⟩, mid0), (⟨1, by decide⟩, mid1)} : Finset _).erase
            ((⟨0, by decide⟩ : Fin 2).succ, mid0) ∪
          ({atom0, atom1} : Finset _).image (fun w ↦ ((⟨0, by decide⟩ : Fin 2).castSucc, w)) =
          {(⟨1, by decide⟩, mid1), (⟨0, by decide⟩, atom0), (⟨0, by decide⟩, atom1)} := by
      decide
    rw [hc2]
    rw [reasoningNavLoop_step_expand sampleHierarchy sampleNavSelect
      (rem := 4) (ℓ := (⟨0, by decide⟩ : Fin 2)) (v := mid1)
      (by decide) (by decide) (by decide),
      sampleChildren_mid1_eq]
    have hc3 :
        ({(⟨1, by decide⟩, mid1), (⟨0, by decide⟩, atom0),
              (⟨0, by decide⟩, atom1)} : Finset _).erase ((⟨0, by decide⟩ : Fin 2).succ, mid1) ∪
          ({atom2, atom3} : Finset _).image (fun w ↦ ((⟨0, by decide⟩ : Fin 2).castSucc, w)) =
          {(⟨0, by decide⟩, atom0), (⟨0, by decide⟩, atom1),
           (⟨0, by decide⟩, atom2), (⟨0, by decide⟩, atom3)} := by
      decide
    rw [hc3]
    rw [reasoningNavLoop_step_leaf_accept sampleHierarchy sampleNavSelect
      (rem := 4) (v := atom0) (by decide) (by decide) (by decide) (by decide) (by decide)]
    have hc4 :
        ({(⟨0, by decide⟩, atom0), (⟨0, by decide⟩, atom1),
              (⟨0, by decide⟩, atom2), (⟨0, by decide⟩, atom3)} :
            Finset (Fin 3 × SampleUnit)).erase (0, atom0) =
          {(⟨0, by decide⟩, atom1), (⟨0, by decide⟩, atom2),
           (⟨0, by decide⟩, atom3)} := by decide
    have hrem4 : 4 - atom0.tokenLen = 2 := by decide
    rw [hc4, hrem4]
    rw [reasoningNavLoop_step_leaf_skip sampleHierarchy sampleNavSelect
      (rem := 2) (v := atom1) (by decide) (by decide) (by decide) (by decide)]
    have hc5 :
        ({(⟨0, by decide⟩, atom1), (⟨0, by decide⟩, atom2),
              (⟨0, by decide⟩, atom3)} :
            Finset (Fin 3 × SampleUnit)).erase (0, atom1) =
          {(⟨0, by decide⟩, atom2), (⟨0, by decide⟩, atom3)} := by decide
    rw [hc5]
    rw [reasoningNavLoop_step_leaf_accept sampleHierarchy sampleNavSelect
      (rem := 2) (v := atom2) (by decide) (by decide) (by decide) (by decide) (by decide)]
    have hc6 :
        ({(⟨0, by decide⟩, atom2), (⟨0, by decide⟩, atom3)} :
            Finset (Fin 3 × SampleUnit)).erase (0, atom2) =
          {(⟨0, by decide⟩, atom3)} := by decide
    have hrem6 : 2 - atom2.tokenLen = 1 := by decide
    rw [hc6, hrem6]
    rw [reasoningNavLoop_step_leaf_skip sampleHierarchy sampleNavSelect
      (rem := 1) (v := atom3) (by decide) (by decide) (by decide) (by decide)]
    have hc7 :
        ({(⟨0, by decide⟩, atom3)} : Finset (Fin 3 × SampleUnit)).erase (0, atom3) = ∅ := by
      decide
    rw [hc7]
    dsimp only [reasoningNavLoop]
    have hcol : insert atom2 (insert atom0 (∅ : Finset SampleUnit)) = {atom0, atom2} := by decide
    exact hcol
  rw [hstep1]
  exact ⟨atom0, by simp⟩

/-- Non-degenerate dual-coarsening witness on `sampleBaseGraph`: `atom0` and `atom2` are
separated into disjoint fibers under `sampleC1`, yet co-grouped under `sampleC1Alt`, avoiding
dual-view mis-partition. -/
theorem exists_dualCoarsening_recovered_pair :
    ∃ (C₁ C₂ : Coarsening sampleBaseGraph) (u v : SampleUnit),
      u ∈ sampleBaseGraph.vertices ∧ v ∈ sampleBaseGraph.vertices ∧ u ≠ v ∧
      Disjoint (C₁.groupFiber (C₁.group u)) (C₁.groupFiber (C₁.group v)) ∧
      C₂.groupFiber (C₂.group u) = C₂.groupFiber (C₂.group v) := by
  refine ⟨sampleC1, sampleC1Alt, atom0, atom2, by decide, by decide, by decide, ?_, ?_⟩
  · refine sampleC1.groupFiber_disjoint ?_
    decide
  · have hgrp : sampleC1Alt.group atom0 = sampleC1Alt.group atom2 := by decide
    rw [hgrp]

/-- Non-degenerate 2-cluster $W$-coherent partition witness on 4 vertices (`Fin 4`) with
intra-cluster affinity `1`, inter-cluster affinity `0`, and coherence gap `1 > 0`. -/
theorem exists_wCoherent_partition :
    ∃ (G : UnitGraph (Fin 4)) (π : Fin 4 → Fin 2) (W : Affinity G),
      IsWCoherent G.vertices π W := by
  let G : UnitGraph (Fin 4) := ⟨Finset.univ, ∅, Finset.empty_subset _⟩
  let π : Fin 4 → Fin 2 := fun i ↦ if i.val < 2 then 0 else 1
  let W : Affinity G :=
    { weight := fun i j ↦ if π i = π j then 1 else 0
      symm := fun i j ↦ by simp only [eq_comm]
      nonneg := fun i j ↦ by split_ifs <;> norm_num }
  refine ⟨G, π, W, ?_⟩
  rw [isWCoherent_iff]
  refine ⟨⟨(0, 0), by decide⟩, ⟨(0, 2), by decide⟩, ?_⟩
  have hw : withinAffinityMean G.vertices π W = 1 := by
    rw [withinAffinityMean_def]
    have hcard : (withinPairs G.vertices π).card = 8 := by decide
    have hsum : ∑ p ∈ withinPairs G.vertices π, W.weight p.1 p.2 = 8 := by
      have h1 : ∀ p ∈ withinPairs G.vertices π, W.weight p.1 p.2 = 1 := by
        intro p hp
        rw [withinPairs_def, Finset.mem_filter] at hp
        simp [W, hp.2]
      rw [Finset.sum_congr rfl h1, Finset.sum_const, hcard]
      norm_num
    rw [hsum, hcard]
    norm_num
  have hb : betweenAffinityMean G.vertices π W = 0 := by
    rw [betweenAffinityMean_def]
    have hsum : ∑ p ∈ betweenPairs G.vertices π, W.weight p.1 p.2 = 0 := by
      refine Finset.sum_eq_zero fun p hp ↦ ?_
      rw [betweenPairs_def, Finset.mem_filter] at hp
      simp [W, hp.2]
    rw [hsum]
    norm_num
  linarith

/-- Non-degenerate acyclic 4-task DAG routed monotonically to 3 capability-ordered agent tiers
(`Fin 3`). -/
theorem exists_acyclic_monotone_routing :
    ∃ (G : Digraph (Fin 4)) (R : Fin 4 → Fin 3),
      G.IsAcyclic ∧ IsMonotoneRouting G R := by
  let G : Digraph (Fin 4) := { Adj := fun u v ↦ u.val < v.val }
  let R : Fin 4 → Fin 3 := fun u ↦ ⟨2 - min 2 u.val, by omega⟩
  refine ⟨G, R, ?_, ?_⟩
  · have hlt : ∀ {a b : Fin 4}, Relation.TransGen G.Adj a b → a.val < b.val := by
      intro a b hab
      induction hab with
      | single h => exact h
      | tail _ h ih => exact ih.trans h
    intro t ht
    exact Nat.lt_irrefl _ (hlt ht)
  · rw [IsMonotoneRouting.iff_edge_antitone]
    intro u v huv
    change R v ≤ R u
    simp only [R, Fin.mk_le_mk]
    omega

end ConcreteInstantiations

end Papers.arxiv_2603_21564
