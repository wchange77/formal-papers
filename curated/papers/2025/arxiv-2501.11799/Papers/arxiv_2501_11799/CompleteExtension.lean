module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johnny Joyce, "Policy-Adaptable Methods For
   Resolving Normative Conflicts Through Argumentation and Graph Colouring", arXiv:2501.11799
   (v1), https://arxiv.org/abs/2501.11799v1. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2501_11799.ColourResolve

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Counterexample Graph $G_6$, `ColourResolveComplete`, and Complete Extension Guarantees

This module formalizes Section 4.3 together with the extension
comparisons in Sections 4.4.1 and 5 of
`arXiv:2501.11799v1`, proved under standard Lean axioms:

- **Six-vertex 3-sun counterexample $G_6$**: `counterexampleGraphG6`
  on `Fin 6` with central triangle `{0, 1, 2}` and outer degree-two vertices `{3, 4, 5}`, chromatic
  number `chromaticNumber_counterexampleGraphG6` (`= 3`), rigidity of every optimal `3`-colouring
  (`card_colourClassFinset_eq_two_of_coloring_fin_three`), outer size-`3` maximum independent /
  admissible set `{3, 4, 5}` (`indepNum_counterexampleGraphG6`), failure of `colourResolve` under
  `maxClassHeuristic` for every optimal `3`-colouring
  (`not_isMaximumAdmissible_colourResolve_counterexampleGraphG6`), suboptimal `4`-colouring witness
  `suboptimalFourColoringG6` attaining `{3, 4, 5}`, and a non-completeness witness for
  `colourResolve` on `pathGraph 3`.
- **`ColourResolveComplete` and complete extension guarantees**: sequential vertex recolouring
  `recolorStep`, `recolorList`, properness
  preservation `completeColoring`, `colourResolveCompleteAt`, `colourResolveCompleteOn`, and
  `colourResolveComplete`, subset and cardinality dominance over `colourResolve`, completeness /
  preferred / stable / maximal-independence guarantees
  (`isCompleteExtension_colourResolveCompleteAt`, `isCompleteExtension_colourResolveCompleteOn`,
  `isCompleteExtension_colourResolveComplete`), traversal-order sensitivity
  (`exists_order_dependent_colourResolveComplete`), failure of simultaneous recolouring
  (`not_valid_simultaneous_recoloring`), and the size-`2` bound on $G_6$.
-/

@[expose] public section
namespace Papers.arxiv_2501_11799
open Finset SimpleGraph Digraph

/-! ### 1. Six-Vertex Counterexample Graph $G_6$ and Non-Completeness of `ColourResolve` -/

/-- Six-vertex 3-sun (net) conflict graph on `Fin 6`, consisting of a central triangle `{0, 1, 2}`
and three outer degree-two vertices `3` (adjacent to `0, 1`), `4` (adjacent to `1, 2`), and `5`
(adjacent to `2, 0`). -/
def counterexampleGraphG6 : SimpleGraph (Fin 6) where
  Adj u v :=
    (u ≠ v ∧ u < 3 ∧ v < 3) ∨
    (u = 3 ∧ (v = 0 ∨ v = 1)) ∨ ((u = 0 ∨ u = 1) ∧ v = 3) ∨
    (u = 4 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 4) ∨
    (u = 5 ∧ (v = 2 ∨ v = 0)) ∨ ((u = 2 ∨ u = 0) ∧ v = 5)
  symm := ⟨fun u v h ↦ by fin_cases u <;> fin_cases v <;> simp_all⟩
  loopless := ⟨fun v h ↦ by fin_cases v <;> simp_all⟩
@[simp, grind =] theorem counterexampleGraphG6_adj (u v : Fin 6) :
    counterexampleGraphG6.Adj u v ↔
      (u ≠ v ∧ u < 3 ∧ v < 3) ∨
      (u = 3 ∧ (v = 0 ∨ v = 1)) ∨ ((u = 0 ∨ u = 1) ∧ v = 3) ∨
      (u = 4 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ v = 4) ∨
      (u = 5 ∧ (v = 2 ∨ v = 0)) ∨ ((u = 2 ∨ u = 0) ∧ v = 5) := .rfl
instance instDecidableRelCounterexampleGraphG6Adj : DecidableRel counterexampleGraphG6.Adj :=
  fun u v ↦ decidable_of_iff _ (counterexampleGraphG6_adj u v).symm
theorem card_edgeFinset_counterexampleGraphG6 : #counterexampleGraphG6.edgeFinset = 9 := by decide

/-- The central vertices `{0, 1, 2}` form a `3`-clique (triangle) in `counterexampleGraphG6`. -/
theorem isThreeClique_central_counterexampleGraphG6 :
    counterexampleGraphG6.IsNClique 3 {0, 1, 2} := by
  rw [isNClique_iff]
  exact ⟨fun u hu v hv huv ↦ by fin_cases u <;> fin_cases v <;> simp_all, by decide⟩

/-- `counterexampleGraphG6` is not `2`-colourable because `{0, 1, 2}` is a triangle. -/
theorem not_colorable_two_counterexampleGraphG6 : ¬ counterexampleGraphG6.Colorable 2 := by
  rintro ⟨C⟩
  have h01 : C 0 ≠ C 1 := C.valid (by decide : counterexampleGraphG6.Adj 0 1)
  have h12 : C 1 ≠ C 2 := C.valid (by decide : counterexampleGraphG6.Adj 1 2)
  have h02 : C 0 ≠ C 2 := C.valid (by decide : counterexampleGraphG6.Adj 0 2)
  generalize C 0 = c0, C 1 = c1, C 2 = c2 at h01 h12 h02
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> simp_all

/-- Explicit optimal `3`-colouring of `counterexampleGraphG6` partitioning `Fin 6` into the three
size-`2` colour classes `{0, 4}`, `{1, 5}`, and `{2, 3}`. -/
def optimalColoringG6 : counterexampleGraphG6.Coloring (Fin 3) :=
  Coloring.mk ![0, 1, 2, 2, 0, 1] fun {u v} huv ↦ by
    fin_cases u <;> fin_cases v <;> simp_all
@[simp] theorem optimalColoringG6_apply (v : Fin 6) :
    optimalColoringG6 v = ![0, 1, 2, 2, 0, 1] v := rfl
theorem colorable_three_counterexampleGraphG6 : counterexampleGraphG6.Colorable 3 :=
  ⟨optimalColoringG6⟩

/-- `counterexampleGraphG6` is `3`-chromatic (`χ(G_6) = 3`). -/
theorem chromaticNumber_counterexampleGraphG6 : counterexampleGraphG6.chromaticNumber = 3 := by
  change counterexampleGraphG6.chromaticNumber = (2 : ℕ) + 1
  rw [chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨colorable_three_counterexampleGraphG6, not_colorable_two_counterexampleGraphG6⟩

private lemma fin_three_eq_of_ne {a b c d : Fin 3} (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hda : d ≠ a) (hdb : d ≠ b) : d = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

private lemma coloring_fin_three_outer_eq (C : counterexampleGraphG6.Coloring (Fin 3)) :
    C 3 = C 2 ∧ C 4 = C 0 ∧ C 5 = C 1 := by
  have h01 : C 0 ≠ C 1 := C.valid (by decide : counterexampleGraphG6.Adj 0 1)
  have h12 : C 1 ≠ C 2 := C.valid (by decide : counterexampleGraphG6.Adj 1 2)
  have h02 : C 0 ≠ C 2 := C.valid (by decide : counterexampleGraphG6.Adj 0 2)
  refine ⟨fin_three_eq_of_ne h01 h12 h02
      (C.valid (by decide : counterexampleGraphG6.Adj 3 0))
      (C.valid (by decide : counterexampleGraphG6.Adj 3 1)),
    fin_three_eq_of_ne h12 h02.symm h01.symm
      (C.valid (by decide : counterexampleGraphG6.Adj 4 1))
      (C.valid (by decide : counterexampleGraphG6.Adj 4 2)),
    fin_three_eq_of_ne h02.symm h01 h12.symm
      (C.valid (by decide : counterexampleGraphG6.Adj 5 2))
      (C.valid (by decide : counterexampleGraphG6.Adj 5 0))⟩

private lemma fin_three_surj_triple {c0 c1 c2 : Fin 3} (h01 : c0 ≠ c1) (h12 : c1 ≠ c2)
    (h02 : c0 ≠ c2) (c : Fin 3) : c = c0 ∨ c = c1 ∨ c = c2 := by
  fin_cases c0 <;> fin_cases c1 <;> fin_cases c2 <;> fin_cases c <;> simp_all

/-- In every proper `3`-colouring of `counterexampleGraphG6`, each colour class is one of `{0, 4}`,
`{1, 5}`, or `{2, 3}`. -/
theorem colourClassFinset_coloring_fin_three_cases (C : counterexampleGraphG6.Coloring (Fin 3))
    (c : Fin 3) :
    colourClassFinset C c = {0, 4} ∨
      colourClassFinset C c = {1, 5} ∨
      colourClassFinset C c = {2, 3} := by
  have h01 : C 0 ≠ C 1 := C.valid (by decide : counterexampleGraphG6.Adj 0 1)
  have h12 : C 1 ≠ C 2 := C.valid (by decide : counterexampleGraphG6.Adj 1 2)
  have h02 : C 0 ≠ C 2 := C.valid (by decide : counterexampleGraphG6.Adj 0 2)
  obtain ⟨h3, h4, h5⟩ := coloring_fin_three_outer_eq C
  rcases fin_three_surj_triple h01 h12 h02 c with rfl | rfl | rfl
  · left; ext v; fin_cases v <;> simp [h01.symm, h02.symm, h3, h4, h5]
  · right; left; ext v; fin_cases v <;> simp [h01, h12.symm, h3, h4, h5]
  · right; right; ext v; fin_cases v <;> simp [h02, h12, h3, h4, h5]

/-- Rigidity of optimal `3`-colourings of `counterexampleGraphG6`: every colour class of any proper
`3`-colouring has cardinality `2`. -/
theorem card_colourClassFinset_eq_two_of_coloring_fin_three
    (C : counterexampleGraphG6.Coloring (Fin 3)) (c : Fin 3) :
    #(colourClassFinset C c) = 2 := by
  rcases colourClassFinset_coloring_fin_three_cases C c with h | h | h <;> rw [h] <;> decide

/-- The three outer vertices `{3, 4, 5}` form an independent set of size `3` in
`counterexampleGraphG6`. -/
theorem isThreeIndepSet_outer_counterexampleGraphG6 :
    counterexampleGraphG6.IsNIndepSet 3 {3, 4, 5} := by
  rw [isNIndepSet_iff]
  exact ⟨fun u hu v hv _ ↦ by fin_cases u <;> fin_cases v <;> simp_all, by decide⟩

/-- The outer vertex set `{3, 4, 5}` is a maximum independent set of `counterexampleGraphG6`. -/
theorem isMaximumIndepSet_outer_counterexampleGraphG6 :
    counterexampleGraphG6.IsMaximumIndepSet {3, 4, 5} := by
  rw [isMaximumIndepSet_iff]
  refine ⟨isThreeIndepSet_outer_counterexampleGraphG6.isIndepSet, fun t ht ↦ ?_⟩
  by_cases h0 : (0 : Fin 6) ∈ t
  · have hsub : t ⊆ {0, 4} := fun v hv ↦ by
      have hn1 : v ≠ 1 := fun h ↦ ht h0 (h ▸ hv) (by decide) (by decide)
      have hn2 : v ≠ 2 := fun h ↦ ht h0 (h ▸ hv) (by decide) (by decide)
      have hn3 : v ≠ 3 := fun h ↦ ht h0 (h ▸ hv) (by decide) (by decide)
      have hn5 : v ≠ 5 := fun h ↦ ht h0 (h ▸ hv) (by decide) (by decide)
      fin_cases v <;> simp_all
    exact (Finset.card_le_card hsub).trans (by decide)
  · by_cases h1 : (1 : Fin 6) ∈ t
    · have hsub : t ⊆ {1, 5} := fun v hv ↦ by
        have hn2 : v ≠ 2 := fun h ↦ ht h1 (h ▸ hv) (by decide) (by decide)
        have hn3 : v ≠ 3 := fun h ↦ ht h1 (h ▸ hv) (by decide) (by decide)
        have hn4 : v ≠ 4 := fun h ↦ ht h1 (h ▸ hv) (by decide) (by decide)
        fin_cases v <;> simp_all
      exact (Finset.card_le_card hsub).trans (by decide)
    · by_cases h2 : (2 : Fin 6) ∈ t
      · have hsub : t ⊆ {2, 3} := fun v hv ↦ by
          have hn4 : v ≠ 4 := fun h ↦ ht h2 (h ▸ hv) (by decide) (by decide)
          have hn5 : v ≠ 5 := fun h ↦ ht h2 (h ▸ hv) (by decide) (by decide)
          fin_cases v <;> simp_all
        exact (Finset.card_le_card hsub).trans (by decide)
      · exact Finset.card_le_card fun v hv ↦ by fin_cases v <;> simp_all

/-- `{3, 4, 5}` is a maximum-cardinality admissible finset of `counterexampleGraphG6.toDigraph`. -/
theorem isMaximumAdmissible_outer_counterexampleGraphG6 :
    counterexampleGraphG6.toDigraph.IsMaximumAdmissible {3, 4, 5} :=
  isMaximumAdmissible_toDigraph_iff.mpr isMaximumIndepSet_outer_counterexampleGraphG6

/-- The independence number of `counterexampleGraphG6` is `3`. -/
theorem indepNum_counterexampleGraphG6 : counterexampleGraphG6.indepNum = 3 :=
  (counterexampleGraphG6.maximumIndepSet_card_eq_indepNum {3, 4, 5}
    isMaximumIndepSet_outer_counterexampleGraphG6).symm.trans (by decide)

/-- No colour class of any optimal `3`-colouring of `counterexampleGraphG6` is a
maximum-cardinality admissible set. -/
theorem not_isMaximumAdmissible_colourClassFinset_counterexampleGraphG6
    (C : counterexampleGraphG6.Coloring (Fin 3)) (cBest : Fin 3) :
    #(colourClassFinset C cBest) = 2 ∧
      ¬ counterexampleGraphG6.toDigraph.IsMaximumAdmissible (colourClassFinset C cBest) := by
  have hcard := card_colourClassFinset_eq_two_of_coloring_fin_three C cBest
  refine ⟨hcard, fun hmax ↦ ?_⟩
  have hle := hmax.card_le isMaximumAdmissible_outer_counterexampleGraphG6.isAdmissible
  have h3 : #({3, 4, 5} : Finset (Fin 6)) = 3 := by decide
  omega

/-- For every optimal `3`-colouring `C` of `counterexampleGraphG6`, `colourResolve` under
`maxClassHeuristic` admits exactly `2` arguments and therefore fails to find a maximum-cardinality
admissible set. -/
theorem not_isMaximumAdmissible_colourResolve_counterexampleGraphG6
    (C : counterexampleGraphG6.Coloring (Fin 3)) :
    #(colourResolve counterexampleGraphG6 C maxClassHeuristic) = 2 ∧
      ¬ counterexampleGraphG6.toDigraph.IsMaximumAdmissible
          (colourResolve counterexampleGraphG6 C maxClassHeuristic) := by
  rw [colourResolve_def]
  exact not_isMaximumAdmissible_colourClassFinset_counterexampleGraphG6 C _

/-- Suboptimal proper `4`-colouring of `counterexampleGraphG6` assigning `{3, 4, 5} ↦ 0` and
`0 ↦ 1`, `1 ↦ 2`, `2 ↦ 3`. -/
def suboptimalFourColoringG6 : counterexampleGraphG6.Coloring (Fin 4) :=
  Coloring.mk ![1, 2, 3, 0, 0, 0] fun {u v} huv ↦ by
    fin_cases u <;> fin_cases v <;> simp_all
@[simp] theorem suboptimalFourColoringG6_apply (v : Fin 6) :
    suboptimalFourColoringG6 v = ![1, 2, 3, 0, 0, 0] v := rfl

/-- On the suboptimal `4`-colouring `suboptimalFourColoringG6`, colour `0` is the unique strict
maximiser of `maxClassHeuristic` and `colourResolve` recovers the maximum-cardinality admissible set
`{3, 4, 5}`. -/
theorem colourResolve_suboptimalFourColoringG6_maxClassHeuristic :
    colourResolve counterexampleGraphG6 suboptimalFourColoringG6 maxClassHeuristic = {3, 4, 5} ∧
      counterexampleGraphG6.toDigraph.IsMaximumAdmissible
        (colourResolve counterexampleGraphG6 suboptimalFourColoringG6 maxClassHeuristic) := by
  have hc0 : colourClassFinset suboptimalFourColoringG6 0 = {3, 4, 5} := by
    ext v; fin_cases v <;> simp
  have hbest : bestColour counterexampleGraphG6 suboptimalFourColoringG6 maxClassHeuristic
      Finset.univ_nonempty = 0 := by
    refine bestColour_eq_of_strict_max Finset.univ_nonempty (Finset.mem_univ 0) fun c _ hc ↦ ?_
    rw [maxClassHeuristic_apply, maxClassHeuristic_apply]
    fin_cases c
    · exact (hc rfl).elim
    all_goals exact_mod_cast (by decide)
  have hres : colourResolve counterexampleGraphG6 suboptimalFourColoringG6 maxClassHeuristic =
      {3, 4, 5} := by
    rw [colourResolve_def, hbest, hc0]
  exact ⟨hres, hres ▸ isMaximumAdmissible_outer_counterexampleGraphG6⟩

/-- Proper `3`-colouring of `pathGraph 3` (`0 - 1 - 2`) assigning each vertex its own colour. -/
def pathThreeColoring : (pathGraph 3).Coloring (Fin 3) :=
  Coloring.mk id fun {_ _} huv ↦ huv.ne
@[simp] theorem pathThreeColoring_apply (v : Fin 3) : pathThreeColoring v = v := rfl

private lemma bestColour_pathThreeColoring_netPrefGt :
    bestColour (pathGraph 3) pathThreeColoring (netPrefHeuristic (· > ·))
      Finset.univ_nonempty = 2 := by
  have hc : ∀ c : Fin 3, colourClassFinset pathThreeColoring c = {c} := fun c ↦ by
    ext v; simp [eq_comm]
  have hw2 : #(Finset.univ.filter fun v' : Fin 3 ↦ (pathGraph 3).Adj 2 v' ∧ (2 : Fin 3) > v') =
      1 := by decide
  have hl2 : #(Finset.univ.filter fun v' : Fin 3 ↦ (pathGraph 3).Adj 2 v' ∧ v' > (2 : Fin 3)) =
      0 := by decide
  refine bestColour_eq_of_strict_max Finset.univ_nonempty (Finset.mem_univ 2) fun c _ hcne ↦ ?_
  fin_cases c
  · change netPrefHeuristic (· > ·) (pathGraph 3) pathThreeColoring 0 <
      netPrefHeuristic (· > ·) (pathGraph 3) pathThreeColoring 2
    rw [netPrefHeuristic_apply, netPrefHeuristic_apply, hc 0, hc 2, Finset.sum_singleton,
      Finset.sum_singleton, vertexNetScore_apply, vertexNetScore_apply, hw2, hl2]
    have hw0 : #(Finset.univ.filter fun v' : Fin 3 ↦ (pathGraph 3).Adj 0 v' ∧ (0 : Fin 3) > v') =
        0 := by decide
    have hl0 : #(Finset.univ.filter fun v' : Fin 3 ↦ (pathGraph 3).Adj 0 v' ∧ v' > (0 : Fin 3)) =
        1 := by decide
    rw [hw0, hl0]; norm_num
  · change netPrefHeuristic (· > ·) (pathGraph 3) pathThreeColoring 1 <
      netPrefHeuristic (· > ·) (pathGraph 3) pathThreeColoring 2
    rw [netPrefHeuristic_apply, netPrefHeuristic_apply, hc 1, hc 2, Finset.sum_singleton,
      Finset.sum_singleton, vertexNetScore_apply, vertexNetScore_apply, hw2, hl2]
    have hw1 : #(Finset.univ.filter fun v' : Fin 3 ↦ (pathGraph 3).Adj 1 v' ∧ (1 : Fin 3) > v') =
        1 := by decide
    have hl1 : #(Finset.univ.filter fun v' : Fin 3 ↦ (pathGraph 3).Adj 1 v' ∧ v' > (1 : Fin 3)) =
        1 := by decide
    rw [hw1, hl1]; norm_num
  · exact (hcne rfl).elim

/-- Non-completeness of `colourResolve`: on `pathGraph 3` with `pathThreeColoring` and
`netPrefHeuristic (· > ·)`, `colourResolve` returns `{2}`, which is admissible yet omits the
acceptable vertex `0` and is therefore not a complete extension. -/
theorem not_isCompleteExtension_colourResolve_pathThree :
    colourResolve (pathGraph 3) pathThreeColoring (netPrefHeuristic (· > ·)) = {2} ∧
      ¬ (pathGraph 3).toDigraph.IsCompleteExtension
          (colourResolve (pathGraph 3) pathThreeColoring (netPrefHeuristic (· > ·)) :
            Set (Fin 3)) := by
  have hc2 : colourClassFinset pathThreeColoring 2 = {2} := by ext v; simp
  have hres : colourResolve (pathGraph 3) pathThreeColoring (netPrefHeuristic (· > ·)) = {2} := by
    rw [colourResolve_def, bestColour_pathThreeColoring_netPrefGt, hc2]
  refine ⟨hres, ?_⟩
  rw [hres, Finset.coe_singleton]
  intro hcomp
  have hacc0 : (pathGraph 3).toDigraph.IsAcceptable ({(2 : Fin 3)} : Set (Fin 3)) 0 := by
    rw [SimpleGraph.isAcceptable_toDigraph_iff]
    intro b hb0
    have hb1 : b = 1 := by fin_cases b <;> simp_all [pathGraph_adj]
    subst hb1; exact ⟨2, by simp, by decide⟩
  have hmem : (0 : Fin 3) ∈ ({(2 : Fin 3)} : Set (Fin 3)) := hcomp.2 hacc0
  simp at hmem

/-! ### 2. `ColourResolveComplete` and Complete Extension Guarantees (Section 4.3) -/

section SequentialRecoloring
variable {V α : Type*}

/-- Single vertex-inspection step of sequential colour completion: if `v` has no neighbour in `G`
currently assigned `cBest` by `φ`, recolour `v` to `cBest`; otherwise keep `φ` unchanged. -/
noncomputable def recolorStep (G : SimpleGraph V) (cBest : α) (φ : V → α) (v : V) : V → α := by
  classical exact if ∃ w, G.Adj v w ∧ φ w = cBest then φ else Function.update φ v cBest
lemma recolorStep_def (G : SimpleGraph V) [DecidableEq V] (cBest : α) (φ : V → α) (v : V)
    [Decidable (∃ w, G.Adj v w ∧ φ w = cBest)] :
    recolorStep G cBest φ v =
      if ∃ w, G.Adj v w ∧ φ w = cBest then φ else Function.update φ v cBest := by
  ext u; simp only [recolorStep]
  split_ifs with h
  · rfl
  · by_cases huv : u = v <;> simp [Function.update, huv]
theorem recolorStep_of_exists_adj {G : SimpleGraph V} {cBest : α} {φ : V → α} {v : V}
    (h : ∃ w, G.Adj v w ∧ φ w = cBest) : recolorStep G cBest φ v = φ := by
  classical exact ite_eq_left_iff.mpr fun hnot ↦ (hnot h).elim
theorem recolorStep_of_forall_not_adj [DecidableEq V] {G : SimpleGraph V} {cBest : α} {φ : V → α}
    {v : V} (h : ∀ w, G.Adj v w → φ w ≠ cBest) :
    recolorStep G cBest φ v = Function.update φ v cBest := by
  classical
  ext u; simp only [recolorStep]
  rw [ite_eq_right_iff.mpr fun ⟨w, hvw, hφw⟩ ↦ (h w hvw hφw).elim]
  by_cases huv : u = v <;> simp [Function.update, huv]
theorem recolorStep_apply_ne {G : SimpleGraph V} {cBest : α} {φ : V → α} {v u : V}
    (huv : u ≠ v) : recolorStep G cBest φ v u = φ u := by
  classical
  dsimp only [recolorStep]; split_ifs
  · rfl
  · exact Function.update_of_ne huv cBest φ
theorem eq_cBest_recolorStep_of_eq {G : SimpleGraph V} {cBest : α} {φ : V → α} (v : V) {u : V}
    (hu : φ u = cBest) : recolorStep G cBest φ v u = cBest := by
  classical
  by_cases huv : u = v
  · subst huv; dsimp only [recolorStep]; split_ifs
    · exact hu
    · exact Function.update_self u cBest φ
  · rw [recolorStep_apply_ne huv, hu]
theorem recolorStep_eq_self_or_cBest (G : SimpleGraph V) (cBest : α) (φ : V → α) (v u : V) :
    recolorStep G cBest φ v u = φ u ∨ recolorStep G cBest φ v u = cBest := by
  classical
  by_cases huv : u = v
  · subst huv; dsimp only [recolorStep]; split_ifs
    · exact .inl rfl
    · exact .inr (Function.update_self u cBest φ)
  · exact .inl (recolorStep_apply_ne huv)
theorem recolorStep_self_eq_or_exists_adj (G : SimpleGraph V) (cBest : α) (φ : V → α) (v : V) :
    recolorStep G cBest φ v v = cBest ∨ ∃ w, G.Adj v w ∧ recolorStep G cBest φ v w = cBest := by
  classical
  by_cases hex : ∃ w, G.Adj v w ∧ φ w = cBest
  · obtain ⟨w, hvw, hφw⟩ := hex
    rw [recolorStep_of_exists_adj ⟨w, hvw, hφw⟩]; exact .inr ⟨w, hvw, hφw⟩
  · push Not at hex
    rw [recolorStep_of_forall_not_adj (V := V) hex, Function.update_self]; exact .inl rfl

/-- `recolorStep` preserves properness of any valid vertex colouring `φ` of `G`. -/
theorem recolorStep_valid {G : SimpleGraph V} (cBest : α) {φ : V → α}
    (hφ : ∀ ⦃u w : V⦄, G.Adj u w → φ u ≠ φ w) (v : V) :
    ∀ ⦃u w : V⦄, G.Adj u w → recolorStep G cBest φ v u ≠ recolorStep G cBest φ v w := by
  classical
  by_cases hex : ∃ z, G.Adj v z ∧ φ z = cBest
  · rw [recolorStep_of_exists_adj hex]; exact hφ
  · push Not at hex
    rw [recolorStep_of_forall_not_adj (V := V) hex]
    intro u w huw
    by_cases huv : u = v
    · subst huv; rw [Function.update_self, Function.update_of_ne huw.ne.symm]
      exact (hex w huw).symm
    · by_cases hwv : w = v
      · subst hwv; rw [Function.update_self, Function.update_of_ne huv]; exact hex u huw.symm
      · rw [Function.update_of_ne huv, Function.update_of_ne hwv]; exact hφ huw

/-- Sequential vertex-list recolouring folding `recolorStep G cBest` along `order`. -/
noncomputable def recolorList (G : SimpleGraph V) (cBest : α) (φ : V → α) (order : List V) :
    V → α := order.foldl (recolorStep G cBest) φ
lemma recolorList_def (G : SimpleGraph V) (cBest : α) (φ : V → α) (order : List V) :
    recolorList G cBest φ order = order.foldl (recolorStep G cBest) φ := rfl
@[simp] theorem recolorList_nil (G : SimpleGraph V) (cBest : α) (φ : V → α) :
    recolorList G cBest φ [] = φ := rfl
@[simp] theorem recolorList_cons (G : SimpleGraph V) (cBest : α) (φ : V → α) (v : V)
    (vs : List V) :
    recolorList G cBest φ (v :: vs) = recolorList G cBest (recolorStep G cBest φ v) vs := rfl
theorem recolorList_append (G : SimpleGraph V) (cBest : α) (φ : V → α) (l₁ l₂ : List V) :
    recolorList G cBest φ (l₁ ++ l₂) = recolorList G cBest (recolorList G cBest φ l₁) l₂ :=
  List.foldl_append

/-- Any vertex initially assigned `cBest` retains colour `cBest` throughout `recolorList`. -/
theorem eq_cBest_recolorList_of_eq {G : SimpleGraph V} {cBest : α} {φ : V → α} (order : List V)
    {u : V} (hu : φ u = cBest) : recolorList G cBest φ order u = cBest := by
  induction order generalizing φ with
  | nil => exact hu
  | cons v _ ih => exact ih (eq_cBest_recolorStep_of_eq v hu)

/-- Vertices not visited in `order` retain their original colour in `recolorList`. -/
theorem recolorList_apply_of_notMem {G : SimpleGraph V} {cBest : α} {φ : V → α} {order : List V}
    {u : V} (hu : u ∉ order) : recolorList G cBest φ order u = φ u := by
  induction order generalizing φ with
  | nil => rfl
  | cons v vs ih =>
    have huv : u ≠ v := fun h ↦ hu (h ▸ List.mem_cons_self)
    have huvs : u ∉ vs := fun h ↦ hu (List.mem_cons_of_mem v h)
    rw [recolorList_cons, ih huvs, recolorStep_apply_ne huv]

/-- Every vertex either keeps its original colour under `recolorList` or is visited in `order` and
recoloured to `cBest`. -/
theorem recolorList_eq_self_or_cBest (G : SimpleGraph V) (cBest : α) (φ : V → α) (order : List V)
    (u : V) :
    recolorList G cBest φ order u = φ u ∨
      (recolorList G cBest φ order u = cBest ∧ u ∈ order) := by
  induction order generalizing φ with
  | nil => exact .inl rfl
  | cons v vs ih =>
    rw [recolorList_cons]
    rcases ih (recolorStep G cBest φ v) with hkeep | ⟨hc, hmem⟩
    · rcases recolorStep_eq_self_or_cBest G cBest φ v u with hstep | hstepc
      · exact .inl (hkeep.trans hstep)
      · by_cases huv : u = v
        · exact .inr ⟨hkeep.trans hstepc, huv ▸ List.mem_cons_self⟩
        · exact .inl (hkeep.trans (recolorStep_apply_ne huv))
    · exact .inr ⟨hc, List.mem_cons_of_mem v hmem⟩

theorem eq_cBest_and_mem_of_recolorList_ne {G : SimpleGraph V} {cBest : α} {φ : V → α}
    {order : List V} {u : V} (hne : recolorList G cBest φ order u ≠ φ u) :
    recolorList G cBest φ order u = cBest ∧ u ∈ order :=
  (recolorList_eq_self_or_cBest G cBest φ order u).resolve_left hne

/-- If every vertex in `order` already has colour `cBest` or a `cBest`-coloured neighbour, then
`recolorList` leaves `φ` unchanged. -/
theorem recolorList_eq_self_of_forall_mem {G : SimpleGraph V} {cBest : α} {φ : V → α}
    {order : List V} (hdom : ∀ v ∈ order, φ v = cBest ∨ ∃ w, G.Adj v w ∧ φ w = cBest) :
    recolorList G cBest φ order = φ := by
  induction order with
  | nil => rfl
  | cons v vs ih =>
    have hstep : recolorStep G cBest φ v = φ := by
      rcases hdom v List.mem_cons_self with hv | hex
      · classical
        dsimp only [recolorStep]; split_ifs
        · rfl
        · exact Function.update_eq_self_iff.mpr hv.symm
      · exact recolorStep_of_exists_adj hex
    rw [recolorList_cons, hstep]
    exact ih fun u hu ↦ hdom u (List.mem_cons_of_mem v hu)

/-- `recolorList` preserves properness of any valid vertex colouring `φ` of `G`. -/
theorem recolorList_valid {G : SimpleGraph V} (cBest : α) {φ : V → α}
    (hφ : ∀ ⦃u w : V⦄, G.Adj u w → φ u ≠ φ w) (order : List V) :
    ∀ ⦃u w : V⦄, G.Adj u w →
      recolorList G cBest φ order u ≠ recolorList G cBest φ order w := by
  induction order generalizing φ with
  | nil => exact hφ
  | cons v _ ih => exact ih (recolorStep_valid cBest hφ v)

/-- Every vertex `v ∈ order` ends `recolorList` either with colour `cBest` itself or adjacent to a
neighbour of colour `cBest`. -/
theorem eq_cBest_or_exists_adj_recolorList {G : SimpleGraph V} {cBest : α} (φ : V → α)
    {order : List V} {v : V} (hv : v ∈ order) :
    recolorList G cBest φ order v = cBest ∨
      ∃ w, G.Adj v w ∧ recolorList G cBest φ order w = cBest := by
  induction order generalizing φ with
  | nil => cases hv
  | cons x xs ih =>
    rw [recolorList_cons]
    rcases List.mem_cons.mp hv with rfl | hvxs
    · rcases recolorStep_self_eq_or_exists_adj G cBest φ v with hself | ⟨w, hvw, hw⟩
      · exact .inl (eq_cBest_recolorList_of_eq xs hself)
      · exact .inr ⟨w, hvw, eq_cBest_recolorList_of_eq xs hw⟩
    · exact ih (recolorStep G cBest φ x) hvxs

/-- Proper graph colouring obtained by sequentially completing colour `cBest` along `order` from
an initial proper colouring `C : G.Coloring α`. -/
noncomputable def completeColoring (G : SimpleGraph V) (C : G.Coloring α) (cBest : α)
    (order : List V) : G.Coloring α :=
  Coloring.mk (recolorList G cBest C order) fun {_ _} huv ↦
    recolorList_valid cBest (fun _ _ h ↦ C.valid h) order huv
lemma completeColoring_def (G : SimpleGraph V) (C : G.Coloring α) (cBest : α) (order : List V) :
    (completeColoring G C cBest order : V → α) = recolorList G cBest C order := rfl
@[simp, grind =] theorem completeColoring_apply (G : SimpleGraph V) (C : G.Coloring α) (cBest : α)
    (order : List V) (v : V) :
    completeColoring G C cBest order v = recolorList G cBest C order v := rfl
theorem eq_cBest_or_exists_adj_completeColoring {G : SimpleGraph V} (C : G.Coloring α) (cBest : α)
    {order : List V} {v : V} (hv : v ∈ order) :
    completeColoring G C cBest order v = cBest ∨
      ∃ w, G.Adj v w ∧ completeColoring G C cBest order w = cBest :=
  eq_cBest_or_exists_adj_recolorList C hv

/-- For any vertex traversal `order` covering `V`, the `cBest` colour class of
`completeColoring G C cBest order` is a complete extension of `G.toDigraph`. -/
theorem isCompleteExtension_colorClass_completeColoring (G : SimpleGraph V) (C : G.Coloring α)
    (cBest : α) {order : List V} (hcover : ∀ v : V, v ∈ order) :
    G.toDigraph.IsCompleteExtension ((completeColoring G C cBest order).colorClass cBest) := by
  set C' := completeColoring G C cBest order
  refine ⟨isAdmissible_colourClass G C' cBest, fun a ha ↦ ?_⟩
  have hno : ∀ b : V, G.Adj a b → C' b ≠ cBest := by
    intro b hab hCb; obtain ⟨c, hc, hcb⟩ := ha hab.symm
    exact C'.valid hcb (hc.trans hCb.symm)
  rcases eq_cBest_or_exists_adj_completeColoring C cBest (hcover a) with ha_eq | ⟨b, hab, hCb⟩
  · exact ha_eq
  · exact (hno b hab hCb).elim

/-- For any vertex traversal `order` covering `V`, the `cBest` colour class of
`completeColoring G C cBest order` is a stable extension of `G.toDigraph`. -/
theorem isStableExtension_colorClass_completeColoring (G : SimpleGraph V) (C : G.Coloring α)
    (cBest : α) {order : List V} (hcover : ∀ v : V, v ∈ order) :
    G.toDigraph.IsStableExtension ((completeColoring G C cBest order).colorClass cBest) := by
  set C' := completeColoring G C cBest order
  refine ⟨SimpleGraph.isIndepSet_toDigraph_iff.mpr (C'.isIndepSet_colorClass cBest), fun z hz ↦ ?_⟩
  rcases eq_cBest_or_exists_adj_completeColoring C cBest (hcover z) with hz_eq | ⟨w, hzw, hw⟩
  · exact (hz hz_eq).elim
  · exact ⟨w, hw, hzw.symm⟩

/-- General target-colour form of `ColourResolveComplete`: returns the finite colour class of
`cBest` after sequential completion along `order`. -/
noncomputable def colourResolveCompleteAt [Fintype V] (G : SimpleGraph V) (C : G.Coloring α)
    (cBest : α) (order : List V) : Finset V := by
  classical exact colourClassFinset (completeColoring G C cBest order) cBest
lemma colourResolveCompleteAt_def [Fintype V] [DecidableEq α] (G : SimpleGraph V)
    (C : G.Coloring α) (cBest : α) (order : List V) :
    colourResolveCompleteAt G C cBest order =
      colourClassFinset (completeColoring G C cBest order) cBest := by
  classical ext v; simp [colourResolveCompleteAt]
@[simp, grind =] theorem mem_colourResolveCompleteAt [Fintype V] {G : SimpleGraph V}
    {C : G.Coloring α} {cBest : α} {order : List V} {v : V} :
    v ∈ colourResolveCompleteAt G C cBest order ↔
      completeColoring G C cBest order v = cBest := by
  classical simp [colourResolveCompleteAt]
theorem coe_colourResolveCompleteAt [Fintype V] (G : SimpleGraph V) (C : G.Coloring α)
    (cBest : α) (order : List V) :
    (colourResolveCompleteAt G C cBest order : Set V) =
      (completeColoring G C cBest order).colorClass cBest := by
  ext v; simp [Coloring.colorClass]

/-- General palette form of `ColourResolveComplete`, selecting `bestColour G C h hne` and
completing sequentially along `order`. -/
noncomputable def colourResolveCompleteOn [Fintype V] (G : SimpleGraph V) (C : G.Coloring α)
    (h : ColourHeuristic V α) {palette : Finset α} (hne : palette.Nonempty) (order : List V) :
    Finset V := colourResolveCompleteAt G C (bestColour G C h hne) order
lemma colourResolveCompleteOn_def [Fintype V] (G : SimpleGraph V) (C : G.Coloring α)
    (h : ColourHeuristic V α) {palette : Finset α} (hne : palette.Nonempty) (order : List V) :
    colourResolveCompleteOn G C h hne order =
      colourResolveCompleteAt G C (bestColour G C h hne) order := rfl
@[simp, grind =] theorem mem_colourResolveCompleteOn [Fintype V] {G : SimpleGraph V}
    {C : G.Coloring α} {h : ColourHeuristic V α} {palette : Finset α} (hne : palette.Nonempty)
    {order : List V} {v : V} :
    v ∈ colourResolveCompleteOn G C h hne order ↔
      completeColoring G C (bestColour G C h hne) order v = bestColour G C h hne :=
  mem_colourResolveCompleteAt

/-- `ColourResolveComplete` for a `k`-colouring `C : G.Coloring (Fin k)` (`k ≥ 1`), selecting the
best colour under heuristic `h` and completing sequentially along `order`. -/
noncomputable def colourResolveComplete [Fintype V] {k : ℕ} [NeZero k] (G : SimpleGraph V)
    (C : G.Coloring (Fin k)) (h : ColourHeuristic V (Fin k)) (order : List V) : Finset V :=
  colourResolveCompleteAt G C (bestColour G C h Finset.univ_nonempty) order
lemma colourResolveComplete_def [Fintype V] {k : ℕ} [NeZero k] (G : SimpleGraph V)
    (C : G.Coloring (Fin k)) (h : ColourHeuristic V (Fin k)) (order : List V) :
    colourResolveComplete G C h order =
      colourResolveCompleteAt G C (bestColour G C h Finset.univ_nonempty) order := rfl
theorem colourResolveComplete_eq_colourResolveCompleteOn [Fintype V] {k : ℕ} [NeZero k]
    (G : SimpleGraph V) (C : G.Coloring (Fin k)) (h : ColourHeuristic V (Fin k)) (order : List V) :
    colourResolveComplete G C h order =
      colourResolveCompleteOn G C h Finset.univ_nonempty order := rfl
@[simp, grind =] theorem mem_colourResolveComplete [Fintype V] {k : ℕ} [NeZero k]
    {G : SimpleGraph V} {C : G.Coloring (Fin k)} {h : ColourHeuristic V (Fin k)} {order : List V}
    {v : V} :
    v ∈ colourResolveComplete G C h order ↔
      completeColoring G C (bestColour G C h Finset.univ_nonempty) order v =
        bestColour G C h Finset.univ_nonempty :=
  mem_colourResolveCompleteAt

/-- Sequential completion preserves all original members of `colourClassFinset C cBest`. -/
theorem subset_colourResolveCompleteAt [Fintype V] [DecidableEq α] (G : SimpleGraph V)
    (C : G.Coloring α) (cBest : α) (order : List V) :
    colourClassFinset C cBest ⊆ colourResolveCompleteAt G C cBest order := fun _ hv ↦
  mem_colourResolveCompleteAt.mpr (eq_cBest_recolorList_of_eq order (mem_colourClassFinset.mp hv))
theorem card_le_colourResolveCompleteAt [Fintype V] [DecidableEq α] (G : SimpleGraph V)
    (C : G.Coloring α) (cBest : α) (order : List V) :
    #(colourClassFinset C cBest) ≤ #(colourResolveCompleteAt G C cBest order) :=
  Finset.card_le_card (subset_colourResolveCompleteAt G C cBest order)

/-- `colourResolveOn` is always a subset of `colourResolveCompleteOn` under the same heuristic. -/
theorem colourResolveOn_subset_colourResolveCompleteOn [Fintype V] [DecidableEq α]
    (G : SimpleGraph V) (C : G.Coloring α) (h : ColourHeuristic V α) {palette : Finset α}
    (hne : palette.Nonempty) (order : List V) :
    colourResolveOn G C h hne ⊆ colourResolveCompleteOn G C h hne order :=
  subset_colourResolveCompleteAt G C (bestColour G C h hne) order
theorem card_colourResolveOn_le_colourResolveCompleteOn [Fintype V] [DecidableEq α]
    (G : SimpleGraph V) (C : G.Coloring α) (h : ColourHeuristic V α) {palette : Finset α}
    (hne : palette.Nonempty) (order : List V) :
    #(colourResolveOn G C h hne) ≤ #(colourResolveCompleteOn G C h hne order) :=
  Finset.card_le_card (colourResolveOn_subset_colourResolveCompleteOn G C h hne order)

/-- `colourResolve` is always a subset of `colourResolveComplete`, and therefore admits no more
norms than `colourResolveComplete` under the same heuristic. -/
theorem colourResolve_subset_colourResolveComplete [Fintype V] {k : ℕ} [NeZero k]
    (G : SimpleGraph V) (C : G.Coloring (Fin k)) (h : ColourHeuristic V (Fin k)) (order : List V) :
    colourResolve G C h ⊆ colourResolveComplete G C h order :=
  subset_colourResolveCompleteAt G C (bestColour G C h Finset.univ_nonempty) order
theorem card_colourResolve_le_colourResolveComplete [Fintype V] {k : ℕ} [NeZero k]
    (G : SimpleGraph V) (C : G.Coloring (Fin k)) (h : ColourHeuristic V (Fin k)) (order : List V) :
    #(colourResolve G C h) ≤ #(colourResolveComplete G C h order) :=
  Finset.card_le_card (colourResolve_subset_colourResolveComplete G C h order)

/-- For any conflict graph `G`, proper colouring `C`, target colour `cBest`, and vertex traversal
`order` covering `V`, `colourResolveCompleteAt` produces a complete extension of `G.toDigraph`. -/
theorem isCompleteExtension_colourResolveCompleteAt [Fintype V] (G : SimpleGraph V)
    (C : G.Coloring α) (cBest : α) {order : List V} (hcover : ∀ v : V, v ∈ order) :
    G.toDigraph.IsCompleteExtension (colourResolveCompleteAt G C cBest order : Set V) := by
  rw [coe_colourResolveCompleteAt]
  exact isCompleteExtension_colorClass_completeColoring G C cBest hcover

/-- For any vertex traversal `order` covering `V`, `colourResolveCompleteAt` produces a stable,
preferred (`⊆`-maximal admissible), and `⊆`-maximal independent set of `G`. -/
theorem isStableExtension_colourResolveCompleteAt [Fintype V] (G : SimpleGraph V)
    (C : G.Coloring α) (cBest : α) {order : List V} (hcover : ∀ v : V, v ∈ order) :
    G.toDigraph.IsStableExtension (colourResolveCompleteAt G C cBest order : Set V) := by
  rw [coe_colourResolveCompleteAt]
  exact isStableExtension_colorClass_completeColoring G C cBest hcover
theorem isMaximalIndepSet_colourResolveCompleteAt [Fintype V] (G : SimpleGraph V)
    (C : G.Coloring α) (cBest : α) {order : List V} (hcover : ∀ v : V, v ∈ order) :
    Maximal G.IsIndepSet (colourResolveCompleteAt G C cBest order : Set V) :=
  SimpleGraph.isStableExtension_toDigraph_iff.mp
    (isStableExtension_colourResolveCompleteAt G C cBest hcover)
theorem isPreferredExtension_colourResolveCompleteAt [Fintype V] (G : SimpleGraph V)
    (C : G.Coloring α) (cBest : α) {order : List V} (hcover : ∀ v : V, v ∈ order) :
    G.toDigraph.IsPreferredExtension (colourResolveCompleteAt G C cBest order : Set V) :=
  (isStableExtension_colourResolveCompleteAt G C cBest hcover).isPreferredExtension

/-- Complete extension guarantee for `colourResolveCompleteOn` over any nonempty finite palette and
any vertex traversal `order` covering `V`. -/
theorem isCompleteExtension_colourResolveCompleteOn [Fintype V] (G : SimpleGraph V)
    (C : G.Coloring α) (h : ColourHeuristic V α) {palette : Finset α} (hne : palette.Nonempty)
    {order : List V} (hcover : ∀ v : V, v ∈ order) :
    G.toDigraph.IsCompleteExtension (colourResolveCompleteOn G C h hne order : Set V) :=
  isCompleteExtension_colourResolveCompleteAt G C (bestColour G C h hne) hcover

/-- Complete, stable, preferred, and maximal-independence guarantees for `colourResolveComplete` on
any conflict graph `G`, proper `k`-colouring `C`, heuristic `h`, and traversal `order` covering
`V`. -/
theorem isCompleteExtension_colourResolveComplete [Fintype V] {k : ℕ} [NeZero k]
    (G : SimpleGraph V) (C : G.Coloring (Fin k)) (h : ColourHeuristic V (Fin k)) {order : List V}
    (hcover : ∀ v : V, v ∈ order) :
    G.toDigraph.IsCompleteExtension (colourResolveComplete G C h order : Set V) :=
  isCompleteExtension_colourResolveCompleteAt G C (bestColour G C h Finset.univ_nonempty) hcover
theorem isStableExtension_colourResolveComplete [Fintype V] {k : ℕ} [NeZero k]
    (G : SimpleGraph V) (C : G.Coloring (Fin k)) (h : ColourHeuristic V (Fin k)) {order : List V}
    (hcover : ∀ v : V, v ∈ order) :
    G.toDigraph.IsStableExtension (colourResolveComplete G C h order : Set V) :=
  isStableExtension_colourResolveCompleteAt G C (bestColour G C h Finset.univ_nonempty) hcover
theorem isPreferredExtension_colourResolveComplete [Fintype V] {k : ℕ} [NeZero k]
    (G : SimpleGraph V) (C : G.Coloring (Fin k)) (h : ColourHeuristic V (Fin k)) {order : List V}
    (hcover : ∀ v : V, v ∈ order) :
    G.toDigraph.IsPreferredExtension (colourResolveComplete G C h order : Set V) :=
  isPreferredExtension_colourResolveCompleteAt G C (bestColour G C h Finset.univ_nonempty) hcover
theorem isMaximalIndepSet_colourResolveComplete [Fintype V] {k : ℕ} [NeZero k]
    (G : SimpleGraph V) (C : G.Coloring (Fin k)) (h : ColourHeuristic V (Fin k)) {order : List V}
    (hcover : ∀ v : V, v ∈ order) :
    Maximal G.IsIndepSet (colourResolveComplete G C h order : Set V) :=
  isMaximalIndepSet_colourResolveCompleteAt G C (bestColour G C h Finset.univ_nonempty) hcover

/-- Simultaneous one-shot recolouring towards `cBest`, assigning `cBest` in parallel to all
vertices lacking a `cBest`-coloured neighbour under `φ`. -/
noncomputable def simultaneousRecolor (G : SimpleGraph V) (cBest : α) (φ : V → α) : V → α := by
  classical exact fun v ↦ if ∃ w, G.Adj v w ∧ φ w = cBest then φ v else cBest
lemma simultaneousRecolor_def (G : SimpleGraph V) (cBest : α) (φ : V → α) (v : V)
    [Decidable (∃ w, G.Adj v w ∧ φ w = cBest)] :
    simultaneousRecolor G cBest φ v =
      if ∃ w, G.Adj v w ∧ φ w = cBest then φ v else cBest := by
  simp only [simultaneousRecolor]; split_ifs <;> rfl

end SequentialRecoloring

/-! ### 3. Order Dependence, Simultaneous Recolouring Failure, and Size-2 Bound on $G_6$ -/

/-- On `pathGraph 3` with `pathThreeColoring` and `netPrefHeuristic (· > ·)`, sequential completion
promotes vertex `0` to colour `2`, extending `colourResolve = {2}` to the complete extension
`{0, 2}`. -/
theorem colourResolveComplete_pathThree :
    colourResolveComplete (pathGraph 3) pathThreeColoring (netPrefHeuristic (· > ·)) [0, 1, 2] =
      {0, 2} ∧
      (pathGraph 3).toDigraph.IsCompleteExtension
        (colourResolveComplete (pathGraph 3) pathThreeColoring (netPrefHeuristic (· > ·))
          [0, 1, 2] : Set (Fin 3)) := by
  refine ⟨?_, isCompleteExtension_colourResolveComplete (pathGraph 3) pathThreeColoring
    (netPrefHeuristic (· > ·)) fun v ↦ by fin_cases v <;> simp⟩
  rw [colourResolveComplete_def, bestColour_pathThreeColoring_netPrefGt]
  ext v
  simp only [mem_colourResolveCompleteAt, completeColoring_apply, recolorList_cons,
    recolorList_nil, recolorStep_def]
  fin_cases v <;> decide

/-- Proper `3`-colouring `![0, 1, 2, 1]` of `pathGraph 4` (`0 - 1 - 2 - 3`). -/
def pathFourColoring : (pathGraph 4).Coloring (Fin 3) :=
  Coloring.mk ![0, 1, 2, 1] fun {u v} huv ↦ by
    fin_cases u <;> fin_cases v <;> simp_all [pathGraph_adj]
@[simp] theorem pathFourColoring_apply (v : Fin 4) :
    pathFourColoring v = ![0, 1, 2, 1] v := rfl

private lemma bestColour_pathFourColoring_netPrefLt :
    bestColour (pathGraph 4) pathFourColoring (netPrefHeuristic (· < ·))
      Finset.univ_nonempty = 0 := by
  have hc0 : colourClassFinset pathFourColoring 0 = {0} := by ext v; fin_cases v <;> simp
  have hc1 : colourClassFinset pathFourColoring 1 = {1, 3} := by ext v; fin_cases v <;> simp
  have hc2 : colourClassFinset pathFourColoring 2 = {2} := by ext v; fin_cases v <;> simp
  refine bestColour_eq_of_strict_max Finset.univ_nonempty (Finset.mem_univ 0) fun c _ hcne ↦ ?_
  have hscore0 : netPrefHeuristic (· < ·) (pathGraph 4) pathFourColoring 0 = 1 := by
    rw [netPrefHeuristic_apply, hc0, Finset.sum_singleton, vertexNetScore_apply]
    have hw : #(Finset.univ.filter fun v' : Fin 4 ↦ (pathGraph 4).Adj 0 v' ∧ (0 : Fin 4) < v') =
        1 := by decide
    have hl : #(Finset.univ.filter fun v' : Fin 4 ↦ (pathGraph 4).Adj 0 v' ∧ v' < (0 : Fin 4)) =
        0 := by decide
    rw [hw, hl]; norm_num
  fin_cases c
  · exact (hcne rfl).elim
  · change netPrefHeuristic (· < ·) (pathGraph 4) pathFourColoring 1 <
      netPrefHeuristic (· < ·) (pathGraph 4) pathFourColoring 0
    rw [hscore0, netPrefHeuristic_apply, hc1,
      Finset.sum_pair (by decide : (1 : Fin 4) ≠ 3), vertexNetScore_apply, vertexNetScore_apply]
    have hw1 : #(Finset.univ.filter fun v' : Fin 4 ↦ (pathGraph 4).Adj 1 v' ∧ (1 : Fin 4) < v') =
        1 := by decide
    have hl1 : #(Finset.univ.filter fun v' : Fin 4 ↦ (pathGraph 4).Adj 1 v' ∧ v' < (1 : Fin 4)) =
        1 := by decide
    have hw3 : #(Finset.univ.filter fun v' : Fin 4 ↦ (pathGraph 4).Adj 3 v' ∧ (3 : Fin 4) < v') =
        0 := by decide
    have hl3 : #(Finset.univ.filter fun v' : Fin 4 ↦ (pathGraph 4).Adj 3 v' ∧ v' < (3 : Fin 4)) =
        1 := by decide
    rw [hw1, hl1, hw3, hl3]; norm_num
  · change netPrefHeuristic (· < ·) (pathGraph 4) pathFourColoring 2 <
      netPrefHeuristic (· < ·) (pathGraph 4) pathFourColoring 0
    rw [hscore0, netPrefHeuristic_apply, hc2, Finset.sum_singleton, vertexNetScore_apply]
    have hw2 : #(Finset.univ.filter fun v' : Fin 4 ↦ (pathGraph 4).Adj 2 v' ∧ (2 : Fin 4) < v') =
        1 := by decide
    have hl2 : #(Finset.univ.filter fun v' : Fin 4 ↦ (pathGraph 4).Adj 2 v' ∧ v' < (2 : Fin 4)) =
        1 := by decide
    rw [hw2, hl2]; norm_num

/-- Order dependence of `colourResolveComplete`: on `(pathGraph 4, pathFourColoring)` under
`netPrefHeuristic (· < ·)`, traversing vertices in order `[0, 1, 2, 3]` yields the complete
extension `{0, 2}`, whereas `[0, 1, 3, 2]` yields `{0, 3}`. -/
theorem exists_order_dependent_colourResolveComplete :
    ∃ (order₁ order₂ : List (Fin 4)),
      (∀ v : Fin 4, v ∈ order₁) ∧ (∀ v : Fin 4, v ∈ order₂) ∧
      colourResolveComplete (pathGraph 4) pathFourColoring (netPrefHeuristic (· < ·)) order₁ =
        {0, 2} ∧
      colourResolveComplete (pathGraph 4) pathFourColoring (netPrefHeuristic (· < ·)) order₂ =
        {0, 3} ∧
      colourResolveComplete (pathGraph 4) pathFourColoring (netPrefHeuristic (· < ·)) order₁ ≠
        colourResolveComplete (pathGraph 4) pathFourColoring (netPrefHeuristic (· < ·)) order₂ := by
  have h1 : colourResolveComplete (pathGraph 4) pathFourColoring (netPrefHeuristic (· < ·))
      [0, 1, 2, 3] = {0, 2} := by
    rw [colourResolveComplete_def, bestColour_pathFourColoring_netPrefLt]; ext v
    simp only [mem_colourResolveCompleteAt, completeColoring_apply, recolorList_cons,
      recolorList_nil, recolorStep_def]
    fin_cases v <;> decide
  have h2 : colourResolveComplete (pathGraph 4) pathFourColoring (netPrefHeuristic (· < ·))
      [0, 1, 3, 2] = {0, 3} := by
    rw [colourResolveComplete_def, bestColour_pathFourColoring_netPrefLt]; ext v
    simp only [mem_colourResolveCompleteAt, completeColoring_apply, recolorList_cons,
      recolorList_nil, recolorStep_def]
    fin_cases v <;> decide
  exact ⟨[0, 1, 2, 3], [0, 1, 3, 2], fun v ↦ by fin_cases v <;> simp,
    fun v ↦ by fin_cases v <;> simp, h1, h2, by rw [h1, h2]; decide⟩

/-- Simultaneous recolouring fails to preserve colouring validity: on `(pathGraph 4,
pathFourColoring)` with target colour `0`, both adjacent vertices `2` and `3` lack a `0`-coloured
neighbour initially and are simultaneously recoloured to `0`. -/
theorem not_valid_simultaneous_recoloring :
    (pathGraph 4).Adj 2 3 ∧
      simultaneousRecolor (pathGraph 4) 0 pathFourColoring 2 = 0 ∧
      simultaneousRecolor (pathGraph 4) 0 pathFourColoring 3 = 0 ∧
      ¬ ∀ ⦃u v : Fin 4⦄, (pathGraph 4).Adj u v →
          simultaneousRecolor (pathGraph 4) 0 pathFourColoring u ≠
            simultaneousRecolor (pathGraph 4) 0 pathFourColoring v := by
  have h23 : (pathGraph 4).Adj 2 3 := by decide
  have hs2 : simultaneousRecolor (pathGraph 4) 0 pathFourColoring 2 = 0 := by
    rw [simultaneousRecolor_def]; decide
  have hs3 : simultaneousRecolor (pathGraph 4) 0 pathFourColoring 3 = 0 := by
    rw [simultaneousRecolor_def]; decide
  exact ⟨h23, hs2, hs3, fun hval ↦ hval h23 (hs2.trans hs3.symm)⟩

/-- On `counterexampleGraphG6`, every colour class of any optimal `3`-colouring `C` already
dominates the graph, so `colourResolveComplete` equals `colourResolve` and has cardinality
`2 < 3 = counterexampleGraphG6.indepNum` for every heuristic `h` and traversal `order`. -/
theorem colourResolveComplete_counterexampleGraphG6_eq_colourResolve
    (C : counterexampleGraphG6.Coloring (Fin 3)) (h : ColourHeuristic (Fin 6) (Fin 3))
    (order : List (Fin 6)) :
    colourResolveComplete counterexampleGraphG6 C h order =
      colourResolve counterexampleGraphG6 C h ∧
      #(colourResolveComplete counterexampleGraphG6 C h order) = 2 ∧
      #(colourResolveComplete counterexampleGraphG6 C h order) <
        counterexampleGraphG6.indepNum ∧
      ¬ counterexampleGraphG6.toDigraph.IsMaximumAdmissible
          (colourResolveComplete counterexampleGraphG6 C h order) := by
  let cBest := bestColour counterexampleGraphG6 C h Finset.univ_nonempty
  have hdom : ∀ v ∈ order, C v = cBest ∨ ∃ w, counterexampleGraphG6.Adj v w ∧ C w = cBest := by
    intro v _
    rcases colourClassFinset_coloring_fin_three_cases C cBest with hc | hc | hc
    · have h0 : C 0 = cBest := mem_colourClassFinset.mp (by rw [hc]; simp)
      have h4 : C 4 = cBest := mem_colourClassFinset.mp (by rw [hc]; simp)
      fin_cases v <;> first | exact .inl h0 | exact .inl h4 | exact .inr ⟨0, by decide, h0⟩
    · have h1 : C 1 = cBest := mem_colourClassFinset.mp (by rw [hc]; simp)
      have h5 : C 5 = cBest := mem_colourClassFinset.mp (by rw [hc]; simp)
      fin_cases v <;> first | exact .inl h1 | exact .inl h5 | exact .inr ⟨1, by decide, h1⟩
    · have h2 : C 2 = cBest := mem_colourClassFinset.mp (by rw [hc]; simp)
      have h3 : C 3 = cBest := mem_colourClassFinset.mp (by rw [hc]; simp)
      fin_cases v <;> first | exact .inl h2 | exact .inl h3 | exact .inr ⟨2, by decide, h2⟩
  have heq : colourResolveComplete counterexampleGraphG6 C h order =
      colourResolve counterexampleGraphG6 C h := by
    rw [colourResolveComplete_def, colourResolve_def, colourResolveCompleteAt_def]
    exact congrArg (fun φ ↦ colourClassFinset φ cBest) (recolorList_eq_self_of_forall_mem hdom)
  obtain ⟨hcard, hnotmax⟩ := not_isMaximumAdmissible_colourClassFinset_counterexampleGraphG6 C cBest
  rw [← colourResolve_def] at hcard hnotmax
  refine ⟨heq, heq.symm ▸ hcard, ?_, heq.symm ▸ hnotmax⟩
  rw [heq, hcard, indepNum_counterexampleGraphG6]; decide

/-- Specialization of `colourResolveComplete_counterexampleGraphG6_eq_colourResolve` to
`optimalColoringG6` and `maxClassHeuristic`: for any full traversal `order` of `Fin 6`,
`colourResolveComplete` produces a complete extension of size `2 < 3 = indepNum`. -/
theorem isCompleteExtension_and_card_two_colourResolveComplete_optimalColoringG6
    {order : List (Fin 6)} (hcover : ∀ v : Fin 6, v ∈ order) :
    counterexampleGraphG6.toDigraph.IsCompleteExtension
        (colourResolveComplete counterexampleGraphG6 optimalColoringG6 maxClassHeuristic order :
          Set (Fin 6)) ∧
      #(colourResolveComplete counterexampleGraphG6 optimalColoringG6 maxClassHeuristic order) =
        2 ∧
      #(colourResolveComplete counterexampleGraphG6 optimalColoringG6 maxClassHeuristic order) <
        counterexampleGraphG6.indepNum := by
  obtain ⟨-, hcard, hlt, -⟩ :=
    colourResolveComplete_counterexampleGraphG6_eq_colourResolve optimalColoringG6
      maxClassHeuristic order
  exact ⟨isCompleteExtension_colourResolveComplete counterexampleGraphG6 optimalColoringG6
    maxClassHeuristic hcover, hcard, hlt⟩

end Papers.arxiv_2501_11799
end
