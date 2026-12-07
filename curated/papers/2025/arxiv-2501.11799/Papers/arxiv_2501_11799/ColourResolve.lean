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

public import PaperLib.Combinatorics.Digraph.Argumentation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Max

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Normative Conflict Graphs, `ColourResolve`, `DSatur`, and Policy-Adaptable Heuristics

This module formalizes the conflict-graph examples, `ColourResolve`, its
admissibility guarantee, Brélaz's `DSatur` greedy colouring algorithm, and the policy-adaptable
heuristic family from `arXiv:2501.11799v1`
(Sections 2.2–2.3, 4.1–4.2, and 5.1–5.3), proved under standard Lean axioms:

- **Conflict graphs & examples**: `andyConflictGraph` and
  `colouringExampleGraph` (`\label{examplescolouring}`, $K_{3,3}$ on `Fin 6`: valid `4`-colouring
  in Fig. 2(a), optimal `2`-colouring with maximum independent sets `{0, 2, 4}` and `{1, 3, 5}` in
  Fig. 2(b), and invalid `3`-assignment in Fig. 2(c)).
- **`ColourResolve` & `DSatur`**: `ColourHeuristic`, `colourClassFinset`, `IsMaximisingColour`,
  `bestColour`, `colourResolveOn`, `colourResolve`, admissibility theorems
  `isAdmissible_colourClass`, `isAdmissible_of_isMaximisingColour`, `isAdmissible_colourResolveOn`,
  `isAdmissible_colourResolve`, and `DSatur` (`saturationDegree`, `leastAvailableColour`,
  `IsDSaturChoice`, `dsaturMap`, `dsaturColoring`, `dsaturColoringFin`).
- **Heuristics & complete-graph analysis**: `prefHeuristic`, `lexPosteriorHeuristic`,
  `lexSuperiorHeuristic`, `lexSpecialisRel`, `lexSpecialisHeuristic`, `vertexNetScore`,
  `netPrefHeuristic` (zero-sum laws and `K_{16}` top-norm score `15`), and `maxClassHeuristic`.
-/

@[expose] public section
namespace Papers.arxiv_2501_11799
open Finset SimpleGraph Digraph

/-! ### 1. Conflict Graphs and Graph-Colouring Examples (Sections 2.2–2.3) -/

/-- Andy's six-norm retail conflict graph on `Fin 6` (0-indexed for Norms 1 through 6), with
undirected conflict edges `{1, 3}` (Norms 2 and 4) and `{4, 5}` (Norms 5 and 6). -/
def andyConflictGraph : SimpleGraph (Fin 6) where
  Adj u v := (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4)
  symm := ⟨fun _ _ h ↦ by rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩
  loopless := ⟨fun v h ↦ by fin_cases v <;> simp_all⟩
@[simp, grind =] theorem andyConflictGraph_adj (u v : Fin 6) :
    andyConflictGraph.Adj u v ↔
      (u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1) ∨ (u = 4 ∧ v = 5) ∨ (u = 5 ∧ v = 4) := .rfl
instance instDecidableRelAndyConflictGraphAdj : DecidableRel andyConflictGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (andyConflictGraph_adj u v).symm
theorem not_andyConflictGraph_adj_zero_two : ¬ andyConflictGraph.Adj 0 2 := by decide
theorem andyConflictGraph_adj_one_three : andyConflictGraph.Adj 1 3 := by decide
theorem andyConflictGraph_adj_four_five : andyConflictGraph.Adj 4 5 := by decide
theorem card_edgeFinset_andyConflictGraph : #andyConflictGraph.edgeFinset = 2 := by decide

/-- Explicit proper `2`-colouring of `andyConflictGraph`. -/
def andyConflictColoringTwo : andyConflictGraph.Coloring (Fin 2) :=
  Coloring.mk (fun v ↦ if v = 3 ∨ v = 5 then 1 else 0) fun {u v} huv ↦ by
    fin_cases u <;> fin_cases v <;> simp_all
theorem chromaticNumber_andyConflictGraph : andyConflictGraph.chromaticNumber = 2 := by
  change andyConflictGraph.chromaticNumber = (1 : ℕ) + 1
  rw [chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨⟨andyConflictColoringTwo⟩, fun ⟨C⟩ ↦
    C.valid andyConflictGraph_adj_one_three (Subsingleton.elim (C 1) (C 3))⟩

/-- Six-vertex conflict graph from Figure 2 (`\label{examplescolouring}`, `K_{3,3}` formed by a
6-cycle plus 3 main diagonals) indexed clockwise around the hexagon (`0` = left, `1` = top-left,
`2` = top-right, `3` = right, `4` = bottom-right, `5` = bottom-left), with bipartite parts
`{0, 2, 4}` and `{1, 3, 5}`. -/
def colouringExampleGraph : SimpleGraph (Fin 6) where
  Adj u v :=
    ((u = 0 ∨ u = 2 ∨ u = 4) ∧ (v = 1 ∨ v = 3 ∨ v = 5)) ∨
    ((u = 1 ∨ u = 3 ∨ u = 5) ∧ (v = 0 ∨ v = 2 ∨ v = 4))
  symm := ⟨fun _ _ h ↦ h.elim (fun h ↦ .inr h.symm) (fun h ↦ .inl h.symm)⟩
  loopless := ⟨fun v h ↦ by fin_cases v <;> simp_all⟩
@[simp, grind =] theorem colouringExampleGraph_adj (u v : Fin 6) :
    colouringExampleGraph.Adj u v ↔
      ((u = 0 ∨ u = 2 ∨ u = 4) ∧ (v = 1 ∨ v = 3 ∨ v = 5)) ∨
      ((u = 1 ∨ u = 3 ∨ u = 5) ∧ (v = 0 ∨ v = 2 ∨ v = 4)) := .rfl
instance instDecidableRelColouringExampleGraphAdj : DecidableRel colouringExampleGraph.Adj :=
  fun u v ↦ decidable_of_iff _ (colouringExampleGraph_adj u v).symm
theorem card_edgeFinset_colouringExampleGraph : #colouringExampleGraph.edgeFinset = 9 := by decide

/-- Valid `4`-colouring shown in Figure 2(a) (`colouringexample3.svg`, captioned "5-colouring" in
`dissertation.tex`), mapping `0, 2 ↦ 0` (green), `1, 5 ↦ 1` (red), `3 ↦ 2` (yellow), and
`4 ↦ 3` (blue). -/
def colouringExampleFour : colouringExampleGraph.Coloring (Fin 4) :=
  Coloring.mk ![0, 1, 0, 2, 3, 1] fun {u v} huv ↦ by fin_cases u <;> fin_cases v <;> simp_all
@[simp] theorem colouringExampleFour_apply (v : Fin 6) :
    colouringExampleFour v = ![0, 1, 0, 2, 3, 1] v := rfl
theorem colorable_four_colouringExampleGraph : colouringExampleGraph.Colorable 4 :=
  ⟨colouringExampleFour⟩

/-- Optimal proper `2`-colouring from Figure 2(b) (`colouringexample1.svg`) alternating blue
(`0` on `{0, 2, 4}`) and red (`1` on `{1, 3, 5}`). -/
def colouringExampleTwo : colouringExampleGraph.Coloring (Fin 2) :=
  Coloring.mk (fun v ↦ if v = 0 ∨ v = 2 ∨ v = 4 then 0 else 1) fun {u v} huv ↦ by
    fin_cases u <;> fin_cases v <;> simp_all
@[simp] theorem colouringExampleTwo_apply (v : Fin 6) :
    colouringExampleTwo v = if v = 0 ∨ v = 2 ∨ v = 4 then 0 else 1 := rfl
theorem chromaticNumber_colouringExampleGraph : colouringExampleGraph.chromaticNumber = 2 := by
  change colouringExampleGraph.chromaticNumber = (1 : ℕ) + 1
  rw [chromaticNumber_eq_iff_colorable_not_colorable]
  exact ⟨⟨colouringExampleTwo⟩, fun ⟨C⟩ ↦
    C.valid (by decide : colouringExampleGraph.Adj 0 1) (Subsingleton.elim (C 0) (C 1))⟩

/-- `{0, 2, 4}` is a maximum independent set of `colouringExampleGraph` (`K_{3,3}`). -/
theorem isMaximumIndepSet_colouringExampleGraph :
    colouringExampleGraph.IsMaximumIndepSet {0, 2, 4} := by
  rw [isMaximumIndepSet_iff]
  refine ⟨fun u hu v hv _ ↦ by fin_cases u <;> fin_cases v <;> simp_all, fun t ht ↦ ?_⟩
  by_cases h024 : (0 : Fin 6) ∈ t ∨ (2 : Fin 6) ∈ t ∨ (4 : Fin 6) ∈ t
  · have hsub : t ⊆ {0, 2, 4} := fun v hv ↦ by
      have hnot : ∀ w ∈ t, w = 0 ∨ w = 2 ∨ w = 4 → v ≠ 1 ∧ v ≠ 3 ∧ v ≠ 5 := fun w hw hw024 ↦ by
        rcases hw024 with rfl | rfl | rfl <;>
          exact ⟨fun h ↦ ht hw (h ▸ hv) (by decide) (by decide),
            fun h ↦ ht hw (h ▸ hv) (by decide) (by decide),
            fun h ↦ ht hw (h ▸ hv) (by decide) (by decide)⟩
      rcases h024 with h0 | h2 | h4
      · have := hnot 0 h0 (.inl rfl); fin_cases v <;> simp_all
      · have := hnot 2 h2 (.inr (.inl rfl)); fin_cases v <;> simp_all
      · have := hnot 4 h4 (.inr (.inr rfl)); fin_cases v <;> simp_all
    exact (Finset.card_le_card hsub).trans (by decide)
  · push Not at h024
    exact (Finset.card_le_card (t := {1, 3, 5}) fun v hv ↦ by fin_cases v <;> simp_all).trans
      (by decide)

/-- Invalid `3`-colour assignment from Figure 2(c) (`colouringexample4.svg`: `![0, 1, 1, 2, 2, 0]`
for green, red, blue), clashing along edges `{1, 2}`, `{3, 4}`, and `{5, 0}`. -/
def colouringExampleInvalidThree : Fin 6 → Fin 3 := ![0, 1, 1, 2, 2, 0]
theorem not_valid_colouringExampleInvalidThree :
    ¬ ∀ ⦃u v : Fin 6⦄, colouringExampleGraph.Adj u v →
      colouringExampleInvalidThree u ≠ colouringExampleInvalidThree v :=
  fun h ↦ h (u := 1) (v := 2) (by decide) (by decide)

/-! ### 2. `ColourResolve`, Admissibility (Proposition 1), and Brélaz's `DSatur` (Section 4.1) -/

/-- A colour heuristic scores a colour `c : α` under a conflict graph `G` and map `φ : V → α`. -/
abbrev ColourHeuristic (V α : Type*) : Type _ := SimpleGraph V → (V → α) → α → ℝ

section ColourResolve
variable {V α : Type*}

/-- Finite colour class `{v : V | φ v = c}` of a vertex-colour assignment `φ : V → α`. -/
def colourClassFinset [Fintype V] [DecidableEq α] (φ : V → α) (c : α) : Finset V :=
  Finset.univ.filter fun v ↦ φ v = c
lemma colourClassFinset_def [Fintype V] [DecidableEq α] (φ : V → α) (c : α) :
    colourClassFinset φ c = Finset.univ.filter fun v ↦ φ v = c := rfl
@[simp, grind =] theorem mem_colourClassFinset [Fintype V] [DecidableEq α] {φ : V → α} {c : α}
    {v : V} : v ∈ colourClassFinset φ c ↔ φ v = c := by simp [colourClassFinset]
theorem coe_colourClassFinset_coloring [Fintype V] [DecidableEq α] {G : SimpleGraph V}
    (C : G.Coloring α) (c : α) : (colourClassFinset C c : Set V) = C.colorClass c := by
  ext v; simp [Coloring.colorClass]
theorem isIndepSet_colourClassFinset [Fintype V] [DecidableEq α] {G : SimpleGraph V}
    (C : G.Coloring α) (c : α) : G.IsIndepSet (colourClassFinset C c : Set V) := by
  rw [coe_colourClassFinset_coloring]; exact C.isIndepSet_colorClass c
theorem disjoint_colourClassFinset [Fintype V] [DecidableEq α] (φ : V → α) {c₁ c₂ : α}
    (hne : c₁ ≠ c₂) : Disjoint (colourClassFinset φ c₁) (colourClassFinset φ c₂) :=
  Finset.disjoint_left.mpr fun _ hv₁ hv₂ ↦
    hne ((mem_colourClassFinset.mp hv₁).symm.trans (mem_colourClassFinset.mp hv₂))
theorem biUnion_colourClassFinset_of_forall_mem [Fintype V] [DecidableEq V] [DecidableEq α]
    {φ : V → α} {palette : Finset α} (hpal : ∀ v : V, φ v ∈ palette) :
    palette.biUnion (colourClassFinset φ) = Finset.univ := by
  ext v; simp only [Finset.mem_biUnion, mem_colourClassFinset, Finset.mem_univ, iff_true]
  exact ⟨φ v, hpal v, rfl⟩

/-- Relational specification that `cBest ∈ palette` maximises `h G C` across `palette`. -/
def IsMaximisingColour (G : SimpleGraph V) (C : G.Coloring α) (h : ColourHeuristic V α)
    (palette : Finset α) (cBest : α) : Prop :=
  cBest ∈ palette ∧ ∀ c ∈ palette, h G C c ≤ h G C cBest
lemma isMaximisingColour_def (G : SimpleGraph V) (C : G.Coloring α) (h : ColourHeuristic V α)
    (palette : Finset α) (cBest : α) : IsMaximisingColour G C h palette cBest =
      (cBest ∈ palette ∧ ∀ c ∈ palette, h G C c ≤ h G C cBest) := rfl
@[simp, grind =] theorem isMaximisingColour_iff {G : SimpleGraph V} {C : G.Coloring α}
    {h : ColourHeuristic V α} {palette : Finset α} {cBest : α} :
    IsMaximisingColour G C h palette cBest ↔
      cBest ∈ palette ∧ ∀ c ∈ palette, h G C c ≤ h G C cBest := .rfl

/-- Canonical choice of a colour in a nonempty finite `palette` maximising `h G C`. -/
noncomputable def bestColour (G : SimpleGraph V) (C : G.Coloring α) (h : ColourHeuristic V α)
    {palette : Finset α} (hne : palette.Nonempty) : α :=
  (Finset.exists_max_image palette (fun c ↦ h G C c) hne).choose
theorem bestColour_spec (G : SimpleGraph V) (C : G.Coloring α) (h : ColourHeuristic V α)
    {palette : Finset α} (hne : palette.Nonempty) :
    IsMaximisingColour G C h palette (bestColour G C h hne) :=
  (Finset.exists_max_image palette (fun c ↦ h G C c) hne).choose_spec
theorem bestColour_mem (G : SimpleGraph V) (C : G.Coloring α) (h : ColourHeuristic V α)
    {palette : Finset α} (hne : palette.Nonempty) : bestColour G C h hne ∈ palette :=
  (bestColour_spec G C h hne).1
theorem le_bestColour (G : SimpleGraph V) (C : G.Coloring α) (h : ColourHeuristic V α)
    {palette : Finset α} (hne : palette.Nonempty) {c : α} (hc : c ∈ palette) :
    h G C c ≤ h G C (bestColour G C h hne) := (bestColour_spec G C h hne).2 c hc
theorem bestColour_eq_of_strict_max {G : SimpleGraph V} {C : G.Coloring α}
    {h : ColourHeuristic V α} {palette : Finset α} (hne : palette.Nonempty) {c₀ : α}
    (hc₀ : c₀ ∈ palette) (hstrict : ∀ c ∈ palette, c ≠ c₀ → h G C c < h G C c₀) :
    bestColour G C h hne = c₀ := by
  by_contra hne_best
  exact (hstrict _ (bestColour_mem G C h hne) hne_best).not_ge (le_bestColour G C h hne hc₀)

/-- General palette form of `ColourResolve`: returns the colour class of `bestColour G C h hne`. -/
noncomputable def colourResolveOn [Fintype V] [DecidableEq α] (G : SimpleGraph V)
    (C : G.Coloring α) (h : ColourHeuristic V α) {palette : Finset α} (hne : palette.Nonempty) :
    Finset V := colourClassFinset C (bestColour G C h hne)
lemma colourResolveOn_def [Fintype V] [DecidableEq α] (G : SimpleGraph V) (C : G.Coloring α)
    (h : ColourHeuristic V α) {palette : Finset α} (hne : palette.Nonempty) :
    colourResolveOn G C h hne = colourClassFinset C (bestColour G C h hne) := rfl
@[simp, grind =] theorem mem_colourResolveOn [Fintype V] [DecidableEq α] {G : SimpleGraph V}
    {C : G.Coloring α} {h : ColourHeuristic V α} {palette : Finset α} (hne : palette.Nonempty)
    {v : V} : v ∈ colourResolveOn G C h hne ↔ C v = bestColour G C h hne := mem_colourClassFinset

/-- `ColourResolve` for a `k`-colouring `C : G.Coloring (Fin k)` (`k ≥ 1`). -/
noncomputable def colourResolve [Fintype V] {k : ℕ} [NeZero k] (G : SimpleGraph V)
    (C : G.Coloring (Fin k)) (h : ColourHeuristic V (Fin k)) : Finset V :=
  colourClassFinset C (bestColour G C h Finset.univ_nonempty)
lemma colourResolve_def [Fintype V] {k : ℕ} [NeZero k] (G : SimpleGraph V)
    (C : G.Coloring (Fin k)) (h : ColourHeuristic V (Fin k)) :
    colourResolve G C h = colourClassFinset C (bestColour G C h Finset.univ_nonempty) := rfl
theorem colourResolve_eq_colourResolveOn [Fintype V] {k : ℕ} [NeZero k] (G : SimpleGraph V)
    (C : G.Coloring (Fin k)) (h : ColourHeuristic V (Fin k)) :
    colourResolve G C h = colourResolveOn G C h Finset.univ_nonempty := rfl
@[simp, grind =] theorem mem_colourResolve [Fintype V] {k : ℕ} [NeZero k] {G : SimpleGraph V}
    {C : G.Coloring (Fin k)} {h : ColourHeuristic V (Fin k)} {v : V} :
    v ∈ colourResolve G C h ↔ C v = bestColour G C h Finset.univ_nonempty := mem_colourClassFinset

/-- Every colour class `C.colorClass c` of any proper vertex colouring `C` of an undirected
conflict graph `G` is admissible in `G.toDigraph`. -/
theorem isAdmissible_colourClass (G : SimpleGraph V) (C : G.Coloring α) (c : α) :
    G.toDigraph.IsAdmissible (C.colorClass c) :=
  ⟨fun _ hu _ hv huv ↦ C.valid huv (hu.trans hv.symm), fun a ha _ hba ↦ ⟨a, ha, hba.symm⟩⟩
theorem isAdmissible_colourClassFinset [Fintype V] [DecidableEq α] (G : SimpleGraph V)
    (C : G.Coloring α) (c : α) : G.toDigraph.IsAdmissible (colourClassFinset C c : Set V) := by
  rw [coe_colourClassFinset_coloring]; exact isAdmissible_colourClass G C c

/-- Admissibility holds for the colour class of any colour `cBest` maximising `h` over `palette`,
regardless of tie-breaking. -/
theorem isAdmissible_of_isMaximisingColour [Fintype V] [DecidableEq α] {G : SimpleGraph V}
    {C : G.Coloring α} {h : ColourHeuristic V α} {palette : Finset α} {Ω : Finset V}
    (hΩ : ∃ cBest : α, IsMaximisingColour G C h palette cBest ∧ Ω = colourClassFinset C cBest) :
    G.toDigraph.IsAdmissible (Ω : Set V) := by
  obtain ⟨cBest, -, rfl⟩ := hΩ; exact isAdmissible_colourClassFinset G C cBest
theorem isAdmissible_colourResolveOn [Fintype V] [DecidableEq α] (G : SimpleGraph V)
    (C : G.Coloring α) (h : ColourHeuristic V α) {palette : Finset α} (hne : palette.Nonempty) :
    G.toDigraph.IsAdmissible (colourResolveOn G C h hne : Set V) :=
  isAdmissible_of_isMaximisingColour ⟨bestColour G C h hne, bestColour_spec G C h hne, rfl⟩
theorem isAdmissible_colourResolve [Fintype V] {k : ℕ} [NeZero k] (G : SimpleGraph V)
    (C : G.Coloring (Fin k)) (h : ColourHeuristic V (Fin k)) :
    G.toDigraph.IsAdmissible (colourResolve G C h : Set V) :=
  isAdmissible_colourResolveOn G C h Finset.univ_nonempty

end ColourResolve
end Papers.arxiv_2501_11799
end

/-! ### 2b. Brélaz's `DSatur` Greedy Graph-Colouring Algorithm (Algorithm 2) -/

public section
namespace Papers.arxiv_2501_11799
open Finset SimpleGraph Digraph

section DSatur
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Set of colours currently assigned by `φ` to already-coloured neighbours of `v` in `G`. -/
@[expose] def neighbourColours (G : SimpleGraph V) [DecidableRel G.Adj] (colored : Finset V)
    (φ : V → ℕ) (v : V) : Finset ℕ := (G.neighborFinset v ∩ colored).image φ
lemma neighbourColours_def (G : SimpleGraph V) [DecidableRel G.Adj] (colored : Finset V)
    (φ : V → ℕ) (v : V) : neighbourColours G colored φ v = (G.neighborFinset v ∩ colored).image φ :=
  rfl
@[simp, grind =] theorem mem_neighbourColours {G : SimpleGraph V} [DecidableRel G.Adj]
    {colored : Finset V} {φ : V → ℕ} {v : V} {c : ℕ} :
    c ∈ neighbourColours G colored φ v ↔ ∃ w ∈ colored, G.Adj v w ∧ φ w = c := by
  simp only [neighbourColours, Finset.mem_image, Finset.mem_inter, mem_neighborFinset]
  exact ⟨fun ⟨w, ⟨hvw, hw⟩, hφ⟩ ↦ ⟨w, hw, hvw, hφ⟩, fun ⟨w, hw, hvw, hφ⟩ ↦ ⟨w, ⟨hvw, hw⟩, hφ⟩⟩

/-- Brélaz's saturation degree of `v`: distinct colours among coloured neighbours of `v` in `G`. -/
@[expose] def saturationDegree (G : SimpleGraph V) [DecidableRel G.Adj] (colored : Finset V)
    (φ : V → ℕ) (v : V) : ℕ := #(neighbourColours G colored φ v)
lemma saturationDegree_def (G : SimpleGraph V) [DecidableRel G.Adj] (colored : Finset V)
    (φ : V → ℕ) (v : V) : saturationDegree G colored φ v = #(neighbourColours G colored φ v) := rfl
@[simp] theorem saturationDegree_empty (G : SimpleGraph V) [DecidableRel G.Adj] (φ : V → ℕ)
    (v : V) : saturationDegree G ∅ φ v = 0 := by simp [saturationDegree, neighbourColours]
theorem saturationDegree_le_degree (G : SimpleGraph V) [DecidableRel G.Adj] (colored : Finset V)
    (φ : V → ℕ) (v : V) : saturationDegree G colored φ v ≤ G.degree v :=
  Finset.card_image_le.trans ((Finset.card_le_card Finset.inter_subset_left).trans_eq
    (G.card_neighborFinset_eq_degree v))
theorem saturationDegree_le_card_sub_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (colored : Finset V) (φ : V → ℕ) (v : V) :
    saturationDegree G colored φ v ≤ Fintype.card V - 1 := by
  have hlt := G.degree_lt_card_verts v; have hle := saturationDegree_le_degree G colored φ v; omega

/-- Least natural-number colour not present among the coloured neighbours of `v`. -/
@[expose] noncomputable def leastAvailableColour (G : SimpleGraph V) [DecidableRel G.Adj]
    (colored : Finset V) (φ : V → ℕ) (v : V) : ℕ :=
  sInf {c : ℕ | c ∉ neighbourColours G colored φ v}
lemma leastAvailableColour_def (G : SimpleGraph V) [DecidableRel G.Adj] (colored : Finset V)
    (φ : V → ℕ) (v : V) :
    leastAvailableColour G colored φ v = sInf {c : ℕ | c ∉ neighbourColours G colored φ v} := rfl

private lemma exists_le_saturationDegree_notMem_neighbourColours (G : SimpleGraph V)
    [DecidableRel G.Adj] (colored : Finset V) (φ : V → ℕ) (v : V) :
    ∃ c ≤ saturationDegree G colored φ v, c ∉ neighbourColours G colored φ v := by
  by_contra! hall
  have hcard := Finset.card_le_card (s := Finset.range (saturationDegree G colored φ v + 1))
    (t := neighbourColours G colored φ v) fun c hc ↦
      hall c (Nat.lt_succ_iff.mp (Finset.mem_range.mp hc))
  rw [Finset.card_range, ← saturationDegree_def] at hcard; omega

theorem leastAvailableColour_notMem_neighbourColours (G : SimpleGraph V) [DecidableRel G.Adj]
    (colored : Finset V) (φ : V → ℕ) (v : V) :
    leastAvailableColour G colored φ v ∉ neighbourColours G colored φ v := by
  obtain ⟨c, -, hc⟩ := exists_le_saturationDegree_notMem_neighbourColours G colored φ v
  exact Nat.sInf_mem (s := {c : ℕ | c ∉ neighbourColours G colored φ v}) ⟨c, hc⟩
theorem mem_neighbourColours_of_lt_leastAvailableColour {G : SimpleGraph V} [DecidableRel G.Adj]
    {colored : Finset V} {φ : V → ℕ} {v : V} {c : ℕ}
    (hc : c < leastAvailableColour G colored φ v) : c ∈ neighbourColours G colored φ v := by
  by_contra hnot; exact hc.not_ge (Nat.sInf_le hnot)
theorem leastAvailableColour_le_saturationDegree (G : SimpleGraph V) [DecidableRel G.Adj]
    (colored : Finset V) (φ : V → ℕ) (v : V) :
    leastAvailableColour G colored φ v ≤ saturationDegree G colored φ v := by
  obtain ⟨c, hcle, hc⟩ := exists_le_saturationDegree_notMem_neighbourColours G colored φ v
  exact (Nat.sInf_le hc).trans hcle
theorem leastAvailableColour_le_card_sub_one (G : SimpleGraph V) [DecidableRel G.Adj]
    (colored : Finset V) (φ : V → ℕ) (v : V) :
    leastAvailableColour G colored φ v ≤ Fintype.card V - 1 :=
  (leastAvailableColour_le_saturationDegree G colored φ v).trans
    (saturationDegree_le_card_sub_one G colored φ v)

/-- Predicate that `v` is an uncoloured vertex maximising `(saturationDegree, degree)`
lexicographically, with remaining ties left arbitrary. -/
@[expose] def IsDSaturChoice (G : SimpleGraph V) [DecidableRel G.Adj] (colored : Finset V)
    (φ : V → ℕ) (v : V) : Prop :=
  v ∈ Finset.univ \ colored ∧ ∀ u ∈ Finset.univ \ colored,
    saturationDegree G colored φ u < saturationDegree G colored φ v ∨
      (saturationDegree G colored φ u = saturationDegree G colored φ v ∧ G.degree u ≤ G.degree v)
lemma isDSaturChoice_def (G : SimpleGraph V) [DecidableRel G.Adj] (colored : Finset V) (φ : V → ℕ)
    (v : V) : IsDSaturChoice G colored φ v = (v ∈ Finset.univ \ colored ∧
      ∀ u ∈ Finset.univ \ colored,
        saturationDegree G colored φ u < saturationDegree G colored φ v ∨
          (saturationDegree G colored φ u = saturationDegree G colored φ v ∧
            G.degree u ≤ G.degree v)) := rfl

theorem exists_isDSaturChoice (G : SimpleGraph V) [DecidableRel G.Adj] (colored : Finset V)
    (φ : V → ℕ) (hne : (Finset.univ \ colored).Nonempty) :
    ∃ v : V, IsDSaturChoice G colored φ v := by
  let B : ℕ := Fintype.card V + 1
  let score : V → ℕ := fun u ↦ saturationDegree G colored φ u * B + G.degree u
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image (Finset.univ \ colored) score hne
  refine ⟨v, hv, fun u hu ↦ ?_⟩
  have hle : score u ≤ score v := hmax u hu
  have hdu : G.degree u < B := Nat.lt_succ_of_lt (G.degree_lt_card_verts u)
  have hdv : G.degree v < B := Nat.lt_succ_of_lt (G.degree_lt_card_verts v)
  rcases lt_trichotomy (saturationDegree G colored φ u) (saturationDegree G colored φ v) with
    hlt | heq | hgt
  · exact .inl hlt
  · dsimp only [score] at hle; rw [heq] at hle; exact .inr ⟨heq, by omega⟩
  · have hmul := Nat.mul_le_mul_right B hgt
    dsimp only [score] at hle; rw [Nat.succ_mul] at hmul; omega

private noncomputable def dsaturStep (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V × (V → ℕ)) : Finset V × (V → ℕ) :=
  if hne : (Finset.univ \ s.1).Nonempty then
    let v := (exists_isDSaturChoice G s.1 s.2 hne).choose
    (insert v s.1, Function.update s.2 v (leastAvailableColour G s.1 s.2 v))
  else s

private def dsaturValid (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V × (V → ℕ)) : Prop :=
  (∀ ⦃u w : V⦄, u ∈ s.1 → w ∈ s.1 → G.Adj u w → s.2 u ≠ s.2 w) ∧ ∀ u : V, s.2 u ≤ G.degree u

private lemma dsaturValid_step (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : Finset V × (V → ℕ)} (hs : dsaturValid G s) : dsaturValid G (dsaturStep G s) := by
  by_cases hne : (Finset.univ \ s.1).Nonempty
  · simp only [dsaturStep, hne, ↓reduceDIte]
    set v := (exists_isDSaturChoice G s.1 s.2 hne).choose
    have hv_notMem : v ∉ s.1 :=
      (Finset.mem_sdiff.mp (exists_isDSaturChoice G s.1 s.2 hne).choose_spec.1).2
    have hc_notMem := leastAvailableColour_notMem_neighbourColours G s.1 s.2 v
    refine ⟨fun u w hu hw huv ↦ ?_, fun u ↦ ?_⟩
    · dsimp only at hu hw ⊢
      rcases Finset.mem_insert.mp hu with rfl | hu' <;>
        rcases Finset.mem_insert.mp hw with rfl | hw'
      · exact (G.loopless.irrefl _ huv).elim
      · rw [Function.update_self, Function.update_of_ne huv.ne.symm]
        exact fun heq ↦ hc_notMem (mem_neighbourColours.mpr ⟨w, hw', huv, heq.symm⟩)
      · rw [Function.update_self, Function.update_of_ne huv.ne]
        exact fun heq ↦ hc_notMem (mem_neighbourColours.mpr ⟨u, hu', huv.symm, heq⟩)
      · rw [Function.update_of_ne (fun h : u = v ↦ hv_notMem (h ▸ hu')),
          Function.update_of_ne (fun h : w = v ↦ hv_notMem (h ▸ hw'))]
        exact hs.1 hu' hw' huv
    · dsimp only; by_cases huv : u = v
      · rw [huv, Function.update_self]
        exact (leastAvailableColour_le_saturationDegree G s.1 s.2 v).trans
          (saturationDegree_le_degree G s.1 s.2 v)
      · rw [Function.update_of_ne huv]; exact hs.2 u
  · simp only [dsaturStep, hne, ↓reduceDIte]; exact hs

private lemma card_colored_iterate_dsaturStep (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∀ n : ℕ, #(((dsaturStep G)^[n] (∅, fun _ ↦ 0)).1) = min n (Fintype.card V)
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    set s := (dsaturStep G)^[n] (∅, fun _ ↦ 0)
    have ih := card_colored_iterate_dsaturStep G n
    by_cases hne : (Finset.univ \ s.1).Nonempty
    · simp only [dsaturStep, hne, ↓reduceDIte]
      have hv_notMem : (exists_isDSaturChoice G s.1 s.2 hne).choose ∉ s.1 :=
        (Finset.mem_sdiff.mp (exists_isDSaturChoice G s.1 s.2 hne).choose_spec.1).2
      have hlt : #s.1 < Fintype.card V :=
        lt_of_le_of_ne (Finset.card_le_univ s.1) fun hcard ↦ by
          simp [Finset.eq_univ_of_card s.1 hcard] at hne
      rw [Finset.card_insert_of_notMem hv_notMem, ih]; rw [ih] at hlt; omega
    · simp only [dsaturStep, hne, ↓reduceDIte]
      have huniv : s.1 = Finset.univ := Finset.eq_univ_of_forall fun x ↦
        Finset.sdiff_eq_empty_iff_subset.mp (Finset.not_nonempty_iff_eq_empty.mp hne)
          (Finset.mem_univ x)
      have hcard : #s.1 = Fintype.card V := by rw [huniv, Finset.card_univ]
      rw [hcard] at ih ⊢; omega

/-- Vertex-colour map produced by running Brélaz's `DSatur` algorithm for `Fintype.card V` steps. -/
noncomputable def dsaturMap (G : SimpleGraph V) [DecidableRel G.Adj] : V → ℕ :=
  (((dsaturStep G)^[Fintype.card V] (∅, fun _ ↦ 0))).2

private lemma dsaturValid_final (G : SimpleGraph V) [DecidableRel G.Adj] :
    dsaturValid G ((dsaturStep G)^[Fintype.card V] (∅, fun _ ↦ 0)) := by
  have hind : ∀ n : ℕ, dsaturValid G ((dsaturStep G)^[n] (∅, fun _ ↦ 0)) := fun n ↦ by
    induction n with
    | zero => exact ⟨fun _ _ hu ↦ (Finset.notMem_empty _ hu).elim, fun _ ↦ Nat.zero_le _⟩
    | succ n ih => rw [Function.iterate_succ_apply']; exact dsaturValid_step G ih
  exact hind (Fintype.card V)

private lemma colored_final_eq_univ (G : SimpleGraph V) [DecidableRel G.Adj] :
    (((dsaturStep G)^[Fintype.card V] (∅, fun _ ↦ 0))).1 = Finset.univ :=
  Finset.eq_univ_of_card _ (by simpa using card_colored_iterate_dsaturStep G (Fintype.card V))

theorem dsaturMap_le_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    dsaturMap G v ≤ G.degree v := (dsaturValid_final G).2 v
theorem dsaturMap_lt_card (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    dsaturMap G v < Fintype.card V :=
  (dsaturMap_le_degree G v).trans_lt (G.degree_lt_card_verts v)
theorem dsaturMap_ne_of_adj (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V}
    (huv : G.Adj u v) : dsaturMap G u ≠ dsaturMap G v := by
  dsimp only [dsaturMap]; have huniv := colored_final_eq_univ G
  exact (dsaturValid_final G).1 (huniv ▸ Finset.mem_univ u) (huniv ▸ Finset.mem_univ v) huv

/-- Brélaz's `DSatur` proper graph colouring packaged as a `G.Coloring ℕ`. -/
@[expose] noncomputable def dsaturColoring (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.Coloring ℕ := Coloring.mk (dsaturMap G) fun {_ _} huv ↦ dsaturMap_ne_of_adj G huv
@[simp] theorem dsaturColoring_apply (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    dsaturColoring G v = dsaturMap G v := rfl

/-- Brélaz's `DSatur` proper graph colouring valued in `Fin (Fintype.card V)`. -/
@[expose] noncomputable def dsaturColoringFin (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.Coloring (Fin (Fintype.card V)) :=
  Coloring.mk (fun v ↦ ⟨dsaturMap G v, dsaturMap_lt_card G v⟩) fun {_ _} huv h ↦
    dsaturMap_ne_of_adj G huv (congrArg Fin.val h)

end DSatur

theorem colorable_card_of_dsatur {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.Colorable (Fintype.card V) := by classical exact ⟨dsaturColoringFin G⟩

end Papers.arxiv_2501_11799
end

/-! ### 3. Policy-Adaptable Heuristics and Complete-Graph Analysis (Sections 4.2 & 5) -/

@[expose] public section
namespace Papers.arxiv_2501_11799
open Finset SimpleGraph Digraph

section LexSpecialisOrder
variable {V Cond : Type*}

/-- *Lex specialis* strict preference relation `ant u ⊂ ant v` on antecedent sets. -/
def lexSpecialisRel (ant : V → Set Cond) (u v : V) : Prop := ant u ⊂ ant v
lemma lexSpecialisRel_def (ant : V → Set Cond) (u v : V) :
    lexSpecialisRel ant u v = (ant u ⊂ ant v) := rfl
@[simp, grind =] theorem lexSpecialisRel_iff {ant : V → Set Cond} {u v : V} :
    lexSpecialisRel ant u v ↔ ant u ⊂ ant v := .rfl
theorem isStrictOrder_lexSpecialisRel (ant : V → Set Cond) :
    IsStrictOrder V (lexSpecialisRel ant) :=
  { irrefl := fun _ ↦ ssubset_irrefl _, trans := fun _ _ _ ↦ ssubset_trans }
end LexSpecialisOrder

/-- Every proper colouring of the complete conflict graph `⊤ : SimpleGraph V` is injective. -/
theorem injective_coloring_top {V α : Type*} (C : (⊤ : SimpleGraph V).Coloring α) :
    Function.Injective C := SimpleGraph.Hom.injective_of_top_hom C

section Heuristics
variable {V α : Type*} [Fintype V] [DecidableEq α]

/-- General preference-relation heuristic counting conflicting neighbours defeated under `pref`. -/
noncomputable def prefHeuristic (pref : V → V → Prop) : ColourHeuristic V α := fun G φ c ↦ by
  classical exact ∑ v ∈ colourClassFinset φ c,
    (#(Finset.univ.filter fun v' ↦ G.Adj v v' ∧ pref v v') : ℝ)
lemma prefHeuristic_def (pref : V → V → Prop) (G : SimpleGraph V) (φ : V → α) (c : α) :
    prefHeuristic pref G φ c = ∑ v ∈ colourClassFinset φ c,
      ({v' : V | G.Adj v v' ∧ pref v v'}.ncard : ℝ) := by
  classical simp only [prefHeuristic]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_; rw [← Set.ncard_coe_finset]; congr 2; ext; simp
@[simp] theorem prefHeuristic_apply (pref : V → V → Prop) (G : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel pref] (φ : V → α) (c : α) :
    prefHeuristic pref G φ c = ∑ v ∈ colourClassFinset φ c,
      (#(Finset.univ.filter fun v' ↦ G.Adj v v' ∧ pref v v') : ℝ) := by
  simp only [prefHeuristic]
  exact Finset.sum_congr rfl fun _ _ ↦
    congrArg Nat.cast (congrArg Finset.card (Finset.filter_congr_decidable _ _ _))

/-- *Lex posterior* heuristic counting conflicting neighbours `v'` with `T v < T v'`. -/
noncomputable def lexPosteriorHeuristic {τ : Type*} [Preorder τ] (T : V → τ) :
    ColourHeuristic V α := fun G φ c ↦ by
  classical exact ∑ v ∈ colourClassFinset φ c,
    (#(Finset.univ.filter fun v' ↦ G.Adj v v' ∧ T v < T v') : ℝ)
theorem lexPosteriorHeuristic_eq_prefHeuristic {τ : Type*} [Preorder τ] (T : V → τ) :
    lexPosteriorHeuristic (α := α) T = prefHeuristic (fun u v ↦ T u < T v) := by
  ext G φ c; simp only [lexPosteriorHeuristic, prefHeuristic]
lemma lexPosteriorHeuristic_def {τ : Type*} [Preorder τ] (T : V → τ) (G : SimpleGraph V)
    (φ : V → α) (c : α) : lexPosteriorHeuristic T G φ c = ∑ v ∈ colourClassFinset φ c,
      ({v' : V | G.Adj v v' ∧ T v < T v'}.ncard : ℝ) := by
  rw [lexPosteriorHeuristic_eq_prefHeuristic, prefHeuristic_def]
@[simp] theorem lexPosteriorHeuristic_apply {τ : Type*} [Preorder τ] (T : V → τ)
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableLT τ] (φ : V → α) (c : α) :
    lexPosteriorHeuristic T G φ c = ∑ v ∈ colourClassFinset φ c,
      (#(Finset.univ.filter fun v' ↦ G.Adj v v' ∧ T v < T v') : ℝ) := by
  rw [lexPosteriorHeuristic_eq_prefHeuristic, prefHeuristic_apply]

/-- *Lex superior* heuristic counting conflicting neighbours `v'` with `rankGt (ρ v) (ρ v')`. -/
noncomputable def lexSuperiorHeuristic {A : Type*} (ρ : V → A) (rankGt : A → A → Prop) :
    ColourHeuristic V α := fun G φ c ↦ by
  classical exact ∑ v ∈ colourClassFinset φ c,
    (#(Finset.univ.filter fun v' ↦ G.Adj v v' ∧ rankGt (ρ v) (ρ v')) : ℝ)
theorem lexSuperiorHeuristic_eq_prefHeuristic {A : Type*} (ρ : V → A) (rankGt : A → A → Prop) :
    lexSuperiorHeuristic (α := α) ρ rankGt = prefHeuristic (fun u v ↦ rankGt (ρ u) (ρ v)) := by
  ext G φ c; simp only [lexSuperiorHeuristic, prefHeuristic]
lemma lexSuperiorHeuristic_def {A : Type*} (ρ : V → A) (rankGt : A → A → Prop)
    (G : SimpleGraph V) (φ : V → α) (c : α) :
    lexSuperiorHeuristic ρ rankGt G φ c = ∑ v ∈ colourClassFinset φ c,
      ({v' : V | G.Adj v v' ∧ rankGt (ρ v) (ρ v')}.ncard : ℝ) := by
  rw [lexSuperiorHeuristic_eq_prefHeuristic, prefHeuristic_def]
@[simp] theorem lexSuperiorHeuristic_apply {A : Type*} (ρ : V → A) (rankGt : A → A → Prop)
    (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel rankGt] (φ : V → α) (c : α) :
    lexSuperiorHeuristic ρ rankGt G φ c = ∑ v ∈ colourClassFinset φ c,
      (#(Finset.univ.filter fun v' ↦ G.Adj v v' ∧ rankGt (ρ v) (ρ v')) : ℝ) := by
  rw [lexSuperiorHeuristic_eq_prefHeuristic, prefHeuristic_apply]

/-- *Lex specialis* colour heuristic obtained from `prefHeuristic (lexSpecialisRel ant)`. -/
noncomputable def lexSpecialisHeuristic {Cond : Type*} (ant : V → Set Cond) :
    ColourHeuristic V α := prefHeuristic (lexSpecialisRel ant)
lemma lexSpecialisHeuristic_def {Cond : Type*} (ant : V → Set Cond) :
    lexSpecialisHeuristic (α := α) ant = prefHeuristic (lexSpecialisRel ant) := rfl
theorem lexSpecialisHeuristic_eq_sum_ncard {Cond : Type*} (ant : V → Set Cond)
    (G : SimpleGraph V) (φ : V → α) (c : α) :
    lexSpecialisHeuristic ant G φ c = ∑ v ∈ colourClassFinset φ c,
      ({v' : V | G.Adj v v' ∧ ant v ⊂ ant v'}.ncard : ℝ) := by
  rw [lexSpecialisHeuristic_def, prefHeuristic_def]; rfl

/-- Per-vertex net preference score in `G`: defeated conflicting neighbours minus defeating ones. -/
noncomputable def vertexNetScore (G : SimpleGraph V) (pref : V → V → Prop) (v : V) : ℝ := by
  classical exact (#(Finset.univ.filter fun v' ↦ G.Adj v v' ∧ pref v v') : ℝ) -
    (#(Finset.univ.filter fun v' ↦ G.Adj v v' ∧ pref v' v) : ℝ)
lemma vertexNetScore_def (G : SimpleGraph V) (pref : V → V → Prop) (v : V) :
    vertexNetScore G pref v = ({v' : V | G.Adj v v' ∧ pref v v'}.ncard : ℝ) -
      ({v' : V | G.Adj v v' ∧ pref v' v}.ncard : ℝ) := by
  classical
  have hnc (p : V → Prop) [DecidablePred p] : #(Finset.univ.filter p) = {v' : V | p v'}.ncard := by
    rw [← Set.ncard_coe_finset]; congr 1; ext; simp
  simp only [vertexNetScore, hnc]
@[simp] theorem vertexNetScore_apply (G : SimpleGraph V) [DecidableRel G.Adj]
    (pref : V → V → Prop) [DecidableRel pref] (v : V) :
    vertexNetScore G pref v = (#(Finset.univ.filter fun v' ↦ G.Adj v v' ∧ pref v v') : ℝ) -
      (#(Finset.univ.filter fun v' ↦ G.Adj v v' ∧ pref v' v) : ℝ) := by
  simp only [vertexNetScore]
  congr 2 <;> exact congrArg Finset.card (Finset.filter_congr_decidable _ _ _)

/-- Modified net-score preference heuristic summing `vertexNetScore G pref v` across colour `c`. -/
noncomputable def netPrefHeuristic (pref : V → V → Prop) : ColourHeuristic V α :=
  fun G φ c ↦ ∑ v ∈ colourClassFinset φ c, vertexNetScore G pref v
lemma netPrefHeuristic_def (pref : V → V → Prop) (G : SimpleGraph V) (φ : V → α) (c : α) :
    netPrefHeuristic pref G φ c = ∑ v ∈ colourClassFinset φ c, vertexNetScore G pref v := rfl
@[simp] theorem netPrefHeuristic_apply (pref : V → V → Prop) (G : SimpleGraph V) (φ : V → α)
    (c : α) :
    netPrefHeuristic pref G φ c = ∑ v ∈ colourClassFinset φ c, vertexNetScore G pref v := rfl
theorem netPrefHeuristic_eq_sub (pref : V → V → Prop) (G : SimpleGraph V) (φ : V → α) (c : α) :
    netPrefHeuristic pref G φ c =
      prefHeuristic pref G φ c - prefHeuristic (flip pref) G φ c := by
  simp only [netPrefHeuristic_def, vertexNetScore_def, prefHeuristic_def, flip,
    Finset.sum_sub_distrib]

/-- **Zero-sum identity over all norms**: `∑ v : V, vertexNetScore G pref v = 0`. -/
theorem sum_vertexNetScore_eq_zero (G : SimpleGraph V) (pref : V → V → Prop) :
    ∑ v : V, vertexNetScore G pref v = 0 := by
  classical
  simp only [vertexNetScore_apply, Finset.sum_sub_distrib, sub_eq_zero]
  norm_cast; simp only [Finset.card_filter]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp only [G.adj_comm]

/-- **Zero-sum identity across colour classes**: summing `netPrefHeuristic` over any `palette`
covering the range of `φ` equals `0`. -/
theorem sum_netPrefHeuristic_eq_zero (G : SimpleGraph V) (pref : V → V → Prop) {φ : V → α}
    {palette : Finset α} (hpal : ∀ v : V, φ v ∈ palette) :
    ∑ c ∈ palette, netPrefHeuristic pref G φ c = 0 := by
  classical
  have hdisj : (palette : Set α).PairwiseDisjoint (colourClassFinset φ) :=
    fun _ _ _ _ hne ↦ disjoint_colourClassFinset φ hne
  simp only [netPrefHeuristic_def]
  rw [← Finset.sum_biUnion hdisj, biUnion_colourClassFinset_of_forall_mem hpal,
    sum_vertexNetScore_eq_zero]
theorem sum_univ_netPrefHeuristic_eq_zero [Fintype α] (G : SimpleGraph V) (pref : V → V → Prop)
    (φ : V → α) : ∑ c : α, netPrefHeuristic pref G φ c = 0 :=
  sum_netPrefHeuristic_eq_zero G pref fun v ↦ Finset.mem_univ (φ v)

theorem arcCount_toDigraph (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.toDigraph.arcCount = 2 * #G.edgeFinset := by
  let _ : DecidableRel G.toDigraph.Adj := ‹DecidableRel G.Adj›
  rw [Digraph.arcCount_eq_card_filter, G.two_mul_card_edgeFinset]; rfl
@[simp] theorem colourClassFinset_coloring_top (C : (⊤ : SimpleGraph V).Coloring α) (v : V) :
    colourClassFinset C (C v) = {v} := by ext w; simp [(injective_coloring_top C).eq_iff]

private noncomputable abbrev topVert [LinearOrder V] [Nonempty V] : V :=
  (Finset.univ : Finset V).max' Finset.univ_nonempty

private lemma card_win_top_max [LinearOrder V] [Nonempty V] :
    #(Finset.univ.filter fun v' : V ↦ (⊤ : SimpleGraph V).Adj topVert v' ∧ topVert > v') =
      Fintype.card V - 1 := by
  have hwin : (Finset.univ.filter fun v' : V ↦ (⊤ : SimpleGraph V).Adj topVert v' ∧ topVert > v') =
      Finset.univ.erase topVert := by
    ext v'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.top_adj, ne_eq,
      gt_iff_lt, Finset.mem_erase, and_true]
    exact ⟨fun ⟨hne, _⟩ ↦ ne_comm.mp hne, fun hne ↦
      ⟨ne_comm.mp hne, lt_of_le_of_ne (Finset.le_max' Finset.univ v' (Finset.mem_univ v')) hne⟩⟩
  rw [hwin, Finset.card_erase_of_mem (Finset.mem_univ topVert), Finset.card_univ]

private lemma card_win_top_le_sub_two [LinearOrder V] [Nonempty V] {v : V} (hv : v ≠ topVert) :
    #(Finset.univ.filter fun v' : V ↦ (⊤ : SimpleGraph V).Adj v v' ∧ v > v') ≤
      Fintype.card V - 2 := by
  have hv_lt : v < topVert := lt_of_le_of_ne (Finset.le_max' Finset.univ v (Finset.mem_univ v)) hv
  have hsub : (Finset.univ.filter fun v' : V ↦ (⊤ : SimpleGraph V).Adj v v' ∧ v > v') ⊆
      (Finset.univ.erase topVert).erase v := fun v' hv' ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.top_adj, gt_iff_lt] at hv'
    exact Finset.mem_erase.mpr ⟨hv'.2.ne, Finset.mem_erase.mpr
      ⟨(hv'.2.trans hv_lt).ne, Finset.mem_univ v'⟩⟩
  have hcard := Finset.card_le_card hsub
  rwa [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩),
    Finset.card_erase_of_mem (Finset.mem_univ topVert), Finset.card_univ] at hcard

/-- On `⊤ : SimpleGraph V` under `(· > ·)`, the unique maximum element achieves net score
`Fintype.card V - 1`. -/
theorem vertexNetScore_top_max [LinearOrder V] [Nonempty V] :
    vertexNetScore (⊤ : SimpleGraph V) (· > ·)
        ((Finset.univ : Finset V).max' Finset.univ_nonempty) = (Fintype.card V - 1 : ℕ) := by
  rw [vertexNetScore_apply, card_win_top_max]
  have hlose : (Finset.univ.filter fun v' : V ↦ (⊤ : SimpleGraph V).Adj topVert v' ∧ v' > topVert) =
      ∅ := by
    ext v'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, SimpleGraph.top_adj,
      gt_iff_lt, Finset.notMem_empty, iff_false, not_and]
    exact fun _ hlt ↦ hlt.not_ge (Finset.le_max' Finset.univ v' (Finset.mem_univ v'))
  rw [hlose, Finset.card_empty, Nat.cast_zero, sub_zero]

private lemma vertexNetScore_top_lt_max [LinearOrder V] [Nonempty V] {v : V} (hv : v ≠ topVert) :
    vertexNetScore (⊤ : SimpleGraph V) (· > ·) v <
      vertexNetScore (⊤ : SimpleGraph V) (· > ·) topVert := by
  rw [vertexNetScore_top_max, vertexNetScore_apply]
  have hv_lt : v < topVert := lt_of_le_of_ne (Finset.le_max' Finset.univ v (Finset.mem_univ v)) hv
  have hlose_pos : 1 ≤ #(Finset.univ.filter fun v' : V ↦ (⊤ : SimpleGraph V).Adj v v' ∧ v' > v) :=
    Finset.card_pos.mpr ⟨topVert, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv, hv_lt⟩⟩
  have hcard_ge_two : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨v, topVert, hv⟩
  have h1 : (#(Finset.univ.filter fun v' : V ↦ (⊤ : SimpleGraph V).Adj v v' ∧ v > v') : ℝ) ≤
      (Fintype.card V - 2 : ℕ) := by exact_mod_cast card_win_top_le_sub_two hv
  have h2 : (1 : ℝ) ≤
      (#(Finset.univ.filter fun v' : V ↦ (⊤ : SimpleGraph V).Adj v v' ∧ v' > v) : ℝ) := by
    exact_mod_cast hlose_pos
  have hcast : ((Fintype.card V - 1 : ℕ) : ℝ) = ((Fintype.card V - 2 : ℕ) : ℝ) + 1 := by
    exact_mod_cast (by omega : Fintype.card V - 1 = (Fintype.card V - 2) + 1)
  linarith

/-- On a nontrivial complete conflict graph `⊤ : SimpleGraph V` with a strict linear preference
order, `colourResolveOn` under `netPrefHeuristic (· > ·)` selects `{vMax}`. -/
theorem colourResolveOn_top_netPrefHeuristic [LinearOrder V] [Nontrivial V]
    (C : (⊤ : SimpleGraph V).Coloring α) {palette : Finset α} (hne : palette.Nonempty)
    (hmem : C ((Finset.univ : Finset V).max' Finset.univ_nonempty) ∈ palette) :
    colourResolveOn (⊤ : SimpleGraph V) C (netPrefHeuristic (· > ·)) hne =
      {(Finset.univ : Finset V).max' Finset.univ_nonempty} := by
  have hbest : bestColour (⊤ : SimpleGraph V) C (netPrefHeuristic (· > ·)) hne = C topVert := by
    refine bestColour_eq_of_strict_max hne hmem fun c _ hc ↦ ?_
    have hmax_val : netPrefHeuristic (· > ·) (⊤ : SimpleGraph V) C (C topVert) =
        (Fintype.card V - 1 : ℕ) := by
      rw [netPrefHeuristic_def, colourClassFinset_coloring_top, Finset.sum_singleton]
      exact vertexNetScore_top_max
    by_cases hrange : ∃ v : V, C v = c
    · obtain ⟨v, rfl⟩ := hrange
      simp only [netPrefHeuristic_def, colourClassFinset_coloring_top, Finset.sum_singleton]
      exact vertexNetScore_top_lt_max fun h ↦ hc (congrArg C h)
    · push Not at hrange
      have hempty : colourClassFinset C c = ∅ := by ext v; simp [hrange v]
      rw [netPrefHeuristic_def, hempty, Finset.sum_empty, hmax_val]
      exact_mod_cast Nat.sub_pos_of_lt Fintype.one_lt_card
  rw [colourResolveOn_def, hbest, colourClassFinset_coloring_top]

/-- On a nontrivial complete conflict graph `⊤ : SimpleGraph V` with a strict linear preference
order, `colourResolveOn` under `prefHeuristic (· > ·)` likewise selects `{vMax}`. -/
theorem colourResolveOn_top_prefHeuristic [LinearOrder V] [Nontrivial V]
    (C : (⊤ : SimpleGraph V).Coloring α) {palette : Finset α} (hne : palette.Nonempty)
    (hmem : C ((Finset.univ : Finset V).max' Finset.univ_nonempty) ∈ palette) :
    colourResolveOn (⊤ : SimpleGraph V) C (prefHeuristic (· > ·)) hne =
      {(Finset.univ : Finset V).max' Finset.univ_nonempty} := by
  classical
  have hbest : bestColour (⊤ : SimpleGraph V) C (prefHeuristic (· > ·)) hne = C topVert := by
    refine bestColour_eq_of_strict_max hne hmem fun c _ hc ↦ ?_
    have hmax_val : prefHeuristic (· > ·) (⊤ : SimpleGraph V) C (C topVert) =
        (Fintype.card V - 1 : ℕ) := by
      rw [prefHeuristic_apply, colourClassFinset_coloring_top, Finset.sum_singleton,
        card_win_top_max]
    by_cases hrange : ∃ v : V, C v = c
    · obtain ⟨v, rfl⟩ := hrange
      have hv : v ≠ topVert := fun h ↦ hc (congrArg C h)
      have hcard_ge_two : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.mpr ⟨v, topVert, hv⟩
      rw [hmax_val, prefHeuristic_apply, colourClassFinset_coloring_top, Finset.sum_singleton]
      exact_mod_cast (card_win_top_le_sub_two hv).trans_lt (by omega)
    · push Not at hrange
      have hempty : colourClassFinset C c = ∅ := by ext v; simp [hrange v]
      rw [prefHeuristic_apply, hempty, Finset.sum_empty, hmax_val]
      exact_mod_cast Nat.sub_pos_of_lt Fintype.one_lt_card
  rw [colourResolveOn_def, hbest, colourClassFinset_coloring_top]

/-- Maximal colour class heuristic `h_max(G, φ, c) = |{v ∈ V | φ(v) = c}|`. -/
def maxClassHeuristic : ColourHeuristic V α := fun _ φ c ↦ (#(colourClassFinset φ c) : ℝ)
lemma maxClassHeuristic_def (G : SimpleGraph V) (φ : V → α) (c : α) :
    maxClassHeuristic G φ c = (#(colourClassFinset φ c) : ℝ) := rfl
@[simp] theorem maxClassHeuristic_apply (G : SimpleGraph V) (φ : V → α) (c : α) :
    maxClassHeuristic G φ c = (#(colourClassFinset φ c) : ℝ) := rfl
end Heuristics

theorem card_edgeFinset_top_fin_sixteen : #(⊤ : SimpleGraph (Fin 16)).edgeFinset = 120 := by
  rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]; decide
theorem arcCount_toDigraph_top_fin_sixteen :
    (⊤ : SimpleGraph (Fin 16)).toDigraph.arcCount = 240 := by
  rw [arcCount_toDigraph, card_edgeFinset_top_fin_sixteen]

/-- On `⊤ : SimpleGraph (Fin 16)`, `colourResolve` under `netPrefHeuristic (· > ·)` selects `{15}`
with heuristic score `15` for any proper `k`-colouring `C`. -/
theorem colourResolve_top_fin_sixteen_netPrefHeuristic {k : ℕ} [NeZero k]
    (C : (⊤ : SimpleGraph (Fin 16)).Coloring (Fin k)) :
    colourResolve (⊤ : SimpleGraph (Fin 16)) C (netPrefHeuristic (· > ·)) = {15} ∧
      netPrefHeuristic (· > ·) (⊤ : SimpleGraph (Fin 16)) C
        (bestColour (⊤ : SimpleGraph (Fin 16)) C (netPrefHeuristic (· > ·))
          Finset.univ_nonempty) = 15 := by
  have hmax15 : (Finset.univ : Finset (Fin 16)).max' Finset.univ_nonempty = 15 := by decide
  have hres := colourResolveOn_top_netPrefHeuristic C Finset.univ_nonempty
    (Finset.mem_univ (C ((Finset.univ : Finset (Fin 16)).max' Finset.univ_nonempty)))
  rw [← colourResolve_eq_colourResolveOn, hmax15] at hres
  refine ⟨hres, ?_⟩
  have hbest : bestColour (⊤ : SimpleGraph (Fin 16)) C (netPrefHeuristic (· > ·))
      Finset.univ_nonempty = C 15 :=
    (mem_colourResolve.mp (by simp [hres] : (15 : Fin 16) ∈ colourResolve _ C _)).symm
  rw [hbest, netPrefHeuristic_def, colourClassFinset_coloring_top, Finset.sum_singleton, ← hmax15,
    vertexNetScore_top_max, Fintype.card_fin]
  norm_num

theorem card_colourClassFinset_le_colourResolve_maxClassHeuristic {V : Type*} [Fintype V]
    {k : ℕ} [NeZero k] (G : SimpleGraph V) (C : G.Coloring (Fin k)) (c : Fin k) :
    #(colourClassFinset C c) ≤ #(colourResolve G C maxClassHeuristic) := by
  have hle := le_bestColour G C maxClassHeuristic Finset.univ_nonempty (Finset.mem_univ c)
  simp only [maxClassHeuristic_apply, ← colourResolve_def] at hle
  exact Nat.cast_le.mp hle

/-- On `colouringExampleGraph` (`K_{3,3}`) with `colouringExampleTwo`, both colour classes
`{0, 2, 4}` and `{1, 3, 5}` have cardinality `3`, so `colourResolve` under `maxClassHeuristic`
returns one of these two maximum-cardinality admissible sets of size `3`. -/
theorem colourResolve_colouringExampleTwo_maxClassHeuristic :
    colourResolve colouringExampleGraph colouringExampleTwo maxClassHeuristic = {0, 2, 4} ∨
      colourResolve colouringExampleGraph colouringExampleTwo maxClassHeuristic = {1, 3, 5} := by
  have hc0 : colourClassFinset colouringExampleTwo 0 = {0, 2, 4} := by ext v; fin_cases v <;> simp
  have hc1 : colourClassFinset colouringExampleTwo 1 = {1, 3, 5} := by ext v; fin_cases v <;> simp
  rw [colourResolve_def]
  generalize bestColour colouringExampleGraph colouringExampleTwo maxClassHeuristic
      Finset.univ_nonempty = cBest
  fin_cases cBest
  · exact .inl hc0
  · exact .inr hc1

/-- `{1, 3, 5}` is also a maximum independent set of `colouringExampleGraph` (`K_{3,3}`). -/
theorem isMaximumIndepSet_colouringExampleGraph_odd :
    colouringExampleGraph.IsMaximumIndepSet {1, 3, 5} := by
  have hmax := isMaximumIndepSet_colouringExampleGraph
  rw [isMaximumIndepSet_iff] at hmax ⊢
  refine ⟨fun u hu v hv _ ↦ by fin_cases u <;> fin_cases v <;> simp_all, fun t ht ↦ ?_⟩
  exact (hmax.2 t ht).trans (by decide)

theorem isMaximumAdmissible_colourResolve_colouringExampleTwo :
    colouringExampleGraph.toDigraph.IsMaximumAdmissible
      (colourResolve colouringExampleGraph colouringExampleTwo maxClassHeuristic) ∧
      #(colourResolve colouringExampleGraph colouringExampleTwo maxClassHeuristic) = 3 := by
  rcases colourResolve_colouringExampleTwo_maxClassHeuristic with h | h <;>
    rw [h, SimpleGraph.isMaximumAdmissible_toDigraph_iff]
  · exact ⟨isMaximumIndepSet_colouringExampleGraph, by decide⟩
  · exact ⟨isMaximumIndepSet_colouringExampleGraph_odd, by decide⟩

end Papers.arxiv_2501_11799
end
