module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aman Timalsina, Matthew G. Knepley,
   "Tetrahedralization of a Hexahedral Mesh", arXiv:2208.07128 (v1),
   https://arxiv.org/abs/2208.07128. Original paper copyright (c) 2022 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2208_07128.CubeDefs
public import Papers.arxiv_2208_07128.CubePrismSplitting
public import Papers.arxiv_2208_07128.Defs
public import Papers.arxiv_2208_07128.GridMesh
public import Papers.arxiv_2208_07128.PredeterminedCuts
public import Papers.arxiv_2208_07128.SteinerDecomposition

import Mathlib.Tactic.FinCases

/-!
# Figure 11 Five-Cube Euclidean Cross Counterexample

This module formalizes the Figure 11 five-cube Euclidean cross
counterexample from Section 3.3 of Timalsina and Knepley, *Tetrahedralization of a Hexahedral
Mesh* (`arXiv:2208.07128v1`), under standard Lean axioms:

- `fiveCubeCrossCells` and `fiveCubeCrossConfig`: center unit cube `(0, 0, 0)` and its four
  axis-adjacent neighbors `(±1, 0, 0)` and `(0, ±1, 0)` with globally conforming face cuts
  (`isGridConforming_fiveCubeCross`).
- All four outer neighbors admit 6-tetrahedron prism decompositions
  (`isPrismDecomposable_fiveCubeCross_outer`), yet fail `HasSameOppOrientation` along their
  shared axes with the central cube (`not_hasSameOppOrientation_fiveCubeCross_neighbors`),
  blocking neighbor-cube flipping.
- The central cube is `IsCubeDegenerate` (`isCubeDegenerate_fiveCubeCross_center`) and admits
  no vertex-preserving tetrahedralization at all
  (`isEmpty_cubeTetDecomposition_fiveCubeCross_center`).
- Introducing an interior Steiner point on the central cube via `canonicalSteinerDecomposition`
  yields a global 36-tetrahedron Euclidean `Geometry.SimplicialComplex ℝ Euclid3`
  (`fiveCubeCrossSimplicialComplex`, `card_fiveCubeCrossTets`).

## Source correspondence
- Section 3.3, Section 3.3.1, Section 3.3.2, and Figure 11.
-/

public section

namespace Papers.arxiv_2208_07128

open Finset Set

/-- The 5 grid cells forming the Figure 11 cross configuration: center
`(0, 0, 0)` and its four neighbors `(±1, 0, 0)` and `(0, ±1, 0)`. -/
def fiveCubeCrossCells : Finset GridCell :=
  {![0, 0, 0], ![-1, 0, 0], ![1, 0, 0], ![0, -1, 0], ![0, 1, 0]}

theorem fiveCubeCrossCells_def :
    fiveCubeCrossCells = {![0, 0, 0], ![-1, 0, 0], ![1, 0, 0], ![0, -1, 0], ![0, 1, 0]} := by
  rfl

@[simp]
theorem mem_fiveCubeCrossCells {g : GridCell} :
    g ∈ fiveCubeCrossCells ↔
      g = ![0, 0, 0] ∨ g = ![-1, 0, 0] ∨ g = ![1, 0, 0] ∨ g = ![0, -1, 0] ∨ g = ![0, 1, 0] := by
  simp [fiveCubeCrossCells]

theorem card_fiveCubeCrossCells : fiveCubeCrossCells.card = 5 := by
  rw [fiveCubeCrossCells_def,
    Finset.card_insert_of_notMem (by decide), Finset.card_insert_of_notMem (by decide),
    Finset.card_insert_of_notMem (by decide), Finset.card_insert_of_notMem (by decide),
    Finset.card_singleton]

/-- Face-conforming cut configuration for the Figure 11 5-cube Euclidean cross counterexample. -/
def fiveCubeCrossConfig (g : GridCell) : CubeCutConfig :=
  if g = ![0, 0, 0] then
    fun f ↦ if f.1 = 0 then (if f.2 then .falling else .rising)
      else if f.1 = 1 then (if f.2 then .rising else .falling) else .rising
  else if g = ![-1, 0, 0] ∨ g = ![1, 0, 0] then
    fun f ↦ if f.1 = 0 then (if f.2 then .rising else .falling) else .rising
  else if g = ![0, -1, 0] ∨ g = ![0, 1, 0] then
    fun f ↦ if f.1 = 1 then (if f.2 then .falling else .rising) else .rising
  else fun _ ↦ .rising

@[simp]
theorem fiveCubeCrossConfig_center (f : CubeFace) :
    fiveCubeCrossConfig ![0, 0, 0] f =
      if f.1 = 0 then (if f.2 then .falling else .rising)
      else if f.1 = 1 then (if f.2 then .rising else .falling) else .rising := by
  simp only [fiveCubeCrossConfig, ↓reduceIte]

@[simp]
theorem fiveCubeCrossConfig_left (f : CubeFace) :
    fiveCubeCrossConfig ![-1, 0, 0] f =
      if f.1 = 0 then (if f.2 then .rising else .falling) else .rising := by
  rw [fiveCubeCrossConfig, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
    ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h)]

@[simp]
theorem fiveCubeCrossConfig_right (f : CubeFace) :
    fiveCubeCrossConfig ![1, 0, 0] f =
      if f.1 = 0 then (if f.2 then .rising else .falling) else .rising := by
  rw [fiveCubeCrossConfig, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
    ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr rfl) h)]

@[simp]
theorem fiveCubeCrossConfig_bottom (f : CubeFace) :
    fiveCubeCrossConfig ![0, -1, 0] f =
      if f.1 = 1 then (if f.2 then .falling else .rising) else .rising := by
  rw [fiveCubeCrossConfig, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
    ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inl rfl) h)]

@[simp]
theorem fiveCubeCrossConfig_top (f : CubeFace) :
    fiveCubeCrossConfig ![0, 1, 0] f =
      if f.1 = 1 then (if f.2 then .falling else .rising) else .rising := by
  rw [fiveCubeCrossConfig, ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by decide)),
    ite_eq_left_iff.mpr (fun h ↦ absurd (Or.inr rfl) h)]

theorem isGridConforming_fiveCubeCross :
    IsGridConforming fiveCubeCrossCells fiveCubeCrossConfig := by
  rw [isGridConforming_iff]
  intro g₁ hg₁ g₂ hg₂ i hupd
  rw [mem_fiveCubeCrossCells] at hg₁ hg₂
  rcases hg₁ with rfl | rfl | rfl | rfl | rfl <;>
    rcases hg₂ with rfl | rfl | rfl | rfl | rfl <;>
    fin_cases i <;>
    first
    | rfl
    | exact absurd hupd (by decide)

theorem isPrismDecomposable_fiveCubeCross_outer :
    ∀ g ∈ fiveCubeCrossCells, g ≠ ![0, 0, 0] → IsPrismDecomposable (fiveCubeCrossConfig g) := by
  intro g hg hne
  rw [mem_fiveCubeCrossCells] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl
  · exact False.elim (hne rfl)
  · simp only [isPrismDecomposable_iff, isCubeDegenerate_iff, hasSameOppOrientation_iff,
      hasDiffOppOrientation_iff, fiveCubeCrossConfig_left]; decide
  · simp only [isPrismDecomposable_iff, isCubeDegenerate_iff, hasSameOppOrientation_iff,
      hasDiffOppOrientation_iff, fiveCubeCrossConfig_right]; decide
  · simp only [isPrismDecomposable_iff, isCubeDegenerate_iff, hasSameOppOrientation_iff,
      hasDiffOppOrientation_iff, fiveCubeCrossConfig_bottom]; decide
  · simp only [isPrismDecomposable_iff, isCubeDegenerate_iff, hasSameOppOrientation_iff,
      hasDiffOppOrientation_iff, fiveCubeCrossConfig_top]; decide

theorem isCubeDegenerate_fiveCubeCross_center :
    IsCubeDegenerate (fiveCubeCrossConfig ![0, 0, 0]) := by
  simp only [isCubeDegenerate_iff, hasDiffOppOrientation_iff, fiveCubeCrossConfig_center]; decide

theorem not_hasSameOppOrientation_fiveCubeCross_neighbors :
    ¬HasSameOppOrientation (fiveCubeCrossConfig ![-1, 0, 0]) 0 ∧
    ¬HasSameOppOrientation (fiveCubeCrossConfig ![1, 0, 0]) 0 ∧
    ¬HasSameOppOrientation (fiveCubeCrossConfig ![0, -1, 0]) 1 ∧
    ¬HasSameOppOrientation (fiveCubeCrossConfig ![0, 1, 0]) 1 := by
  simp only [hasSameOppOrientation_iff, fiveCubeCrossConfig_left, fiveCubeCrossConfig_right,
    fiveCubeCrossConfig_bottom, fiveCubeCrossConfig_top]
  decide

/-- The degenerate central cube of the Figure 11 cross admits NO vertex-preserving tetrahedral
decomposition `CubeTetDecomposition` at all (not merely no 6-tet prism decomposition). -/
theorem isEmpty_cubeTetDecomposition_fiveCubeCross_center :
    IsEmpty (CubeTetDecomposition (fiveCubeCrossConfig ![0, 0, 0])) :=
  isEmpty_cubeTetDecomposition_of_isCubeDegenerate isCubeDegenerate_fiveCubeCross_center

/-- Per-cell triangulation of `fiveCubeCrossCells` using 6-tetrahedron prism decompositions on the
4 outer cubes and the 12-tetrahedron Steiner decomposition on the degenerate central cube. -/
noncomputable def fiveCubeCrossResult (g : GridCell) (hg : g ∈ fiveCubeCrossCells) :
    HexElementResult (fiveCubeCrossConfig g) :=
  if h : g = ![0, 0, 0] then
    .steiner (canonicalSteinerDecomposition (fiveCubeCrossConfig g))
  else
    .prism (canonicalCubePrismDecomposition (isPrismDecomposable_fiveCubeCross_outer g hg h))

/-- Global 36-tetrahedron Euclidean `Geometry.SimplicialComplex ℝ Euclid3` realizing the Figure 11
5-cube cross mesh. -/
noncomputable def fiveCubeCrossSimplicialComplex : Geometry.SimplicialComplex ℝ Euclid3 :=
  gridMeshSimplicialComplex fiveCubeCrossCells fiveCubeCrossConfig isGridConforming_fiveCubeCross
    fiveCubeCrossResult

theorem fiveCubeCrossSimplicialComplex_space :
    fiveCubeCrossSimplicialComplex.space = ⋃ g ∈ fiveCubeCrossCells, translatedUnitCube g :=
  gridMeshSimplicialComplex_space fiveCubeCrossCells fiveCubeCrossConfig
    isGridConforming_fiveCubeCross fiveCubeCrossResult

theorem card_fiveCubeCrossTets :
    (gridMeshTets fiveCubeCrossCells fiveCubeCrossConfig fiveCubeCrossResult).card = 36 := by
  rw [gridMeshTets_def, Finset.card_biUnion (fun ⟨g₁, _⟩ _ ⟨g₂, _⟩ _ hne ↦
    disjoint_euclidTets_of_ne (fun h ↦ hne (Subtype.ext h)) _ _)]
  have hconst : ∑ x ∈ fiveCubeCrossCells.attach,
        ((fiveCubeCrossResult x.1 x.2).euclidTets x.1).card =
      ∑ x ∈ fiveCubeCrossCells.attach, if x.1 = ![0, 0, 0] then 12 else 6 := by
    refine Finset.sum_congr rfl fun ⟨g, hg⟩ _ ↦ ?_
    rw [card_euclidTets_eq, fiveCubeCrossResult]; split_ifs <;> simp
  rw [hconst, Finset.sum_attach fiveCubeCrossCells (fun g ↦ if g = ![0, 0, 0] then 12 else 6),
    fiveCubeCrossCells_def,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [show (![-1, 0, 0] : GridCell) ≠ ![0, 0, 0] by decide,
    show (![1, 0, 0] : GridCell) ≠ ![0, 0, 0] by decide,
    show (![0, -1, 0] : GridCell) ≠ ![0, 0, 0] by decide,
    show (![0, 1, 0] : GridCell) ≠ ![0, 0, 0] by decide]

end Papers.arxiv_2208_07128
