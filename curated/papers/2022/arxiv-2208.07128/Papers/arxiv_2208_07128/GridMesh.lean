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
public import Papers.arxiv_2208_07128.FiveTetDecomposition
public import Papers.arxiv_2208_07128.SteinerDecomposition

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Translated Grid Hexahedral Meshes and Global Simplicial Complex Assembly

This module formalizes Euclidean translated-cube grid meshes and their global geometric
simplicial-complex assembly in `Euclid3 := EuclideanSpace ℝ (Fin 3)` for Timalsina and Knepley,
*Tetrahedralization of a Hexahedral Mesh* (`arXiv:2208.07128v1`), under standard Lean axioms:

1. **Grid Cells, Translations, and Shared-Face Cut Matching (`GridCell`, `gridTranslate`)**:
   - Integer-grid unit hexahedra `translatedUnitCube g`, affine translations
     `gridTranslateAffine g : Euclid3 ≃ᵃ[ℝ] Euclid3`, adjacent cell lookup `adjGridCell`, and
     exact shared-face diagonal correspondence (`gridTranslate_cubeFaceCut_eq_iff`).
2. **Global Grid Simplicial Complex (`IsGridConforming`, `gridMeshSimplicialComplex`)**:
   - Assembles any face-conforming family of per-cell `HexElementResult` triangulations
     (arbitrarily mixing 5-tetrahedron, 6-tetrahedron prism, and 12-tetrahedron Steiner cubes) on
     `cells : Finset GridCell` into a single global `Geometry.SimplicialComplex ℝ Euclid3` spanning
     `⋃ g ∈ cells, translatedUnitCube g`.
-/

public section

namespace Papers.arxiv_2208_07128

open Finset Set

/-! ### 1. Translated Unit-Cube Grid Cells and Shared-Face Correspondence -/

/-- Integer lattice coordinates indexing unit hexahedral cells in $\mathbb{R}^3$. -/
abbrev GridCell : Type := Fin 3 → ℤ

/-- Translation by integer lattice vector `g : GridCell` in `Euclid3`. -/
noncomputable def gridTranslate (g : GridCell) (x : Euclid3) : Euclid3 :=
  ofFnEuclid3 (fun i ↦ (g i : ℝ) + x i)

theorem gridTranslate_def (g : GridCell) (x : Euclid3) :
    gridTranslate g x = ofFnEuclid3 (fun i ↦ (g i : ℝ) + x i) := by
  simp [gridTranslate]

@[simp]
theorem gridTranslate_apply (g : GridCell) (x : Euclid3) (i : Fin 3) :
    gridTranslate g x i = (g i : ℝ) + x i := by
  simp [gridTranslate]

theorem gridTranslate_injective (g : GridCell) : Function.Injective (gridTranslate g) := by
  intro x y h
  apply PiLp.ext
  intro i
  have hi := congrArg (fun p : Euclid3 ↦ p i) h
  simp only [gridTranslate_apply] at hi
  linarith

/-- Affine equivalence in `Euclid3` translating the unit cube to grid cell `g`. -/
noncomputable def gridTranslateAffine (g : GridCell) : Euclid3 ≃ᵃ[ℝ] Euclid3 where
  toFun := gridTranslate g
  invFun x := ofFnEuclid3 (fun i ↦ x i - (g i : ℝ))
  left_inv x := by
    apply PiLp.ext
    intro i
    simp [gridTranslate_apply]
  right_inv x := by
    apply PiLp.ext
    intro i
    simp [gridTranslate_apply]
  linear := LinearEquiv.refl ℝ Euclid3
  map_vadd' p v := by
    apply PiLp.ext
    intro i
    simp [gridTranslate_apply, PiLp.add_apply, vadd_eq_add]
    ring

@[simp]
theorem gridTranslateAffine_apply (g : GridCell) (x : Euclid3) :
    gridTranslateAffine g x = gridTranslate g x := by
  simp [gridTranslateAffine]

@[simp]
theorem gridTranslateAffine_symm_apply (g : GridCell) (x : Euclid3) (i : Fin 3) :
    (gridTranslateAffine g).symm x i = x i - (g i : ℝ) := by
  change (ofFnEuclid3 (fun k ↦ x k - (g k : ℝ))) i = x i - (g i : ℝ)
  simp

/-- Solid unit cube translated by integer lattice coordinates `g : GridCell`. -/
def translatedUnitCube (g : GridCell) : Set Euclid3 :=
  {x | ∀ i : Fin 3, (g i : ℝ) ≤ x i ∧ x i ≤ (g i : ℝ) + 1}

theorem translatedUnitCube_def (g : GridCell) :
    translatedUnitCube g = {x | ∀ i : Fin 3, (g i : ℝ) ≤ x i ∧ x i ≤ (g i : ℝ) + 1} := by
  simp [translatedUnitCube]

@[simp]
theorem mem_translatedUnitCube {g : GridCell} {x : Euclid3} :
    x ∈ translatedUnitCube g ↔ ∀ i : Fin 3, (g i : ℝ) ≤ x i ∧ x i ≤ (g i : ℝ) + 1 := Iff.rfl

theorem convex_translatedUnitCube (g : GridCell) : Convex ℝ (translatedUnitCube g) := by
  intro x hx y hy a b ha hb hab i
  rcases hx i with ⟨hx0, hx1⟩
  rcases hy i with ⟨hy0, hy1⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  have hlo : (a + b) * (g i : ℝ) ≤ a * x i + b * y i := by nlinarith
  have hhi : a * x i + b * y i ≤ (a + b) * ((g i : ℝ) + 1) := by nlinarith
  rw [hab, one_mul] at hlo hhi
  exact ⟨hlo, hhi⟩

theorem image_gridTranslate_unitCubeSet (g : GridCell) :
    gridTranslate g '' unitCubeSet = translatedUnitCube g := by
  ext x
  simp only [Set.mem_image, mem_unitCubeSet, mem_translatedUnitCube]
  constructor
  · rintro ⟨y, hy, rfl⟩ i
    rcases hy i with ⟨h0, h1⟩
    simp only [gridTranslate_apply]
    exact ⟨by linarith, by linarith⟩
  · intro hx
    refine ⟨(gridTranslateAffine g).symm x, fun i ↦ ?_, ?_⟩
    · rcases hx i with ⟨h0, h1⟩
      simp only [gridTranslateAffine_symm_apply]
      exact ⟨by linarith, by linarith⟩
    · apply PiLp.ext
      intro i
      simp [gridTranslate_apply]

/-- Neighboring integer grid cell across cube face `f : CubeFace`. -/
def adjGridCell (g : GridCell) (f : CubeFace) : GridCell :=
  Function.update g f.1 (if f.2 then g f.1 + 1 else g f.1 - 1)

theorem adjGridCell_def (g : GridCell) (f : CubeFace) :
    adjGridCell g f = Function.update g f.1 (if f.2 then g f.1 + 1 else g f.1 - 1) := by
  simp [adjGridCell]

@[simp]
theorem adjGridCell_apply (g : GridCell) (f : CubeFace) (k : Fin 3) :
    adjGridCell g f k =
      if k = f.1 then (if f.2 then g f.1 + 1 else g f.1 - 1) else g k := by
  rw [adjGridCell_def]
  by_cases hkf : k = f.1 <;> simp [hkf]

private theorem oppCubeFace_apply (i : Fin 3) (b : Bool) :
    oppCubeFace (i, b) = (i, !b) := rfl

theorem adjGridCell_oppCubeFace (g : GridCell) (f : CubeFace) :
    adjGridCell (adjGridCell g f) (oppCubeFace f) = g := by
  ext k
  rcases f with ⟨i, b⟩
  simp only [oppCubeFace_apply, adjGridCell_apply]
  by_cases hki : k = i
  · subst hki; cases b <;> simp
  · simp [hki]

private def flipCoord (i : Fin 3) (v : CubeVertex) : CubeVertex :=
  fun k ↦ if k = i then !v k else v k

private theorem flipCoord_image_cubeFaceCut (i : Fin 3) (o : CutOrientation) :
    (cubeFaceCut (i, true) o).image (flipCoord i) = cubeFaceCut (i, false) o := by
  revert i o
  decide

private theorem cubeFaceCut_false_inj (i : Fin 3) (o₁ o₂ : CutOrientation) :
    cubeFaceCut (i, false) o₁ = cubeFaceCut (i, false) o₂ ↔ o₁ = o₂ := by
  revert i o₁ o₂
  decide

private theorem gridTranslate_cubeEmbed_flipCoord (g : GridCell) (i : Fin 3) {v : CubeVertex}
    (hv : v ∈ cubeFaceVertices (i, true)) :
    gridTranslate g (cubeEmbed v) =
      gridTranslate (Function.update g i (g i + 1)) (cubeEmbed (flipCoord i v)) := by
  rw [mem_cubeFaceVertices] at hv
  apply PiLp.ext
  intro k
  simp only [gridTranslate_apply, cubeEmbed_apply, flipCoord]
  by_cases hki : k = i
  · subst hki
    simp only [hv, ↓reduceIte, Bool.not_true, Bool.false_eq_true, Function.update_self,
      Int.cast_add, Int.cast_one]
    ring
  · simp [hki]

/-- Euclidean shared-face diagonal correspondence across adjacent grid cells: the translated face
cuts on the shared square face between `g` and `Function.update g i (g i + 1)` coincide as subsets
of $\mathbb{R}^3$ if and only if their `CutOrientation`s agree. -/
theorem gridTranslate_cubeFaceCut_eq_iff (g : GridCell) (i : Fin 3) (o₁ o₂ : CutOrientation) :
    (cubeFaceCut (i, true) o₁).image (gridTranslate g ∘ cubeEmbed) =
      (cubeFaceCut (i, false) o₂).image
        (gridTranslate (Function.update g i (g i + 1)) ∘ cubeEmbed) ↔ o₁ = o₂ := by
  let g' := Function.update g i (g i + 1)
  have hmatch :
      (cubeFaceCut (i, true) o₁).image (gridTranslate g ∘ cubeEmbed) =
        (cubeFaceCut (i, false) o₁).image (gridTranslate g' ∘ cubeEmbed) := by
    rw [← flipCoord_image_cubeFaceCut i o₁, Finset.image_image]
    exact Finset.image_congr fun v hv ↦
      gridTranslate_cubeEmbed_flipCoord g i (cubeFaceCut_subset_faceVertices (i, true) o₁ hv)
  rw [hmatch, (Finset.image_injective
    ((gridTranslate_injective g').comp cubeEmbed_injective)).eq_iff]
  exact cubeFaceCut_false_inj i o₁ o₂

/-! ### 2. Per-Cell Euclidean Tetrahedra and Global Grid `SimplicialComplex` -/

/-- Embedded Euclidean tetrahedra in cell `g : GridCell` produced by `HexElementResult c`. -/
noncomputable def HexElementResult.euclidTets {c : CubeCutConfig} (g : GridCell) :
    HexElementResult c → Finset (Finset Euclid3)
  | .five D => D.tets.image (fun T ↦ T.image (gridTranslate g ∘ cubeEmbed))
  | .prism D => D.tets.image (fun T ↦ T.image (gridTranslate g ∘ cubeEmbed))
  | .steiner D => D.tets.image (fun T ↦ T.image (gridTranslate g ∘ steinerEmbed))

@[simp]
theorem HexElementResult.euclidTets_five {c : CubeCutConfig} (g : GridCell)
    (D : CubeFiveTetDecomposition c) :
    (HexElementResult.five D).euclidTets g =
      D.tets.image (fun T ↦ T.image (gridTranslate g ∘ cubeEmbed)) := by
  simp [HexElementResult.euclidTets]

@[simp]
theorem HexElementResult.euclidTets_prism {c : CubeCutConfig} (g : GridCell)
    (D : CubePrismDecomposition c) :
    (HexElementResult.prism D).euclidTets g =
      D.tets.image (fun T ↦ T.image (gridTranslate g ∘ cubeEmbed)) := by
  simp [HexElementResult.euclidTets]

@[simp]
theorem HexElementResult.euclidTets_steiner {c : CubeCutConfig} (g : GridCell)
    (D : CubeSteinerDecomposition c) :
    (HexElementResult.steiner D).euclidTets g =
      D.tets.image (fun T ↦ T.image (gridTranslate g ∘ steinerEmbed)) := by
  simp [HexElementResult.euclidTets]

/-- Face-cut conformity across shared faces of a finite grid mesh `cells`. -/
def IsGridConforming (cells : Finset GridCell) (cfg : GridCell → CubeCutConfig) : Prop :=
  ∀ g₁ ∈ cells, ∀ g₂ ∈ cells, ∀ i : Fin 3,
    g₂ = Function.update g₁ i (g₁ i + 1) → cfg g₁ (i, true) = cfg g₂ (i, false)

@[simp]
theorem isGridConforming_iff (cells : Finset GridCell) (cfg : GridCell → CubeCutConfig) :
    IsGridConforming cells cfg ↔
      ∀ g₁ ∈ cells, ∀ g₂ ∈ cells, ∀ i : Fin 3,
        g₂ = Function.update g₁ i (g₁ i + 1) → cfg g₁ (i, true) = cfg g₂ (i, false) := Iff.rfl

private def HexElementResult.steinerTets {c : CubeCutConfig} :
    HexElementResult c → Finset (Finset SteinerVertex)
  | .five D => D.tets.image (Finset.image Option.some)
  | .prism D => D.tets.image (Finset.image Option.some)
  | .steiner D => D.tets

private theorem euclidTets_eq_steinerTets {c : CubeCutConfig} (g : GridCell)
    (R : HexElementResult c) :
    R.euclidTets g =
      R.steinerTets.image (Finset.image (gridTranslate g ∘ steinerEmbed)) := by
  cases R with
  | steiner _ => rfl
  | five _ =>
    simp only [HexElementResult.euclidTets, HexElementResult.steinerTets, Finset.image_image]
    exact Finset.image_congr fun T _ ↦ by
      dsimp
      rw [Finset.image_image]
      exact Finset.image_congr fun v _ ↦ by simp
  | prism _ =>
    simp only [HexElementResult.euclidTets, HexElementResult.steinerTets, Finset.image_image]
    exact Finset.image_congr fun T _ ↦ by
      dsimp
      rw [Finset.image_image]
      exact Finset.image_congr fun v _ ↦ by simp

private theorem steinerTets_card {c : CubeCutConfig} (R : HexElementResult c) :
    R.steinerTets.card = R.method.tetCount := by
  cases R with
  | five D =>
    rw [HexElementResult.steinerTets,
      Finset.card_image_of_injective _ (Finset.image_injective (Option.some_injective _)),
      D.card_tets]
    simp
  | prism D =>
    rw [HexElementResult.steinerTets,
      Finset.card_image_of_injective _ (Finset.image_injective (Option.some_injective _)),
      D.card_tets]
    simp
  | steiner D =>
    rw [HexElementResult.steinerTets, D.card_tets]
    simp

private theorem steinerTets_card_eq_four {c : CubeCutConfig} (R : HexElementResult c)
    {T : Finset SteinerVertex} (hT : T ∈ R.steinerTets) : T.card = 4 := by
  have hcube : ∀ (D : CubeTetDecomposition c),
      T ∈ D.tets.image (Finset.image Option.some) → T.card = 4 := fun D hD ↦ by
    rcases Finset.mem_image.mp hD with ⟨T₀, hT₀, rfl⟩
    rw [Finset.card_image_of_injective _ (Option.some_injective _), D.card_eq_four T₀ hT₀]
  cases R with
  | five D => exact hcube D.toCubeTetDecomposition hT
  | prism D => exact hcube D.toCubeTetDecomposition hT
  | steiner D => exact D.card_eq_four T hT

private theorem affineIndependent_translate_set (g : GridCell) (S : Finset Euclid3)
    (h : AffineIndependent ℝ ((↑) : ↥(S : Set Euclid3) → Euclid3)) :
    AffineIndependent ℝ
      ((↑) : ↥((S.image (gridTranslate g) : Finset Euclid3) : Set Euclid3) → Euclid3) := by
  let A := gridTranslateAffine g
  let e : ↥(S : Set Euclid3) ≃ ↥((S.image A : Finset Euclid3) : Set Euclid3) :=
    Equiv.ofBijective
      (fun p ↦ ⟨A p.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ p.2)⟩)
      ⟨fun _ _ hpq ↦ Subtype.ext (A.injective (Subtype.mk.inj hpq)), by
        rintro ⟨y, hy⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨p, hp, rfl⟩
        exact ⟨⟨p, hp⟩, rfl⟩⟩
  have hcomp : ((↑) : ↥((S.image A : Finset Euclid3) : Set Euclid3) → Euclid3) ∘ e =
      A ∘ ((↑) : ↥(S : Set Euclid3) → Euclid3) := rfl
  have himg : S.image (gridTranslate g) = S.image A :=
    Finset.image_congr fun x _ ↦ (gridTranslateAffine_apply g x).symm
  rw [himg, ← affineIndependent_equiv e, hcomp, A.affineIndependent_iff]
  exact h

private theorem steinerTets_affineIndependent {c : CubeCutConfig} (R : HexElementResult c)
    {T : Finset SteinerVertex} (hT : T ∈ R.steinerTets) :
    AffineIndependent ℝ ((↑) : ↥(T.image steinerEmbed : Set Euclid3) → Euclid3) := by
  have hcube : ∀ (D : CubeTetDecomposition c),
      T ∈ D.tets.image (Finset.image Option.some) →
      AffineIndependent ℝ ((↑) : ↥(T.image steinerEmbed : Set Euclid3) → Euclid3) := fun D hD ↦ by
    rcases Finset.mem_image.mp hD with ⟨T₀, hT₀, rfl⟩
    rw [Finset.image_image]
    have himg : T₀.image (steinerEmbed ∘ Option.some) = T₀.image cubeEmbed :=
      Finset.image_congr fun v _ ↦ by simp
    rw [himg]
    exact D.affineIndependent T₀ hT₀
  cases R with
  | five D => exact hcube D.toCubeTetDecomposition hT
  | prism D => exact hcube D.toCubeTetDecomposition hT
  | steiner D => exact D.affineIndependent T hT

private theorem euclidTets_affineIndependent {c : CubeCutConfig} (g : GridCell)
    (R : HexElementResult c) {T : Finset Euclid3} (hT : T ∈ R.euclidTets g) :
    AffineIndependent ℝ ((↑) : ↥(T : Set Euclid3) → Euclid3) := by
  rw [euclidTets_eq_steinerTets, Finset.mem_image] at hT
  rcases hT with ⟨T₀, hT₀, rfl⟩
  rw [← Finset.image_image]
  exact affineIndependent_translate_set g _ (steinerTets_affineIndependent R hT₀)

private theorem euclidTets_subset_translatedUnitCube {c : CubeCutConfig} (g : GridCell)
    (R : HexElementResult c) {T : Finset Euclid3} (hT : T ∈ R.euclidTets g) :
    (T : Set Euclid3) ⊆ translatedUnitCube g := by
  rw [euclidTets_eq_steinerTets, Finset.mem_image] at hT
  rcases hT with ⟨T₀, _, rfl⟩
  intro y hy
  rw [← image_gridTranslate_unitCubeSet]
  rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨w, _, rfl⟩
  exact ⟨steinerEmbed w, steinerEmbed_mem_unitCubeSet w, rfl⟩

private theorem steinerTets_union_convexHull {c : CubeCutConfig} (R : HexElementResult c) :
    (⋃ T ∈ R.steinerTets, convexHull ℝ (steinerEmbed '' (T : Set SteinerVertex))) =
      unitCubeSet := by
  have hcube : ∀ (D : CubeTetDecomposition c),
      (⋃ T ∈ D.tets.image (Finset.image Option.some),
        convexHull ℝ (steinerEmbed '' (T : Set SteinerVertex))) = unitCubeSet := fun D ↦ by
    rw [← D.union_convexHull]
    ext x
    simp only [Set.mem_iUnion, Finset.mem_image, exists_prop, exists_exists_and_eq_and,
      Finset.coe_image, Set.image_image, steinerEmbed_some]
  cases R with
  | five D => exact hcube D.toCubeTetDecomposition
  | prism D => exact hcube D.toCubeTetDecomposition
  | steiner D => exact D.union_convexHull

private theorem euclidTets_union_convexHull {c : CubeCutConfig} (g : GridCell)
    (R : HexElementResult c) :
    (⋃ T ∈ R.euclidTets g, convexHull ℝ (T : Set Euclid3)) = translatedUnitCube g := by
  rw [euclidTets_eq_steinerTets, ← image_gridTranslate_unitCubeSet,
    ← steinerTets_union_convexHull R]
  have heq_img : ∀ (S : Finset Euclid3),
      convexHull ℝ ((S.image (gridTranslate g) : Finset Euclid3) : Set Euclid3) =
        gridTranslateAffine g '' convexHull ℝ (S : Set Euclid3) := fun S ↦ by
    rw [Finset.coe_image]
    simpa [gridTranslateAffine_apply] using
      ((gridTranslateAffine g).toAffineMap.image_convexHull (S : Set Euclid3)).symm
  calc (⋃ T ∈ R.steinerTets.image (Finset.image (gridTranslate g ∘ steinerEmbed)),
          convexHull ℝ (T : Set Euclid3))
      = ⋃ T₀ ∈ R.steinerTets, convexHull ℝ
          (((T₀.image steinerEmbed).image (gridTranslate g) : Finset Euclid3) : Set Euclid3) := by
        ext x; simp [Finset.image_image]
    _ = ⋃ T₀ ∈ R.steinerTets,
          gridTranslateAffine g '' convexHull ℝ (steinerEmbed '' (T₀ : Set SteinerVertex)) := by
        refine Set.iUnion₂_congr fun T₀ _ ↦ ?_
        rw [heq_img, Finset.coe_image]
    _ = gridTranslate g ''
          (⋃ T₀ ∈ R.steinerTets, convexHull ℝ (steinerEmbed '' (T₀ : Set SteinerVertex))) := by
        simp only [Set.image_iUnion, gridTranslateAffine_apply]

private theorem filter_image_eq {α β : Type*} [DecidableEq β]
    (f : α → β) {s : Finset β} {T : Finset α} (hs : s ⊆ T.image f) :
    s = (T.filter (fun v ↦ f v ∈ s)).image f := by
  ext w
  simp only [Finset.mem_image, Finset.mem_filter]
  refine ⟨fun hw ↦ ?_, by rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv⟩
  rcases Finset.mem_image.mp (hs hw) with ⟨v, hv, rfl⟩
  exact ⟨v, ⟨hv, hw⟩, rfl⟩

private theorem steinerTets_inter_convexHull {c : CubeCutConfig} (R : HexElementResult c)
    {T₁ T₂ : Finset SteinerVertex} (hT₁ : T₁ ∈ R.steinerTets) (hT₂ : T₂ ∈ R.steinerTets)
    {s t : Finset SteinerVertex} (hs : s ⊆ T₁) (ht : t ⊆ T₂) :
    convexHull ℝ (steinerEmbed '' (s : Set SteinerVertex)) ∩
      convexHull ℝ (steinerEmbed '' (t : Set SteinerVertex)) ⊆
      convexHull ℝ (steinerEmbed '' ((s ∩ t : Finset SteinerVertex) : Set SteinerVertex)) := by
  have hcube : ∀ (D : CubeTetDecomposition c),
      T₁ ∈ D.tets.image (Finset.image Option.some) →
      T₂ ∈ D.tets.image (Finset.image Option.some) →
      convexHull ℝ (steinerEmbed '' (s : Set SteinerVertex)) ∩
        convexHull ℝ (steinerEmbed '' (t : Set SteinerVertex)) ⊆
        convexHull ℝ (steinerEmbed '' ((s ∩ t : Finset SteinerVertex) : Set SteinerVertex)) := by
    intro D h1 h2
    rcases Finset.mem_image.mp h1 with ⟨T₁', hT₁', rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨T₂', hT₂', rfl⟩
    let s₀ := T₁'.filter (fun v ↦ some v ∈ s)
    let t₀ := T₂'.filter (fun v ↦ some v ∈ t)
    have hs_eq : s = s₀.image Option.some := filter_image_eq Option.some hs
    have ht_eq : t = t₀.image Option.some := filter_image_eq Option.some ht
    have hst_eq : s ∩ t = (s₀ ∩ t₀).image Option.some := by
      rw [hs_eq, ht_eq, Finset.image_inter _ _ (Option.some_injective _)]
    rw [hst_eq, hs_eq, ht_eq, Finset.coe_image, Finset.coe_image, Finset.coe_image,
      Set.image_image, Set.image_image, Set.image_image]
    simpa only [Function.comp_def, steinerEmbed_some] using
      D.inter_convexHull T₁' hT₁' T₂' hT₂' s₀ (Finset.filter_subset _ _) t₀
        (Finset.filter_subset _ _)
  cases R with
  | five D => exact hcube D.toCubeTetDecomposition hT₁ hT₂
  | prism D => exact hcube D.toCubeTetDecomposition hT₁ hT₂
  | steiner D => exact D.inter_convexHull T₁ hT₁ T₂ hT₂ s hs t ht

private theorem euclidTets_inter_convexHull_same {c : CubeCutConfig} (g : GridCell)
    (R : HexElementResult c) {T₁ T₂ : Finset Euclid3} (hT₁ : T₁ ∈ R.euclidTets g)
    (hT₂ : T₂ ∈ R.euclidTets g) {s t : Finset Euclid3} (hs : s ⊆ T₁) (ht : t ⊆ T₂) :
    convexHull ℝ (s : Set Euclid3) ∩ convexHull ℝ (t : Set Euclid3) ⊆
      convexHull ℝ ((s ∩ t : Finset Euclid3) : Set Euclid3) := by
  rw [euclidTets_eq_steinerTets, Finset.mem_image] at hT₁ hT₂
  rcases hT₁ with ⟨T₁', hT₁', rfl⟩
  rcases hT₂ with ⟨T₂', hT₂', rfl⟩
  let f := gridTranslate g ∘ steinerEmbed
  have hfinj : Function.Injective f := (gridTranslate_injective g).comp steinerEmbed_injective
  let s₀ := T₁'.filter (fun v ↦ f v ∈ s)
  let t₀ := T₂'.filter (fun v ↦ f v ∈ t)
  have hs_eq : s = s₀.image f := filter_image_eq f hs
  have ht_eq : t = t₀.image f := filter_image_eq f ht
  have hst_eq : s ∩ t = (s₀ ∩ t₀).image f := by
    rw [hs_eq, ht_eq, Finset.image_inter _ _ hfinj]
  have himg_conv : ∀ u : Finset SteinerVertex,
      convexHull ℝ ((u.image f : Finset Euclid3) : Set Euclid3) =
        gridTranslateAffine g '' convexHull ℝ (steinerEmbed '' (u : Set SteinerVertex)) := by
    intro u
    rw [Finset.coe_image]
    have himg : f '' (u : Set SteinerVertex) =
        gridTranslateAffine g '' (steinerEmbed '' (u : Set SteinerVertex)) := by
      simp [f, Set.image_image, gridTranslateAffine_apply]
    rw [himg]
    exact ((gridTranslateAffine g).toAffineMap.image_convexHull _).symm
  rw [hst_eq, hs_eq, ht_eq, himg_conv s₀, himg_conv t₀, himg_conv (s₀ ∩ t₀)]
  rintro x ⟨⟨y₁, hy₁, rfl⟩, ⟨y₂, hy₂, heq⟩⟩
  obtain rfl : y₁ = y₂ := (gridTranslateAffine g).injective heq.symm
  exact ⟨y₁, steinerTets_inter_convexHull R hT₁' hT₂' (Finset.filter_subset _ _)
    (Finset.filter_subset _ _) ⟨hy₁, hy₂⟩, rfl⟩

private theorem weight_eq_zero_of_coord_extreme {S : Finset Euclid3} {w : Euclid3 → ℝ}
    (hw0 : ∀ y ∈ S, 0 ≤ w y) (hw1 : ∑ y ∈ S, w y = 1) {x : Euclid3}
    (hwx : ∑ y ∈ S, w y • y = x) (i : Fin 3) (r : ℝ)
    (hbound : (∀ y ∈ S, y i ≤ r) ∨ (∀ y ∈ S, r ≤ y i)) (hxr : x i = r) :
    ∀ y ∈ S, y i ≠ r → w y = 0 := by
  have hsum_coord : ∑ y ∈ S, w y * y i = r := by
    have hi := congrArg (fun p : Euclid3 ↦ p i) hwx
    rw [euclid3_sum_apply] at hi
    simpa [PiLp.smul_apply, smul_eq_mul, hxr] using hi
  have hlin : ∀ a b : ℝ, (∀ y ∈ S, 0 ≤ a * y i + b) → a * r + b = 0 →
      ∀ y ∈ S, a * y i + b ≠ 0 → w y = 0 := fun a b hnn hab y hy hne ↦ by
    have hsum0 : ∑ z ∈ S, w z * (a * z i + b) = 0 := by
      simp only [mul_add, mul_left_comm, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hw1, one_mul, hsum_coord, hab]
    exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun z hz ↦
      mul_nonneg (hw0 z hz) (hnn z hz)).mp hsum0 y hy)).resolve_right hne
  rcases hbound with hle | hge
  · exact fun y hy hne ↦ hlin (-1) r (fun z hz ↦ by linarith [hle z hz]) (by ring)
      y hy (fun h ↦ hne (by linarith))
  · exact fun y hy hne ↦ hlin 1 (-r) (fun z hz ↦ by linarith [hge z hz]) (by ring)
      y hy (fun h ↦ hne (by linarith))

private theorem steinerCenter_ne_int (g : GridCell) (i : Fin 3) (n : ℤ) :
    gridTranslate g steinerCenter i ≠ (n : ℝ) := by
  intro h
  have hst := steinerCenter_apply i
  simp only [gridTranslate_apply, hst] at h
  have h2 : (2 * g i + 1 : ℤ) = 2 * n := Int.cast_injective (by push_cast; linarith :
    ((2 * g i + 1 : ℤ) : ℝ) = ((2 * n : ℤ) : ℝ))
  omega

private theorem euclidTets_mem_gridTranslate_cubeEmbed_of_int {c : CubeCutConfig} (g : GridCell)
    (R : HexElementResult c) {T : Finset Euclid3} (hT : T ∈ R.euclidTets g) {y : Euclid3}
    (hy : y ∈ T) (hint : ∃ i : Fin 3, ∃ n : ℤ, y i = (n : ℝ)) :
    ∃ v : CubeVertex, y = gridTranslate g (cubeEmbed v) := by
  rw [euclidTets_eq_steinerTets, Finset.mem_image] at hT
  rcases hT with ⟨T₀, _, rfl⟩
  rcases Finset.mem_image.mp hy with ⟨w, _, rfl⟩
  cases w with
  | none =>
    rcases hint with ⟨i, n, hn⟩
    simp only [Function.comp_apply, steinerEmbed_none] at hn
    exact False.elim (steinerCenter_ne_int g i n hn)
  | some v => exact ⟨v, by simp⟩

private theorem cubeFaceVertices_sdiff_cubeFaceCut (f : CubeFace) (o : CutOrientation) :
    cubeFaceVertices f \ cubeFaceCut f o = cubeFaceCut f o.flip := by
  revert f o
  decide

private theorem cubeFace_subset_triangle_of_not_diag (f : CubeFace) (o : CutOrientation)
    (u : Finset CubeVertex) (hu : u ⊆ cubeFaceVertices f)
    (hno : ¬(cubeFaceCut f o.flip ⊆ u)) :
    ∃ B ∈ cubeFaceTriangles f o, u ⊆ B := by
  rcases Finset.not_subset.mp hno with ⟨w₁, hw₁_cut, hw₁_nu⟩
  have hcard1 : ((cubeFaceCut f o.flip).erase w₁).card = 1 := by
    rw [Finset.card_erase_of_mem hw₁_cut, card_cubeFaceCut]
  rcases Finset.card_eq_one.mp hcard1 with ⟨w₂, hw₂_eq⟩
  have hw₂_sdiff : w₂ ∈ cubeFaceVertices f \ cubeFaceCut f o := by
    rw [cubeFaceVertices_sdiff_cubeFaceCut]
    exact Finset.erase_subset w₁ _ (hw₂_eq ▸ Finset.mem_singleton_self w₂)
  refine ⟨insert w₂ (cubeFaceCut f o), Finset.mem_image_of_mem _ hw₂_sdiff, fun z hz ↦ ?_⟩
  by_cases hzc : z ∈ cubeFaceCut f o
  · exact Finset.mem_insert_of_mem hzc
  · have hz_sdiff : z ∈ cubeFaceCut f o.flip := by
      rw [← cubeFaceVertices_sdiff_cubeFaceCut]
      exact Finset.mem_sdiff.mpr ⟨hu hz, hzc⟩
    have hmem : z ∈ (cubeFaceCut f o.flip).erase w₁ :=
      Finset.mem_erase.mpr ⟨fun heq ↦ hw₁_nu (heq ▸ hz), hz_sdiff⟩
    rw [hw₂_eq, Finset.mem_singleton] at hmem
    subst hmem
    exact Finset.mem_insert_self _ _

private theorem cubeFaceCut_notMem_cubeOrigEdges (f : CubeFace) (o : CutOrientation) :
    cubeFaceCut f o ∉ cubeOrigEdges := by
  revert f o
  decide

private theorem cubeFaceCut_subset_cubeFaceVertices_eq' (f₁ f₂ : CubeFace) (o : CutOrientation) :
    cubeFaceCut f₁ o ⊆ cubeFaceVertices f₂ → f₁ = f₂ := by
  revert f₁ f₂ o
  decide

private theorem cubeFaceCut_flip_ne (f : CubeFace) (o : CutOrientation) :
    cubeFaceCut f o.flip ≠ cubeFaceCut f o := by
  revert f o
  decide

private theorem steinerTets_not_opp_diag {c : CubeCutConfig} (R : HexElementResult c)
    {T : Finset SteinerVertex} (hT : T ∈ R.steinerTets) (f : CubeFace) :
    ¬((cubeFaceCut f (c f).flip).image Option.some ⊆ T) := by
  have hcube : ∀ (D : CubeTetDecomposition c),
      T ∈ D.tets.image (Finset.image Option.some) →
      ¬((cubeFaceCut f (c f).flip).image Option.some ⊆ T) := by
    intro D hD hsub
    rcases Finset.mem_image.mp hD with ⟨T₀, hT₀, rfl⟩
    rw [Finset.image_subset_image_iff (Option.some_injective _)] at hsub
    rcases D.boundary_edges_conform T₀ hT₀ f _ hsub (cubeFaceCut_subset_faceVertices f _)
        (card_cubeFaceCut f _) with horig | heq
    · exact cubeFaceCut_notMem_cubeOrigEdges f _ horig
    · exact cubeFaceCut_flip_ne f (c f) heq
  cases R with
  | five D => exact hcube D.toCubeTetDecomposition hT
  | prism D => exact hcube D.toCubeTetDecomposition hT
  | steiner D =>
    intro hsub
    have hcard_s : ((cubeFaceCut f (c f).flip).image Option.some).card = 2 := by
      rw [Finset.card_image_of_injective _ (Option.some_injective _), card_cubeFaceCut]
    rcases Finset.mem_union.mp (D.edges_allowed T hT _ hsub hcard_s) with hleft | hcone
    · rcases Finset.mem_image.mp hleft with ⟨e₀, he₀, he₀_eq⟩
      obtain rfl : e₀ = cubeFaceCut f (c f).flip :=
        Finset.image_injective (Option.some_injective _) he₀_eq
      rcases Finset.mem_union.mp he₀ with horig | hcuts
      · exact cubeFaceCut_notMem_cubeOrigEdges f _ horig
      · rcases Finset.mem_image.mp hcuts with ⟨f', _, hf'⟩
        have hfeq : f' = f := cubeFaceCut_subset_cubeFaceVertices_eq' f' f (c f')
          (hf'.symm ▸ cubeFaceCut_subset_faceVertices f _)
        rw [hfeq] at hf'
        exact cubeFaceCut_flip_ne f (c f) hf'.symm
    · rcases Finset.mem_image.mp hcone with ⟨v, _, hv_eq⟩
      have hnone : (none : SteinerVertex) ∈ (cubeFaceCut f (c f).flip).image Option.some :=
        hv_eq ▸ Finset.mem_insert_self _ _
      simp at hnone

private theorem euclidTets_not_opp_diag {c : CubeCutConfig} (g : GridCell)
    (R : HexElementResult c) {T : Finset Euclid3} (hT : T ∈ R.euclidTets g) (f : CubeFace) :
    ¬((cubeFaceCut f (c f).flip).image (gridTranslate g ∘ cubeEmbed) ⊆ T) := by
  rw [euclidTets_eq_steinerTets, Finset.mem_image] at hT
  rcases hT with ⟨T₀, hT₀, rfl⟩
  intro hsub
  apply steinerTets_not_opp_diag R hT₀ f
  have himg : (cubeFaceCut f (c f).flip).image (gridTranslate g ∘ cubeEmbed) =
      ((cubeFaceCut f (c f).flip).image Option.some).image (gridTranslate g ∘ steinerEmbed) := by
    rw [Finset.image_image]
    exact Finset.image_congr fun v _ ↦ by simp
  rw [himg, Finset.image_subset_image_iff
    ((gridTranslate_injective g).comp steinerEmbed_injective)] at hsub
  exact hsub

private theorem steinerTets_boundary_covered {c : CubeCutConfig} (R : HexElementResult c)
    {B : Finset CubeVertex} (hB : B ∈ cubeBoundaryTriangles c) :
    ∃ T ∈ R.steinerTets, B.image Option.some ⊆ T := by
  have hcube : ∀ (D : CubeTetDecomposition c),
      (∀ B ∈ cubeBoundaryTriangles c, ∃ T ∈ D.tets, B ⊆ T) →
      ∃ T ∈ D.tets.image (Finset.image Option.some), B.image Option.some ⊆ T := by
    intro D hcov
    rcases hcov B hB with ⟨T₀, hT₀, hBT₀⟩
    exact ⟨T₀.image Option.some, Finset.mem_image_of_mem _ hT₀, Finset.image_subset_image hBT₀⟩
  cases R with
  | five D => exact hcube D.toCubeTetDecomposition D.boundary_covered
  | prism D => exact hcube D.toCubeTetDecomposition D.boundary_covered
  | steiner D => exact D.boundary_covered B hB

private theorem euclidTets_boundary_covered {c : CubeCutConfig} (g : GridCell)
    (R : HexElementResult c) {f : CubeFace} {B : Finset CubeVertex}
    (hB : B ∈ cubeFaceTriangles f (c f)) :
    ∃ T ∈ R.euclidTets g, B.image (gridTranslate g ∘ cubeEmbed) ⊆ T := by
  rcases steinerTets_boundary_covered R (Finset.mem_biUnion.mpr ⟨f, Finset.mem_univ _, hB⟩) with
    ⟨T₀, hT₀, hBT₀⟩
  refine ⟨T₀.image (gridTranslate g ∘ steinerEmbed), ?_, ?_⟩
  · rw [euclidTets_eq_steinerTets]
    exact Finset.mem_image_of_mem _ hT₀
  · have himg : B.image (gridTranslate g ∘ cubeEmbed) =
        (B.image Option.some).image (gridTranslate g ∘ steinerEmbed) := by
      rw [Finset.image_image]
      exact Finset.image_congr fun v _ ↦ by simp
    rw [himg]
    exact Finset.image_subset_image hBT₀

private theorem flipCoord_invol (i : Fin 3) (v : CubeVertex) :
    flipCoord i (flipCoord i v) = v := by
  ext k
  simp only [flipCoord]
  split_ifs <;> simp

private theorem flipCoord_image_cubeFaceVertices (i : Fin 3) :
    (cubeFaceVertices (i, false)).image (flipCoord i) = cubeFaceVertices (i, true) := by
  revert i
  decide

private theorem gridTranslate_cubeEmbed_flipCoord_false (g : GridCell) (i : Fin 3)
    {v : CubeVertex} (hv : v ∈ cubeFaceVertices (i, false)) :
    gridTranslate (Function.update g i (g i + 1)) (cubeEmbed v) =
      gridTranslate g (cubeEmbed (flipCoord i v)) := by
  have hv' : flipCoord i v ∈ cubeFaceVertices (i, true) := by
    rw [← flipCoord_image_cubeFaceVertices i]
    exact Finset.mem_image_of_mem _ hv
  have h := (gridTranslate_cubeEmbed_flipCoord g i hv').symm
  rwa [flipCoord_invol] at h

private theorem inter_convexHull_adj_face {c₁ c₂ : CubeCutConfig} (g₁ g₂ : GridCell)
    (R₁ : HexElementResult c₁) (R₂ : HexElementResult c₂) (i : Fin 3)
    (hg₂ : g₂ = Function.update g₁ i (g₁ i + 1)) (hconf : c₁ (i, true) = c₂ (i, false))
    {T₁ T₂ : Finset Euclid3} (hT₁ : T₁ ∈ R₁.euclidTets g₁) (hT₂ : T₂ ∈ R₂.euclidTets g₂)
    {s' t' : Finset Euclid3} (hs' : s' ⊆ T₁) (ht' : t' ⊆ T₂)
    (ht'_coord : ∀ y ∈ t', y i = (g₁ i : ℝ) + 1) :
    convexHull ℝ (s' : Set Euclid3) ∩ convexHull ℝ (t' : Set Euclid3) ⊆
      convexHull ℝ ((s' ∩ t' : Finset Euclid3) : Set Euclid3) := by
  have ht'_v : ∀ y ∈ t', ∃ v ∈ cubeFaceVertices (i, false),
      y = gridTranslate g₂ (cubeEmbed v) := fun y hy ↦ by
    rcases euclidTets_mem_gridTranslate_cubeEmbed_of_int g₂ R₂ hT₂ (ht' hy)
        ⟨i, g₁ i + 1, by push_cast; exact ht'_coord y hy⟩ with ⟨v, rfl⟩
    refine ⟨v, mem_cubeFaceVertices.mpr ?_, rfl⟩
    have hci := ht'_coord _ hy
    rw [gridTranslate_apply, hg₂, Function.update_self, Int.cast_add, Int.cast_one] at hci
    cases hvi : v i
    · rfl
    · simp only [cubeEmbed_apply, hvi, ↓reduceIte] at hci; linarith
  let t₀ := (cubeFaceVertices (i, false)).filter (fun v ↦ gridTranslate g₂ (cubeEmbed v) ∈ t')
  have ht'_eq0 : t' = t₀.image (gridTranslate g₂ ∘ cubeEmbed) := by
    ext y
    simp only [t₀, Finset.mem_image, Finset.mem_filter, Function.comp_apply]
    exact ⟨fun hy ↦ let ⟨v, hv, he⟩ := ht'_v y hy; ⟨v, ⟨hv, he ▸ hy⟩, he.symm⟩,
      by rintro ⟨v, ⟨_, hy⟩, rfl⟩; exact hy⟩
  have hno_diag₀ : ¬(cubeFaceCut (i, false) (c₂ (i, false)).flip ⊆ t₀) := fun hsub ↦
    euclidTets_not_opp_diag g₂ R₂ hT₂ (i, false)
      ((Finset.image_subset_image hsub).trans (ht'_eq0 ▸ ht'))
  let t₁ := t₀.image (flipCoord i)
  have ht₁_face : t₁ ⊆ cubeFaceVertices (i, true) := by
    rw [← flipCoord_image_cubeFaceVertices i]
    exact Finset.image_subset_image (Finset.filter_subset _ _)
  have hno_diag₁ : ¬(cubeFaceCut (i, true) (c₁ (i, true)).flip ⊆ t₁) := fun hsub ↦ by
    apply hno_diag₀
    rw [hconf] at hsub
    intro v hv
    have hmem_true : flipCoord i v ∈ cubeFaceCut (i, true) (c₂ (i, false)).flip := by
      rw [← flipCoord_image_cubeFaceCut i] at hv
      rcases Finset.mem_image.mp hv with ⟨w, hw, hwv⟩
      rwa [← hwv, flipCoord_invol]
    rcases Finset.mem_image.mp (hsub hmem_true) with ⟨w, hw, hwv⟩
    have hinj : Function.Injective (flipCoord i) :=
      fun a b hab ↦ by simpa [flipCoord_invol] using congrArg (flipCoord i) hab
    rwa [← hinj hwv]
  rcases cubeFace_subset_triangle_of_not_diag (i, true) (c₁ (i, true)) t₁ ht₁_face hno_diag₁
    with ⟨B, hB, ht₁B⟩
  rcases euclidTets_boundary_covered g₁ R₁ hB with ⟨T₃, hT₃, hBT₃⟩
  have ht'_eq1 : t' = t₁.image (gridTranslate g₁ ∘ cubeEmbed) := by
    rw [ht'_eq0, Finset.image_image]
    refine Finset.image_congr fun v hv ↦ ?_
    change gridTranslate g₂ (cubeEmbed v) = gridTranslate g₁ (cubeEmbed (flipCoord i v))
    rw [hg₂]
    exact gridTranslate_cubeEmbed_flipCoord_false g₁ i (Finset.mem_filter.mp hv).1
  exact euclidTets_inter_convexHull_same g₁ R₁ hT₁ hT₃ hs'
    (ht'_eq1 ▸ (Finset.image_subset_image ht₁B).trans hBT₃)

private theorem inter_convexHull_pair {p₀ p₁ : Euclid3}
    {A B : Finset Euclid3} (hA : A ⊆ {p₀, p₁}) (hB : B ⊆ {p₀, p₁}) :
    convexHull ℝ (A : Set Euclid3) ∩ convexHull ℝ (B : Set Euclid3) ⊆
      convexHull ℝ ((A ∩ B : Finset Euclid3) : Set Euclid3) := by
  intro x ⟨hxA, hxB⟩
  by_cases hAB : A ⊆ B
  · rwa [Finset.inter_eq_left.mpr hAB]
  · by_cases hBA : B ⊆ A
    · rwa [Finset.inter_eq_right.mpr hBA]
    · rcases Finset.not_subset.mp hAB with ⟨a, haA, haB⟩
      rcases Finset.not_subset.mp hBA with ⟨b, hbB, hbA⟩
      have heq : ∀ {S : Finset Euclid3} {u v : Euclid3}, S ⊆ {p₀, p₁} → u ∈ S → v ∉ S →
          v ∈ ({p₀, p₁} : Finset Euclid3) → S = {u} := fun hS hu hv hvp ↦
        Finset.eq_singleton_iff_unique_mem.mpr ⟨hu, fun z hz ↦ by
          rcases Finset.mem_insert.mp (hS hz) with rfl | hz1 <;>
            rcases Finset.mem_insert.mp (hS hu) with rfl | hu1 <;>
            rcases Finset.mem_insert.mp hvp with rfl | hv1 <;> simp_all⟩
      rw [heq hA haA hbA (hB hbB), Finset.coe_singleton, convexHull_singleton,
        Set.mem_singleton_iff] at hxA
      rw [heq hB hbB haB (hA haA), Finset.coe_singleton, convexHull_singleton,
        Set.mem_singleton_iff] at hxB
      exact False.elim (haB ((hxA.symm.trans hxB) ▸ hbB))

private theorem mem_convexHull_filter_diffAxes {ga gb : GridCell}
    (hst : ∀ i : Fin 3, ga i ≤ gb i + 1 ∧ gb i ≤ ga i + 1)
    {u : Finset Euclid3} (hu : (u : Set Euclid3) ⊆ translatedUnitCube ga)
    {x : Euclid3} (hx : x ∈ convexHull ℝ (u : Set Euclid3))
    (hx_other : x ∈ translatedUnitCube gb)
    (P : Euclid3 → Prop) [DecidablePred P]
    (hP : ∀ y : Euclid3, P y ↔ ∀ i : Fin 3, ga i ≠ gb i → y i = ((max (ga i) (gb i) : ℤ) : ℝ)) :
    x ∈ convexHull ℝ ((u.filter P : Finset Euclid3) : Set Euclid3) := by
  classical
  have hxa : x ∈ translatedUnitCube ga := convexHull_min hu (convex_translatedUnitCube ga) hx
  rw [Finset.mem_convexHull'] at hx ⊢
  rcases hx with ⟨w, hw0, hw1, hwx⟩
  have hzero : ∀ y ∈ u, y ∉ u.filter P → w y = 0 := by
    intro y hy hyf
    have hnotP : ¬P y := fun hp ↦ hyf (Finset.mem_filter.mpr ⟨hy, hp⟩)
    rw [hP] at hnotP
    push Not at hnotP
    rcases hnotP with ⟨i, hne, hy_ne⟩
    rcases hst i with ⟨h_le1, h_le2⟩
    rcases hxa i with ⟨hxa0, hxa1⟩
    rcases hx_other i with ⟨hxb0, hxb1⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmax : max (ga i) (gb i) = gb i := max_eq_right hlt.le
      have hgb : gb i = ga i + 1 := by omega
      have hxr : x i = ((max (ga i) (gb i) : ℤ) : ℝ) := by
        rw [hgb] at hxb0; push_cast at hxb0; rw [hmax, hgb]; push_cast; linarith
      refine weight_eq_zero_of_coord_extreme hw0 hw1 hwx i _ (Or.inl fun z hz ↦ ?_) hxr y hy
        hy_ne
      rw [hmax, hgb]; push_cast; exact (hu hz i).2
    · have hmax : max (ga i) (gb i) = ga i := max_eq_left hgt.le
      have hga : ga i = gb i + 1 := by omega
      have hxr : x i = ((max (ga i) (gb i) : ℤ) : ℝ) := by
        rw [hga] at hxa0; push_cast at hxa0; rw [hmax, hga]; push_cast; linarith
      refine weight_eq_zero_of_coord_extreme hw0 hw1 hwx i _ (Or.inr fun z hz ↦ ?_) hxr y hy
        hy_ne
      rw [hmax]; exact (hu hz i).1
  refine ⟨w, fun y hy ↦ hw0 y (Finset.filter_subset _ _ hy), ?_, ?_⟩
  · rw [Finset.sum_subset (Finset.filter_subset _ _), hw1]; exact hzero
  · rw [Finset.sum_subset (Finset.filter_subset _ _), hwx]
    intro y hy hyf; simp [hzero y hy hyf]

private theorem inter_convexHull_diff_cells {cells : Finset GridCell}
    {cfg : GridCell → CubeCutConfig} (hconf : IsGridConforming cells cfg)
    (res : ∀ g ∈ cells, HexElementResult (cfg g))
    {g₁ g₂ : GridCell} (hg₁ : g₁ ∈ cells) (hg₂ : g₂ ∈ cells) (hgne : g₁ ≠ g₂)
    {T₁ T₂ : Finset Euclid3} (hT₁ : T₁ ∈ (res g₁ hg₁).euclidTets g₁)
    (hT₂ : T₂ ∈ (res g₂ hg₂).euclidTets g₂) {s t : Finset Euclid3} (hs : s ⊆ T₁) (ht : t ⊆ T₂) :
    convexHull ℝ (s : Set Euclid3) ∩ convexHull ℝ (t : Set Euclid3) ⊆
      convexHull ℝ ((s ∩ t : Finset Euclid3) : Set Euclid3) := by
  classical
  intro x ⟨hxs, hxt⟩
  have hs_cube : (s : Set Euclid3) ⊆ translatedUnitCube g₁ :=
    (Finset.coe_subset.mpr hs).trans (euclidTets_subset_translatedUnitCube g₁ (res g₁ hg₁) hT₁)
  have ht_cube : (t : Set Euclid3) ⊆ translatedUnitCube g₂ :=
    (Finset.coe_subset.mpr ht).trans (euclidTets_subset_translatedUnitCube g₂ (res g₂ hg₂) hT₂)
  have hx1 : x ∈ translatedUnitCube g₁ := convexHull_min hs_cube (convex_translatedUnitCube g₁) hxs
  have hx2 : x ∈ translatedUnitCube g₂ := convexHull_min ht_cube (convex_translatedUnitCube g₂) hxt
  have hstep : ∀ i : Fin 3, g₁ i ≤ g₂ i + 1 ∧ g₂ i ≤ g₁ i + 1 := fun i ↦ by
    rcases hx1 i with ⟨h10, h11⟩; rcases hx2 i with ⟨h20, h21⟩
    exact ⟨Int.cast_le.mp (by push_cast; linarith : (g₁ i : ℝ) ≤ ((g₂ i + 1 : ℤ) : ℝ)),
      Int.cast_le.mp (by push_cast; linarith : (g₂ i : ℝ) ≤ ((g₁ i + 1 : ℤ) : ℝ))⟩
  let P : Euclid3 → Prop :=
    fun y ↦ ∀ i : Fin 3, g₁ i ≠ g₂ i → y i = ((max (g₁ i) (g₂ i) : ℤ) : ℝ)
  let s' := s.filter P
  let t' := t.filter P
  have hxs' : x ∈ convexHull ℝ (s' : Set Euclid3) :=
    mem_convexHull_filter_diffAxes hstep hs_cube hxs hx2 P fun _ ↦ Iff.rfl
  have hxt' : x ∈ convexHull ℝ (t' : Set Euclid3) :=
    mem_convexHull_filter_diffAxes (fun i ↦ ⟨(hstep i).2, (hstep i).1⟩) ht_cube hxt hx1 P
      fun y ↦ ⟨fun h i hi ↦ by rw [max_comm]; exact h i hi.symm,
        fun h i hi ↦ by rw [max_comm]; exact h i hi.symm⟩
  suffices hsub : x ∈ convexHull ℝ ((s' ∩ t' : Finset Euclid3) : Set Euclid3) from
    convexHull_mono (Finset.coe_subset.mpr (Finset.inter_subset_inter
      (Finset.filter_subset _ _) (Finset.filter_subset _ _))) hsub
  let diffAxes := Finset.univ.filter (fun i : Fin 3 ↦ g₁ i ≠ g₂ i)
  have hdiff_ne : diffAxes.Nonempty := by
    by_contra hempty; apply hgne; ext i; by_contra hne
    exact hempty ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
  have hy_int : ∀ y, P y → ∃ i : Fin 3, ∃ n : ℤ, y i = (n : ℝ) := fun y hy ↦
    let ⟨i₀, hi₀⟩ := hdiff_ne
    ⟨i₀, max (g₁ i₀) (g₂ i₀), hy i₀ (Finset.mem_filter.mp hi₀).2⟩
  have hcard_le : diffAxes.card ≤ 3 := by simpa using Finset.card_le_univ diffAxes
  have hcard_pos : 0 < diffAxes.card := Finset.card_pos.mpr hdiff_ne
  rcases (by omega : diffAxes.card = 3 ∨ diffAxes.card = 2 ∨ diffAxes.card = 1) with
      h3 | h2 | h1
  · have huniv : diffAxes = Finset.univ := Finset.eq_univ_of_card diffAxes (by simpa)
    let pt : Euclid3 := ofFnEuclid3 (fun i ↦ ((max (g₁ i) (g₂ i) : ℤ) : ℝ))
    have sub_pt : ∀ {u : Finset Euclid3}, (∀ y ∈ u, P y) →
        x ∈ convexHull ℝ (u : Set Euclid3) → u = {pt} := fun hu hxu ↦
      Finset.eq_singleton_iff_nonempty_unique_mem.mpr
        ⟨by rw [← Finset.coe_nonempty, ← convexHull_nonempty_iff (𝕜 := ℝ)]; exact ⟨x, hxu⟩,
         fun y hy ↦ by
          apply PiLp.ext
          intro i
          have hi : i ∈ diffAxes := by rw [huniv]; exact Finset.mem_univ i
          simp only [pt, ofFnEuclid3_apply]
          exact hu y hy i (Finset.mem_filter.mp hi).2⟩
    have hs'_eq : s' = {pt} := sub_pt (fun y hy ↦ (Finset.mem_filter.mp hy).2) hxs'
    have ht'_eq : t' = {pt} := sub_pt (fun y hy ↦ (Finset.mem_filter.mp hy).2) hxt'
    rw [hs'_eq, ht'_eq, Finset.inter_self]
    exact hs'_eq ▸ hxs'
  · have hcomp_card : (Finset.univ \ diffAxes).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, h2]
    rcases Finset.card_eq_one.mp hcomp_card with ⟨k, hk_eq⟩
    have hgk : g₁ k = g₂ k := by
      have hk_mem : k ∈ Finset.univ \ diffAxes := hk_eq ▸ Finset.mem_singleton_self k
      by_contra hne
      exact (Finset.mem_sdiff.mp hk_mem).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
    have hne_k : ∀ i : Fin 3, i ≠ k → g₁ i ≠ g₂ i := fun i hik heq ↦ by
      have hi_mem : i ∈ Finset.univ \ diffAxes :=
        Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun h ↦ (Finset.mem_filter.mp h).2 heq⟩
      exact hik (Finset.mem_singleton.mp (hk_eq ▸ hi_mem))
    let p₀ : Euclid3 :=
      ofFnEuclid3 (fun i ↦ if i = k then (g₁ k : ℝ) else ((max (g₁ i) (g₂ i) : ℤ) : ℝ))
    let p₁ : Euclid3 :=
      ofFnEuclid3 (fun i ↦ if i = k then (g₁ k : ℝ) + 1 else ((max (g₁ i) (g₂ i) : ℤ) : ℝ))
    have sub_pair : ∀ (ga : GridCell) (Ra : HexElementResult (cfg ga)) {Ta : Finset Euclid3},
        Ta ∈ Ra.euclidTets ga → ga k = g₁ k → ∀ u ⊆ Ta, (∀ y ∈ u, P y) → u ⊆ {p₀, p₁} :=
      fun ga Ra Ta hTa hgak u huT huP y hyu ↦ by
        rcases euclidTets_mem_gridTranslate_cubeEmbed_of_int ga Ra hTa (huT hyu)
            (hy_int y (huP y hyu)) with ⟨v, rfl⟩
        rw [Finset.mem_insert, Finset.mem_singleton]
        cases hvk : v k
        · left; apply PiLp.ext; intro i; by_cases hik : i = k
          · subst hik
            simp [p₀, ofFnEuclid3_apply, gridTranslate_apply, cubeEmbed_apply, hvk, hgak]
          · simp only [p₀, ofFnEuclid3_apply, hik, ↓reduceIte]
            exact huP _ hyu i (hne_k i hik)
        · right; apply PiLp.ext; intro i; by_cases hik : i = k
          · subst hik
            simp [p₁, ofFnEuclid3_apply, gridTranslate_apply, cubeEmbed_apply, hvk, hgak]
          · simp only [p₁, ofFnEuclid3_apply, hik, ↓reduceIte]
            exact huP _ hyu i (hne_k i hik)
    exact inter_convexHull_pair
      (sub_pair g₁ (res g₁ hg₁) hT₁ rfl s' ((Finset.filter_subset _ _).trans hs)
        fun y hy ↦ (Finset.mem_filter.mp hy).2)
      (sub_pair g₂ (res g₂ hg₂) hT₂ hgk.symm t' ((Finset.filter_subset _ _).trans ht)
        fun y hy ↦ (Finset.mem_filter.mp hy).2) ⟨hxs', hxt'⟩
  · rcases Finset.card_eq_one.mp h1 with ⟨i, hi_eq⟩
    have hi_mem : i ∈ diffAxes := by rw [hi_eq]; exact Finset.mem_singleton_self i
    have hi_ne : g₁ i ≠ g₂ i := (Finset.mem_filter.mp hi_mem).2
    have hother_eq : ∀ j : Fin 3, j ≠ i → g₁ j = g₂ j := fun j hji ↦ by
      by_contra hne
      have hj_mem : j ∈ diffAxes := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      exact hji (Finset.mem_singleton.mp (hi_eq ▸ hj_mem))
    have hadj : ∀ {ga gb : GridCell} (hga : ga ∈ cells) (hgb : gb ∈ cells)
        {Ta Tb : Finset Euclid3} (hTa : Ta ∈ (res ga hga).euclidTets ga)
        (hTb : Tb ∈ (res gb hgb).euclidTets gb) {ua ub : Finset Euclid3}
        (hua : ua ⊆ Ta) (hub : ub ⊆ Tb),
        (∀ j : Fin 3, j ≠ i → ga j = gb j) → ga i + 1 = gb i →
        (∀ y ∈ ub, y i = (ga i : ℝ) + 1) →
        x ∈ convexHull ℝ (ua : Set Euclid3) → x ∈ convexHull ℝ (ub : Set Euclid3) →
        x ∈ convexHull ℝ ((ua ∩ ub : Finset Euclid3) : Set Euclid3) := by
      intro ga gb hga hgb Ta Tb hTa hTb ua ub hua hub hoth hinc hcoord hxua hxub
      have hg_upd : gb = Function.update ga i (ga i + 1) := by
        ext j; by_cases hji : j = i
        · subst hji; simp [hinc]
        · simp [Function.update_of_ne hji, (hoth j hji).symm]
      exact inter_convexHull_adj_face ga gb (res ga hga) (res gb hgb) i hg_upd
        (hconf ga hga gb hgb i hg_upd) hTa hTb hua hub hcoord ⟨hxua, hxub⟩
    rcases hstep i with ⟨_, _⟩
    rcases lt_or_gt_of_ne hi_ne with hlt | hgt
    · have hg2i : g₁ i + 1 = g₂ i := by omega
      exact hadj hg₁ hg₂ hT₁ hT₂ ((Finset.filter_subset _ _).trans hs)
        ((Finset.filter_subset _ _).trans ht) hother_eq hg2i (fun y hy ↦ by
          have := (Finset.mem_filter.mp hy).2 i hi_ne
          rw [this, ← hg2i, max_eq_right (by omega : g₁ i ≤ g₁ i + 1)]; push_cast; rfl) hxs' hxt'
    · have hg1i : g₂ i + 1 = g₁ i := by omega
      rw [Finset.inter_comm]
      exact hadj hg₂ hg₁ hT₂ hT₁ ((Finset.filter_subset _ _).trans ht)
        ((Finset.filter_subset _ _).trans hs) (fun j hj ↦ (hother_eq j hj).symm) hg1i
        (fun y hy ↦ by
          have := (Finset.mem_filter.mp hy).2 i hi_ne
          rw [this, ← hg1i, max_eq_left (by omega : g₂ i ≤ g₂ i + 1)]; push_cast; rfl) hxt' hxs'

/-- Union of all translated Euclidean tetrahedra over the cells of a grid mesh. -/
noncomputable def gridMeshTets (cells : Finset GridCell) (cfg : GridCell → CubeCutConfig)
    (res : ∀ g ∈ cells, HexElementResult (cfg g)) : Finset (Finset Euclid3) :=
  cells.attach.biUnion (fun ⟨g, hg⟩ ↦ (res g hg).euclidTets g)

theorem gridMeshTets_def (cells : Finset GridCell) (cfg : GridCell → CubeCutConfig)
    (res : ∀ g ∈ cells, HexElementResult (cfg g)) :
    gridMeshTets cells cfg res =
      cells.attach.biUnion (fun ⟨g, hg⟩ ↦ (res g hg).euclidTets g) := by
  simp [gridMeshTets]

@[simp]
theorem mem_gridMeshTets {cells : Finset GridCell} {cfg : GridCell → CubeCutConfig}
    {res : ∀ g ∈ cells, HexElementResult (cfg g)} {T : Finset Euclid3} :
    T ∈ gridMeshTets cells cfg res ↔ ∃ g : GridCell, ∃ hg : g ∈ cells,
      T ∈ (res g hg).euclidTets g := by
  simp [gridMeshTets]

/-- Global geometric `Geometry.SimplicialComplex ℝ Euclid3` assembled from any face-conforming
family of per-cell `HexElementResult` triangulations (arbitrarily mixing 5-tetrahedron,
6-tetrahedron prism, and 12-tetrahedron Steiner cubes). -/
noncomputable def gridMeshSimplicialComplex (cells : Finset GridCell)
    (cfg : GridCell → CubeCutConfig) (hconf : IsGridConforming cells cfg)
    (res : ∀ g ∈ cells, HexElementResult (cfg g)) : Geometry.SimplicialComplex ℝ Euclid3 :=
  simplicialComplexOfTets (gridMeshTets cells cfg res)
    (fun T hT ↦ let ⟨g, hg, hTg⟩ := mem_gridMeshTets.mp hT
      euclidTets_affineIndependent g (res g hg) hTg)
    (fun T₁ hT₁ T₂ hT₂ s hs t ht ↦ by
      rcases mem_gridMeshTets.mp hT₁ with ⟨g₁, hg₁, hT₁'⟩
      rcases mem_gridMeshTets.mp hT₂ with ⟨g₂, hg₂, hT₂'⟩
      by_cases hgg : g₁ = g₂
      · subst hgg; exact euclidTets_inter_convexHull_same g₁ (res g₁ hg₁) hT₁' hT₂' hs ht
      · exact inter_convexHull_diff_cells hconf res hg₁ hg₂ hgg hT₁' hT₂' hs ht)

/-- The underlying geometric space of `gridMeshSimplicialComplex` equals the union of the
translated unit cubes in `cells`. -/
theorem gridMeshSimplicialComplex_space (cells : Finset GridCell)
    (cfg : GridCell → CubeCutConfig) (hconf : IsGridConforming cells cfg)
    (res : ∀ g ∈ cells, HexElementResult (cfg g)) :
    (gridMeshSimplicialComplex cells cfg hconf res).space =
      ⋃ g ∈ cells, translatedUnitCube g := by
  rw [gridMeshSimplicialComplex, simplicialComplexOfTets_space]
  ext x
  simp only [Set.mem_iUnion, mem_gridMeshTets, exists_prop]
  constructor
  · rintro ⟨T, ⟨g, hg, hTg⟩, hxT⟩
    exact ⟨g, hg, euclidTets_union_convexHull g (res g hg) ▸ Set.mem_iUnion₂.mpr ⟨T, hTg, hxT⟩⟩
  · rintro ⟨g, hg, hxg⟩
    rw [← euclidTets_union_convexHull g (res g hg)] at hxg
    rcases Set.mem_iUnion₂.mp hxg with ⟨T, hTg, hxT⟩
    exact ⟨T, ⟨g, hg, hTg⟩, hxT⟩

theorem card_euclidTets_eq {c : CubeCutConfig} (g : GridCell) (R : HexElementResult c) :
    (R.euclidTets g).card = R.method.tetCount := by
  rw [euclidTets_eq_steinerTets, Finset.card_image_of_injective _
    (Finset.image_injective ((gridTranslate_injective g).comp steinerEmbed_injective)),
    steinerTets_card]

/-- The four vertices of any cube face `f` are affinely dependent (coplanar) in `Euclid3`. -/
theorem not_affineIndependent_cubeFaceVertices (f : CubeFace) :
    ¬AffineIndependent ℝ
      ((↑) : ↥((cubeFaceVertices f).image cubeEmbed : Set Euclid3) → Euclid3) := by
  intro hindep
  have hindepV :
      AffineIndependent ℝ (fun v : ↥(cubeFaceVertices f : Set CubeVertex) ↦ cubeEmbed v.1) := by
    let e : ↥(cubeFaceVertices f : Set CubeVertex) ≃
        ↥((cubeFaceVertices f).image cubeEmbed : Set Euclid3) :=
      Equiv.ofBijective
        (fun v ↦ ⟨cubeEmbed v.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ v.2)⟩)
        ⟨fun _ _ h ↦ Subtype.ext (cubeEmbed_injective (Subtype.mk.inj h)), fun ⟨_, hy⟩ ↦
          let ⟨v, hv, hvy⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hy)
          ⟨⟨v, hv⟩, Subtype.ext hvy⟩⟩
    exact hindep.comp_embedding e.toEmbedding
  rw [affineIndependent_iff_of_fintype] at hindepV
  let w' : CubeVertex → ℝ := fun v ↦ if cubeVertexParity v then 1 else -1
  let w : ↥(cubeFaceVertices f : Set CubeVertex) → ℝ := fun v ↦ w' v.1
  have hsum_aux : ∀ f' : CubeFace,
      (∑ v ∈ cubeFaceVertices f', if cubeVertexParity v then (1 : ℤ) else -1) = 0 ∧
      (∀ k : Fin 3, (∑ v ∈ cubeFaceVertices f',
        (if cubeVertexParity v then (1 : ℤ) else -1) * (if v k then 1 else 0)) = 0) := by decide
  have hw_sum : ∑ v : ↥(cubeFaceVertices f : Set CubeVertex), w v = 0 := by
    have h0 := congrArg (Int.cast (R := ℝ)) (hsum_aux f).1; push_cast at h0
    exact (Finset.sum_subtype (cubeFaceVertices f) (fun _ ↦ Finset.mem_coe.symm) w').symm.trans h0
  have hw_comb : Finset.univ.weightedVSub
      (fun v : ↥(cubeFaceVertices f : Set CubeVertex) ↦ cubeEmbed v.1) w = 0 := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw_sum (0 : Euclid3),
      Finset.weightedVSubOfPoint_apply]
    simp only [vsub_eq_sub, sub_zero]
    apply PiLp.ext
    intro k
    rw [euclid3_sum_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply]
    have hk := congrArg (Int.cast (R := ℝ)) ((hsum_aux f).2 k); push_cast at hk
    refine (Finset.sum_subtype (cubeFaceVertices f) (fun _ ↦ Finset.mem_coe.symm)
      (fun v ↦ w' v * cubeEmbed v k)).symm.trans ?_
    refine (Finset.sum_congr rfl fun v _ ↦ ?_).trans hk
    dsimp only [w']; rw [cubeEmbed_apply]
  rcases Finset.card_pos.mp (by rw [card_cubeFaceVertices f]; omega) with ⟨v₀, hv₀⟩
  have hzero := hindepV w hw_sum hw_comb ⟨v₀, hv₀⟩
  dsimp [w, w'] at hzero
  split_ifs at hzero <;> norm_num at hzero

theorem disjoint_euclidTets_of_ne {c₁ c₂ : CubeCutConfig} {g₁ g₂ : GridCell}
    (hg : g₁ ≠ g₂) (R₁ : HexElementResult c₁) (R₂ : HexElementResult c₂) :
    Disjoint (R₁.euclidTets g₁) (R₂.euclidTets g₂) := by
  rw [Finset.disjoint_left]
  intro T hT₁ hT₂
  have hsub1 := euclidTets_subset_translatedUnitCube g₁ R₁ hT₁
  have hsub2 := euclidTets_subset_translatedUnitCube g₂ R₂ hT₂
  have hex : ∃ i : Fin 3, g₁ i ≠ g₂ i := by
    by_contra h; apply hg; ext i; by_contra hne; exact h ⟨i, hne⟩
  rcases hex with ⟨i, hi⟩
  have hconst : ∃ n : ℤ, ∀ y ∈ T, y i = (n : ℝ) := by
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · refine ⟨g₁ i + 1, fun y hy ↦ ?_⟩
      have h2' : (g₁ i : ℝ) + 1 ≤ (g₂ i : ℝ) := by
        exact_mod_cast (by omega : g₁ i + 1 ≤ g₂ i)
      push_cast; linarith [(hsub1 hy i).2, (hsub2 hy i).1]
    · refine ⟨g₁ i, fun y hy ↦ ?_⟩
      have h1' : (g₂ i : ℝ) + 1 ≤ (g₁ i : ℝ) := by
        exact_mod_cast (by omega : g₂ i + 1 ≤ g₁ i)
      linarith [(hsub1 hy i).1, (hsub2 hy i).2]
  rcases hconst with ⟨n, hn⟩
  rw [euclidTets_eq_steinerTets, Finset.mem_image] at hT₁
  rcases hT₁ with ⟨T₀, hT₀, rfl⟩
  have hno_none : none ∉ T₀ := fun hnone ↦
    steinerCenter_ne_int g₁ i n (by
      have h := hn _ (Finset.mem_image_of_mem (gridTranslate g₁ ∘ steinerEmbed) hnone)
      simpa only [Function.comp_apply, steinerEmbed_none] using h)
  let T₀' := (Finset.univ : Finset CubeVertex).filter (fun v ↦ some v ∈ T₀)
  have hT0_img : T₀'.image Option.some = T₀ := by
    ext w
    simp only [T₀', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨by rintro ⟨v, hv, rfl⟩; exact hv, fun hw ↦ by
      cases w with
      | none => exact False.elim (hno_none hw)
      | some v => exact ⟨v, hw, rfl⟩⟩
  have hT0'_4 : T₀'.card = 4 := by
    have h4 := steinerTets_card_eq_four R₁ hT₀
    rwa [← hT0_img, Finset.card_image_of_injective _ (Option.some_injective _)] at h4
  rcases Finset.card_pos.mp (by omega : 0 < T₀'.card) with ⟨v₀, hv₀⟩
  have hsub_face : T₀' ⊆ cubeFaceVertices (i, v₀ i) := fun v hv ↦ by
    rw [mem_cubeFaceVertices]
    have hy1 := hn _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hv₀).2)
    have hy2 := hn _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hv).2)
    simp only [Function.comp_apply, steinerEmbed_some, gridTranslate_apply, cubeEmbed_apply]
      at hy1 hy2
    cases hvi : v i <;> cases hv0i : v₀ i <;> simp_all
  have hEq := Finset.eq_of_subset_of_card_le hsub_face (by rw [card_cubeFaceVertices, hT0'_4])
  have hind := steinerTets_affineIndependent R₁ hT₀
  rw [← hT0_img, Finset.image_image] at hind
  have himg_eq : T₀'.image (steinerEmbed ∘ Option.some) = T₀'.image cubeEmbed :=
    Finset.image_congr fun v _ ↦ by simp
  rw [himg_eq, hEq] at hind
  exact not_affineIndependent_cubeFaceVertices (i, v₀ i) hind

end Papers.arxiv_2208_07128
