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
public import Papers.arxiv_2208_07128.GridMesh
public import Papers.arxiv_2208_07128.PredeterminedCuts
public import Papers.arxiv_2208_07128.SteinerDecomposition

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Dihedral Face Gluings, Unstructured Hexahedral Meshes, and Mesh State

This module defines the combinatorial face-gluing symmetry theory (`D_4` square-face automorphisms)
and the generalized unstructured hexahedral mesh carrier for Section 3.4 of Timalsina and Knepley,
*Tetrahedralization of a Hexahedral Mesh* (`arXiv:2208.07128v1`), under standard Lean axioms:

1. **Dihedral Face-Cut Transport (`cutOrientEquiv`, `CubeFaceEdgeEquiv`)**:
   - Proves that every edge-preserving bijection `φ : CubeFaceEdgeEquiv f₁ f₂` between two square
     faces of a cube induces a unique orientation-reversal flag `φ.invertOrient : Bool` under which
     `φ` maps `cubeFaceCut f₁ o` to `cubeFaceCut f₂ (cutOrientEquiv φ.invertOrient o)` and
     `cubeFaceTriangles f₁ o` to `cubeFaceTriangles f₂ (cutOrientEquiv φ.invertOrient o)`.
   - Constructs canonical axis-aligned opposite-face gluings (`oppFaceEquiv`).
2. **Generalized Face-Glued Hexahedral Complex (`HexGluing`, `HexMesh`)**:
   - Models arbitrary unstructured face-to-face gluings (permitting arbitrary face labels and
     orientation reversal along Möbius or twisted loops) via `HexGluing H`, `HexMesh.IsConforming`,
     and `HexMesh.IsPartialConforming`, alongside `gridHexMesh` and `singleCubeHexMesh`.
3. **Mutable Triangulation State (`HexMeshState`, `propagateCuts`, `flipNeighborPred`)**:
   - Defines `HexMeshState.WellFormed`, `HexMeshState.ExtendsInitial`, per-element extraction
     `HexMeshState.elementResult`, and conformity-preserving cut propagation and neighbor flips.

## Source correspondence
- Section 3.4 (`\label{sec:main}`, lines 485–548) and Section 3.3.1.
-/

public section

namespace Papers.arxiv_2208_07128

open Finset Set

/-! ### 1. Orientation Equivalence and Dihedral Square-Face Bijections (`CubeFaceEdgeEquiv`) -/

/-- Apply optional orientation reversal (`inv = true` flips `.rising ↔ .falling`) to a face cut
orientation when gluing two square faces of adjacent hexahedra. -/
@[expose] def cutOrientEquiv (inv : Bool) (o : CutOrientation) : CutOrientation :=
  if inv then o.flip else o

@[simp]
theorem cutOrientEquiv_false (o : CutOrientation) : cutOrientEquiv false o = o := rfl

@[simp]
theorem cutOrientEquiv_true (o : CutOrientation) : cutOrientEquiv true o = o.flip := rfl

@[simp]
theorem cutOrientEquiv_invol (inv : Bool) (o : CutOrientation) :
    cutOrientEquiv inv (cutOrientEquiv inv o) = o := by
  cases inv <;> cases o <;> rfl

theorem cutOrientEquiv_xor (inv₁ inv₂ : Bool) (o : CutOrientation) :
    cutOrientEquiv inv₁ (cutOrientEquiv inv₂ o) = cutOrientEquiv (xor inv₁ inv₂) o := by
  cases inv₁ <;> cases inv₂ <;> cases o <;> rfl

theorem cutOrientEquiv_flip (inv : Bool) (o : CutOrientation) :
    cutOrientEquiv inv o.flip = (cutOrientEquiv inv o).flip := by
  cases inv <;> cases o <;> rfl

@[simp]
theorem cutOrientEquiv_inj (inv : Bool) {o₁ o₂ : CutOrientation} :
    cutOrientEquiv inv o₁ = cutOrientEquiv inv o₂ ↔ o₁ = o₂ := by
  cases inv <;> cases o₁ <;> cases o₂ <;> simp

/-- An edge-preserving bijection between the 4 vertices of square cube face `f₁` and the 4
vertices of square cube face `f₂` (the $D_4$ symmetries of the square). -/
@[ext]
structure CubeFaceEdgeEquiv (f₁ f₂ : CubeFace) : Type where
  /-- Bijection on the 4-element vertex sets of `f₁` and `f₂`. -/
  toEquiv : ↥(cubeFaceVertices f₁ : Set CubeVertex) ≃ ↥(cubeFaceVertices f₂ : Set CubeVertex)
  /-- Preservation of the 4 original cube edges on each square face. -/
  map_origEdge_iff :
    ∀ u v : ↥(cubeFaceVertices f₁ : Set CubeVertex),
      ({u.1, v.1} : Finset CubeVertex) ∈ cubeOrigEdges ↔
        ({(toEquiv u).1, (toEquiv v).1} : Finset CubeVertex) ∈ cubeOrigEdges

/-- Identity edge-preserving bijection on face `f`. -/
def CubeFaceEdgeEquiv.refl (f : CubeFace) : CubeFaceEdgeEquiv f f where
  toEquiv := Equiv.refl _
  map_origEdge_iff _ _ := Iff.rfl

/-- Inverse of an edge-preserving face bijection. -/
def CubeFaceEdgeEquiv.symm {f₁ f₂ : CubeFace} (φ : CubeFaceEdgeEquiv f₁ f₂) :
    CubeFaceEdgeEquiv f₂ f₁ where
  toEquiv := φ.toEquiv.symm
  map_origEdge_iff u v := by
    have h := φ.map_origEdge_iff (φ.toEquiv.symm u) (φ.toEquiv.symm v)
    simpa only [Equiv.apply_symm_apply] using h.symm

/-- Composition of edge-preserving face bijections. -/
def CubeFaceEdgeEquiv.trans {f₁ f₂ f₃ : CubeFace} (φ : CubeFaceEdgeEquiv f₁ f₂)
    (ψ : CubeFaceEdgeEquiv f₂ f₃) : CubeFaceEdgeEquiv f₁ f₃ where
  toEquiv := φ.toEquiv.trans ψ.toEquiv
  map_origEdge_iff u v :=
    (φ.map_origEdge_iff u v).trans (ψ.map_origEdge_iff (φ.toEquiv u) (φ.toEquiv v))

/-- Image of `S ∩ cubeFaceVertices f₁` under `φ : CubeFaceEdgeEquiv f₁ f₂`. -/
def CubeFaceEdgeEquiv.mapOnFace {f₁ f₂ : CubeFace} (φ : CubeFaceEdgeEquiv f₁ f₂)
    (S : Finset CubeVertex) : Finset CubeVertex :=
  ((cubeFaceVertices f₁).filter (· ∈ S)).attach.image
    (fun v ↦ (φ.toEquiv ⟨v.1, (Finset.mem_filter.mp v.2).1⟩).1)

@[simp]
theorem CubeFaceEdgeEquiv.mem_mapOnFace {f₁ f₂ : CubeFace} (φ : CubeFaceEdgeEquiv f₁ f₂)
    {S : Finset CubeVertex} {w : CubeVertex} :
    w ∈ φ.mapOnFace S ↔ ∃ (v : CubeVertex) (hv₁ : v ∈ cubeFaceVertices f₁),
      v ∈ S ∧ (φ.toEquiv ⟨v, hv₁⟩).1 = w := by
  simp only [CubeFaceEdgeEquiv.mapOnFace, Finset.mem_image, Finset.mem_attach, true_and,
    Subtype.exists, Finset.mem_filter]
  constructor
  · rintro ⟨v, ⟨hv₁, hvS⟩, hw⟩
    exact ⟨v, hv₁, hvS, hw⟩
  · rintro ⟨v, hv₁, hvS, hw⟩
    exact ⟨v, ⟨hv₁, hvS⟩, hw⟩

theorem CubeFaceEdgeEquiv.mapOnFace_subset {f₁ f₂ : CubeFace} (φ : CubeFaceEdgeEquiv f₁ f₂)
    (S : Finset CubeVertex) : φ.mapOnFace S ⊆ cubeFaceVertices f₂ := by
  intro w hw
  rcases (φ.mem_mapOnFace).mp hw with ⟨v, hv₁, _, rfl⟩
  exact Finset.mem_coe.mp (φ.toEquiv ⟨v, hv₁⟩).2

theorem CubeFaceEdgeEquiv.mapOnFace_card {f₁ f₂ : CubeFace} (φ : CubeFaceEdgeEquiv f₁ f₂)
    {S : Finset CubeVertex} (hS : S ⊆ cubeFaceVertices f₁) :
    (φ.mapOnFace S).card = S.card := by
  rw [CubeFaceEdgeEquiv.mapOnFace, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hS]
  · intro u v huv
    have hmem :
        (⟨u.1, (Finset.mem_filter.mp u.2).1⟩ : ↥(cubeFaceVertices f₁ : Set CubeVertex)) =
          ⟨v.1, (Finset.mem_filter.mp v.2).1⟩ :=
      φ.toEquiv.injective (Subtype.ext huv)
    exact Subtype.ext (Subtype.mk.inj hmem)

theorem CubeFaceEdgeEquiv.mapOnFace_sdiff {f₁ f₂ : CubeFace} (φ : CubeFaceEdgeEquiv f₁ f₂)
    (S : Finset CubeVertex) :
    φ.mapOnFace (cubeFaceVertices f₁ \ S) = cubeFaceVertices f₂ \ φ.mapOnFace S := by
  ext w
  simp only [Finset.mem_sdiff, φ.mem_mapOnFace]
  constructor
  · rintro ⟨v, hv₁, ⟨_, hvS⟩, rfl⟩
    refine ⟨Finset.mem_coe.mp (φ.toEquiv ⟨v, hv₁⟩).2, ?_⟩
    rintro ⟨v', hv₁', hv'S, hvv'⟩
    have hinj : v' = v := congrArg Subtype.val (φ.toEquiv.injective (Subtype.ext hvv'))
    rw [hinj] at hv'S
    exact hvS hv'S
  · rintro ⟨hw₂, hnot⟩
    let pre := φ.toEquiv.symm ⟨w, hw₂⟩
    have hpre_eq : (φ.toEquiv pre).1 = w := congrArg Subtype.val (φ.toEquiv.apply_symm_apply _)
    refine ⟨pre.1, Finset.mem_coe.mp pre.2, ⟨Finset.mem_coe.mp pre.2, fun hpreS ↦ ?_⟩, hpre_eq⟩
    exact hnot ⟨pre.1, Finset.mem_coe.mp pre.2, hpreS, hpre_eq⟩

theorem CubeFaceEdgeEquiv.mapOnFace_insert {f₁ f₂ : CubeFace} (φ : CubeFaceEdgeEquiv f₁ f₂)
    {w : CubeVertex} (hw : w ∈ cubeFaceVertices f₁) (S : Finset CubeVertex) :
    φ.mapOnFace (insert w S) = insert (φ.toEquiv ⟨w, hw⟩).1 (φ.mapOnFace S) := by
  ext z
  simp only [Finset.mem_insert, φ.mem_mapOnFace]
  constructor
  · rintro ⟨v, hv₁, rfl | hvS, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨v, hv₁, hvS, rfl⟩
  · rintro (rfl | ⟨v, hv₁, hvS, rfl⟩)
    · exact ⟨w, hw, Or.inl rfl, rfl⟩
    · exact ⟨v, hv₁, Or.inr hvS, rfl⟩

theorem CubeFaceEdgeEquiv.symm_mapOnFace {f₁ f₂ : CubeFace} (φ : CubeFaceEdgeEquiv f₁ f₂)
    {S : Finset CubeVertex} (hS : S ⊆ cubeFaceVertices f₁) :
    φ.symm.mapOnFace (φ.mapOnFace S) = S := by
  ext v
  rw [φ.symm.mem_mapOnFace]
  dsimp only [CubeFaceEdgeEquiv.symm]
  constructor
  · rintro ⟨w, hw₂, hwS, hinv_eq⟩
    rcases (φ.mem_mapOnFace).mp hwS with ⟨u, hu₁, huS, huw⟩
    have hu_eq : φ.toEquiv ⟨u, hu₁⟩ = ⟨w, hw₂⟩ := Subtype.ext huw
    have hinv : φ.toEquiv.symm ⟨w, hw₂⟩ = ⟨u, hu₁⟩ :=
      φ.toEquiv.symm_apply_eq.mpr hu_eq.symm
    have hvu : u = v := (congrArg Subtype.val hinv).symm.trans hinv_eq
    exact hvu ▸ huS
  · intro hvS
    have hv₁ := hS hvS
    refine ⟨(φ.toEquiv ⟨v, hv₁⟩).1, Finset.mem_coe.mp (φ.toEquiv ⟨v, hv₁⟩).2,
      (φ.mem_mapOnFace).mpr ⟨v, hv₁, hvS, rfl⟩, ?_⟩
    exact congrArg Subtype.val (φ.toEquiv.symm_apply_apply ⟨v, hv₁⟩)

theorem CubeFaceEdgeEquiv.trans_mapOnFace {f₁ f₂ f₃ : CubeFace}
    (φ : CubeFaceEdgeEquiv f₁ f₂) (ψ : CubeFaceEdgeEquiv f₂ f₃) (S : Finset CubeVertex) :
    (φ.trans ψ).mapOnFace S = ψ.mapOnFace (φ.mapOnFace S) := by
  ext z
  rw [(φ.trans ψ).mem_mapOnFace, ψ.mem_mapOnFace]
  dsimp only [CubeFaceEdgeEquiv.trans, Equiv.trans_apply]
  constructor
  · rintro ⟨v, hv₁, hvS, rfl⟩
    refine ⟨(φ.toEquiv ⟨v, hv₁⟩).1, Finset.mem_coe.mp (φ.toEquiv ⟨v, hv₁⟩).2, ?_, rfl⟩
    exact (φ.mem_mapOnFace).mpr ⟨v, hv₁, hvS, rfl⟩
  · rintro ⟨w, hw₂, hwS, hwz⟩
    rcases (φ.mem_mapOnFace).mp hwS with ⟨v, hv₁, hvS, hvw⟩
    refine ⟨v, hv₁, hvS, ?_⟩
    have hsub : φ.toEquiv ⟨v, hv₁⟩ = ⟨w, hw₂⟩ := Subtype.ext hvw
    rw [hsub]
    exact hwz

private theorem cubeFace_pair_trichotomy :
    ∀ f : CubeFace, ∀ u ∈ cubeFaceVertices f, ∀ v ∈ cubeFaceVertices f, u ≠ v →
      ({u, v} : Finset CubeVertex) ∈ cubeOrigEdges ∨
        ({u, v} : Finset CubeVertex) = cubeFaceCut f .rising ∨
        ({u, v} : Finset CubeVertex) = cubeFaceCut f .falling := by decide

private theorem cubeFaceCut_notMem_cubeOrigEdges_face :
    ∀ f : CubeFace, ∀ o : CutOrientation, cubeFaceCut f o ∉ cubeOrigEdges := by decide

private theorem cubeFaceCut_rising_ne_falling :
    ∀ f : CubeFace, cubeFaceCut f .rising ≠ cubeFaceCut f .falling := by decide

private theorem cubeFaceVertices_sdiff_cubeFaceCut_eq :
    ∀ f : CubeFace, ∀ o : CutOrientation,
      cubeFaceVertices f \ cubeFaceCut f o = cubeFaceCut f o.flip := by decide

/-- Canonical Boolean orientation-reversal flag induced by `φ : CubeFaceEdgeEquiv f₁ f₂`: `true`
iff `φ` maps the rising diagonal of `f₁` to the falling diagonal of `f₂`. -/
def CubeFaceEdgeEquiv.invertOrient {f₁ f₂ : CubeFace}
    (φ : CubeFaceEdgeEquiv f₁ f₂) : Bool :=
  if φ.mapOnFace (cubeFaceCut f₁ .rising) = cubeFaceCut f₂ .falling then true else false

/-- Any edge-preserving bijection `φ : CubeFaceEdgeEquiv f₁ f₂` sends each diagonal face cut
`cubeFaceCut f₁ o` to `cubeFaceCut f₂ (cutOrientEquiv φ.invertOrient o)`. -/
theorem CubeFaceEdgeEquiv.mapOnFace_cubeFaceCut {f₁ f₂ : CubeFace}
    (φ : CubeFaceEdgeEquiv f₁ f₂) (o : CutOrientation) :
    φ.mapOnFace (cubeFaceCut f₁ o) = cubeFaceCut f₂ (cutOrientEquiv φ.invertOrient o) := by
  have hrising_or :
      φ.mapOnFace (cubeFaceCut f₁ .rising) = cubeFaceCut f₂ .rising ∨
        φ.mapOnFace (cubeFaceCut f₁ .rising) = cubeFaceCut f₂ .falling := by
    have hcard : (cubeFaceCut f₁ .rising).card = 2 := card_cubeFaceCut f₁ .rising
    rcases Finset.card_eq_two.mp hcard with ⟨u₁, u₂, hu_ne, hu_eq⟩
    have hu₁_f : u₁ ∈ cubeFaceVertices f₁ :=
      cubeFaceCut_subset_faceVertices f₁ .rising (hu_eq ▸ Finset.mem_insert_self _ _)
    have hu₂_f : u₂ ∈ cubeFaceVertices f₁ :=
      cubeFaceCut_subset_faceVertices f₁ .rising
        (hu_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    let w₁ := (φ.toEquiv ⟨u₁, hu₁_f⟩).1
    let w₂ := (φ.toEquiv ⟨u₂, hu₂_f⟩).1
    have hw_ne : w₁ ≠ w₂ := fun heq ↦
      hu_ne (congrArg Subtype.val (φ.toEquiv.injective (Subtype.ext heq)))
    have hmap_eq : φ.mapOnFace (cubeFaceCut f₁ .rising) = {w₁, w₂} := by
      have hs2 : φ.mapOnFace {u₂} = {w₂} := by
        change φ.mapOnFace (insert u₂ ∅) = insert w₂ ∅
        rw [φ.mapOnFace_insert hu₂_f ∅]
        have hem : φ.mapOnFace ∅ = ∅ := by ext z; simp [φ.mem_mapOnFace]
        rw [hem]
      rw [hu_eq, φ.mapOnFace_insert hu₁_f {u₂}, hs2]
    have hno_orig : ({w₁, w₂} : Finset CubeVertex) ∉ cubeOrigEdges := by
      rw [← φ.map_origEdge_iff ⟨u₁, hu₁_f⟩ ⟨u₂, hu₂_f⟩, ← hu_eq]
      exact cubeFaceCut_notMem_cubeOrigEdges_face f₁ .rising
    rcases cubeFace_pair_trichotomy f₂ w₁ (Finset.mem_coe.mp (φ.toEquiv ⟨u₁, hu₁_f⟩).2)
        w₂ (Finset.mem_coe.mp (φ.toEquiv ⟨u₂, hu₂_f⟩).2) hw_ne with
      horig | hr | hf
    · exact absurd horig hno_orig
    · exact Or.inl (hmap_eq.trans hr)
    · exact Or.inr (hmap_eq.trans hf)
  have hrising :
      φ.mapOnFace (cubeFaceCut f₁ .rising) =
        cubeFaceCut f₂ (cutOrientEquiv φ.invertOrient .rising) := by
    dsimp only [CubeFaceEdgeEquiv.invertOrient]
    split_ifs with hdec
    · exact hdec
    · exact hrising_or.resolve_right hdec
  cases o
  · exact hrising
  · have hsdiff : cubeFaceCut f₁ .falling = cubeFaceVertices f₁ \ cubeFaceCut f₁ .rising :=
      (cubeFaceVertices_sdiff_cubeFaceCut_eq f₁ .rising).symm
    rw [hsdiff, φ.mapOnFace_sdiff, hrising, cubeFaceVertices_sdiff_cubeFaceCut_eq]
    cases φ.invertOrient <;> rfl

private theorem mem_cubeFaceTriangles_iff (f : CubeFace) (o : CutOrientation)
    (B : Finset CubeVertex) :
    B ∈ cubeFaceTriangles f o ↔
      ∃ w ∈ cubeFaceVertices f \ cubeFaceCut f o, insert w (cubeFaceCut f o) = B := by
  have h : B ∈ cubeFaceTriangles f o ↔
      B ∈ (cubeFaceVertices f \ cubeFaceCut f o).image
        (fun w ↦ insert w (cubeFaceCut f o)) := Iff.rfl
  rw [h, Finset.mem_image]

/-- Every edge-preserving bijection `φ : CubeFaceEdgeEquiv f₁ f₂` sends the 2 boundary triangles
`cubeFaceTriangles f₁ o` onto `cubeFaceTriangles f₂ (cutOrientEquiv φ.invertOrient o)`. -/
theorem CubeFaceEdgeEquiv.mapOnFace_cubeFaceTriangles {f₁ f₂ : CubeFace}
    (φ : CubeFaceEdgeEquiv f₁ f₂) (o : CutOrientation) :
    (cubeFaceTriangles f₁ o).image φ.mapOnFace =
      cubeFaceTriangles f₂ (cutOrientEquiv φ.invertOrient o) := by
  ext T
  rw [Finset.mem_image, mem_cubeFaceTriangles_iff]
  simp only [mem_cubeFaceTriangles_iff]
  constructor
  · rintro ⟨B, ⟨w, hw_sdiff, rfl⟩, rfl⟩
    have hw₁ := (Finset.mem_sdiff.mp hw_sdiff).1
    rw [φ.mapOnFace_insert hw₁, φ.mapOnFace_cubeFaceCut]
    refine ⟨(φ.toEquiv ⟨w, hw₁⟩).1, Finset.mem_sdiff.mpr
      ⟨Finset.mem_coe.mp (φ.toEquiv ⟨w, hw₁⟩).2, fun hcut ↦ ?_⟩, rfl⟩
    rw [← φ.mapOnFace_cubeFaceCut] at hcut
    rcases (φ.mem_mapOnFace).mp hcut with ⟨u, hu₁, hu_cut, huw⟩
    have heq : u = w := congrArg Subtype.val (φ.toEquiv.injective (Subtype.ext huw))
    rw [heq] at hu_cut
    exact (Finset.mem_sdiff.mp hw_sdiff).2 hu_cut
  · rintro ⟨w', hw'_sdiff, rfl⟩
    have hw'₂ := (Finset.mem_sdiff.mp hw'_sdiff).1
    let pre := φ.toEquiv.symm ⟨w', hw'₂⟩
    have hpre_eq : (φ.toEquiv pre).1 = w' := congrArg Subtype.val (φ.toEquiv.apply_symm_apply _)
    have hpre_not : pre.1 ∉ cubeFaceCut f₁ o := fun hcut ↦ by
      apply (Finset.mem_sdiff.mp hw'_sdiff).2
      rw [← φ.mapOnFace_cubeFaceCut]
      exact (φ.mem_mapOnFace).mpr ⟨pre.1, Finset.mem_coe.mp pre.2, hcut, hpre_eq⟩
    refine ⟨insert pre.1 (cubeFaceCut f₁ o),
      ⟨pre.1, Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp pre.2, hpre_not⟩, rfl⟩, ?_⟩
    rw [φ.mapOnFace_insert (Finset.mem_coe.mp pre.2), hpre_eq, φ.mapOnFace_cubeFaceCut]

@[simp]
theorem CubeFaceEdgeEquiv.refl_invertOrient (f : CubeFace) :
    (CubeFaceEdgeEquiv.refl f).invertOrient = false := by
  dsimp only [CubeFaceEdgeEquiv.invertOrient]
  have hid : (CubeFaceEdgeEquiv.refl f).mapOnFace (cubeFaceCut f .rising) =
      cubeFaceCut f .rising := by
    ext v
    rw [(CubeFaceEdgeEquiv.refl f).mem_mapOnFace]
    dsimp only [CubeFaceEdgeEquiv.refl, Equiv.refl_apply]
    exact ⟨fun ⟨u, _, hu, heq⟩ ↦ heq ▸ hu,
      fun hv ↦ ⟨v, cubeFaceCut_subset_faceVertices f .rising hv, hv, rfl⟩⟩
  rw [hid]
  split_ifs with h
  · exact absurd h (cubeFaceCut_rising_ne_falling f)
  · rfl

@[simp]
theorem CubeFaceEdgeEquiv.symm_invertOrient {f₁ f₂ : CubeFace}
    (φ : CubeFaceEdgeEquiv f₁ f₂) : φ.symm.invertOrient = φ.invertOrient := by
  have hcut := φ.mapOnFace_cubeFaceCut .rising
  have hback : φ.symm.mapOnFace (cubeFaceCut f₂ (cutOrientEquiv φ.invertOrient .rising)) =
      cubeFaceCut f₁ .rising := by
    rw [← hcut, φ.symm_mapOnFace (cubeFaceCut_subset_faceVertices f₁ .rising)]
  have hsymm := φ.symm.mapOnFace_cubeFaceCut (cutOrientEquiv φ.invertOrient .rising)
  rw [hback] at hsymm
  cases hinv : φ.invertOrient <;> cases hsinv : φ.symm.invertOrient <;>
    simp only [hinv, hsinv, cutOrientEquiv_false, cutOrientEquiv_true,
      CutOrientation.flip_rising, CutOrientation.flip_falling] at hsymm
  · rfl
  · exact absurd hsymm (cubeFaceCut_rising_ne_falling f₁)
  · exact absurd hsymm (cubeFaceCut_rising_ne_falling f₁)
  · rfl

theorem CubeFaceEdgeEquiv.trans_invertOrient {f₁ f₂ f₃ : CubeFace}
    (φ : CubeFaceEdgeEquiv f₁ f₂) (ψ : CubeFaceEdgeEquiv f₂ f₃) :
    (φ.trans ψ).invertOrient = xor φ.invertOrient ψ.invertOrient := by
  have htr : (φ.trans ψ).mapOnFace (cubeFaceCut f₁ .rising) =
      cubeFaceCut f₃ (cutOrientEquiv (xor φ.invertOrient ψ.invertOrient) .rising) := by
    rw [φ.trans_mapOnFace ψ, φ.mapOnFace_cubeFaceCut, ψ.mapOnFace_cubeFaceCut,
      cutOrientEquiv_xor, Bool.xor_comm]
  rw [(φ.trans ψ).mapOnFace_cubeFaceCut .rising] at htr
  cases ha : (φ.trans ψ).invertOrient <;> cases hb : xor φ.invertOrient ψ.invertOrient <;>
    simp only [ha, hb, cutOrientEquiv_false, cutOrientEquiv_true,
      CutOrientation.flip_rising] at htr
  · rfl
  · exact absurd htr (cubeFaceCut_rising_ne_falling f₃)
  · exact absurd htr.symm (cubeFaceCut_rising_ne_falling f₃)
  · rfl

private def oppFaceVertexMap (f : CubeFace) (v : CubeVertex) : CubeVertex :=
  fun k ↦ if k = f.1 then !v k else v k

private theorem oppFaceVertexMap_mem :
    ∀ f : CubeFace, ∀ v ∈ cubeFaceVertices f,
      oppFaceVertexMap f v ∈ cubeFaceVertices (oppCubeFace f) := by decide

private theorem oppFaceVertexMap_invol :
    ∀ f : CubeFace, ∀ v : CubeVertex, oppFaceVertexMap f (oppFaceVertexMap f v) = v := by decide

private theorem oppFaceVertexMap_opp (f : CubeFace) :
    oppFaceVertexMap (oppCubeFace f) = oppFaceVertexMap f := rfl

private theorem oppFaceVertexMap_origEdge :
    ∀ f : CubeFace, ∀ u ∈ cubeFaceVertices f, ∀ v ∈ cubeFaceVertices f,
      ({u, v} : Finset CubeVertex) ∈ cubeOrigEdges ↔
        ({oppFaceVertexMap f u, oppFaceVertexMap f v} : Finset CubeVertex) ∈ cubeOrigEdges := by
  decide

/-- Canonical translation bijection between opposite unit-cube faces `f` and `oppCubeFace f`
(preserving face cut orientations, `invertOrient = false`). -/
def oppFaceEquiv (f : CubeFace) : CubeFaceEdgeEquiv f (oppCubeFace f) where
  toEquiv :=
    { toFun := fun v ↦ ⟨oppFaceVertexMap f v.1, oppFaceVertexMap_mem f v.1 v.2⟩
      invFun := fun w ↦
        ⟨oppFaceVertexMap (oppCubeFace f) w.1,
          by simpa [oppCubeFace_oppCubeFace] using oppFaceVertexMap_mem (oppCubeFace f) w.1 w.2⟩
      left_inv := fun v ↦ by
        apply Subtype.ext
        simpa only [oppFaceVertexMap_opp] using oppFaceVertexMap_invol f v.1
      right_inv := fun w ↦ by
        apply Subtype.ext
        simpa only [oppFaceVertexMap_opp] using oppFaceVertexMap_invol f w.1 }
  map_origEdge_iff u v := oppFaceVertexMap_origEdge f u.1 u.2 v.1 v.2

@[simp]
theorem oppFaceEquiv_invertOrient (f : CubeFace) : (oppFaceEquiv f).invertOrient = false := by
  have heq : (oppFaceEquiv f).mapOnFace (cubeFaceCut f .rising) =
      cubeFaceCut (oppCubeFace f) .rising := by
    revert f; decide
  have hc := (oppFaceEquiv f).mapOnFace_cubeFaceCut .rising
  rw [heq] at hc
  cases hinv : (oppFaceEquiv f).invertOrient
  · rfl
  · simp only [hinv, cutOrientEquiv_true, CutOrientation.flip_rising] at hc
    exact absurd hc (cubeFaceCut_rising_ne_falling (oppCubeFace f))

/-! ### 2. Generalized Face-Glued Hexahedral Complex (`HexGluing`, `HexMesh`) -/

/-- Gluing target specification across a cube face: neighboring cell `neighbor`, matched face
`face : CubeFace` on `neighbor`, and Boolean orientation-reversal flag `invertOrient`. -/
@[ext]
structure HexGluing (H : Type*) : Type _ where
  /-- Adjacent hexahedron across the glued face. -/
  neighbor : H
  /-- Face label on `neighbor` identified with the glued face. -/
  face : CubeFace
  /-- Whether cut orientations `.rising`/`.falling` swap across this gluing. -/
  invertOrient : Bool
  deriving DecidableEq, Repr

/-- Build a `HexGluing H` directly from an explicit `CubeFaceEdgeEquiv f₁ f₂`. -/
def HexGluing.ofFaceEquiv {H : Type*} {f₁ f₂ : CubeFace} (neighbor : H)
    (φ : CubeFaceEdgeEquiv f₁ f₂) : HexGluing H :=
  ⟨neighbor, f₂, φ.invertOrient⟩

@[simp]
theorem HexGluing.ofFaceEquiv_eq {H : Type*} {f₁ f₂ : CubeFace} (neighbor : H)
    (φ : CubeFaceEdgeEquiv f₁ f₂) :
    HexGluing.ofFaceEquiv neighbor φ = ⟨neighbor, f₂, φ.invertOrient⟩ := by rfl

/-- Unstructured face-glued hexahedral mesh carrier in which any face `f` of cell `h : H` may glue
to any face `glu.face` of a distinct neighboring cell `glu.neighbor` with optional orientation
reversal `glu.invertOrient`. -/
structure HexMesh (H : Type*) where
  /-- Optional glued neighbor and face-matching data across face `f : CubeFace`. -/
  adj : H → CubeFace → Option (HexGluing H)
  /-- Face gluing is symmetric with identical `invertOrient`. -/
  adj_symm : ∀ h : H, ∀ f : CubeFace, ∀ glu : HexGluing H,
    adj h f = some glu → adj glu.neighbor glu.face = some ⟨h, f, glu.invertOrient⟩
  /-- No face of a hexahedron is glued to a face of the same hexahedron. -/
  adj_irrefl : ∀ h : H, ∀ f : CubeFace, ∀ glu : HexGluing H,
    adj h f = some glu → glu.neighbor ≠ h

/-- Distinct `(cell, face)` pairs cannot glue to the same target `(neighbor, face)`. -/
theorem HexMesh.adj_target_inj {H : Type*} (M : HexMesh H) {x₁ x₂ : H} {f₁ f₂ : CubeFace}
    {g₁ g₂ : HexGluing H} (h1 : M.adj x₁ f₁ = some g₁) (h2 : M.adj x₂ f₂ = some g₂)
    (hn : g₁.neighbor = g₂.neighbor) (hf : g₁.face = g₂.face) :
    x₁ = x₂ ∧ f₁ = f₂ ∧ g₁.invertOrient = g₂.invertOrient := by
  have hs₁ := M.adj_symm x₁ f₁ g₁ h1
  have hs₂ := M.adj_symm x₂ f₂ g₂ h2
  rw [hn, hf] at hs₁
  have hgl := Option.some.inj (hs₁.symm.trans hs₂)
  rcases HexGluing.ext_iff.mp hgl with ⟨hx, hfc, hinv⟩
  exact ⟨hx, hfc, hinv⟩

/-- Total face-cut assignments `cfg : H → CubeCutConfig` are conforming on `M` if every glued
face pair agrees up to `cutOrientEquiv glu.invertOrient`. -/
def HexMesh.IsConforming {H : Type*} (M : HexMesh H) (cfg : H → CubeCutConfig) : Prop :=
  ∀ h : H, ∀ f : CubeFace, ∀ glu : HexGluing H,
    M.adj h f = some glu → cfg h f = cutOrientEquiv glu.invertOrient (cfg glu.neighbor glu.face)

@[simp]
theorem HexMesh.isConforming_iff {H : Type*} (M : HexMesh H) (cfg : H → CubeCutConfig) :
    M.IsConforming cfg ↔
      ∀ h : H, ∀ f : CubeFace, ∀ glu : HexGluing H,
        M.adj h f = some glu →
          cfg h f = cutOrientEquiv glu.invertOrient (cfg glu.neighbor glu.face) := by rfl

/-- Partial face-cut assignments `p : H → PartialCubeCutConfig` are conforming on `M` if every
predetermined face cut agrees across glued faces up to `cutOrientEquiv glu.invertOrient`. -/
def HexMesh.IsPartialConforming {H : Type*} (M : HexMesh H)
    (p : H → PartialCubeCutConfig) : Prop :=
  ∀ h : H, ∀ f : CubeFace, ∀ glu : HexGluing H, M.adj h f = some glu →
    ∀ o : CutOrientation, p h f = some o →
      p glu.neighbor glu.face = some (cutOrientEquiv glu.invertOrient o)

@[simp]
theorem HexMesh.isPartialConforming_iff {H : Type*} (M : HexMesh H)
    (p : H → PartialCubeCutConfig) :
    M.IsPartialConforming p ↔
      ∀ h : H, ∀ f : CubeFace, ∀ glu : HexGluing H, M.adj h f = some glu →
        ∀ o : CutOrientation, p h f = some o →
          p glu.neighbor glu.face = some (cutOrientEquiv glu.invertOrient o) := by rfl

/-- Under `HexMesh.IsPartialConforming`, glued faces carry matching `Option` values up to
`cutOrientEquiv glu.invertOrient`. -/
theorem HexMesh.partial_eq_of_isPartialConforming {H : Type*} {M : HexMesh H}
    {p : H → PartialCubeCutConfig} (hp : M.IsPartialConforming p) {h : H} {f : CubeFace}
    {glu : HexGluing H} (hadj : M.adj h f = some glu) :
    p h f = (p glu.neighbor glu.face).map (cutOrientEquiv glu.invertOrient) := by
  cases h1 : p h f with
  | some o =>
    rw [hp h f glu hadj o h1]
    simp
  | none =>
    cases h2 : p glu.neighbor glu.face with
    | none => rfl
    | some o' =>
      have hback := hp glu.neighbor glu.face ⟨h, f, glu.invertOrient⟩ (M.adj_symm h f glu hadj)
        o' h2
      dsimp only at hback
      rw [h1] at hback
      cases hback

/-- Under `HexMesh.IsConforming`, any `CubeFaceEdgeEquiv f glu.face` realizing the gluing
identifies both the diagonal face cuts and the two exterior face triangles across the glued
interface. -/
theorem HexMesh.shared_face_match_of_isConforming {H : Type*} {M : HexMesh H}
    {cfg : H → CubeCutConfig} (hconf : M.IsConforming cfg) {h : H} {f : CubeFace}
    {glu : HexGluing H} (hadj : M.adj h f = some glu) (φ : CubeFaceEdgeEquiv f glu.face)
    (hinv : φ.invertOrient = glu.invertOrient) :
    φ.mapOnFace (cubeFaceCut f (cfg h f)) = cubeFaceCut glu.face (cfg glu.neighbor glu.face) ∧
      (cubeFaceTriangles f (cfg h f)).image φ.mapOnFace =
        cubeFaceTriangles glu.face (cfg glu.neighbor glu.face) := by
  have heq : cutOrientEquiv φ.invertOrient (cfg h f) = cfg glu.neighbor glu.face := by
    rw [hinv, hconf h f glu hadj, cutOrientEquiv_invol]
  exact ⟨(φ.mapOnFace_cubeFaceCut (cfg h f)).trans (congrArg (cubeFaceCut glu.face) heq),
    (φ.mapOnFace_cubeFaceTriangles (cfg h f)).trans (congrArg (cubeFaceTriangles glu.face) heq)⟩

/-- Two-dimensional tangential coordinates `(v (i + 1), v (i + 2))` on cube faces perpendicular to
axis `i`. -/
def faceTangentialCoords (i : Fin 3) (v : CubeVertex) : Bool × Bool := (v (i + 1), v (i + 2))

@[simp]
theorem faceTangentialCoords_apply (i : Fin 3) (v : CubeVertex) :
    faceTangentialCoords i v = (v (i + 1), v (i + 2)) := by rfl

/-- Opposite cube faces `(i, true)` and `(i, false)` induce identical 2D tangential diagonal cuts
if and only if their `CutOrientation`s coincide. -/
theorem faceTangentialCoords_cubeFaceCut_eq_iff (i : Fin 3) (o₁ o₂ : CutOrientation) :
    (cubeFaceCut (i, true) o₁).image (faceTangentialCoords i) =
      (cubeFaceCut (i, false) o₂).image (faceTangentialCoords i) ↔ o₁ = o₂ := by
  revert i o₁ o₂; decide

/-- Canonical `HexMesh` structure on any finite family `cells : Finset GridCell` of integer-grid
translated unit cubes in $\mathbb{R}^3$. -/
def gridHexMesh (cells : Finset GridCell) : HexMesh ↥cells where
  adj g f :=
    if hmem : adjGridCell g.1 f ∈ cells then
      some ⟨⟨adjGridCell g.1 f, hmem⟩, oppCubeFace f, false⟩
    else none
  adj_symm := by
    rintro ⟨g₁, hg₁⟩ f ⟨⟨g₂, hg₂⟩, f', inv⟩ hadj
    dsimp only at hadj ⊢
    split_ifs at hadj with hmem
    · cases hadj
      have hback := adjGridCell_oppCubeFace g₁ f
      split_ifs with hmem'
      · exact congrArg some (HexGluing.ext (Subtype.ext hback) (oppCubeFace_oppCubeFace f) rfl)
      · exact absurd (hback.symm ▸ hg₁) hmem'
  adj_irrefl := by
    rintro ⟨g, hg⟩ ⟨i, b⟩ ⟨⟨g', hg'⟩, f', inv⟩ hadj
    dsimp only at hadj ⊢
    split_ifs at hadj with hmem
    · intro hsub
      have hgv : g' = g := congrArg Subtype.val hsub
      subst hgv
      have heq := congr_fun (congrArg (fun x : HexGluing ↥cells ↦ x.neighbor.1)
        (Option.some.inj hadj)) i
      simp only [adjGridCell_apply, ↓reduceIte] at heq
      cases b <;> simp at heq

@[simp]
theorem gridHexMesh_adj_eq_some_iff {cells : Finset GridCell} {g₁ : ↥cells} {f : CubeFace}
    {glu : HexGluing ↥cells} :
    (gridHexMesh cells).adj g₁ f = some glu ↔
      glu.neighbor.1 = adjGridCell g₁.1 f ∧
        glu.face = oppCubeFace f ∧ glu.invertOrient = false := by
  dsimp only [gridHexMesh]
  split_ifs with hmem
  · constructor
    · intro h
      cases h
      exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨hn, hf, hinv⟩
      exact congrArg some (HexGluing.ext (Subtype.ext hn.symm) hf.symm hinv.symm)
  · constructor
    · intro h
      cases h
    · rintro ⟨hn, _⟩
      exact absurd (hn ▸ glu.neighbor.2) hmem

/-- Face conformity on `gridHexMesh cells` coincides with Euclidean `IsGridConforming cells cfg`. -/
theorem gridHexMesh_isConforming_iff (cells : Finset GridCell) (cfg : GridCell → CubeCutConfig) :
    (gridHexMesh cells).IsConforming (fun g : ↥cells ↦ cfg g.1) ↔
      IsGridConforming cells cfg := by
  rw [HexMesh.isConforming_iff, isGridConforming_iff]
  constructor
  · intro hconf g₁ hg₁ g₂ hg₂ i hg₂_eq
    have hadj : (gridHexMesh cells).adj ⟨g₁, hg₁⟩ (i, true) =
        some ⟨⟨g₂, hg₂⟩, (i, false), false⟩ := by
      rw [gridHexMesh_adj_eq_some_iff]
      refine ⟨?_, rfl, rfl⟩
      ext k
      simp [hg₂_eq, adjGridCell_apply, Function.update_apply]
    simpa [cutOrientEquiv_false] using hconf ⟨g₁, hg₁⟩ (i, true) _ hadj
  · intro hgrid ⟨g₁, hg₁⟩ ⟨i, b⟩ ⟨⟨g₂, hg₂⟩, f', inv⟩ hadj
    rw [gridHexMesh_adj_eq_some_iff] at hadj
    rcases hadj with ⟨hadj_g, rfl, rfl⟩
    dsimp only at hadj_g ⊢
    rw [cutOrientEquiv_false]
    cases b
    · have hg₁_eq : g₁ = Function.update g₂ i (g₂ i + 1) := by
        ext k; have hk := congr_fun hadj_g k
        by_cases hki : k = i
        · subst hki
          simp only [adjGridCell_apply, ↓reduceIte, Bool.false_eq_true,
            Function.update_self] at hk ⊢
          linarith
        · simp only [adjGridCell_apply, hki, ↓reduceIte, Function.update_of_ne hki] at hk ⊢
          exact hk.symm
      exact (hgrid g₂ hg₂ g₁ hg₁ i hg₁_eq).symm
    · have hg₂_eq : g₂ = Function.update g₁ i (g₁ i + 1) := by
        ext k; have hk := congr_fun hadj_g k
        by_cases hki : k = i
        · subst hki; simp only [adjGridCell_apply, ↓reduceIte, Function.update_self] at hk ⊢
          exact hk
        · simp only [adjGridCell_apply, hki, ↓reduceIte, Function.update_of_ne hki] at hk ⊢
          exact hk
      exact hgrid g₁ hg₁ g₂ hg₂ i hg₂_eq

/-- Single-cube mesh on `Unit` with all 6 faces on the exterior boundary. -/
def singleCubeHexMesh : HexMesh Unit where
  adj _ _ := none
  adj_symm _ _ _ h := by cases h
  adj_irrefl _ _ _ h := by cases h

/-! ### 3. Mutable Mesh State (`HexMeshState`), Conformity Invariant, and Cut Propagation -/

/-- Mutable triangulation state of an unstructured hexahedral mesh `M`. -/
structure HexMeshState {H : Type*} (M : HexMesh H) where
  /-- Subset of hexahedral cells that have already been triangulated and marked. -/
  marked : Finset H
  /-- Current partial (or total on marked cells) face-cut constraints on each cell. -/
  predetermined : H → PartialCubeCutConfig
  /-- Total face-cut configuration assigned to marked cells. -/
  chosenConfig : H → CubeCutConfig
  /-- Subdivision method (`fiveTets`, `sixTetsPrism`, or `twelveTetsSteiner`) on marked cells. -/
  method : H → HexTetMethod

/-- Well-formedness invariant for `HexMeshState M`: marked cells have total predetermined cuts
matching `chosenConfig`, valid subdivision methods, and mesh-wide partial face conformity. -/
structure HexMeshState.WellFormed {H : Type*} {M : HexMesh H} (s : HexMeshState M) : Prop where
  /-- Every marked cell has all 6 faces predetermined equal to `s.chosenConfig`. -/
  marked_total : ∀ h ∈ s.marked, ∀ f : CubeFace, s.predetermined h f = some (s.chosenConfig h f)
  /-- Every marked 5-tetrahedron cell satisfies `HasUniformCutParity` (`false` or `true`). -/
  marked_five : ∀ h ∈ s.marked, s.method h = .fiveTets →
    HasUniformCutParity (s.chosenConfig h) false ∨ HasUniformCutParity (s.chosenConfig h) true
  /-- Every marked 6-tetrahedron prism cell satisfies `IsPrismDecomposable`. -/
  marked_prism : ∀ h ∈ s.marked, s.method h = .sixTetsPrism → IsPrismDecomposable (s.chosenConfig h)
  /-- Predetermined face cuts agree across every glued interior face of `M`. -/
  partial_conforming : M.IsPartialConforming s.predetermined

/-- Predicate recording that `s.predetermined` preserves every user-specified cut in `p₀`. -/
def HexMeshState.ExtendsInitial {H : Type*} {M : HexMesh H}
    (p₀ : H → PartialCubeCutConfig) (s : HexMeshState M) : Prop :=
  ∀ h : H, ∀ f : CubeFace, ∀ o : CutOrientation, p₀ h f = some o → s.predetermined h f = some o

@[simp]
theorem HexMeshState.extendsInitial_iff {H : Type*} {M : HexMesh H}
    (p₀ : H → PartialCubeCutConfig) (s : HexMeshState M) :
    s.ExtendsInitial p₀ ↔
      ∀ h : H, ∀ f : CubeFace, ∀ o : CutOrientation,
        p₀ h f = some o → s.predetermined h f = some o := by rfl

/-- Initial `HexMeshState` with no marked cells and initial partial constraints `p₀`. -/
def initHexMeshState {H : Type*} (M : HexMesh H)
    (p₀ : H → PartialCubeCutConfig) : HexMeshState M where
  marked := ∅
  predetermined := p₀
  chosenConfig := fun h ↦ completeSameOpp (p₀ h)
  method := fun _ ↦ .sixTetsPrism

@[simp] theorem initHexMeshState_marked {H : Type*} (M : HexMesh H)
    (p₀ : H → PartialCubeCutConfig) : (initHexMeshState M p₀).marked = ∅ := by rfl

@[simp] theorem initHexMeshState_predetermined {H : Type*} (M : HexMesh H)
    (p₀ : H → PartialCubeCutConfig) : (initHexMeshState M p₀).predetermined = p₀ := by rfl

/-- `initHexMeshState M p₀` is well-formed whenever `p₀` is face-conforming on `M`. -/
theorem wellFormed_initHexMeshState {H : Type*} {M : HexMesh H} {p₀ : H → PartialCubeCutConfig}
    (hp₀ : M.IsPartialConforming p₀) : (initHexMeshState M p₀).WellFormed where
  marked_total := by simp
  marked_five := by simp
  marked_prism := by simp
  partial_conforming := hp₀

/-- `initHexMeshState M p₀` extends `p₀`. -/
theorem extendsInitial_initHexMeshState {H : Type*} (M : HexMesh H)
    (p₀ : H → PartialCubeCutConfig) : (initHexMeshState M p₀).ExtendsInitial p₀ :=
  fun _ _ _ h ↦ h

/-- Canonical per-element geometric decomposition `HexElementResult (s.chosenConfig h)` extracted
from any marked cell `h ∈ s.marked` of a `WellFormed` mesh state `s`. -/
noncomputable def HexMeshState.elementResult {H : Type*} {M : HexMesh H}
    (s : HexMeshState M) (hs : s.WellFormed) (h : H) (hh : h ∈ s.marked) :
    HexElementResult (s.chosenConfig h) :=
  match hm : s.method h with
  | .fiveTets =>
    if hf : HasUniformCutParity (s.chosenConfig h) false then
      .five (canonicalFiveTetDecomposition hf)
    else .five (canonicalFiveTetDecomposition ((hs.marked_five h hh hm).resolve_left hf))
  | .sixTetsPrism => .prism (canonicalCubePrismDecomposition (hs.marked_prism h hh hm))
  | .twelveTetsSteiner => .steiner (canonicalSteinerDecomposition (s.chosenConfig h))

@[simp]
theorem HexMeshState.elementResult_method {H : Type*} {M : HexMesh H}
    (s : HexMeshState M) (hs : s.WellFormed) (h : H) (hh : h ∈ s.marked) :
    (s.elementResult hs h hh).method = s.method h := by
  dsimp only [HexMeshState.elementResult]; split <;> [split_ifs <;> simp_all; simp_all; simp_all]

/-- Every marked cell in a `WellFormed` state is decomposed into 5, 6, or 12 tetrahedra. -/
theorem HexMeshState.elementResult_tetCount_mem {H : Type*} {M : HexMesh H}
    (s : HexMeshState M) (hs : s.WellFormed) (h : H) (hh : h ∈ s.marked) :
    (s.elementResult hs h hh).method.tetCount ∈ ({5, 6, 12} : Set ℕ) := by
  rw [s.elementResult_method hs h hh]; cases s.method h <;> simp

/-- Once every cell of `M` is marked in a `WellFormed` state `s`, `s.chosenConfig` is globally
face-conforming on `M`. -/
theorem HexMeshState.isConforming_of_all_marked {H : Type*} {M : HexMesh H}
    {s : HexMeshState M} (hs : s.WellFormed) (hall : ∀ h : H, h ∈ s.marked) :
    M.IsConforming s.chosenConfig := by
  rw [HexMesh.isConforming_iff]
  intro h f glu hadj
  have h1 := hs.marked_total h (hall h) f
  have h2 := hs.marked_total glu.neighbor (hall glu.neighbor) glu.face
  have heq := hs.partial_conforming h f glu hadj (s.chosenConfig h f) h1
  rw [h2, Option.some.injEq] at heq
  simpa [cutOrientEquiv_invol] using congrArg (cutOrientEquiv glu.invertOrient) heq.symm

/-- Propagate a newly chosen total cut configuration `c` on cell `h` to `h` and all adjacent
glued faces across `M`. -/
@[expose] def propagateCuts {H : Type*} [DecidableEq H] (M : HexMesh H)
    (pred : H → PartialCubeCutConfig) (h : H) (c : CubeCutConfig) : H → PartialCubeCutConfig :=
  fun x f ↦
    if x = h then some (c f)
    else match M.adj x f with
      | some glu =>
        if glu.neighbor = h then some (cutOrientEquiv glu.invertOrient (c glu.face)) else pred x f
      | none => pred x f

@[simp]
theorem propagateCuts_apply {H : Type*} [DecidableEq H] (M : HexMesh H)
    (pred : H → PartialCubeCutConfig) (h : H) (c : CubeCutConfig) (x : H) (f : CubeFace) :
    propagateCuts M pred h c x f =
      if x = h then some (c f)
      else match M.adj x f with
        | some glu =>
          if glu.neighbor = h then some (cutOrientEquiv glu.invertOrient (c glu.face)) else pred x f
        | none => pred x f := by rfl

/-- `propagateCuts` preserves partial face conformity across `M`. -/
theorem isPartialConforming_propagateCuts {H : Type*} [DecidableEq H] {M : HexMesh H}
    {pred : H → PartialCubeCutConfig} (hconf : M.IsPartialConforming pred) (h : H)
    (c : CubeCutConfig) : M.IsPartialConforming (propagateCuts M pred h c) := by
  rw [HexMesh.isPartialConforming_iff]
  intro x₁ f₁ glu hadj o hx₁
  have hadj' := M.adj_symm x₁ f₁ glu hadj
  simp only [propagateCuts_apply] at hx₁ ⊢
  by_cases h1 : x₁ = h
  · subst h1
    have h2 : glu.neighbor ≠ x₁ := M.adj_irrefl x₁ f₁ glu hadj
    simp only [↓reduceIte, Option.some.injEq] at hx₁
    simp [h2, hadj', hx₁]
  · by_cases h2 : glu.neighbor = h
    · subst h2
      simp only [h1, ↓reduceIte, hadj, Option.some.injEq] at hx₁ ⊢
      rw [← hx₁, cutOrientEquiv_invol]
    · simp only [h1, ↓reduceIte, hadj, h2] at hx₁
      simp only [h2, ↓reduceIte, hadj', h1]
      exact hconf x₁ f₁ glu hadj o hx₁

/-- When `c` extends `pred h`, `propagateCuts` preserves all existing predetermined face cuts. -/
theorem propagateCuts_mono {H : Type*} [DecidableEq H] {M : HexMesh H}
    {pred : H → PartialCubeCutConfig} (hconf : M.IsPartialConforming pred) {h : H}
    {c : CubeCutConfig} (hext : (pred h).ExtendsTo c) {x : H} {f : CubeFace}
    {o : CutOrientation} (hx : pred x f = some o) :
    propagateCuts M pred h c x f = some o := by
  simp only [propagateCuts_apply]
  split_ifs with hxh
  · subst hxh; exact congrArg some (hext f o hx)
  · cases hadj : M.adj x f with
    | none => exact hx
    | some glu =>
      dsimp only
      split_ifs with hgn
      · subst hgn
        rw [hext glu.face (cutOrientEquiv glu.invertOrient o) (hconf x f glu hadj o hx),
          cutOrientEquiv_invol]
      · exact hx

/-- Update mesh-wide partial face cuts when flipping both opposite faces along axis `i` of a
marked neighbor `h'`. -/
@[expose] def flipNeighborPred {H : Type*} [DecidableEq H] (M : HexMesh H)
    (pred : H → PartialCubeCutConfig) (h' : H) (i : Fin 3) : H → PartialCubeCutConfig :=
  fun x g ↦
    if x = h' then if g.1 = i then (pred x g).map CutOrientation.flip else pred x g
    else match M.adj x g with
      | some glu =>
        if glu.neighbor = h' ∧ glu.face.1 = i then (pred x g).map CutOrientation.flip
        else pred x g
      | none => pred x g

@[simp]
theorem flipNeighborPred_apply {H : Type*} [DecidableEq H] (M : HexMesh H)
    (pred : H → PartialCubeCutConfig) (h' : H) (i : Fin 3) (x : H) (g : CubeFace) :
    flipNeighborPred M pred h' i x g =
      if x = h' then if g.1 = i then (pred x g).map CutOrientation.flip else pred x g
      else match M.adj x g with
        | some glu =>
          if glu.neighbor = h' ∧ glu.face.1 = i then (pred x g).map CutOrientation.flip
          else pred x g
        | none => pred x g := by rfl

/-- `flipNeighborPred` preserves `M.IsPartialConforming`. -/
theorem isPartialConforming_flipNeighborPred {H : Type*} [DecidableEq H] {M : HexMesh H}
    {pred : H → PartialCubeCutConfig} (hconf : M.IsPartialConforming pred) (h' : H) (i : Fin 3) :
    M.IsPartialConforming (flipNeighborPred M pred h' i) := by
  intro x₁ g glu hadj o hx₁
  have hadj' := M.adj_symm x₁ g glu hadj
  have heq := HexMesh.partial_eq_of_isPartialConforming hconf hadj
  simp only [flipNeighborPred_apply] at hx₁ ⊢
  by_cases h1 : x₁ = h'
  · subst h1
    have h2 : glu.neighbor ≠ x₁ := M.adj_irrefl x₁ g glu hadj
    simp only [↓reduceIte] at hx₁
    simp only [h2, ↓reduceIte, hadj', true_and]
    by_cases hgi : g.1 = i
    · simp only [hgi, ↓reduceIte, heq] at hx₁ ⊢
      cases hp : pred glu.neighbor glu.face with
      | none => simp [hp] at hx₁
      | some u =>
        simp only [hp, Option.map_some, Option.some.injEq] at hx₁ ⊢
        rw [← hx₁, cutOrientEquiv_flip, cutOrientEquiv_invol]
    · simp only [hgi, ↓reduceIte, heq] at hx₁ ⊢
      cases hp : pred glu.neighbor glu.face with
      | none => simp [hp] at hx₁
      | some u =>
        simp only [hp, Option.map_some, Option.some.injEq] at hx₁ ⊢
        rw [← hx₁, cutOrientEquiv_invol]
  · by_cases h2 : glu.neighbor = h'
    · subst h2
      simp only [h1, ↓reduceIte, hadj, true_and] at hx₁ ⊢
      by_cases hfi : glu.face.1 = i
      · simp only [hfi, ↓reduceIte, heq] at hx₁ ⊢
        cases hp : pred glu.neighbor glu.face with
        | none => simp [hp] at hx₁
        | some u =>
          simp only [hp, Option.map_some, Option.some.injEq] at hx₁ ⊢
          rw [← hx₁, cutOrientEquiv_flip, cutOrientEquiv_invol]
      · simp only [hfi, ↓reduceIte, heq] at hx₁ ⊢
        cases hp : pred glu.neighbor glu.face with
        | none => simp [hp] at hx₁
        | some u =>
          simp only [hp, Option.map_some, Option.some.injEq] at hx₁ ⊢
          rw [← hx₁, cutOrientEquiv_invol]
    · simp only [h1, ↓reduceIte, hadj, h2, false_and] at hx₁
      simp only [h2, ↓reduceIte, hadj', h1, false_and]
      exact hconf x₁ g glu hadj o hx₁

end Papers.arxiv_2208_07128
