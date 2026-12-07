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
public import Papers.arxiv_2208_07128.Defs

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Twelve-Tetrahedron Interior Steiner Decomposition of the Unit Cube

This module formalizes the 12-tetrahedron interior Steiner-point decomposition of Section 3.3.2
of Timalsina and Knepley, *Tetrahedralization of a Hexahedral Mesh* (`arXiv:2208.07128v1`), under
standard Lean axioms:

1. **Cone Construction (`canonicalSteinerTets`)**:
   - For any exterior face-cut configuration `c : CubeCutConfig`, each of the 12 exterior boundary
     triangles `B ∈ cubeBoundaryTriangles c` is coned with the interior Steiner vertex `none`
     representing $P = (1/2, 1/2, 1/2)$ (`coneOverBoundaryTri B`), yielding a 12-tetrahedron
     collection `canonicalSteinerTets c`.
   - Every tetrahedron in `canonicalSteinerTets c` has 4 vertices, uses only edges in
     `steinerAllowedEdges c`, and covers all 12 boundary triangles.
2. **Uniform Barycentric Coordinate Simplicial Complex Proof**:
   - On each face `f = (i, b)`, a boundary triangle `B ∈ cubeFaceTriangles f (c f)` has a unique
     right-angle corner `u₀ ∈ cubeFaceVertices f \ cubeFaceCut f (c f)` and adjacent cut vertices
     `u₁, u₂` obtained by flipping coordinates `i + 1` and `i + 2`.
   - The explicit barycentric coordinates `steinerBary` give a uniform proof of affine
     independence, proper face-intersection compatibility, and geometric coverage of `unitCubeSet`
     across all 64 exterior face-cut configurations `c : CubeCutConfig`.
3. **Canonical Constructor**:
   - `canonicalSteinerDecomposition c : CubeSteinerDecomposition c` and
     `nonempty_cubeSteinerDecomposition c : Nonempty (CubeSteinerDecomposition c)`.

## Source correspondence
- Section 3.3.2 and Figure 12.
-/

public section

namespace Papers.arxiv_2208_07128

open Finset Set

/-! ### 1. 12-Tetrahedron Cone Construction (`canonicalSteinerTets`) -/

/-- Cone with apex `none` (the interior Steiner point $P = (1/2, 1/2, 1/2)$) over a boundary
triangle `B` of the unit cube. -/
def coneOverBoundaryTri (B : Finset CubeVertex) : Finset SteinerVertex :=
  insert none (B.image Option.some)

theorem coneOverBoundaryTri_def (B : Finset CubeVertex) :
    coneOverBoundaryTri B = insert none (B.image Option.some) := by
  simp [coneOverBoundaryTri]

@[simp]
theorem none_mem_coneOverBoundaryTri (B : Finset CubeVertex) :
    none ∈ coneOverBoundaryTri B :=
  Finset.mem_insert_self none _

@[simp]
theorem some_mem_coneOverBoundaryTri {B : Finset CubeVertex} {v : CubeVertex} :
    some v ∈ coneOverBoundaryTri B ↔ v ∈ B := by
  simp [coneOverBoundaryTri]

theorem mem_coneOverBoundaryTri {B : Finset CubeVertex} {v : SteinerVertex} :
    v ∈ coneOverBoundaryTri B ↔ v = none ∨ ∃ u ∈ B, some u = v := by
  simp [coneOverBoundaryTri, eq_comm]

theorem image_some_subset_coneOverBoundaryTri (B : Finset CubeVertex) :
    B.image Option.some ⊆ coneOverBoundaryTri B :=
  Finset.subset_insert _ _

theorem coneOverBoundaryTri_injective : Function.Injective coneOverBoundaryTri := by
  intro B₁ B₂ h
  ext v
  have hv := congrArg (fun S ↦ some v ∈ S) h
  rw [some_mem_coneOverBoundaryTri, some_mem_coneOverBoundaryTri] at hv
  exact iff_of_eq hv

theorem card_coneOverBoundaryTri {B : Finset CubeVertex} (hB : B.card = 3) :
    (coneOverBoundaryTri B).card = 4 := by
  have hnot : none ∉ B.image Option.some := by simp
  rw [coneOverBoundaryTri, Finset.card_insert_of_notMem hnot,
    Finset.card_image_of_injective _ (Option.some_injective CubeVertex), hB]

/-- The 12 tetrahedra obtained by coning the interior Steiner point `none` over each of the 12
exterior boundary triangles of the unit cube under face-cut configuration `c`. -/
def canonicalSteinerTets (c : CubeCutConfig) : Finset (Finset SteinerVertex) :=
  (cubeBoundaryTriangles c).image coneOverBoundaryTri

theorem canonicalSteinerTets_def (c : CubeCutConfig) :
    canonicalSteinerTets c = (cubeBoundaryTriangles c).image coneOverBoundaryTri := by
  simp [canonicalSteinerTets]

@[simp]
theorem mem_canonicalSteinerTets {c : CubeCutConfig} {T : Finset SteinerVertex} :
    T ∈ canonicalSteinerTets c ↔ ∃ B ∈ cubeBoundaryTriangles c, coneOverBoundaryTri B = T := by
  simp [canonicalSteinerTets]

@[simp]
theorem card_canonicalSteinerTets (c : CubeCutConfig) :
    (canonicalSteinerTets c).card = 12 := by
  rw [canonicalSteinerTets, Finset.card_image_of_injective _ coneOverBoundaryTri_injective,
    card_cubeBoundaryTriangles]

private theorem mem_cubeBoundaryTriangles_iff (c : CubeCutConfig) (B : Finset CubeVertex) :
    B ∈ cubeBoundaryTriangles c ↔ ∃ f : CubeFace, B ∈ cubeFaceTriangles f (c f) := by
  have h : B ∈ cubeBoundaryTriangles c ↔
      B ∈ Finset.univ.biUnion (fun f : CubeFace ↦ cubeFaceTriangles f (c f)) := Iff.rfl
  rw [h, Finset.mem_biUnion]; simp

private theorem mem_cubeFaceTriangles_iff (f : CubeFace) (o : CutOrientation)
    (B : Finset CubeVertex) :
    B ∈ cubeFaceTriangles f o ↔
      ∃ u₀ ∈ cubeFaceVertices f \ cubeFaceCut f o, insert u₀ (cubeFaceCut f o) = B := by
  have h : B ∈ cubeFaceTriangles f o ↔
      B ∈ (cubeFaceVertices f \ cubeFaceCut f o).image
        (fun w ↦ insert w (cubeFaceCut f o)) := Iff.rfl
  rw [h, Finset.mem_image]

private theorem card_cubeFaceTriangle {f : CubeFace} {o : CutOrientation}
    {B : Finset CubeVertex} (hB : B ∈ cubeFaceTriangles f o) : B.card = 3 := by
  rcases (mem_cubeFaceTriangles_iff f o B).mp hB with ⟨u₀, hu₀, rfl⟩
  rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hu₀).2, card_cubeFaceCut]

theorem card_eq_four_of_mem_canonicalSteinerTets {c : CubeCutConfig} {T : Finset SteinerVertex}
    (hT : T ∈ canonicalSteinerTets c) : T.card = 4 := by
  rcases mem_canonicalSteinerTets.mp hT with ⟨B, hB, rfl⟩
  rcases (mem_cubeBoundaryTriangles_iff c B).mp hB with ⟨f, hf⟩
  exact card_coneOverBoundaryTri (card_cubeFaceTriangle hf)

private def flipCubeCoord (j : Fin 3) (v : CubeVertex) : CubeVertex :=
  fun k ↦ if k = j then !v k else v k

private theorem flipCubeCoord_self (j : Fin 3) (v : CubeVertex) :
    flipCubeCoord j v j = !v j := by simp [flipCubeCoord]

private theorem flipCubeCoord_ne {j k : Fin 3} (hjk : k ≠ j) (v : CubeVertex) :
    flipCubeCoord j v k = v k := by simp [flipCubeCoord, hjk]

private theorem cubeHammingDist_flipCubeCoord (j : Fin 3) (u : CubeVertex) :
    cubeHammingDist u (flipCubeCoord j u) = 1 := by
  have hfilter : Finset.univ.filter (fun k : Fin 3 ↦ u k ≠ flipCubeCoord j u k) = {j} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hkj : k = j <;> simp [flipCubeCoord, hkj]
  have hdef : cubeHammingDist u (flipCubeCoord j u) =
      (Finset.univ.filter (fun k : Fin 3 ↦ u k ≠ flipCubeCoord j u k)).card := rfl
  rw [hdef, hfilter, Finset.card_singleton]

private theorem pair_flipCubeCoord_mem_cubeOrigEdges (j : Fin 3) (u : CubeVertex) :
    ({u, flipCubeCoord j u} : Finset CubeVertex) ∈ cubeOrigEdges := by
  have hdef : ({u, flipCubeCoord j u} : Finset CubeVertex) ∈ cubeOrigEdges ↔
      ({u, flipCubeCoord j u} : Finset CubeVertex) ∈
        Finset.univ.biUnion fun u' : CubeVertex ↦
          (Finset.univ.filter (fun v : CubeVertex ↦ cubeHammingDist u' v = 1)).image
            (fun v ↦ {u', v}) := Iff.rfl
  rw [hdef, Finset.mem_biUnion]
  refine ⟨u, Finset.mem_univ u, Finset.mem_image.mpr ⟨flipCubeCoord j u, ?_, rfl⟩⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, cubeHammingDist_flipCubeCoord j u⟩

private theorem cubeFaceCut_eq_pair_aux :
    ∀ (f : CubeFace) (o : CutOrientation) (u₀ : CubeVertex),
      u₀ ∈ cubeFaceVertices f \ cubeFaceCut f o →
      cubeFaceCut f o = {flipCubeCoord (f.1 + 1) u₀, flipCubeCoord (f.1 + 2) u₀} := by
  decide

private theorem cubeFaceTriangle_edges {f : CubeFace} {o : CutOrientation}
    {B : Finset CubeVertex} (hB : B ∈ cubeFaceTriangles f o)
    {e₀ : Finset CubeVertex} (he₀ : e₀ ⊆ B) (hcard : e₀.card = 2) :
    e₀ ∈ cubeOrigEdges ∨ e₀ = cubeFaceCut f o := by
  rcases (mem_cubeFaceTriangles_iff f o B).mp hB with ⟨u₀, hu₀, rfl⟩
  rw [cubeFaceCut_eq_pair_aux f o u₀ hu₀] at he₀ ⊢
  by_cases hu : u₀ ∈ e₀
  · have herase : (e₀.erase u₀).card = 1 := by rw [Finset.card_erase_of_mem hu, hcard]
    rcases Finset.card_eq_one.mp herase with ⟨w, hw⟩
    have hw_mem : w ∈ e₀.erase u₀ := hw ▸ Finset.mem_singleton_self w
    have hw_ne : w ≠ u₀ := Finset.ne_of_mem_erase hw_mem
    have hw_in := he₀ (Finset.erase_subset u₀ e₀ hw_mem)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
    rw [show e₀ = {u₀, w} by rw [← Finset.insert_erase hu, hw]]
    rcases hw_in with rfl | rfl | rfl
    · exact False.elim (hw_ne rfl)
    · exact Or.inl (pair_flipCubeCoord_mem_cubeOrigEdges (f.1 + 1) u₀)
    · exact Or.inl (pair_flipCubeCoord_mem_cubeOrigEdges (f.1 + 2) u₀)
  · have hsub : e₀ ⊆ {flipCubeCoord (f.1 + 1) u₀, flipCubeCoord (f.1 + 2) u₀} := by
      intro w hw
      rcases Finset.mem_insert.mp (he₀ hw) with rfl | hw2
      · exact False.elim (hu hw)
      · exact hw2
    exact Or.inr (Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact Finset.card_le_two))

private theorem cubeFaceCut_mem_cubeConfigCuts (c : CubeCutConfig) (f : CubeFace) :
    cubeFaceCut f (c f) ∈ cubeConfigCuts c := by
  have h : cubeFaceCut f (c f) ∈ cubeConfigCuts c ↔
      cubeFaceCut f (c f) ∈ Finset.univ.image (fun g : CubeFace ↦ cubeFaceCut g (c g)) := Iff.rfl
  exact h.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ f))

private theorem image_some_mem_steinerAllowedEdges {c : CubeCutConfig} {e₀ : Finset CubeVertex}
    (he₀ : e₀ ∈ cubeOrigEdges ∪ cubeConfigCuts c) :
    e₀.image Option.some ∈ steinerAllowedEdges c := by
  have h : e₀.image Option.some ∈ steinerAllowedEdges c ↔
      e₀.image Option.some ∈
        (cubeOrigEdges ∪ cubeConfigCuts c).image (fun e ↦ e.image Option.some) ∪
        Finset.univ.image (fun v : CubeVertex ↦ ({none, some v} : Finset SteinerVertex)) :=
    Iff.rfl
  exact h.mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ he₀))

theorem edges_allowed_canonicalSteinerTets (c : CubeCutConfig) :
    ∀ T ∈ canonicalSteinerTets c, ∀ e ⊆ T, e.card = 2 → e ∈ steinerAllowedEdges c := by
  intro T hT e heT hcard
  rcases mem_canonicalSteinerTets.mp hT with ⟨B, hB, rfl⟩
  rcases (mem_cubeBoundaryTriangles_iff c B).mp hB with ⟨f, hf⟩
  by_cases hnone : none ∈ e
  · have herase : (e.erase none).card = 1 := by rw [Finset.card_erase_of_mem hnone, hcard]
    rcases Finset.card_eq_one.mp herase with ⟨w, hw⟩
    have hw_mem : w ∈ e.erase none := hw ▸ Finset.mem_singleton_self w
    have hw_ne : w ≠ none := Finset.ne_of_mem_erase hw_mem
    rcases mem_coneOverBoundaryTri.mp (heT (Finset.erase_subset none e hw_mem)) with
      rfl | ⟨v, _, rfl⟩
    · exact False.elim (hw_ne rfl)
    · rw [show e = {none, some v} by rw [← Finset.insert_erase hnone, hw]]
      exact mem_steinerAllowedEdges_cone c v
  · let e₀ : Finset CubeVertex := B.filter (fun v ↦ some v ∈ e)
    have he₀_img : e₀.image Option.some = e := by
      ext w
      simp only [e₀, Finset.mem_image, Finset.mem_filter]
      refine ⟨fun ⟨v, ⟨_, hv⟩, hvw⟩ ↦ hvw ▸ hv, fun hw ↦ ?_⟩
      rcases mem_coneOverBoundaryTri.mp (heT hw) with rfl | ⟨v, hvB, rfl⟩
      · exact False.elim (hnone hw)
      · exact ⟨v, ⟨hvB, hw⟩, rfl⟩
    have he₀_card : e₀.card = 2 := by
      rw [← Finset.card_image_of_injective e₀ (Option.some_injective CubeVertex), he₀_img, hcard]
    rcases cubeFaceTriangle_edges hf (Finset.filter_subset _ _) he₀_card with horig | hcut
    · rw [← he₀_img]
      exact image_some_mem_steinerAllowedEdges (Finset.mem_union_left _ horig)
    · rw [← he₀_img, show e₀ = cubeFaceCut f (c f) from hcut]
      exact image_some_mem_steinerAllowedEdges
        (Finset.mem_union_right _ (cubeFaceCut_mem_cubeConfigCuts c f))

theorem boundary_covered_canonicalSteinerTets (c : CubeCutConfig) :
    ∀ B ∈ cubeBoundaryTriangles c, ∃ T ∈ canonicalSteinerTets c, B.image Option.some ⊆ T :=
  fun B hB ↦ ⟨coneOverBoundaryTri B, mem_canonicalSteinerTets.mpr ⟨B, hB, rfl⟩,
    image_some_subset_coneOverBoundaryTri B⟩

/-! ### 2. Combinatorial Face-Triangle Decomposition and Barycentric Coordinates -/

private theorem fin3_cases_offset (i k : Fin 3) : k = i ∨ k = i + 1 ∨ k = i + 2 := by
  revert i k; decide

private theorem fin3_offset_ne_self (i : Fin 3) : i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 1 ≠ i + 2 := by
  revert i; decide

private theorem fin3_ne_cases {i j : Fin 3} (hij : i ≠ j) : j = i + 1 ∨ j = i + 2 := by
  revert i j hij; decide

private def otherFin3 (i j : Fin 3) : Fin 3 := -(i + j)

private theorem otherFin3_comm (i j : Fin 3) : otherFin3 i j = otherFin3 j i := by
  rw [otherFin3, otherFin3, add_comm]

private theorem otherFin3_ne {i j : Fin 3} (hij : i ≠ j) :
    otherFin3 i j ≠ i ∧ otherFin3 i j ≠ j := by revert i j hij; decide

private theorem fin3_three_cases {i j : Fin 3} (hij : i ≠ j) (m : Fin 3) :
    m = i ∨ m = j ∨ m = otherFin3 i j := by revert i j m hij; decide

private def flipFaceBoth (i : Fin 3) (v : CubeVertex) : CubeVertex :=
  flipCubeCoord (i + 1) (flipCubeCoord (i + 2) v)

private theorem flipFaceBoth_add_one (i : Fin 3) (v : CubeVertex) :
    flipFaceBoth i v (i + 1) = !v (i + 1) := by revert i v; decide

private theorem flipFaceBoth_add_two (i : Fin 3) (v : CubeVertex) :
    flipFaceBoth i v (i + 2) = !v (i + 2) := by revert i v; decide

private theorem flipCubeCoord_add_one_flipFaceBoth (i : Fin 3) (v : CubeVertex) :
    flipCubeCoord (i + 1) (flipFaceBoth i v) = flipCubeCoord (i + 2) v := by
  revert i v; decide

private theorem flipCubeCoord_add_two_flipFaceBoth (i : Fin 3) (v : CubeVertex) :
    flipCubeCoord (i + 2) (flipFaceBoth i v) = flipCubeCoord (i + 1) v := by
  revert i v; decide

private theorem triVerts_pairwise_ne (i : Fin 3) (u₀ : CubeVertex) :
    u₀ ≠ flipCubeCoord (i + 1) u₀ ∧
    u₀ ≠ flipCubeCoord (i + 2) u₀ ∧
    flipCubeCoord (i + 1) u₀ ≠ flipCubeCoord (i + 2) u₀ := by revert i u₀; decide

private def steinerTet (f : CubeFace) (u₀ : CubeVertex) : Finset SteinerVertex :=
  {none, some u₀, some (flipCubeCoord (f.1 + 1) u₀), some (flipCubeCoord (f.1 + 2) u₀)}

private theorem faceDiff_pair_aux :
    ∀ (f : CubeFace) (o : CutOrientation) (u₀ v : CubeVertex),
      u₀ ∈ cubeFaceVertices f \ cubeFaceCut f o →
      v ∈ cubeFaceVertices f \ cubeFaceCut f o →
      v = u₀ ∨ v = flipFaceBoth f.1 u₀ := by decide

private theorem exists_mem_sdiff_cubeFaceCut :
    ∀ (f : CubeFace) (o : CutOrientation),
      ∃ u₀ : CubeVertex, u₀ ∈ cubeFaceVertices f \ cubeFaceCut f o := by decide

private theorem flipFaceBoth_mem_sdiff_aux :
    ∀ (f : CubeFace) (o : CutOrientation) (u₀ : CubeVertex),
      u₀ ∈ cubeFaceVertices f \ cubeFaceCut f o →
      flipFaceBoth f.1 u₀ ∈ cubeFaceVertices f \ cubeFaceCut f o := by decide

private theorem coneOverBoundaryTri_eq_steinerTet {f : CubeFace} {o : CutOrientation}
    {u₀ : CubeVertex} (hu₀ : u₀ ∈ cubeFaceVertices f \ cubeFaceCut f o) :
    coneOverBoundaryTri (insert u₀ (cubeFaceCut f o)) = steinerTet f u₀ := by
  rw [cubeFaceCut_eq_pair_aux f o u₀ hu₀, coneOverBoundaryTri, steinerTet]
  ext v
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
  refine ⟨by rintro (rfl | ⟨w, rfl | rfl | rfl, rfl⟩) <;> simp, ?_⟩
  rintro (rfl | rfl | rfl | rfl)
  · exact Or.inl rfl
  · exact Or.inr ⟨u₀, Or.inl rfl, rfl⟩
  · exact Or.inr ⟨flipCubeCoord (f.1 + 1) u₀, Or.inr (Or.inl rfl), rfl⟩
  · exact Or.inr ⟨flipCubeCoord (f.1 + 2) u₀, Or.inr (Or.inr rfl), rfl⟩

private theorem canonicalSteinerTet_eq_steinerTet {c : CubeCutConfig} {T : Finset SteinerVertex}
    (hT : T ∈ canonicalSteinerTets c) :
    ∃ (f : CubeFace) (u₀ : CubeVertex),
      u₀ ∈ cubeFaceVertices f \ cubeFaceCut f (c f) ∧ T = steinerTet f u₀ := by
  rcases mem_canonicalSteinerTets.mp hT with ⟨B, hB, rfl⟩
  rcases (mem_cubeBoundaryTriangles_iff c B).mp hB with ⟨f, hf⟩
  rcases (mem_cubeFaceTriangles_iff f (c f) B).mp hf with ⟨u₀, hu₀, rfl⟩
  exact ⟨f, u₀, hu₀, coneOverBoundaryTri_eq_steinerTet hu₀⟩

private def boolSign (β : Bool) : ℝ := if β then 1 else -1

@[simp]
private theorem boolSign_not (β : Bool) : boolSign (!β) = -boolSign β := by
  cases β <;> simp [boolSign]

private theorem boolSign_abs (β : Bool) : |boolSign β| = 1 := by
  cases β <;> simp [boolSign]

private theorem steinerEmbed_some_eq (v : CubeVertex) (k : Fin 3) :
    steinerEmbed (some v) k = (1 / 2 : ℝ) + (1 / 2 : ℝ) * boolSign (v k) := by
  rw [steinerEmbed_some, cubeEmbed_apply]
  cases v k
  · simp [boolSign]
  · simp [boolSign]; norm_num

private theorem steinerEmbed_none_eq (k : Fin 3) :
    steinerEmbed none k = (1 / 2 : ℝ) := by
  rw [steinerEmbed_none, steinerCenter_apply]

private noncomputable def steinerAlpha0 (f : CubeFace) (x : Euclid3) : ℝ :=
  boolSign f.2 * (x f.1 - 1 / 2)

private noncomputable def steinerAlpha1 (i : Fin 3) (u₀ : CubeVertex) (x : Euclid3) : ℝ :=
  boolSign (u₀ (i + 1)) * (x (i + 1) - 1 / 2)

private noncomputable def steinerAlpha2 (i : Fin 3) (u₀ : CubeVertex) (x : Euclid3) : ℝ :=
  boolSign (u₀ (i + 2)) * (x (i + 2) - 1 / 2)

private noncomputable def steinerBary (f : CubeFace) (u₀ : CubeVertex) (x : Euclid3)
    (v : SteinerVertex) : ℝ :=
  let α₀ := steinerAlpha0 f x
  let α₁ := steinerAlpha1 f.1 u₀ x
  let α₂ := steinerAlpha2 f.1 u₀ x
  if v = none then 1 - 2 * α₀
  else if v = some u₀ then α₁ + α₂
  else if v = some (flipCubeCoord (f.1 + 1) u₀) then α₀ - α₁
  else if v = some (flipCubeCoord (f.1 + 2) u₀) then α₀ - α₂
  else 0

private theorem steinerBary_none (f : CubeFace) (u₀ : CubeVertex) (x : Euclid3) :
    steinerBary f u₀ x none = 1 - 2 * steinerAlpha0 f x := by simp [steinerBary]

private theorem steinerBary_u0 (f : CubeFace) (u₀ : CubeVertex) (x : Euclid3) :
    steinerBary f u₀ x (some u₀) = steinerAlpha1 f.1 u₀ x + steinerAlpha2 f.1 u₀ x := by
  simp [steinerBary]

private theorem steinerBary_u1 (f : CubeFace) (u₀ : CubeVertex) (x : Euclid3) :
    steinerBary f u₀ x (some (flipCubeCoord (f.1 + 1) u₀)) =
      steinerAlpha0 f x - steinerAlpha1 f.1 u₀ x := by
  rcases triVerts_pairwise_ne f.1 u₀ with ⟨h01, _, _⟩
  simp [steinerBary, h01.symm]

private theorem steinerBary_u2 (f : CubeFace) (u₀ : CubeVertex) (x : Euclid3) :
    steinerBary f u₀ x (some (flipCubeCoord (f.1 + 2) u₀)) =
      steinerAlpha0 f x - steinerAlpha2 f.1 u₀ x := by
  rcases triVerts_pairwise_ne f.1 u₀ with ⟨_, h02, h12⟩
  simp [steinerBary, h02.symm, h12.symm]

private theorem steinerBary_eq_zero_of_notMem (f : CubeFace) (u₀ : CubeVertex) (x : Euclid3)
    {v : SteinerVertex} (hv : v ∉ steinerTet f u₀) :
    steinerBary f u₀ x v = 0 := by
  simp only [steinerTet, Finset.mem_insert, Finset.mem_singleton, not_or] at hv
  rcases hv with ⟨h0, h1, h2, h3⟩
  simp [steinerBary, h0, h1, h2, h3]

private theorem sum_of_support_steinerTet {M : Type*} [AddCommMonoid M]
    (f : CubeFace) (u₀ : CubeVertex) (g : SteinerVertex → M)
    (hsupp : ∀ v ∉ steinerTet f u₀, g v = 0) :
    ∑ v : SteinerVertex, g v =
      g none + g (some u₀) +
        g (some (flipCubeCoord (f.1 + 1) u₀)) +
        g (some (flipCubeCoord (f.1 + 2) u₀)) := by
  rcases triVerts_pairwise_ne f.1 u₀ with ⟨h01, h02, h12⟩
  have hsub : ∑ v : SteinerVertex, g v = ∑ v ∈ steinerTet f u₀, g v :=
    (Finset.sum_subset (Finset.subset_univ _) (fun v _ hv ↦ hsupp v hv)).symm
  rw [hsub, steinerTet, Finset.sum_insert (by simp),
    Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton]
  abel

private theorem sum_steinerBary (f : CubeFace) (u₀ : CubeVertex) (x : Euclid3) :
    ∑ v : SteinerVertex, steinerBary f u₀ x v = 1 := by
  rw [sum_of_support_steinerTet f u₀ _ (fun v hv ↦ steinerBary_eq_zero_of_notMem f u₀ x hv),
    steinerBary_none, steinerBary_u0, steinerBary_u1, steinerBary_u2]
  ring

private theorem steiner_coord_sum {w₀ a b₁ b₂ s₀ s₁ s₂ : ℝ} (hsum : w₀ + a + b₁ + b₂ = 1) :
    w₀ * (1 / 2 : ℝ) + a * (1 / 2 + (1 / 2) * s₀) +
      b₁ * (1 / 2 + (1 / 2) * s₁) + b₂ * (1 / 2 + (1 / 2) * s₂) =
      1 / 2 + (1 / 2) * (a * s₀ + b₁ * s₁ + b₂ * s₂) := by
  rw [show w₀ = 1 - a - b₁ - b₂ by linarith]; ring

private theorem eval_steinerBary {f : CubeFace} {u₀ : CubeVertex} (hu₀ : u₀ f.1 = f.2)
    (x : Euclid3) :
    ∑ v : SteinerVertex, steinerBary f u₀ x v • steinerEmbed v = x := by
  apply PiLp.ext
  intro k
  simp only [euclid3_sum_apply, PiLp.smul_apply, smul_eq_mul]
  rw [sum_of_support_steinerTet f u₀ _ (fun v hv ↦ by
    simp [steinerBary_eq_zero_of_notMem f u₀ x hv])]
  rw [steinerBary_none, steinerBary_u0, steinerBary_u1, steinerBary_u2,
    steinerEmbed_none_eq, steinerEmbed_some_eq, steinerEmbed_some_eq, steinerEmbed_some_eq]
  have hsum : (1 - 2 * steinerAlpha0 f x) +
      (steinerAlpha1 f.1 u₀ x + steinerAlpha2 f.1 u₀ x) +
      (steinerAlpha0 f x - steinerAlpha1 f.1 u₀ x) +
      (steinerAlpha0 f x - steinerAlpha2 f.1 u₀ x) = 1 := by ring
  rw [steiner_coord_sum hsum]
  rcases fin3_offset_ne_self f.1 with ⟨h10, h20, h12⟩
  rcases fin3_cases_offset f.1 k with rfl | rfl | rfl
  · rw [flipCubeCoord_ne h10.symm, flipCubeCoord_ne h20.symm, hu₀]
    cases hb : f.2 <;> simp [steinerAlpha0, boolSign, hb] <;> ring
  · rw [flipCubeCoord_self, flipCubeCoord_ne h12, boolSign_not]
    cases hb : u₀ (f.1 + 1) <;> simp [steinerAlpha1, boolSign, hb] <;> ring
  · rw [flipCubeCoord_ne h12.symm, flipCubeCoord_self, boolSign_not]
    cases hb : u₀ (f.1 + 2) <;> simp [steinerAlpha2, boolSign, hb] <;> ring

private theorem unique_weights_steinerTet {f : CubeFace} {u₀ : CubeVertex} (hu₀ : u₀ f.1 = f.2)
    {w : SteinerVertex → ℝ} (hsupp : ∀ v ∉ steinerTet f u₀, w v = 0)
    (x : Euclid3) (hsum : ∑ u : SteinerVertex, w u = 1)
    (heval : ∑ u : SteinerVertex, w u • steinerEmbed u = x) :
    ∀ v : SteinerVertex, w v = steinerBary f u₀ x v := by
  let u₁ := flipCubeCoord (f.1 + 1) u₀
  let u₂ := flipCubeCoord (f.1 + 2) u₀
  have hsum4 : w none + w (some u₀) + w (some u₁) + w (some u₂) = 1 := by
    rw [← sum_of_support_steinerTet f u₀ w hsupp, hsum]
  have hcoord : ∀ k : Fin 3,
      1 / 2 + (1 / 2) * (w (some u₀) * boolSign (u₀ k) +
        w (some u₁) * boolSign (u₁ k) + w (some u₂) * boolSign (u₂ k)) = x k := by
    intro k
    have hk := congrArg (fun p : Euclid3 ↦ p k) heval
    simp only [euclid3_sum_apply, PiLp.smul_apply, smul_eq_mul] at hk
    rw [sum_of_support_steinerTet f u₀ _ (fun v hv ↦ by simp [hsupp v hv]),
      steinerEmbed_none_eq, steinerEmbed_some_eq, steinerEmbed_some_eq,
      steinerEmbed_some_eq] at hk
    rwa [steiner_coord_sum hsum4] at hk
  rcases fin3_offset_ne_self f.1 with ⟨h10, h20, h12⟩
  have h0_eq : w (some u₀) + w (some u₁) + w (some u₂) = 2 * steinerAlpha0 f x := by
    have hk := hcoord f.1
    simp only [u₁, u₂, flipCubeCoord_ne h10.symm, flipCubeCoord_ne h20.symm, hu₀] at hk
    cases hb : f.2 <;> simp [steinerAlpha0, boolSign, hb] at hk ⊢ <;> linarith
  have h1_eq : w (some u₀) - w (some u₁) + w (some u₂) = 2 * steinerAlpha1 f.1 u₀ x := by
    have hk := hcoord (f.1 + 1)
    simp only [u₁, u₂, flipCubeCoord_self, flipCubeCoord_ne h12, boolSign_not] at hk
    cases hb : u₀ (f.1 + 1) <;> simp [steinerAlpha1, boolSign, hb] at hk ⊢ <;> linarith
  have h2_eq : w (some u₀) + w (some u₁) - w (some u₂) = 2 * steinerAlpha2 f.1 u₀ x := by
    have hk := hcoord (f.1 + 2)
    simp only [u₁, u₂, flipCubeCoord_ne h12.symm, flipCubeCoord_self, boolSign_not] at hk
    cases hb : u₀ (f.1 + 2) <;> simp [steinerAlpha2, boolSign, hb] at hk ⊢ <;> linarith
  intro v
  by_cases hv : v ∈ steinerTet f u₀
  · simp only [steinerTet, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · rw [steinerBary_none]; linarith
    · rw [steinerBary_u0]; linarith
    · rw [steinerBary_u1]; linarith
    · rw [steinerBary_u2]; linarith
  · rw [hsupp v hv, steinerBary_eq_zero_of_notMem f u₀ x hv]

/-! ### 3. Affine Independence, Face Compatibility, and Cube Coverage -/

private theorem affineIndependent_of_zero_weights {T : Finset SteinerVertex}
    (hzero : ∀ w : SteinerVertex → ℝ, (∀ v ∉ T, w v = 0) →
      ∑ u : SteinerVertex, w u = 0 → ∑ u : SteinerVertex, w u • steinerEmbed u = 0 →
      ∀ v : SteinerVertex, w v = 0) :
    AffineIndependent ℝ ((↑) : ↥(T.image steinerEmbed : Set Euclid3) → Euclid3) := by
  have hindepT : AffineIndependent ℝ (fun v : ↥(T : Set SteinerVertex) ↦ steinerEmbed v.1) := by
    rw [affineIndependent_iff_of_fintype]
    intro w' hw' hcomb ⟨v, hv⟩
    let w : SteinerVertex → ℝ := fun u ↦ if hu : u ∈ T then w' ⟨u, hu⟩ else 0
    have hsupp : ∀ u ∉ T, w u = 0 := fun u hu ↦ by simp [w, hu]
    have hsum : ∑ u : SteinerVertex, w u = 0 := by
      have h1 : ∑ u : SteinerVertex, w u = ∑ u ∈ T, w u :=
        (Finset.sum_subset (Finset.subset_univ T) (fun u _ hu ↦ hsupp u hu)).symm
      have h2 : (∑ u ∈ T.attach, w u.1) = ∑ u : ↥(T : Set SteinerVertex), w' u :=
        Finset.sum_congr rfl (fun ⟨u, hu⟩ _ ↦ by simp [w, hu])
      rw [h1, ← Finset.sum_attach T, h2, hw']
    have heval : ∑ u : SteinerVertex, w u • steinerEmbed u = 0 := by
      rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw' (0 : Euclid3),
        Finset.weightedVSubOfPoint_apply] at hcomb
      simp only [vsub_eq_sub, sub_zero] at hcomb
      have h1 : ∑ u : SteinerVertex, w u • steinerEmbed u = ∑ u ∈ T, w u • steinerEmbed u :=
        (Finset.sum_subset (Finset.subset_univ T) (fun u _ hu ↦ by simp [hsupp u hu])).symm
      have h2 : (∑ u ∈ T.attach, w u.1 • steinerEmbed u.1) =
          ∑ u : ↥(T : Set SteinerVertex), w' u • steinerEmbed u.1 :=
        Finset.sum_congr rfl (fun ⟨u, hu⟩ _ ↦ by simp [w, hu])
      rw [h1, ← Finset.sum_attach T, h2, hcomb]
    simpa [w, Finset.mem_coe.mp hv] using hzero w hsupp hsum heval v
  let e : ↥(T : Set SteinerVertex) ≃ ↥(T.image steinerEmbed : Set Euclid3) :=
    Equiv.ofBijective
      (fun v ↦ ⟨steinerEmbed v.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ v.2)⟩)
      ⟨fun _ _ h ↦ Subtype.ext (steinerEmbed_injective (Subtype.mk.inj h)), by
        rintro ⟨y, hy⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨v, hv, rfl⟩
        exact ⟨⟨v, hv⟩, rfl⟩⟩
  have hcomp : ((↑) : ↥(T.image steinerEmbed : Set Euclid3) → Euclid3) =
      (fun v : ↥(T : Set SteinerVertex) ↦ steinerEmbed v.1) ∘ e.symm.toEmbedding := by
    funext y; exact (congr_arg Subtype.val (e.apply_symm_apply y)).symm
  rw [hcomp]
  exact hindepT.comp_embedding e.symm.toEmbedding

private theorem affineIndependent_steinerTet {f : CubeFace} {u₀ : CubeVertex}
    (hu₀ : u₀ f.1 = f.2) :
    AffineIndependent ℝ
      ((↑) : ↥((steinerTet f u₀).image steinerEmbed : Set Euclid3) → Euclid3) := by
  apply affineIndependent_of_zero_weights
  intro w hw hsum0 heval0 v
  let w' : SteinerVertex → ℝ := fun u ↦ w u + steinerBary f u₀ 0 u
  have hw'supp : ∀ u ∉ steinerTet f u₀, w' u = 0 := fun u hu ↦ by
    simp [w', hw u hu, steinerBary_eq_zero_of_notMem f u₀ 0 hu]
  have hw'sum : ∑ u : SteinerVertex, w' u = 1 := by
    simp only [w', Finset.sum_add_distrib, hsum0, sum_steinerBary, zero_add]
  have hw'eval : ∑ u : SteinerVertex, w' u • steinerEmbed u = 0 := by
    simp only [w', add_smul, Finset.sum_add_distrib, heval0, eval_steinerBary hu₀, zero_add]
  have h := unique_weights_steinerTet hu₀ hw'supp 0 hw'sum hw'eval v
  dsimp [w'] at h; linarith

/-- The 4 embedded vertices of every tetrahedron in `canonicalSteinerTets c` are affinely
independent in $\mathbb{R}^3$. -/
theorem affineIndependent_canonicalSteinerTets (c : CubeCutConfig) :
    ∀ T ∈ canonicalSteinerTets c,
      AffineIndependent ℝ ((↑) : ↥(T.image steinerEmbed : Set Euclid3) → Euclid3) := by
  intro T hT
  rcases canonicalSteinerTet_eq_steinerTet hT with ⟨f, u₀, hu₀, rfl⟩
  exact affineIndependent_steinerTet (mem_cubeFaceVertices.mp (Finset.mem_sdiff.mp hu₀).1)

private theorem mem_convexHull_steinerEmbed_iff {s : Finset SteinerVertex} {x : Euclid3} :
    x ∈ convexHull ℝ (steinerEmbed '' (s : Set SteinerVertex)) ↔
      ∃ w : SteinerVertex → ℝ,
        (∀ v ∉ s, w v = 0) ∧ (∀ v, 0 ≤ w v) ∧
        ∑ v : SteinerVertex, w v = 1 ∧ ∑ v : SteinerVertex, w v • steinerEmbed v = x := by
  classical
  rw [← Finset.coe_image, Finset.mem_convexHull']
  constructor
  · rintro ⟨w', hw'0, hw'1, hw'x⟩
    let w : SteinerVertex → ℝ := fun v ↦ if v ∈ s then w' (steinerEmbed v) else 0
    have hsupp : ∀ v ∉ s, w v = 0 := fun v hv ↦ by simp [w, hv]
    refine ⟨w, hsupp, fun v ↦ ?_, ?_, ?_⟩
    · by_cases hv : v ∈ s
      · simp only [w, ite_eq_left hv]; exact hw'0 _ (Finset.mem_image_of_mem _ hv)
      · simp [w, hv]
    · have h1 : ∑ v : SteinerVertex, w v = ∑ v ∈ s, w' (steinerEmbed v) := by
        rw [← Finset.sum_subset (Finset.subset_univ s) (fun v _ hv ↦ hsupp v hv)]
        exact Finset.sum_congr rfl (fun v hv ↦ by simp [w, hv])
      rw [Finset.sum_image (fun _ _ _ _ h ↦ steinerEmbed_injective h)] at hw'1
      rw [h1, hw'1]
    · have h1 : ∑ v : SteinerVertex, w v • steinerEmbed v =
          ∑ v ∈ s, w' (steinerEmbed v) • steinerEmbed v := by
        rw [← Finset.sum_subset (Finset.subset_univ s) (fun v _ hv ↦ by simp [hsupp v hv])]
        exact Finset.sum_congr rfl (fun v hv ↦ by simp [w, hv])
      rw [Finset.sum_image (fun _ _ _ _ h ↦ steinerEmbed_injective h)] at hw'x
      rw [h1, hw'x]
  · rintro ⟨w, hsupp, hw0, hw1, hwx⟩
    let liftW : Euclid3 → ℝ :=
      fun y ↦ ∑ v : SteinerVertex, if steinerEmbed v = y then w v else 0
    have hlift : ∀ u : SteinerVertex, liftW (steinerEmbed u) = w u := by
      intro u; dsimp [liftW]
      rw [Finset.sum_eq_single u (fun _ _ hv ↦ by simp [steinerEmbed_injective.ne hv])
        (fun h ↦ False.elim (h (Finset.mem_univ u)))]
      simp
    refine ⟨liftW, fun y hy ↦ ?_, ?_, ?_⟩
    · rcases Finset.mem_image.mp hy with ⟨v, _, rfl⟩
      rw [hlift]; exact hw0 v
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ steinerEmbed_injective h)]
      simp only [hlift]
      rw [Finset.sum_subset (Finset.subset_univ s) (fun v _ hv ↦ hsupp v hv), hw1]
    · rw [Finset.sum_image (fun _ _ _ _ h ↦ steinerEmbed_injective h)]
      simp only [hlift]
      rw [Finset.sum_subset (Finset.subset_univ s) (fun v _ hv ↦ by simp [hsupp v hv]), hwx]

private theorem mem_convexHull_steinerSubface_iff {f : CubeFace} {u₀ : CubeVertex}
    (hu₀ : u₀ f.1 = f.2) {s : Finset SteinerVertex} (hs : s ⊆ steinerTet f u₀)
    (x : Euclid3) :
    x ∈ convexHull ℝ (steinerEmbed '' (s : Set SteinerVertex)) ↔
      (∀ v : SteinerVertex, 0 ≤ steinerBary f u₀ x v) ∧
      (∀ v ∉ s, steinerBary f u₀ x v = 0) := by
  rw [mem_convexHull_steinerEmbed_iff]
  constructor
  · rintro ⟨w, hwsupp, hw0, hw1, hwx⟩
    have hwbary := unique_weights_steinerTet hu₀
      (fun v hv ↦ hwsupp v (fun hvs ↦ hv (hs hvs))) x hw1 hwx
    refine ⟨fun v ↦ hwbary v ▸ hw0 v, fun v hv ↦ (hwbary v).symm.trans (hwsupp v hv)⟩
  · rintro ⟨hnonneg, hzero_s⟩
    exact ⟨steinerBary f u₀ x, hzero_s, hnonneg, sum_steinerBary f u₀ x, eval_steinerBary hu₀ x⟩

private theorem steinerAlpha0_bounds_of_nonneg {f : CubeFace} {u₀ : CubeVertex} {x : Euclid3}
    (hnonneg : ∀ v : SteinerVertex, 0 ≤ steinerBary f u₀ x v) :
    0 ≤ steinerAlpha0 f x ∧
    (∀ k : Fin 3, |x k - 1 / 2| ≤ steinerAlpha0 f x) ∧
    steinerAlpha0 f x = |x f.1 - 1 / 2| := by
  have hn0 := hnonneg (some u₀)
  have hn1 := hnonneg (some (flipCubeCoord (f.1 + 1) u₀))
  have hn2 := hnonneg (some (flipCubeCoord (f.1 + 2) u₀))
  rw [steinerBary_u0] at hn0; rw [steinerBary_u1] at hn1; rw [steinerBary_u2] at hn2
  set α₀ := steinerAlpha0 f x
  set α₁ := steinerAlpha1 f.1 u₀ x
  set α₂ := steinerAlpha2 f.1 u₀ x
  have hα₀ : 0 ≤ α₀ := by linarith
  have hα₁ : |α₁| ≤ α₀ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hα₂ : |α₂| ≤ α₀ := abs_le.mpr ⟨by linarith, by linarith⟩
  have heq0 : α₀ = |x f.1 - 1 / 2| := by
    dsimp [α₀, steinerAlpha0] at hα₀ ⊢
    rcases abs_cases (x f.1 - 1 / 2) with ⟨habs, _⟩ | ⟨habs, _⟩ <;>
      rw [habs] <;> cases hb : f.2 <;> simp [boolSign, hb] at hα₀ ⊢ <;> linarith
  have heq1 : |x (f.1 + 1) - 1 / 2| = |α₁| := by
    dsimp [α₁, steinerAlpha1]; rw [abs_mul, boolSign_abs, one_mul]
  have heq2 : |x (f.1 + 2) - 1 / 2| = |α₂| := by
    dsimp [α₂, steinerAlpha2]; rw [abs_mul, boolSign_abs, one_mul]
  refine ⟨hα₀, fun k ↦ ?_, heq0⟩
  rcases fin3_cases_offset f.1 k with rfl | rfl | rfl
  · exact heq0.symm.le
  · linarith
  · linarith

private theorem steinerBary_eq_zero_of_ne_face {f₁ f₂ : CubeFace} {u₀ : CubeVertex}
    {x : Euclid3} (haxis : f₁.1 ≠ f₂.1)
    (hnonneg : ∀ v : SteinerVertex, 0 ≤ steinerBary f₁ u₀ x v)
    (hα : steinerAlpha0 f₂ x = steinerAlpha0 f₁ x) {w : CubeVertex} (hw : w f₂.1 ≠ f₂.2) :
    steinerBary f₁ u₀ x (some w) = 0 := by
  by_cases hmem : (some w : SteinerVertex) ∈ steinerTet f₁ u₀
  · have hn0 := hnonneg (some u₀)
    have hn1 := hnonneg (some (flipCubeCoord (f₁.1 + 1) u₀))
    have hn2 := hnonneg (some (flipCubeCoord (f₁.1 + 2) u₀))
    rw [steinerBary_u0] at hn0; rw [steinerBary_u1] at hn1; rw [steinerBary_u2] at hn2
    simp only [steinerTet, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq,
      reduceCtorEq, false_or] at hmem
    rcases fin3_ne_cases haxis with hcase | hcase <;> rcases hmem with rfl | rfl | rfl
    · have hnot : w (f₁.1 + 1) = !f₂.2 := by
        rw [hcase] at hw; cases hb : w (f₁.1 + 1) <;> cases hc : f₂.2 <;> simp_all
      have hα1 : steinerAlpha1 f₁.1 w x = -steinerAlpha0 f₁ x := by
        dsimp [steinerAlpha1]; rw [← hα]; dsimp [steinerAlpha0]
        rw [hnot, hcase, boolSign_not, neg_mul]
      rw [steinerBary_u0]; linarith
    · have heq : u₀ (f₁.1 + 1) = f₂.2 := by
        rw [hcase, flipCubeCoord_self] at hw
        cases hb : u₀ (f₁.1 + 1) <;> cases hc : f₂.2 <;> simp_all
      have hα1 : steinerAlpha1 f₁.1 u₀ x = steinerAlpha0 f₁ x := by
        dsimp [steinerAlpha1]; rw [← hα]; dsimp [steinerAlpha0]; rw [heq, hcase]
      rw [steinerBary_u1, hα1, sub_self]
    · have hnot : u₀ (f₁.1 + 1) = !f₂.2 := by
        rw [hcase, flipCubeCoord_ne (fin3_offset_ne_self f₁.1).2.2] at hw
        cases hb : u₀ (f₁.1 + 1) <;> cases hc : f₂.2 <;> simp_all
      have hα1 : steinerAlpha1 f₁.1 u₀ x = -steinerAlpha0 f₁ x := by
        dsimp [steinerAlpha1]; rw [← hα]; dsimp [steinerAlpha0]
        rw [hnot, hcase, boolSign_not, neg_mul]
      rw [steinerBary_u2]; dsimp [steinerAlpha1, steinerAlpha2] at hn0 hn1 hn2 hα1 ⊢; linarith
    · have hnot : w (f₁.1 + 2) = !f₂.2 := by
        rw [hcase] at hw; cases hb : w (f₁.1 + 2) <;> cases hc : f₂.2 <;> simp_all
      have hα2 : steinerAlpha2 f₁.1 w x = -steinerAlpha0 f₁ x := by
        dsimp [steinerAlpha2]; rw [← hα]; dsimp [steinerAlpha0]
        rw [hnot, hcase, boolSign_not, neg_mul]
      rw [steinerBary_u0]; linarith
    · have hnot : u₀ (f₁.1 + 2) = !f₂.2 := by
        rw [hcase, flipCubeCoord_ne (fin3_offset_ne_self f₁.1).2.2.symm] at hw
        cases hb : u₀ (f₁.1 + 2) <;> cases hc : f₂.2 <;> simp_all
      have hα2 : steinerAlpha2 f₁.1 u₀ x = -steinerAlpha0 f₁ x := by
        dsimp [steinerAlpha2]; rw [← hα]; dsimp [steinerAlpha0]
        rw [hnot, hcase, boolSign_not, neg_mul]
      rw [steinerBary_u1]; dsimp [steinerAlpha1, steinerAlpha2] at hn0 hn1 hn2 hα2 ⊢; linarith
    · have heq : u₀ (f₁.1 + 2) = f₂.2 := by
        rw [hcase, flipCubeCoord_self] at hw
        cases hb : u₀ (f₁.1 + 2) <;> cases hc : f₂.2 <;> simp_all
      have hα2 : steinerAlpha2 f₁.1 u₀ x = steinerAlpha0 f₁ x := by
        dsimp [steinerAlpha2]; rw [← hα]; dsimp [steinerAlpha0]; rw [heq, hcase]
      rw [steinerBary_u2, hα2, sub_self]
  · exact steinerBary_eq_zero_of_notMem f₁ u₀ x hmem

private def edgeVertex (f₁ f₂ : CubeFace) (β : Bool) : CubeVertex :=
  fun m ↦ if m = f₁.1 then f₁.2 else if m = f₂.1 then f₂.2 else β

private theorem edgeVertex_props {f₁ f₂ : CubeFace} (hax : f₁.1 ≠ f₂.1) (β : Bool) :
    edgeVertex f₁ f₂ β f₁.1 = f₁.2 ∧
    edgeVertex f₁ f₂ β f₂.1 = f₂.2 ∧
    edgeVertex f₁ f₂ β (otherFin3 f₁.1 f₂.1) = β := by
  rcases otherFin3_ne hax with ⟨hn1, hn2⟩
  refine ⟨by simp [edgeVertex], by simp [edgeVertex, hax.symm], by simp [edgeVertex, hn1, hn2]⟩

private theorem edgeVertex_ne {f₁ f₂ : CubeFace} (hax : f₁.1 ≠ f₂.1) :
    edgeVertex f₁ f₂ true ≠ edgeVertex f₁ f₂ false := by
  intro h
  have hq := congr_fun h (otherFin3 f₁.1 f₂.1)
  rw [(edgeVertex_props hax true).2.2, (edgeVertex_props hax false).2.2] at hq
  exact Bool.noConfusion hq

private theorem steinerBary_support_edge {f₁ f₂ : CubeFace} {u₀ : CubeVertex} {x : Euclid3}
    (hu₀ : u₀ f₁.1 = f₁.2) (hax : f₁.1 ≠ f₂.1)
    (hnonneg : ∀ v : SteinerVertex, 0 ≤ steinerBary f₁ u₀ x v)
    (hα : steinerAlpha0 f₂ x = steinerAlpha0 f₁ x) :
    ∀ v ∉ ({none, some (edgeVertex f₁ f₂ true), some (edgeVertex f₁ f₂ false)} :
      Finset SteinerVertex), steinerBary f₁ u₀ x v = 0 := by
  intro v hv
  cases v with
  | none => simp at hv
  | some w =>
    by_cases hw1 : w f₁.1 = f₁.2
    · by_cases hw2 : w f₂.1 = f₂.2
      · exfalso; apply hv
        simp only [Finset.mem_insert, Finset.mem_singleton, Option.some.injEq]
        cases hwk : w (otherFin3 f₁.1 f₂.1)
        · right; right; ext m
          rcases fin3_three_cases hax m with rfl | rfl | rfl
          · rw [hw1, (edgeVertex_props hax false).1]
          · rw [hw2, (edgeVertex_props hax false).2.1]
          · rw [hwk, (edgeVertex_props hax false).2.2]
        · right; left; ext m
          rcases fin3_three_cases hax m with rfl | rfl | rfl
          · rw [hw1, (edgeVertex_props hax true).1]
          · rw [hw2, (edgeVertex_props hax true).2.1]
          · rw [hwk, (edgeVertex_props hax true).2.2]
      · exact steinerBary_eq_zero_of_ne_face hax hnonneg hα hw2
    · apply steinerBary_eq_zero_of_notMem
      simp only [steinerTet, Finset.mem_insert, Finset.mem_singleton, Option.some.injEq,
        not_or, reduceCtorEq, false_or]
      rcases fin3_offset_ne_self f₁.1 with ⟨h10, h20, _⟩
      refine ⟨fun h ↦ hw1 (by rw [h, hu₀]), fun h ↦ hw1 ?_, fun h ↦ hw1 ?_⟩
      · rw [h, flipCubeCoord_ne h10.symm, hu₀]
      · rw [h, flipCubeCoord_ne h20.symm, hu₀]

private theorem edge_weights_eq_of_support {f₁ f₂ : CubeFace} (hax : f₁.1 ≠ f₂.1) {x : Euclid3}
    {g₁ g₂ : SteinerVertex → ℝ}
    (hsupp₁ : ∀ v ∉ ({none, some (edgeVertex f₁ f₂ true),
      some (edgeVertex f₁ f₂ false)} : Finset SteinerVertex), g₁ v = 0)
    (hsupp₂ : ∀ v ∉ ({none, some (edgeVertex f₁ f₂ true),
      some (edgeVertex f₁ f₂ false)} : Finset SteinerVertex), g₂ v = 0)
    (hnone : g₁ none = g₂ none)
    (hsum₁ : ∑ v : SteinerVertex, g₁ v = 1) (hsum₂ : ∑ v : SteinerVertex, g₂ v = 1)
    (heval₁ : ∑ v : SteinerVertex, g₁ v • steinerEmbed v = x)
    (heval₂ : ∑ v : SteinerVertex, g₂ v • steinerEmbed v = x) :
    ∀ v : SteinerVertex, g₁ v = g₂ v := by
  let eT := edgeVertex f₁ f₂ true
  let eF := edgeVertex f₁ f₂ false
  let S : Finset SteinerVertex := {none, some eT, some eF}
  have hne : eT ≠ eF := edgeVertex_ne hax
  have sum3 : ∀ g : SteinerVertex → ℝ, (∀ v ∉ S, g v = 0) →
      ∑ v : SteinerVertex, g v = g none + g (some eT) + g (some eF) := by
    intro g hg
    have hs : ∑ v : SteinerVertex, g v = ∑ v ∈ S, g v :=
      (Finset.sum_subset (Finset.subset_univ S) (fun v _ hv ↦ hg v hv)).symm
    rw [hs, Finset.sum_insert (by simp), Finset.sum_insert (by simp [hne]),
      Finset.sum_singleton, add_assoc]
  have evalk : ∀ g : SteinerVertex → ℝ, (∀ v ∉ S, g v = 0) →
      ∑ v : SteinerVertex, g v = 1 → ∑ v : SteinerVertex, g v • steinerEmbed v = x →
      g (some eT) - g (some eF) = 2 * (x (otherFin3 f₁.1 f₂.1) - 1 / 2) := by
    intro g hg hsum heval
    have hk := congrArg (fun p : Euclid3 ↦ p (otherFin3 f₁.1 f₂.1)) heval
    simp only [euclid3_sum_apply, PiLp.smul_apply, smul_eq_mul] at hk
    have hsup : ∀ v ∉ S, g v * steinerEmbed v (otherFin3 f₁.1 f₂.1) = 0 :=
      fun v hv ↦ by simp [hg v hv]
    have hs : ∑ v : SteinerVertex, g v * steinerEmbed v (otherFin3 f₁.1 f₂.1) =
        ∑ v ∈ S, g v * steinerEmbed v (otherFin3 f₁.1 f₂.1) :=
      (Finset.sum_subset (Finset.subset_univ S) (fun v _ hv ↦ hsup v hv)).symm
    rw [hs, Finset.sum_insert (by simp), Finset.sum_insert (by simp [hne]),
      Finset.sum_singleton, steinerEmbed_none_eq, steinerEmbed_some_eq, steinerEmbed_some_eq] at hk
    have hpT : eT (otherFin3 f₁.1 f₂.1) = true := (edgeVertex_props hax true).2.2
    have hpF : eF (otherFin3 f₁.1 f₂.1) = false := (edgeVertex_props hax false).2.2
    rw [hpT, hpF] at hk
    simp only [boolSign, ↓reduceIte, Bool.false_eq_true] at hk
    have hs3 := sum3 g hg
    rw [hsum] at hs3
    linarith
  have hs1 := sum3 g₁ hsupp₁; rw [hsum₁] at hs1
  have hs2 := sum3 g₂ hsupp₂; rw [hsum₂] at hs2
  have hk1 := evalk g₁ hsupp₁ hsum₁ heval₁
  have hk2 := evalk g₂ hsupp₂ hsum₂ heval₂
  intro v
  by_cases hv : v ∈ S
  · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact hnone
    · linarith
    · linarith
  · rw [hsupp₁ v hv, hsupp₂ v hv]

private theorem steinerBary_eq_of_nonneg {c : CubeCutConfig} {f₁ f₂ : CubeFace}
    {u₀₁ u₀₂ : CubeVertex}
    (hu₀₁ : u₀₁ ∈ cubeFaceVertices f₁ \ cubeFaceCut f₁ (c f₁))
    (hu₀₂ : u₀₂ ∈ cubeFaceVertices f₂ \ cubeFaceCut f₂ (c f₂))
    {x : Euclid3}
    (h₁ : ∀ v : SteinerVertex, 0 ≤ steinerBary f₁ u₀₁ x v)
    (h₂ : ∀ v : SteinerVertex, 0 ≤ steinerBary f₂ u₀₂ x v) :
    ∀ v : SteinerVertex, steinerBary f₁ u₀₁ x v = steinerBary f₂ u₀₂ x v := by
  have hb₁ := steinerAlpha0_bounds_of_nonneg h₁
  have hb₂ := steinerAlpha0_bounds_of_nonneg h₂
  have hα : steinerAlpha0 f₁ x = steinerAlpha0 f₂ x := le_antisymm
    (hb₁.2.2 ▸ hb₂.2.1 f₁.1) (hb₂.2.2 ▸ hb₁.2.1 f₂.1)
  have hu₀₁f : u₀₁ f₁.1 = f₁.2 := mem_cubeFaceVertices.mp (Finset.mem_sdiff.mp hu₀₁).1
  have hu₀₂f : u₀₂ f₂.1 = f₂.2 := mem_cubeFaceVertices.mp (Finset.mem_sdiff.mp hu₀₂).1
  by_cases hf : f₁ = f₂
  · subst hf
    rcases faceDiff_pair_aux f₁ (c f₁) u₀₁ u₀₂ hu₀₁ hu₀₂ with rfl | rfl
    · exact fun _ ↦ rfl
    · have hn1 := h₁ (some u₀₁)
      have hn2 := h₂ (some (flipFaceBoth f₁.1 u₀₁))
      rw [steinerBary_u0] at hn1 hn2
      have hα1_neg : steinerAlpha1 f₁.1 (flipFaceBoth f₁.1 u₀₁) x =
          -steinerAlpha1 f₁.1 u₀₁ x := by
        dsimp [steinerAlpha1]; rw [flipFaceBoth_add_one, boolSign_not, neg_mul]
      have hα2_neg : steinerAlpha2 f₁.1 (flipFaceBoth f₁.1 u₀₁) x =
          -steinerAlpha2 f₁.1 u₀₁ x := by
        dsimp [steinerAlpha2]; rw [flipFaceBoth_add_two, boolSign_not, neg_mul]
      have hsum0 : steinerAlpha1 f₁.1 u₀₁ x + steinerAlpha2 f₁.1 u₀₁ x = 0 := by
        rw [hα1_neg, hα2_neg] at hn2; linarith
      have hsupp : ∀ v ∉ steinerTet f₁ (flipFaceBoth f₁.1 u₀₁), steinerBary f₁ u₀₁ x v = 0 := by
        intro v hv
        by_cases hv1 : v ∈ steinerTet f₁ u₀₁
        · simp only [steinerTet, Finset.mem_insert, Finset.mem_singleton] at hv1
          rcases hv1 with rfl | rfl | rfl | rfl
          · exact False.elim (hv (Finset.mem_insert_self _ _))
          · rw [steinerBary_u0, hsum0]
          · exfalso; apply hv; simp only [steinerTet, Finset.mem_insert, Finset.mem_singleton]
            right; right; right; rw [flipCubeCoord_add_two_flipFaceBoth]
          · exfalso; apply hv; simp only [steinerTet, Finset.mem_insert, Finset.mem_singleton]
            right; right; left; rw [flipCubeCoord_add_one_flipFaceBoth]
        · exact steinerBary_eq_zero_of_notMem f₁ u₀₁ x hv1
      exact unique_weights_steinerTet hu₀₂f hsupp x (sum_steinerBary f₁ u₀₁ x)
        (eval_steinerBary hu₀₁f x)
  · by_cases hax : f₁.1 = f₂.1
    · have hb_ne : f₂.2 = !f₁.2 := by
        rcases f₁ with ⟨i₁, b₁⟩; rcases f₂ with ⟨i₂, b₂⟩
        dsimp at hax; subst hax; cases b₁ <;> cases b₂ <;> simp_all
      have hneg : steinerAlpha0 f₂ x = -steinerAlpha0 f₁ x := by
        dsimp [steinerAlpha0]; rw [hax, hb_ne, boolSign_not, neg_mul]
      have hα₀ : steinerAlpha0 f₁ x = 0 := by linarith
      have hx_eq : ∀ k : Fin 3, x k = 1 / 2 := fun k ↦ by
        have hk := hb₁.2.1 k; rw [hα₀] at hk; exact sub_eq_zero.mp (abs_nonpos_iff.mp hk)
      intro v; cases v with
      | none => rw [steinerBary_none, steinerBary_none, hα]
      | some w => simp [steinerBary, steinerAlpha0, steinerAlpha1, steinerAlpha2, hx_eq]
    · have hsupp₁ := steinerBary_support_edge hu₀₁f hax h₁ hα.symm
      have hsupp₂_raw := steinerBary_support_edge hu₀₂f (Ne.symm hax) h₂ hα
      have hsupp₂ : ∀ v ∉ ({none, some (edgeVertex f₁ f₂ true),
          some (edgeVertex f₁ f₂ false)} : Finset SteinerVertex),
          steinerBary f₂ u₀₂ x v = 0 := by
        intro v hv
        apply hsupp₂_raw v
        intro hv2; apply hv
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv2 ⊢
        rcases hv2 with rfl | rfl | rfl
        · exact Or.inl rfl
        · right; left; congr 1; ext m
          rcases fin3_three_cases hax m with rfl | rfl | rfl
          · rw [(edgeVertex_props (Ne.symm hax) true).2.1, (edgeVertex_props hax true).1]
          · rw [(edgeVertex_props (Ne.symm hax) true).1, (edgeVertex_props hax true).2.1]
          · rw [otherFin3_comm f₁.1 f₂.1, (edgeVertex_props (Ne.symm hax) true).2.2,
              ← otherFin3_comm f₁.1 f₂.1, (edgeVertex_props hax true).2.2]
        · right; right; congr 1; ext m
          rcases fin3_three_cases hax m with rfl | rfl | rfl
          · rw [(edgeVertex_props (Ne.symm hax) false).2.1, (edgeVertex_props hax false).1]
          · rw [(edgeVertex_props (Ne.symm hax) false).1, (edgeVertex_props hax false).2.1]
          · rw [otherFin3_comm f₁.1 f₂.1, (edgeVertex_props (Ne.symm hax) false).2.2,
              ← otherFin3_comm f₁.1 f₂.1, (edgeVertex_props hax false).2.2]
      exact edge_weights_eq_of_support hax hsupp₁ hsupp₂
        (by rw [steinerBary_none, steinerBary_none, hα])
        (sum_steinerBary f₁ u₀₁ x) (sum_steinerBary f₂ u₀₂ x)
        (eval_steinerBary hu₀₁f x) (eval_steinerBary hu₀₂f x)

/-- Any two subfaces of tetrahedra in `canonicalSteinerTets c` intersect in the convex hull of
their common vertices. -/
theorem inter_convexHull_canonicalSteinerTets (c : CubeCutConfig) :
    ∀ T₁ ∈ canonicalSteinerTets c, ∀ T₂ ∈ canonicalSteinerTets c,
      ∀ s ⊆ T₁, ∀ t ⊆ T₂,
        convexHull ℝ (steinerEmbed '' (s : Set SteinerVertex)) ∩
          convexHull ℝ (steinerEmbed '' (t : Set SteinerVertex)) ⊆
          convexHull ℝ (steinerEmbed '' ((s ∩ t : Finset SteinerVertex) : Set SteinerVertex)) := by
  intro T₁ hT₁ T₂ hT₂ s hs t ht x ⟨hxs, hxt⟩
  rcases canonicalSteinerTet_eq_steinerTet hT₁ with ⟨f₁, u₀₁, hu₀₁, rfl⟩
  rcases canonicalSteinerTet_eq_steinerTet hT₂ with ⟨f₂, u₀₂, hu₀₂, rfl⟩
  have hu₀₁f : u₀₁ f₁.1 = f₁.2 := mem_cubeFaceVertices.mp (Finset.mem_sdiff.mp hu₀₁).1
  have hu₀₂f : u₀₂ f₂.1 = f₂.2 := mem_cubeFaceVertices.mp (Finset.mem_sdiff.mp hu₀₂).1
  rw [mem_convexHull_steinerSubface_iff hu₀₁f hs] at hxs
  rw [mem_convexHull_steinerSubface_iff hu₀₂f ht] at hxt
  rw [mem_convexHull_steinerSubface_iff hu₀₁f (Finset.inter_subset_left.trans hs)]
  have heq := steinerBary_eq_of_nonneg hu₀₁ hu₀₂ hxs.1 hxt.1
  refine ⟨hxs.1, fun v hv ↦ ?_⟩
  rw [Finset.mem_inter, not_and_or] at hv
  rcases hv with hvs | hvt
  · exact hxs.2 v hvs
  · rw [heq v]; exact hxt.2 v hvt

private theorem exists_max_fin3 (g : Fin 3 → ℝ) : ∃ i : Fin 3, ∀ k : Fin 3, g k ≤ g i := by
  rcases le_total (g 0) (g 1) with h01 | h10
  · rcases le_total (g 1) (g 2) with h12 | h21
    · refine ⟨2, fun k ↦ ?_⟩; fin_cases k <;> simp <;> linarith
    · refine ⟨1, fun k ↦ ?_⟩; fin_cases k <;> simp <;> linarith
  · rcases le_total (g 0) (g 2) with h02 | h20
    · refine ⟨2, fun k ↦ ?_⟩; fin_cases k <;> simp <;> linarith
    · refine ⟨0, fun k ↦ ?_⟩; fin_cases k <;> simp <;> linarith

/-- The union of the convex hulls of the 12 tetrahedra in `canonicalSteinerTets c` equals the
unit cube `unitCubeSet`. -/
theorem union_convexHull_canonicalSteinerTets (c : CubeCutConfig) :
    (⋃ T ∈ canonicalSteinerTets c, convexHull ℝ (steinerEmbed '' (T : Set SteinerVertex))) =
      unitCubeSet := by
  apply Set.Subset.antisymm
  · refine Set.iUnion₂_subset fun T _ ↦ convexHull_min ?_ convex_unitCubeSet
    rintro _ ⟨v, _, rfl⟩
    exact steinerEmbed_mem_unitCubeSet v
  · intro x hx
    rw [mem_unitCubeSet] at hx
    rcases exists_max_fin3 (fun k ↦ |x k - 1 / 2|) with ⟨i, hi⟩
    let b : Bool := decide (1 / 2 ≤ x i)
    let f : CubeFace := (i, b)
    have hα₀ : steinerAlpha0 f x = |x i - 1 / 2| := by
      dsimp [steinerAlpha0, f, b, boolSign]
      split_ifs with h
      · rw [one_mul, abs_of_nonneg (sub_nonneg.mpr (of_decide_eq_true h))]
      · have hlt : x i - 1 / 2 < 0 :=
          sub_neg.mpr (lt_of_not_ge (of_decide_eq_false (Bool.eq_false_iff.mpr h)))
        rw [neg_one_mul, abs_of_neg hlt]
    have hcube_bound : |x i - 1 / 2| ≤ 1 / 2 := by
      rcases hx i with ⟨hx0, hx1⟩; exact abs_le.mpr ⟨by linarith, by linarith⟩
    rcases exists_mem_sdiff_cubeFaceCut f (c f) with ⟨v₀, hv₀⟩
    have hv₁ : flipFaceBoth i v₀ ∈ cubeFaceVertices f \ cubeFaceCut f (c f) :=
      flipFaceBoth_mem_sdiff_aux f (c f) v₀ hv₀
    have exists_u0 : ∃ u₀ ∈ cubeFaceVertices f \ cubeFaceCut f (c f),
        0 ≤ steinerAlpha1 i u₀ x + steinerAlpha2 i u₀ x := by
      rcases le_total 0 (steinerAlpha1 i v₀ x + steinerAlpha2 i v₀ x) with hpos | hneg
      · exact ⟨v₀, hv₀, hpos⟩
      · refine ⟨flipFaceBoth i v₀, hv₁, ?_⟩
        dsimp [steinerAlpha1, steinerAlpha2]
        rw [flipFaceBoth_add_one, flipFaceBoth_add_two, boolSign_not, boolSign_not]
        dsimp [steinerAlpha1, steinerAlpha2] at hneg
        linarith
    rcases exists_u0 with ⟨u₀, hu₀, hα12⟩
    have hu₀f : u₀ f.1 = f.2 := mem_cubeFaceVertices.mp (Finset.mem_sdiff.mp hu₀).1
    have hnonneg : ∀ v : SteinerVertex, 0 ≤ steinerBary f u₀ x v := by
      intro v
      by_cases hv : v ∈ steinerTet f u₀
      · simp only [steinerTet, Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with rfl | rfl | rfl | rfl
        · rw [steinerBary_none, hα₀]; linarith
        · rw [steinerBary_u0]; exact hα12
        · rw [steinerBary_u1, hα₀]
          have h1 : steinerAlpha1 i u₀ x ≤ |x (i + 1) - 1 / 2| := by
            dsimp [steinerAlpha1]
            calc boolSign (u₀ (i + 1)) * (x (i + 1) - 1 / 2)
                ≤ |boolSign (u₀ (i + 1)) * (x (i + 1) - 1 / 2)| := le_abs_self _
              _ = |x (i + 1) - 1 / 2| := by rw [abs_mul, boolSign_abs, one_mul]
          linarith [hi (i + 1)]
        · rw [steinerBary_u2, hα₀]
          have h2 : steinerAlpha2 i u₀ x ≤ |x (i + 2) - 1 / 2| := by
            dsimp [steinerAlpha2]
            calc boolSign (u₀ (i + 2)) * (x (i + 2) - 1 / 2)
                ≤ |boolSign (u₀ (i + 2)) * (x (i + 2) - 1 / 2)| := le_abs_self _
              _ = |x (i + 2) - 1 / 2| := by rw [abs_mul, boolSign_abs, one_mul]
          linarith [hi (i + 2)]
      · exact (steinerBary_eq_zero_of_notMem f u₀ x hv).ge
    let B : Finset CubeVertex := insert u₀ (cubeFaceCut f (c f))
    have hBc : B ∈ cubeBoundaryTriangles c :=
      (mem_cubeBoundaryTriangles_iff c B).mpr
        ⟨f, (mem_cubeFaceTriangles_iff f (c f) B).mpr ⟨u₀, hu₀, rfl⟩⟩
    have hTmem : steinerTet f u₀ ∈ canonicalSteinerTets c := by
      rw [← coneOverBoundaryTri_eq_steinerTet hu₀]
      exact mem_canonicalSteinerTets.mpr ⟨B, hBc, rfl⟩
    have hxin : x ∈ convexHull ℝ (steinerEmbed '' (steinerTet f u₀ : Set SteinerVertex)) := by
      rw [mem_convexHull_steinerSubface_iff hu₀f Finset.Subset.rfl]
      exact ⟨hnonneg, fun v hv ↦ steinerBary_eq_zero_of_notMem f u₀ x hv⟩
    exact Set.mem_iUnion₂.mpr ⟨steinerTet f u₀, hTmem, hxin⟩

/-! ### 4. Canonical 12-Tetrahedron Steiner Decomposition Constructor -/

/-- Canonical 12-tetrahedron interior Steiner decomposition of the unit cube conforming to any
exterior face-cut configuration `c : CubeCutConfig`. -/
noncomputable def canonicalSteinerDecomposition (c : CubeCutConfig) :
    CubeSteinerDecomposition c where
  tets := canonicalSteinerTets c
  card_tets := card_canonicalSteinerTets c
  card_eq_four := fun _ hT ↦ card_eq_four_of_mem_canonicalSteinerTets hT
  edges_allowed := edges_allowed_canonicalSteinerTets c
  boundary_covered := boundary_covered_canonicalSteinerTets c
  affineIndependent := affineIndependent_canonicalSteinerTets c
  inter_convexHull := inter_convexHull_canonicalSteinerTets c
  union_convexHull := union_convexHull_canonicalSteinerTets c

@[simp]
theorem canonicalSteinerDecomposition_tets (c : CubeCutConfig) :
    (canonicalSteinerDecomposition c).tets = canonicalSteinerTets c := by
  simp [canonicalSteinerDecomposition]

/-- The underlying geometric space of the simplicial complex of
`canonicalSteinerDecomposition c` equals `unitCubeSet`. -/
theorem canonicalSteinerDecomposition_simplicialComplex_space (c : CubeCutConfig) :
    (canonicalSteinerDecomposition c).toSimplicialComplex.space = unitCubeSet :=
  (canonicalSteinerDecomposition c).toSimplicialComplex_space

/-- Lifting `canonicalSteinerDecomposition c` along `A` covers the affine hexahedron
`A '' unitCubeSet`. -/
theorem canonicalSteinerDecomposition_toAffineSimplicialComplex_space (c : CubeCutConfig)
    (A : Euclid3 ≃ᵃ[ℝ] Euclid3) :
    ((canonicalSteinerDecomposition c).toAffineSimplicialComplex A).space = A '' unitCubeSet :=
  (canonicalSteinerDecomposition c).toAffineSimplicialComplex_space A

/-- Every exterior face-cut configuration `c : CubeCutConfig` admits a 12-tetrahedron interior
Steiner decomposition of the unit cube. -/
theorem nonempty_cubeSteinerDecomposition (c : CubeCutConfig) :
    Nonempty (CubeSteinerDecomposition c) :=
  ⟨canonicalSteinerDecomposition c⟩

end Papers.arxiv_2208_07128
