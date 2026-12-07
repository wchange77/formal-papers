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

public import Papers.arxiv_2208_07128.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Cube / Hexahedron Geometry, Parity, Cuts, and Decomposition Carriers

This module defines the combinatorial and Euclidean cube/hexahedron carriers and tetrahedral
decomposition structures for Timalsina and Knepley, *Tetrahedralization of a Hexahedral Mesh*
(`arXiv:2208.07128v1`), under standard Lean axioms:

1. **Unit Cube / Hexahedron Geometry, Parity, and Cuts (`CubeVertex`, `CubeFace`)**:
   - `CubeVertex := Fin 3 → Bool`, `cubeEmbed` into `Euclid3`, `stdPrismToCube`, `unitCubeSet`,
     vertex parity (`cubeVertexParity`), 12 original cube edges, 6 square faces, rising/falling
     diagonals (`cubeFaceCut`), 12 boundary triangles, 4 main space diagonals, and opposite/single
     face flip operations.
2. **Partial Face-Cut Configurations (`PartialCubeCutConfig`)**:
   - Predetermined face subsets (`cutFaces`, `numCuts`), extensions (`ExtendsTo`), and opposite-pair
     predicates (`HasPredeterminedSameOpp`, `HasPredeterminedDiffOpp`).
3. **Cube Tetrahedral Decompositions (`CubeTetDecomposition`, `CubePrismDecomposition`,
   `CubeFiveTetDecomposition`, `CubeSteinerDecomposition`, `HexElementResult`)**:
   - General vertex-preserving, 6-tetrahedron prism, 5-tetrahedron, and 12-tetrahedron Steiner
     decompositions, tagged union `HexElementResult`, and affine transport
     `toAffineSimplicialComplex` to arbitrary parallelepiped hexahedra `A '' unitCubeSet`.
-/

public section

namespace Papers.arxiv_2208_07128

open Finset Set

/-! ### 1. Cube / Hexahedron Geometry, Parity, and Face Cuts -/

/-- A vertex of the unit cube $\{0, 1\}^3$, represented as `Fin 3 → Bool`. -/
abbrev CubeVertex : Type := Fin 3 → Bool

theorem card_cubeVertex : Fintype.card CubeVertex = 8 := by decide

/-- Geometric embedding of `CubeVertex` into $[0, 1]^3 \subset \mathbb{R}^3$. -/
def cubeEmbed (v : CubeVertex) : Euclid3 :=
  ofFnEuclid3 (fun i ↦ if v i then 1 else 0)

@[simp]
theorem cubeEmbed_apply (v : CubeVertex) (i : Fin 3) :
    cubeEmbed v i = if v i then 1 else 0 := by
  simp [cubeEmbed]

theorem cubeEmbed_injective : Function.Injective cubeEmbed := by
  intro u v h
  ext i
  have hi := congrArg (fun x : Euclid3 ↦ x i) h
  simp only [cubeEmbed_apply] at hi
  cases hu : u i <;> cases hv : v i <;>
    simp only [hu, hv] at hi <;>
    first | rfl | norm_num at hi

/-- Embedding of the reference prism vertices into the vertices of the unit cube
$\{(x_0, x_1, x_2) \mid 0 \le x_1 \le x_0 \le 1\}$. -/
@[expose] def stdPrismToCube (v : PrismVertex) : CubeVertex :=
  match v.1 with
  | 0 => ![false, false, v.2]
  | 1 => ![true, false, v.2]
  | 2 => ![true, true, v.2]

theorem stdPrismToCube_injective : Function.Injective stdPrismToCube := by
  decide

@[simp]
theorem cubeEmbed_stdPrismToCube (v : PrismVertex) :
    cubeEmbed (stdPrismToCube v) = prismEmbed v := by
  rcases v with ⟨i, b⟩
  apply PiLp.ext
  intro j
  fin_cases i <;> fin_cases j <;> cases b <;> simp [cubeEmbed, stdPrismToCube]

@[simp]
theorem cubeEmbed_stdPrism (v : PrismVertex) :
    cubeEmbed (match v.1 with
      | 0 => ![false, false, v.2]
      | 1 => ![true, false, v.2]
      | 2 => ![true, true, v.2]) = prismEmbed v :=
  cubeEmbed_stdPrismToCube v

/-- The unit cube $[0, 1]^3 \subset \mathbb{R}^3$. -/
def unitCubeSet : Set Euclid3 :=
  {x | ∀ i : Fin 3, 0 ≤ x i ∧ x i ≤ 1}

@[simp]
theorem mem_unitCubeSet {x : Euclid3} :
    x ∈ unitCubeSet ↔ ∀ i : Fin 3, 0 ≤ x i ∧ x i ≤ 1 := by
  simp [unitCubeSet]

theorem cubeEmbed_mem_unitCubeSet (v : CubeVertex) : cubeEmbed v ∈ unitCubeSet := by
  intro i
  simp only [cubeEmbed_apply]
  split_ifs <;> constructor <;> norm_num

theorem convex_unitCubeSet : Convex ℝ unitCubeSet := by
  intro x hx y hy a b ha hb hab i
  rcases hx i with ⟨hx0, hx1⟩
  rcases hy i with ⟨hy0, hy1⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨by nlinarith, ?_⟩
  calc a * x i + b * y i ≤ a * 1 + b * 1 := by nlinarith
    _ = 1 := by linarith

/-- Parity $(v_0 \oplus v_1 \oplus v_2) \in \mathrm{Bool}$ of a cube vertex $v \in \{0, 1\}^3$. -/
@[expose] def cubeVertexParity (v : CubeVertex) : Bool :=
  Bool.xor (Bool.xor (v 0) (v 1)) (v 2)

/-- The 4 cube vertices of a given parity $p \in \mathrm{Bool}$ (forming the vertices of an
inscribed regular tetrahedron). -/
@[expose] def parityCubeVertices (p : Bool) : Finset CubeVertex :=
  Finset.univ.filter (fun v ↦ cubeVertexParity v = p)

@[simp]
theorem mem_parityCubeVertices {p : Bool} {v : CubeVertex} :
    v ∈ parityCubeVertices p ↔ cubeVertexParity v = p := by
  simp [parityCubeVertices]

@[simp]
theorem card_parityCubeVertices (p : Bool) : (parityCubeVertices p).card = 4 := by
  cases p <;> decide

/-- Hamming distance between two cube vertices $u, v \in \{0, 1\}^3$. -/
@[expose] def cubeHammingDist (u v : CubeVertex) : ℕ :=
  (Finset.univ.filter (fun i : Fin 3 ↦ u i ≠ v i)).card

/-- The 12 original (unsplit) edges of the unit cube, connecting pairs of vertices at Hamming
distance 1. -/
@[expose] def cubeOrigEdges : Finset (Finset CubeVertex) :=
  Finset.univ.biUnion fun u : CubeVertex ↦
    (Finset.univ.filter (fun v : CubeVertex ↦ cubeHammingDist u v = 1)).image (fun v ↦ {u, v})

@[simp]
theorem card_cubeOrigEdges : cubeOrigEdges.card = 12 := by decide

/-- A square face of the unit cube: `(i, b)` is the face $\{x \in [0, 1]^3 \mid x_i = b\}$ with
normal axis $i \in \mathrm{Fin}\, 3$ and coordinate value $b \in \mathrm{Bool}$. -/
abbrev CubeFace : Type := Fin 3 × Bool

theorem card_cubeFace : Fintype.card CubeFace = 6 := by decide

/-- The opposite face `(f.1, !f.2)` of a cube face `f`. -/
@[expose] def oppCubeFace (f : CubeFace) : CubeFace :=
  (f.1, !f.2)

@[simp]
theorem oppCubeFace_oppCubeFace (f : CubeFace) : oppCubeFace (oppCubeFace f) = f := by
  rcases f with ⟨i, b⟩
  simp [oppCubeFace]

@[simp]
theorem oppCubeFace_ne_self (f : CubeFace) : oppCubeFace f ≠ f := by
  revert f
  decide

/-- The 4 vertices of the unit cube lying on face `f = (i, b)`. -/
@[expose] def cubeFaceVertices (f : CubeFace) : Finset CubeVertex :=
  Finset.univ.filter (fun v ↦ v f.1 = f.2)

@[simp]
theorem mem_cubeFaceVertices {f : CubeFace} {v : CubeVertex} :
    v ∈ cubeFaceVertices f ↔ v f.1 = f.2 := by
  simp [cubeFaceVertices]

@[simp]
theorem card_cubeFaceVertices (f : CubeFace) : (cubeFaceVertices f).card = 4 := by
  revert f
  decide

/-- The vertex parity selected by orientation `o` on cube face `f = (i, b)`:
- `rising` (`R`) selects vertices of parity `b`, i.e., `v (i + 1) = v (i + 2)` (so the diagonal
  on `(i, false)` and the diagonal on `(i, true)` with the same orientation are parallel),
- `falling` (`F`) selects vertices of parity `!b`, i.e., `v (i + 1) ≠ v (i + 2)`. -/
@[expose] def cubeFaceCutParity (f : CubeFace) (o : CutOrientation) : Bool :=
  match o with
  | .rising => f.2
  | .falling => !f.2

@[simp]
theorem cubeFaceCutParity_rising (f : CubeFace) :
    cubeFaceCutParity f .rising = f.2 := rfl

@[simp]
theorem cubeFaceCutParity_falling (f : CubeFace) :
    cubeFaceCutParity f .falling = !f.2 := rfl

@[simp]
theorem cubeFaceCutParity_flip (f : CubeFace) (o : CutOrientation) :
    cubeFaceCutParity f o.flip = !cubeFaceCutParity f o := by
  cases o <;> cases h : f.2 <;> simp [cubeFaceCutParity, h]

/-- The 2-vertex diagonal face cut on cube face `f` with orientation `o`. -/
@[expose] def cubeFaceCut (f : CubeFace) (o : CutOrientation) : Finset CubeVertex :=
  (cubeFaceVertices f).filter (fun v ↦ cubeVertexParity v = cubeFaceCutParity f o)

@[simp]
theorem mem_cubeFaceCut {f : CubeFace} {o : CutOrientation} {v : CubeVertex} :
    v ∈ cubeFaceCut f o ↔ v f.1 = f.2 ∧ cubeVertexParity v = cubeFaceCutParity f o := by
  simp [cubeFaceCut]

@[simp]
theorem card_cubeFaceCut (f : CubeFace) (o : CutOrientation) :
    (cubeFaceCut f o).card = 2 := by
  revert f o
  decide

theorem cubeFaceCut_subset_faceVertices (f : CubeFace) (o : CutOrientation) :
    cubeFaceCut f o ⊆ cubeFaceVertices f :=
  Finset.filter_subset _ _

theorem cubeFaceCut_subset_parityCubeVertices (f : CubeFace) (o : CutOrientation) :
    cubeFaceCut f o ⊆ parityCubeVertices (cubeFaceCutParity f o) := by
  intro v hv
  rw [mem_parityCubeVertices]
  exact (mem_cubeFaceCut.mp hv).2

/-- On any cube face `f = (i, b)`, the rising diagonal connects the two vertices where the remaining
two coordinates agree (`v (i + 1) = v (i + 2)`), so rising diagonals on opposite faces `(i, false)`
and `(i, true)` are parallel. -/
theorem mem_cubeFaceCut_rising_iff (f : CubeFace) {v : CubeVertex}
    (hv : v ∈ cubeFaceVertices f) :
    v ∈ cubeFaceCut f .rising ↔ v (f.1 + 1) = v (f.1 + 2) := by
  revert f v hv
  decide

/-- On opposite faces `(i, false)` and `(i, true)`, the face cuts have the same orientation if and
only if they select opposite vertex parities (parallel diagonals across the cube). -/
theorem opp_same_orientation_iff_cutParity_ne (i : Fin 3) (o₁ o₂ : CutOrientation) :
    o₁ = o₂ ↔ cubeFaceCutParity (i, false) o₁ ≠ cubeFaceCutParity (i, true) o₂ := by
  revert i o₁ o₂
  decide

/-- On opposite faces `(i, false)` and `(i, true)`, the face cuts have different orientations if and
only if they select the same vertex parity (crossed diagonals belonging to the same inscribed
regular tetrahedron). -/
theorem opp_diff_orientation_iff_cutParity_eq (i : Fin 3) (o₁ o₂ : CutOrientation) :
    o₁ ≠ o₂ ↔ cubeFaceCutParity (i, false) o₁ = cubeFaceCutParity (i, true) o₂ := by
  revert i o₁ o₂
  decide

/-- Two face cuts on adjacent cube faces (`f₁.1 ≠ f₂.1`) share a common cube vertex if and only if
they select the same vertex parity. -/
theorem adj_cubeFaceCut_inter_nonempty_iff {f₁ f₂ : CubeFace} (hadj : f₁.1 ≠ f₂.1)
    (o₁ o₂ : CutOrientation) :
    (cubeFaceCut f₁ o₁ ∩ cubeFaceCut f₂ o₂).Nonempty ↔
      cubeFaceCutParity f₁ o₁ = cubeFaceCutParity f₂ o₂ := by
  revert f₁ f₂ hadj o₁ o₂
  decide

theorem cubeFaceCut_injective_face :
    ∀ f₁ f₂ : CubeFace, ∀ o₁ o₂ : CutOrientation,
      cubeFaceCut f₁ o₁ = cubeFaceCut f₂ o₂ → f₁ = f₂ := by
  decide

/-- An assignment of rising or falling cut orientations to all 6 faces of the cube. -/
abbrev CubeCutConfig : Type := CubeFace → CutOrientation

theorem card_cubeCutConfig : Fintype.card CubeCutConfig = 64 := by decide

/-- The 6 exterior face-cut diagonals determined by `c : CubeCutConfig`. -/
@[expose] def cubeConfigCuts (c : CubeCutConfig) : Finset (Finset CubeVertex) :=
  Finset.univ.image (fun f : CubeFace ↦ cubeFaceCut f (c f))

@[simp]
theorem card_cubeConfigCuts (c : CubeCutConfig) : (cubeConfigCuts c).card = 6 := by
  rw [cubeConfigCuts, Finset.card_image_of_injective]
  · exact card_cubeFace
  · intro f₁ f₂ h
    exact cubeFaceCut_injective_face f₁ f₂ (c f₁) (c f₂) h

/-- The 2 triangles on cube face `f` formed by splitting `f` along `cubeFaceCut f o`. -/
@[expose] def cubeFaceTriangles (f : CubeFace) (o : CutOrientation) : Finset (Finset CubeVertex) :=
  (cubeFaceVertices f \ cubeFaceCut f o).image (fun w ↦ insert w (cubeFaceCut f o))

@[simp]
theorem card_cubeFaceTriangles (f : CubeFace) (o : CutOrientation) :
    (cubeFaceTriangles f o).card = 2 := by
  revert f o
  decide

theorem disjoint_cubeFaceTriangles :
    ∀ f₁ f₂ : CubeFace, f₁ ≠ f₂ → ∀ o₁ o₂ : CutOrientation,
      Disjoint (cubeFaceTriangles f₁ o₁) (cubeFaceTriangles f₂ o₂) := by
  decide

/-- The 12 exterior boundary triangles of the unit cube under configuration `c : CubeCutConfig`. -/
@[expose] def cubeBoundaryTriangles (c : CubeCutConfig) : Finset (Finset CubeVertex) :=
  Finset.univ.biUnion (fun f : CubeFace ↦ cubeFaceTriangles f (c f))

@[simp]
theorem card_cubeBoundaryTriangles (c : CubeCutConfig) :
    (cubeBoundaryTriangles c).card = 12 := by
  rw [cubeBoundaryTriangles, Finset.card_biUnion]
  · simp [card_cubeFaceTriangles]
  · intro f₁ _ f₂ _ hne
    exact disjoint_cubeFaceTriangles f₁ f₂ hne (c f₁) (c f₂)

/-- The 4 main space diagonals of the unit cube, connecting each vertex `v` to its antipode
`fun i ↦ !v i`. -/
@[expose] def cubeSpaceDiagonals : Finset (Finset CubeVertex) :=
  Finset.univ.image (fun v : CubeVertex ↦ {v, fun i ↦ !v i})

@[simp]
theorem card_cubeSpaceDiagonals : cubeSpaceDiagonals.card = 4 := by decide

/-- Opposite faces `(i, false)` and `(i, true)` along axis `i` have the same cut orientation. -/
@[expose] def HasSameOppOrientation (c : CubeCutConfig) (i : Fin 3) : Prop :=
  c (i, false) = c (i, true)

instance (c : CubeCutConfig) (i : Fin 3) : Decidable (HasSameOppOrientation c i) :=
  inferInstanceAs (Decidable (_ = _))

@[simp]
theorem hasSameOppOrientation_iff (c : CubeCutConfig) (i : Fin 3) :
    HasSameOppOrientation c i ↔ c (i, false) = c (i, true) := Iff.rfl

/-- Opposite faces `(i, false)` and `(i, true)` along axis `i` have different cut orientations. -/
@[expose] def HasDiffOppOrientation (c : CubeCutConfig) (i : Fin 3) : Prop :=
  c (i, false) ≠ c (i, true)

instance (c : CubeCutConfig) (i : Fin 3) : Decidable (HasDiffOppOrientation c i) :=
  inferInstanceAs (Decidable (_ ≠ _))

@[simp]
theorem hasDiffOppOrientation_iff (c : CubeCutConfig) (i : Fin 3) :
    HasDiffOppOrientation c i ↔ c (i, false) ≠ c (i, true) := Iff.rfl

/-- Flip the cut orientations of both faces `(i, false)` and `(i, true)` in an opposite pair. -/
@[expose] def flipOppositePair (i : Fin 3) (c : CubeCutConfig) : CubeCutConfig :=
  fun f ↦ if f.1 = i then (c f).flip else c f

@[simp]
theorem flipOppositePair_apply (i : Fin 3) (c : CubeCutConfig) (f : CubeFace) :
    flipOppositePair i c f = if f.1 = i then (c f).flip else c f := rfl

@[simp]
theorem flipOppositePair_flipOppositePair (i : Fin 3) (c : CubeCutConfig) :
    flipOppositePair i (flipOppositePair i c) = c := by
  ext f
  simp only [flipOppositePair_apply]
  split_ifs <;> simp

/-- Flip the cut orientation of a single face `f₀` of the cube. -/
@[expose] def flipSingleFace (f₀ : CubeFace) (c : CubeCutConfig) : CubeCutConfig :=
  fun f ↦ if f = f₀ then (c f).flip else c f

@[simp]
theorem flipSingleFace_apply (f₀ : CubeFace) (c : CubeCutConfig) (f : CubeFace) :
    flipSingleFace f₀ c f = if f = f₀ then (c f).flip else c f := rfl

@[simp]
theorem flipSingleFace_flipSingleFace (f₀ : CubeFace) (c : CubeCutConfig) :
    flipSingleFace f₀ (flipSingleFace f₀ c) = c := by
  ext f
  simp only [flipSingleFace_apply]
  split_ifs <;> simp

/-! ### 2. Partial (Predetermined) Face-Cut Configurations -/

/-- A partial (predetermined) face-cut configuration on the unit cube, assigning `some o` to each
predetermined face and `none` to each uncut face. -/
abbrev PartialCubeCutConfig : Type := CubeFace → Option CutOrientation

/-- The subset of cube faces whose cut orientation is predetermined in `p`. -/
@[expose] def PartialCubeCutConfig.cutFaces (p : PartialCubeCutConfig) : Finset CubeFace :=
  Finset.univ.filter (fun f ↦ (p f).isSome)

@[simp]
theorem PartialCubeCutConfig.mem_cutFaces {p : PartialCubeCutConfig} {f : CubeFace} :
    f ∈ p.cutFaces ↔ (p f).isSome := by
  simp [PartialCubeCutConfig.cutFaces]

/-- The number $N \in \{0, \dots, 6\}$ of predetermined face cuts in `p`. -/
@[expose] def PartialCubeCutConfig.numCuts (p : PartialCubeCutConfig) : ℕ :=
  p.cutFaces.card

@[simp]
theorem PartialCubeCutConfig.numCuts_le_six (p : PartialCubeCutConfig) :
    p.numCuts ≤ 6 := by
  simpa [PartialCubeCutConfig.numCuts] using Finset.card_le_univ p.cutFaces

/-- A total configuration `c : CubeCutConfig` extends a partial configuration `p` if `c` agrees
with `p` on every predetermined face. -/
@[expose] def PartialCubeCutConfig.ExtendsTo (p : PartialCubeCutConfig)
    (c : CubeCutConfig) : Prop :=
  ∀ f : CubeFace, ∀ o : CutOrientation, p f = some o → c f = o

@[simp]
theorem PartialCubeCutConfig.extendsTo_iff (p : PartialCubeCutConfig) (c : CubeCutConfig) :
    p.ExtendsTo c ↔ ∀ f : CubeFace, ∀ o : CutOrientation, p f = some o → c f = o := Iff.rfl

/-- Both opposite faces along axis `i` are predetermined in `p` with the same orientation. -/
@[expose] def PartialCubeCutConfig.HasPredeterminedSameOpp
    (p : PartialCubeCutConfig) (i : Fin 3) : Prop :=
  ∃ o : CutOrientation, p (i, false) = some o ∧ p (i, true) = some o

theorem PartialCubeCutConfig.hasSameOppOrientation_of_extendsTo
    {p : PartialCubeCutConfig} {c : CubeCutConfig} {i : Fin 3}
    (hext : p.ExtendsTo c) (hsame : p.HasPredeterminedSameOpp i) :
    HasSameOppOrientation c i := by
  rcases hsame with ⟨o, h0, h1⟩
  rw [HasSameOppOrientation, hext (i, false) o h0, hext (i, true) o h1]

/-- Both opposite faces along axis `i` are predetermined in `p` with different orientations. -/
@[expose] def PartialCubeCutConfig.HasPredeterminedDiffOpp
    (p : PartialCubeCutConfig) (i : Fin 3) : Prop :=
  ∃ o₁ o₂ : CutOrientation, o₁ ≠ o₂ ∧ p (i, false) = some o₁ ∧ p (i, true) = some o₂

theorem PartialCubeCutConfig.hasDiffOppOrientation_of_extendsTo
    {p : PartialCubeCutConfig} {c : CubeCutConfig} {i : Fin 3}
    (hext : p.ExtendsTo c) (hdiff : p.HasPredeterminedDiffOpp i) :
    HasDiffOppOrientation c i := by
  rcases hdiff with ⟨o₁, o₂, hne, h0, h1⟩
  rw [HasDiffOppOrientation, hext (i, false) o₁ h0, hext (i, true) o₂ h1]
  exact hne

/-! ### 3. Cube Tetrahedral Decomposition Structures (6-Tet, 5-Tet, and 12-Tet Steiner) -/

/-- A vertex-preserving tetrahedral decomposition of the unit cube conforming to exterior face-cut
configuration `c : CubeCutConfig` without additional Steiner vertices. -/
structure CubeTetDecomposition (c : CubeCutConfig) where
  /-- The finite family of tetrahedra, each represented as a 4-element subset of `CubeVertex`. -/
  tets : Finset (Finset CubeVertex)
  /-- Every tetrahedron has 4 vertices. -/
  card_eq_four : ∀ T ∈ tets, T.card = 4
  /-- Every 2-vertex edge of a tetrahedron lying on an exterior face `f` is either an original
  cube edge or the chosen diagonal `cubeFaceCut f (c f)`. -/
  boundary_edges_conform :
    ∀ T ∈ tets, ∀ f : CubeFace, ∀ e ⊆ T, e ⊆ cubeFaceVertices f → e.card = 2 →
      e ∈ cubeOrigEdges ∨ e = cubeFaceCut f (c f)
  /-- Every one of the 12 boundary triangles of the split cube is a face of some tetrahedron. -/
  boundary_covered : ∀ B ∈ cubeBoundaryTriangles c, ∃ T ∈ tets, B ⊆ T
  /-- The 4 embedded vertices of each tetrahedron are affinely independent in $\mathbb{R}^3$. -/
  affineIndependent :
    ∀ T ∈ tets, AffineIndependent ℝ ((↑) : ↥(T.image cubeEmbed : Set Euclid3) → Euclid3)
  /-- Any two faces of the tetrahedra intersect in the convex hull of their common vertices. -/
  inter_convexHull :
    ∀ T₁ ∈ tets, ∀ T₂ ∈ tets, ∀ s ⊆ T₁, ∀ t ⊆ T₂,
      convexHull ℝ (cubeEmbed '' (s : Set CubeVertex)) ∩
        convexHull ℝ (cubeEmbed '' (t : Set CubeVertex)) ⊆
        convexHull ℝ (cubeEmbed '' ((s ∩ t : Finset CubeVertex) : Set CubeVertex))
  /-- The union of the convex hulls of the tetrahedra equals `unitCubeSet`. -/
  union_convexHull :
    (⋃ T ∈ tets, convexHull ℝ (cubeEmbed '' (T : Set CubeVertex))) = unitCubeSet

/-- The geometric simplicial complex in $\mathbb{R}^3$ associated with a `CubeTetDecomposition`. -/
noncomputable def CubeTetDecomposition.toSimplicialComplex {c : CubeCutConfig}
    (D : CubeTetDecomposition c) : Geometry.SimplicialComplex ℝ Euclid3 :=
  simplicialComplexOfEmbeddedTets cubeEmbed cubeEmbed_injective D.tets
    D.affineIndependent D.inter_convexHull

/-- The underlying space of the simplicial complex of a `CubeTetDecomposition` is `unitCubeSet`. -/
@[simp]
theorem CubeTetDecomposition.toSimplicialComplex_space {c : CubeCutConfig}
    (D : CubeTetDecomposition c) :
    D.toSimplicialComplex.space = unitCubeSet := by
  rw [CubeTetDecomposition.toSimplicialComplex, simplicialComplexOfEmbeddedTets_space,
    D.union_convexHull]

/-- Lift a `CubeTetDecomposition c` along any affine equivalence `A : Euclid3 ≃ᵃ[ℝ] Euclid3`
to triangulate an arbitrary non-degenerate parallelepiped hexahedron `A '' unitCubeSet`. -/
noncomputable def CubeTetDecomposition.toAffineSimplicialComplex {c : CubeCutConfig}
    (D : CubeTetDecomposition c) (A : Euclid3 ≃ᵃ[ℝ] Euclid3) :
    Geometry.SimplicialComplex ℝ Euclid3 :=
  simplicialComplexMapAffine A D.toSimplicialComplex

@[simp]
theorem CubeTetDecomposition.toAffineSimplicialComplex_space {c : CubeCutConfig}
    (D : CubeTetDecomposition c) (A : Euclid3 ≃ᵃ[ℝ] Euclid3) :
    (D.toAffineSimplicialComplex A).space = A '' unitCubeSet := by
  rw [CubeTetDecomposition.toAffineSimplicialComplex, simplicialComplexMapAffine_space,
    D.toSimplicialComplex_space]

/-- A 6-tetrahedron prism decomposition of the unit cube conforming to `c : CubeCutConfig`:
the cube is split across a pair of opposite faces with matching cut orientation (`divAxis`) and
triangulated into 6 tetrahedra sharing a single main space diagonal (`mainDiag`). -/
structure CubePrismDecomposition (c : CubeCutConfig) extends CubeTetDecomposition c where
  /-- The decomposition consists of 6 tetrahedra (3 in each prism). -/
  card_tets : tets.card = 6
  /-- The normal axis of the opposite face pair whose matching cuts define the diagonal dividing
  plane into two triangular prisms. -/
  divAxis : Fin 3
  /-- The opposite faces along `divAxis` have the same cut orientation. -/
  same_opp : HasSameOppOrientation c divAxis
  /-- The shared main space diagonal of the cube serving as the interior face cut of both prisms. -/
  mainDiag : Finset CubeVertex
  /-- `mainDiag` is one of the 4 space diagonals of the cube. -/
  mainDiag_mem : mainDiag ∈ cubeSpaceDiagonals
  /-- Every 2-element edge of every tetrahedron is an original cube edge, a chosen exterior face
  cut, or the single shared `mainDiag`. -/
  edges_allowed :
    ∀ T ∈ tets, ∀ e ⊆ T, e.card = 2 → e ∈ cubeOrigEdges ∪ cubeConfigCuts c ∪ {mainDiag}

theorem CubePrismDecomposition.toSimplicialComplex_space {c : CubeCutConfig}
    (D : CubePrismDecomposition c) :
    D.toCubeTetDecomposition.toSimplicialComplex.space = unitCubeSet :=
  D.toCubeTetDecomposition.toSimplicialComplex_space

/-- A 5-tetrahedron decomposition of the unit cube conforming to `c : CubeCutConfig` (four corner
tetrahedra plus one central regular tetrahedron, using zero interior space diagonals). -/
structure CubeFiveTetDecomposition (c : CubeCutConfig) extends CubeTetDecomposition c where
  /-- The decomposition consists of 5 tetrahedra. -/
  card_tets : tets.card = 5
  /-- Every 2-element edge of every tetrahedron is an original cube edge or one of the 6 exterior
  face cuts (no interior space diagonal is used). -/
  edges_allowed :
    ∀ T ∈ tets, ∀ e ⊆ T, e.card = 2 → e ∈ cubeOrigEdges ∪ cubeConfigCuts c

theorem CubeFiveTetDecomposition.toSimplicialComplex_space {c : CubeCutConfig}
    (D : CubeFiveTetDecomposition c) :
    D.toCubeTetDecomposition.toSimplicialComplex.space = unitCubeSet :=
  D.toCubeTetDecomposition.toSimplicialComplex_space

/-- Vertex carrier for the 12-tetrahedron Steiner decomposition: `none` represents the interior
Steiner point $P = (1/2, 1/2, 1/2)$, and `some v` represents an original cube vertex
$v \in \{0, 1\}^3$. -/
abbrev SteinerVertex : Type := Option CubeVertex

theorem card_steinerVertex : Fintype.card SteinerVertex = 9 := by decide

/-- The interior Steiner point $P = (1/2, 1/2, 1/2) \in [0, 1]^3$. -/
noncomputable def steinerCenter : Euclid3 :=
  mkEuclid3 (1 / 2) (1 / 2) (1 / 2)

@[simp]
theorem steinerCenter_apply (i : Fin 3) : steinerCenter i = (1 / 2 : ℝ) := by
  fin_cases i <;> simp [steinerCenter]

theorem steinerCenter_mem_unitCubeSet : steinerCenter ∈ unitCubeSet := by
  intro i
  simp only [steinerCenter_apply]
  constructor <;> norm_num

/-- Geometric embedding of `SteinerVertex` into $[0, 1]^3 \subset \mathbb{R}^3$. -/
noncomputable def steinerEmbed : SteinerVertex → Euclid3
  | none => steinerCenter
  | some v => cubeEmbed v

@[simp]
theorem steinerEmbed_none : steinerEmbed none = steinerCenter := by
  simp [steinerEmbed]

@[simp]
theorem steinerEmbed_some (v : CubeVertex) : steinerEmbed (some v) = cubeEmbed v := by
  simp [steinerEmbed]

theorem steinerEmbed_injective : Function.Injective steinerEmbed := by
  intro u₁ u₂ h
  cases u₁ with
  | none =>
    cases u₂ with
    | none => rfl
    | some v =>
      exfalso
      have h0 := congrArg (fun x : Euclid3 ↦ x 0) h
      simp only [steinerEmbed_none, steinerEmbed_some, steinerCenter_apply, cubeEmbed_apply] at h0
      cases hv : v 0 <;> simp only [hv] at h0 <;> norm_num at h0
  | some v₁ =>
    cases u₂ with
    | none =>
      exfalso
      have h0 := congrArg (fun x : Euclid3 ↦ x 0) h
      simp only [steinerEmbed_none, steinerEmbed_some, steinerCenter_apply, cubeEmbed_apply] at h0
      cases hv : v₁ 0 <;> simp only [hv] at h0 <;> norm_num at h0
    | some v₂ =>
      exact congrArg some (cubeEmbed_injective h)

theorem steinerEmbed_mem_unitCubeSet (v : SteinerVertex) :
    steinerEmbed v ∈ unitCubeSet := by
  cases v with
  | none => exact steinerCenter_mem_unitCubeSet
  | some v => exact cubeEmbed_mem_unitCubeSet v

/-- The 26 allowed edges of a 12-tetrahedron Steiner decomposition under configuration `c`:
the 12 original cube edges, the 6 exterior face cuts, and the 8 interior edges connecting the
Steiner point `none` to each of the 8 cube vertices `some v`. -/
@[expose] def steinerAllowedEdges (c : CubeCutConfig) : Finset (Finset SteinerVertex) :=
  (cubeOrigEdges ∪ cubeConfigCuts c).image (fun e ↦ e.image Option.some) ∪
    Finset.univ.image (fun v : CubeVertex ↦ ({none, some v} : Finset SteinerVertex))

@[simp]
theorem mem_steinerAllowedEdges_cone (c : CubeCutConfig) (v : CubeVertex) :
    ({none, some v} : Finset SteinerVertex) ∈ steinerAllowedEdges c := by
  rw [steinerAllowedEdges, Finset.mem_union]
  right
  exact Finset.mem_image_of_mem _ (Finset.mem_univ v)

/-- A 12-tetrahedron decomposition of the unit cube using the interior Steiner point `none`
connected to all 8 original cube vertices and conforming to any exterior face-cut configuration
`c : CubeCutConfig`. -/
structure CubeSteinerDecomposition (c : CubeCutConfig) where
  /-- The 12 tetrahedra, each represented as a 4-element subset of `SteinerVertex`. -/
  tets : Finset (Finset SteinerVertex)
  /-- The decomposition consists of 12 tetrahedra (2 per square face pyramid). -/
  card_tets : tets.card = 12
  /-- Every tetrahedron has 4 vertices. -/
  card_eq_four : ∀ T ∈ tets, T.card = 4
  /-- Every 2-element edge of every tetrahedron is an original cube edge, a chosen exterior face
  cut, or one of the 8 interior Steiner edges. -/
  edges_allowed : ∀ T ∈ tets, ∀ e ⊆ T, e.card = 2 → e ∈ steinerAllowedEdges c
  /-- Every one of the 12 boundary triangles of the split cube is a face of some tetrahedron. -/
  boundary_covered :
    ∀ B ∈ cubeBoundaryTriangles c, ∃ T ∈ tets, B.image Option.some ⊆ T
  /-- The 4 embedded vertices of each tetrahedron are affinely independent in $\mathbb{R}^3$. -/
  affineIndependent :
    ∀ T ∈ tets, AffineIndependent ℝ ((↑) : ↥(T.image steinerEmbed : Set Euclid3) → Euclid3)
  /-- Any two faces of the tetrahedra intersect in the convex hull of their common vertices. -/
  inter_convexHull :
    ∀ T₁ ∈ tets, ∀ T₂ ∈ tets, ∀ s ⊆ T₁, ∀ t ⊆ T₂,
      convexHull ℝ (steinerEmbed '' (s : Set SteinerVertex)) ∩
        convexHull ℝ (steinerEmbed '' (t : Set SteinerVertex)) ⊆
        convexHull ℝ (steinerEmbed '' ((s ∩ t : Finset SteinerVertex) : Set SteinerVertex))
  /-- The union of the convex hulls of the 12 tetrahedra equals `unitCubeSet`. -/
  union_convexHull :
    (⋃ T ∈ tets, convexHull ℝ (steinerEmbed '' (T : Set SteinerVertex))) = unitCubeSet

/-- The geometric simplicial complex in $\mathbb{R}^3$ associated with a
`CubeSteinerDecomposition`. -/
noncomputable def CubeSteinerDecomposition.toSimplicialComplex {c : CubeCutConfig}
    (D : CubeSteinerDecomposition c) : Geometry.SimplicialComplex ℝ Euclid3 :=
  simplicialComplexOfEmbeddedTets steinerEmbed steinerEmbed_injective D.tets
    D.affineIndependent D.inter_convexHull

/-- The underlying space of the simplicial complex of a `CubeSteinerDecomposition` is
`unitCubeSet`. -/
@[simp]
theorem CubeSteinerDecomposition.toSimplicialComplex_space {c : CubeCutConfig}
    (D : CubeSteinerDecomposition c) :
    D.toSimplicialComplex.space = unitCubeSet := by
  rw [CubeSteinerDecomposition.toSimplicialComplex, simplicialComplexOfEmbeddedTets_space,
    D.union_convexHull]

/-- Lift a `CubeSteinerDecomposition c` along any affine equivalence `A : Euclid3 ≃ᵃ[ℝ] Euclid3`
to triangulate an arbitrary non-degenerate parallelepiped hexahedron `A '' unitCubeSet`. -/
noncomputable def CubeSteinerDecomposition.toAffineSimplicialComplex {c : CubeCutConfig}
    (D : CubeSteinerDecomposition c) (A : Euclid3 ≃ᵃ[ℝ] Euclid3) :
    Geometry.SimplicialComplex ℝ Euclid3 :=
  simplicialComplexMapAffine A D.toSimplicialComplex

@[simp]
theorem CubeSteinerDecomposition.toAffineSimplicialComplex_space {c : CubeCutConfig}
    (D : CubeSteinerDecomposition c) (A : Euclid3 ≃ᵃ[ℝ] Euclid3) :
    (D.toAffineSimplicialComplex A).space = A '' unitCubeSet := by
  rw [CubeSteinerDecomposition.toAffineSimplicialComplex, simplicialComplexMapAffine_space,
    D.toSimplicialComplex_space]

/-! ### 4. Hexahedral Element Decomposition Tagged Union -/

/-- The three hexahedron-to-tetrahedron subdivision methods employed by the main algorithm:
5 tetrahedra (`fiveTets`), 6 tetrahedra via two prisms (`sixTetsPrism`), or 12 tetrahedra via an
interior Steiner vertex (`twelveTetsSteiner`). -/
inductive HexTetMethod : Type
  | fiveTets : HexTetMethod
  | sixTetsPrism : HexTetMethod
  | twelveTetsSteiner : HexTetMethod
  deriving DecidableEq, Repr

/-- Number of tetrahedra produced by each `HexTetMethod` (5, 6, or 12). -/
@[expose] def HexTetMethod.tetCount : HexTetMethod → ℕ
  | .fiveTets => 5
  | .sixTetsPrism => 6
  | .twelveTetsSteiner => 12

@[simp]
theorem HexTetMethod.tetCount_fiveTets : HexTetMethod.fiveTets.tetCount = 5 := rfl

@[simp]
theorem HexTetMethod.tetCount_sixTetsPrism : HexTetMethod.sixTetsPrism.tetCount = 6 := rfl

@[simp]
theorem HexTetMethod.tetCount_twelveTetsSteiner :
    HexTetMethod.twelveTetsSteiner.tetCount = 12 := rfl

/-- Tagged union packaging a valid tetrahedral decomposition of the unit cube conforming to
exterior face-cut configuration `c : CubeCutConfig` produced by one of the three subdivision
methods (`fiveTets`, `sixTetsPrism`, or `twelveTetsSteiner`). -/
inductive HexElementResult (c : CubeCutConfig) : Type
  | five (D : CubeFiveTetDecomposition c) : HexElementResult c
  | prism (D : CubePrismDecomposition c) : HexElementResult c
  | steiner (D : CubeSteinerDecomposition c) : HexElementResult c

/-- The subdivision method used by a `HexElementResult`. -/
def HexElementResult.method {c : CubeCutConfig} : HexElementResult c → HexTetMethod
  | .five _ => .fiveTets
  | .prism _ => .sixTetsPrism
  | .steiner _ => .twelveTetsSteiner

@[simp]
theorem HexElementResult.method_five {c : CubeCutConfig} (D : CubeFiveTetDecomposition c) :
    (HexElementResult.five D).method = .fiveTets := by
  simp [HexElementResult.method]

@[simp]
theorem HexElementResult.method_prism {c : CubeCutConfig} (D : CubePrismDecomposition c) :
    (HexElementResult.prism D).method = .sixTetsPrism := by
  simp [HexElementResult.method]

@[simp]
theorem HexElementResult.method_steiner {c : CubeCutConfig} (D : CubeSteinerDecomposition c) :
    (HexElementResult.steiner D).method = .twelveTetsSteiner := by
  simp [HexElementResult.method]

/-- The geometric simplicial complex in $\mathbb{R}^3$ produced by a `HexElementResult`. -/
noncomputable def HexElementResult.toSimplicialComplex {c : CubeCutConfig} :
    HexElementResult c → Geometry.SimplicialComplex ℝ Euclid3
  | .five D => D.toCubeTetDecomposition.toSimplicialComplex
  | .prism D => D.toCubeTetDecomposition.toSimplicialComplex
  | .steiner D => D.toSimplicialComplex

/-- Every `HexElementResult` produces a geometric simplicial complex whose underlying space is the
unit cube `unitCubeSet`. -/
@[simp]
theorem HexElementResult.toSimplicialComplex_space {c : CubeCutConfig}
    (R : HexElementResult c) :
    R.toSimplicialComplex.space = unitCubeSet := by
  cases R with
  | five D => exact D.toSimplicialComplex_space
  | prism D => exact D.toSimplicialComplex_space
  | steiner D => exact D.toSimplicialComplex_space

/-- Lift a `HexElementResult c` along any affine equivalence `A : Euclid3 ≃ᵃ[ℝ] Euclid3` to
triangulate an arbitrary non-degenerate parallelepiped hexahedron `A '' unitCubeSet`. -/
noncomputable def HexElementResult.toAffineSimplicialComplex {c : CubeCutConfig}
    (R : HexElementResult c) (A : Euclid3 ≃ᵃ[ℝ] Euclid3) :
    Geometry.SimplicialComplex ℝ Euclid3 :=
  simplicialComplexMapAffine A R.toSimplicialComplex

@[simp]
theorem HexElementResult.toAffineSimplicialComplex_space {c : CubeCutConfig}
    (R : HexElementResult c) (A : Euclid3 ≃ᵃ[ℝ] Euclid3) :
    (R.toAffineSimplicialComplex A).space = A '' unitCubeSet := by
  rw [HexElementResult.toAffineSimplicialComplex, simplicialComplexMapAffine_space,
    R.toSimplicialComplex_space]

end Papers.arxiv_2208_07128
