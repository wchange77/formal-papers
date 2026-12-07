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
public import Papers.arxiv_2208_07128.PrismDecomposition

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cube Prism Splitting and 6-Tetrahedron Decomposition

This module formalizes Section 3.1 of Timalsina and Knepley, *Tetrahedralization of a Hexahedral
Mesh* (`arXiv:2208.07128v1`), under standard Lean axioms, establishing the exact geometric and
combinatorial characterization of when a hexahedral face-cut configuration `c : CubeCutConfig`
admits a 6-tetrahedron decomposition `CubePrismDecomposition c` obtained by splitting the unit
cube into two congruent triangular prisms:

1. **Degenerate and Prism-Decomposable Cube Configurations**:
   - `IsCubeDegenerate c` holds when two distinct axes `i ≠ j` both have differently oriented
     opposite face cuts selecting opposite vertex parities (18 of the 64 configurations).
   - `IsPrismDecomposable c` holds when some axis has matching opposite face-cut orientations and
     `¬IsCubeDegenerate c` (44 of the 64 configurations).
2. **Splitting the Unit Cube into Two Congruent Triangular Prisms**:
   - `halfPrismVertexMap`, `halfPrismAffine`, and `diagPlaneLinear` map `unitPrismSet` onto the
     two closed half-cubes separated by the diagonal plane `diagPlaneLinear = 0`.
3. **Gluing Two Compatible `PrismTetDecomposition`s into a `CubePrismDecomposition`**:
   - `inducedPrismCutConfig` induces the prism face-cut configurations on both halves for a chosen
     interior main diagonal orientation `m`.
   - `cubePrismDecompositionOfPair` lifts two non-degenerate prism decompositions along
     `halfPrismVertexMap` and `halfPrismAffine` to a valid 6-tetrahedron `CubePrismDecomposition c`.
4. **Main Characterization Theorem**:
   - `nonempty_cubePrismDecomposition_iff` proves that `Nonempty (CubePrismDecomposition c)` holds
     if and only if `IsPrismDecomposable c`.

## Source correspondence
- Section 3.1, Figures 5–9, and Algorithm 2 (`Prism-Decomposition`).
-/

public section

namespace Papers.arxiv_2208_07128

open Finset Set

/-! ### 1. Degenerate and Prism-Decomposable Cube Configurations -/

/-- A cube face-cut configuration `c` is prism-degenerate if two distinct axes `i ≠ j` both have
differently oriented opposite face cuts (`HasDiffOppOrientation`) selecting opposite vertex
parities on faces `(i, false)` and `(j, false)`. -/
def IsCubeDegenerate (c : CubeCutConfig) : Prop :=
  ∃ i j : Fin 3, i ≠ j ∧ HasDiffOppOrientation c i ∧ HasDiffOppOrientation c j ∧
    cubeFaceCutParity (i, false) (c (i, false)) ≠
      cubeFaceCutParity (j, false) (c (j, false))

instance (c : CubeCutConfig) : Decidable (IsCubeDegenerate c) :=
  inferInstanceAs
    (Decidable (∃ i j : Fin 3, i ≠ j ∧ HasDiffOppOrientation c i ∧ HasDiffOppOrientation c j ∧
      cubeFaceCutParity (i, false) (c (i, false)) ≠
        cubeFaceCutParity (j, false) (c (j, false))))

@[simp]
theorem isCubeDegenerate_iff (c : CubeCutConfig) :
    IsCubeDegenerate c ↔
      ∃ i j : Fin 3, i ≠ j ∧ HasDiffOppOrientation c i ∧ HasDiffOppOrientation c j ∧
        cubeFaceCutParity (i, false) (c (i, false)) ≠
          cubeFaceCutParity (j, false) (c (j, false)) := Iff.rfl

/-- A cube face-cut configuration `c` is prism-decomposable if some axis has matching opposite
face-cut orientations and `c` is not prism-degenerate. -/
def IsPrismDecomposable (c : CubeCutConfig) : Prop :=
  (∃ i : Fin 3, HasSameOppOrientation c i) ∧ ¬IsCubeDegenerate c

instance (c : CubeCutConfig) : Decidable (IsPrismDecomposable c) :=
  inferInstanceAs (Decidable ((∃ i : Fin 3, HasSameOppOrientation c i) ∧ ¬IsCubeDegenerate c))

@[simp]
theorem isPrismDecomposable_iff (c : CubeCutConfig) :
    IsPrismDecomposable c ↔
      (∃ i : Fin 3, HasSameOppOrientation c i) ∧ ¬IsCubeDegenerate c := Iff.rfl

/-- Exactly 44 of the 64 cube face-cut configurations are prism-decomposable. -/
theorem card_isPrismDecomposableConfigs :
    (Finset.univ.filter (fun c : CubeCutConfig ↦ IsPrismDecomposable c)).card = 44 := by
  decide

/-- Exactly 18 of the 64 cube face-cut configurations are prism-degenerate (`IsCubeDegenerate`). -/
theorem card_isCubeDegenerateConfigs :
    (Finset.univ.filter (fun c : CubeCutConfig ↦ IsCubeDegenerate c)).card = 18 := by
  decide

/-! ### 2. Splitting the Unit Cube into Two Congruent Triangular Prisms -/

/-- Vertex map embedding the 6 vertices of the reference triangular prism onto one of the two
prism halves (`side = false` or `side = true`) formed by cutting the unit cube along the diagonal
plane with normal axis `divAxis` and cut orientation `o`. -/
def halfPrismVertexMap (divAxis : Fin 3) (o : CutOrientation) (side : Bool)
    (v : PrismVertex) : CubeVertex :=
  let w0 := stdPrismToCube v
  let w1 : CubeVertex := if side then (fun j ↦ if j = 2 then w0 j else !w0 j) else w0
  let w2 : CubeVertex := match o with
    | .rising => w1
    | .falling => fun j ↦ if j = 0 then !w1 0 else w1 j
  fun j ↦ w2 (j - (divAxis + 1))

@[simp]
theorem halfPrismVertexMap_apply (divAxis : Fin 3) (o : CutOrientation) (side : Bool)
    (v : PrismVertex) (k : Fin 3) :
    halfPrismVertexMap divAxis o side v k =
      let w0 := stdPrismToCube v
      let w1 : CubeVertex := if side then (fun j ↦ if j = 2 then w0 j else !w0 j) else w0
      let w2 : CubeVertex := match o with
        | .rising => w1
        | .falling => fun j ↦ if j = 0 then !w1 0 else w1 j
      w2 (k - (divAxis + 1)) := by
  dsimp only [halfPrismVertexMap]
  rfl

theorem halfPrismVertexMap_injective (divAxis : Fin 3) (o : CutOrientation) (side : Bool) :
    Function.Injective (halfPrismVertexMap divAxis o side) := by
  revert divAxis o side
  decide

private def cycIdx (d k : Fin 3) : Fin 3 :=
  match d, k with
  | 0, 0 => 2 | 0, 1 => 0 | 0, 2 => 1
  | 1, 0 => 1 | 1, 1 => 2 | 1, 2 => 0
  | 2, k => k

private theorem sub_succ_eq_cycIdx (d k : Fin 3) : k - (d + 1) = cycIdx d k := by
  revert d k
  decide

private def halfPrismLinFunCoord (divAxis : Fin 3) (o : CutOrientation) (side : Bool)
    (x : Euclid3) (k : Fin 3) : ℝ :=
  let x1 : Fin 3 → ℝ :=
    if side then (fun j ↦ if j = 2 then x j else -x j) else (fun j ↦ x j)
  let x2 : Fin 3 → ℝ := match o with
    | .rising => x1
    | .falling => fun j ↦ if j = 0 then -x1 0 else x1 j
  x2 (cycIdx divAxis k)

private def halfPrismLinFun (divAxis : Fin 3) (o : CutOrientation) (side : Bool)
    (x : Euclid3) : Euclid3 :=
  ofFnEuclid3 (halfPrismLinFunCoord divAxis o side x)

private def halfPrismLinInvCoord (divAxis : Fin 3) (o : CutOrientation) (side : Bool)
    (y : Euclid3) (k : Fin 3) : ℝ :=
  match k with
  | 0 => match o, side with
    | .rising, false => y (divAxis + 1)
    | .rising, true => -y (divAxis + 1)
    | .falling, false => -y (divAxis + 1)
    | .falling, true => y (divAxis + 1)
  | 1 => if side then -y (divAxis + 2) else y (divAxis + 2)
  | 2 => y divAxis

private def halfPrismLinInv (divAxis : Fin 3) (o : CutOrientation) (side : Bool)
    (y : Euclid3) : Euclid3 :=
  ofFnEuclid3 (halfPrismLinInvCoord divAxis o side y)

private def halfPrismLinear (divAxis : Fin 3) (o : CutOrientation) (side : Bool) :
    Euclid3 ≃ₗ[ℝ] Euclid3 where
  toFun := halfPrismLinFun divAxis o side
  invFun := halfPrismLinInv divAxis o side
  left_inv x := by
    apply PiLp.ext
    intro k
    fin_cases divAxis <;> cases o <;> cases side <;> fin_cases k <;>
      simp [halfPrismLinFun, halfPrismLinFunCoord, halfPrismLinInv,
        halfPrismLinInvCoord, cycIdx]
  right_inv y := by
    apply PiLp.ext
    intro k
    fin_cases divAxis <;> cases o <;> cases side <;> fin_cases k <;>
      simp [halfPrismLinFun, halfPrismLinFunCoord, halfPrismLinInv,
        halfPrismLinInvCoord, cycIdx]
  map_add' x y := by
    apply PiLp.ext
    intro k
    fin_cases divAxis <;> cases o <;> cases side <;> fin_cases k <;>
      simp [halfPrismLinFun, halfPrismLinFunCoord, cycIdx, PiLp.add_apply] <;> ring
  map_smul' a x := by
    apply PiLp.ext
    intro k
    fin_cases divAxis <;> cases o <;> cases side <;> fin_cases k <;>
      simp [halfPrismLinFun, halfPrismLinFunCoord, cycIdx, PiLp.smul_apply]

private def halfPrismFunCoord (divAxis : Fin 3) (o : CutOrientation) (side : Bool)
    (x : Euclid3) (k : Fin 3) : ℝ :=
  let x1 : Fin 3 → ℝ :=
    if side then (fun j ↦ if j = 2 then x j else 1 - x j) else (fun j ↦ x j)
  let x2 : Fin 3 → ℝ := match o with
    | .rising => x1
    | .falling => fun j ↦ if j = 0 then 1 - x1 0 else x1 j
  x2 (cycIdx divAxis k)

private def halfPrismFun (divAxis : Fin 3) (o : CutOrientation) (side : Bool)
    (x : Euclid3) : Euclid3 :=
  ofFnEuclid3 (halfPrismFunCoord divAxis o side x)

private def halfPrismInvCoord (divAxis : Fin 3) (o : CutOrientation) (side : Bool)
    (y : Euclid3) (k : Fin 3) : ℝ :=
  match k with
  | 0 => match o, side with
    | .rising, false => y (divAxis + 1)
    | .rising, true => 1 - y (divAxis + 1)
    | .falling, false => 1 - y (divAxis + 1)
    | .falling, true => y (divAxis + 1)
  | 1 => if side then 1 - y (divAxis + 2) else y (divAxis + 2)
  | 2 => y divAxis

private def halfPrismInv (divAxis : Fin 3) (o : CutOrientation) (side : Bool)
    (y : Euclid3) : Euclid3 :=
  ofFnEuclid3 (halfPrismInvCoord divAxis o side y)

/-- Affine isometry mapping the reference prism `unitPrismSet` onto half `side` of the unit cube
with diagonal plane normal `divAxis` and cut orientation `o`. -/
def halfPrismAffine (divAxis : Fin 3) (o : CutOrientation) (side : Bool) :
    Euclid3 ≃ᵃ[ℝ] Euclid3 where
  toFun := halfPrismFun divAxis o side
  invFun := halfPrismInv divAxis o side
  left_inv x := by
    apply PiLp.ext
    intro k
    fin_cases divAxis <;> cases o <;> cases side <;> fin_cases k <;>
      simp [halfPrismFun, halfPrismFunCoord, halfPrismInv, halfPrismInvCoord, cycIdx]
  right_inv y := by
    apply PiLp.ext
    intro k
    fin_cases divAxis <;> cases o <;> cases side <;> fin_cases k <;>
      simp [halfPrismFun, halfPrismFunCoord, halfPrismInv, halfPrismInvCoord, cycIdx]
  linear := halfPrismLinear divAxis o side
  map_vadd' p v := by
    apply PiLp.ext
    intro k
    fin_cases divAxis <;> cases o <;> cases side <;> fin_cases k <;>
      simp [halfPrismFun, halfPrismFunCoord, halfPrismLinear, halfPrismLinFun,
        halfPrismLinFunCoord, cycIdx, PiLp.add_apply, vadd_eq_add] <;>
      ring

@[simp]
theorem halfPrismAffine_prismEmbed (divAxis : Fin 3) (o : CutOrientation) (side : Bool)
    (v : PrismVertex) :
    halfPrismAffine divAxis o side (prismEmbed v) =
      cubeEmbed (halfPrismVertexMap divAxis o side v) := by
  rw [← cubeEmbed_stdPrismToCube v]
  apply PiLp.ext
  intro k
  rw [cubeEmbed_apply, halfPrismVertexMap_apply]
  dsimp only
  rw [sub_succ_eq_cycIdx]
  generalize stdPrismToCube v = w
  fin_cases divAxis <;> fin_cases k <;> cases o <;> cases side <;>
    simp [halfPrismAffine, halfPrismFun, halfPrismFunCoord, cycIdx, cubeEmbed_apply] <;>
    split_ifs <;> norm_num <;> simp_all

/-- Affine linear functional defining the diagonal cutting plane across axis `divAxis` with
orientation `o`: it is `≤ 0` on half `false`, `≥ 0` on half `true`, and `0` on their shared
diagonal rectangle. -/
def diagPlaneLinear (divAxis : Fin 3) (o : CutOrientation) (x : Euclid3) : ℝ :=
  match o with
  | .rising => x (divAxis + 2) - x (divAxis + 1)
  | .falling => x (divAxis + 1) + x (divAxis + 2) - 1

@[simp]
theorem diagPlaneLinear_rising (divAxis : Fin 3) (x : Euclid3) :
    diagPlaneLinear divAxis .rising x = x (divAxis + 2) - x (divAxis + 1) := by
  simp [diagPlaneLinear]

@[simp]
theorem diagPlaneLinear_falling (divAxis : Fin 3) (x : Euclid3) :
    diagPlaneLinear divAxis .falling x = x (divAxis + 1) + x (divAxis + 2) - 1 := by
  simp [diagPlaneLinear]

private theorem halfPrismAffine_symm_apply (divAxis : Fin 3) (o : CutOrientation) (side : Bool)
    (y : Euclid3) :
    (halfPrismAffine divAxis o side).symm y = halfPrismInv divAxis o side y := rfl

private theorem mem_unitCubeSet_iff_cyclic (divAxis : Fin 3) (y : Euclid3) :
    y ∈ unitCubeSet ↔
      (0 ≤ y (divAxis + 1) ∧ y (divAxis + 1) ≤ 1) ∧
      (0 ≤ y (divAxis + 2) ∧ y (divAxis + 2) ≤ 1) ∧
      (0 ≤ y divAxis ∧ y divAxis ≤ 1) := by
  rw [mem_unitCubeSet]
  constructor
  · intro hy
    exact ⟨hy _, hy _, hy _⟩
  · rintro ⟨h1, h2, h0⟩ k
    fin_cases divAxis <;> fin_cases k <;> simp_all

theorem mem_halfPrismAffine_image_unitPrismSet_false (divAxis : Fin 3) (o : CutOrientation)
    (x : Euclid3) :
    x ∈ halfPrismAffine divAxis o false '' unitPrismSet ↔
      x ∈ unitCubeSet ∧ diagPlaneLinear divAxis o x ≤ 0 := by
  rw [← AffineEquiv.preimage_symm, Set.mem_preimage, halfPrismAffine_symm_apply, mem_unitPrismSet,
    mem_unitCubeSet_iff_cyclic divAxis]
  cases o <;>
    simp only [halfPrismInv, ofFnEuclid3_apply, halfPrismInvCoord, diagPlaneLinear,
      Bool.false_eq_true, ↓reduceIte] <;>
    refine ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦
      ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        by linarith⟩,
      fun ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩, h7⟩ ↦
        ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩

theorem mem_halfPrismAffine_image_unitPrismSet_true (divAxis : Fin 3) (o : CutOrientation)
    (x : Euclid3) :
    x ∈ halfPrismAffine divAxis o true '' unitPrismSet ↔
      x ∈ unitCubeSet ∧ 0 ≤ diagPlaneLinear divAxis o x := by
  rw [← AffineEquiv.preimage_symm, Set.mem_preimage, halfPrismAffine_symm_apply, mem_unitPrismSet,
    mem_unitCubeSet_iff_cyclic divAxis]
  cases o <;>
    simp only [halfPrismInv, ofFnEuclid3_apply, halfPrismInvCoord, diagPlaneLinear, ↓reduceIte] <;>
    refine ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦
      ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
        by linarith⟩,
      fun ⟨⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩⟩, h7⟩ ↦
        ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩⟩

/-- The two half-prisms partition the unit cube `unitCubeSet`. -/
theorem union_halfPrism_unitPrismSet (divAxis : Fin 3) (o : CutOrientation) :
    (halfPrismAffine divAxis o false '' unitPrismSet) ∪
      (halfPrismAffine divAxis o true '' unitPrismSet) = unitCubeSet := by
  ext x
  simp only [Set.mem_union, mem_halfPrismAffine_image_unitPrismSet_false,
    mem_halfPrismAffine_image_unitPrismSet_true]
  constructor
  · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  · intro hx
    rcases le_total (diagPlaneLinear divAxis o x) 0 with h | h
    · exact Or.inl ⟨hx, h⟩
    · exact Or.inr ⟨hx, h⟩

/-- The two half-prisms intersect precisely along the diagonal rectangle
`{x ∈ unitCubeSet | diagPlaneLinear divAxis o x = 0}`. -/
theorem inter_halfPrism_unitPrismSet (divAxis : Fin 3) (o : CutOrientation) :
    (halfPrismAffine divAxis o false '' unitPrismSet) ∩
      (halfPrismAffine divAxis o true '' unitPrismSet) =
      {x ∈ unitCubeSet | diagPlaneLinear divAxis o x = 0} := by
  ext x
  simp only [Set.mem_inter_iff, mem_halfPrismAffine_image_unitPrismSet_false,
    mem_halfPrismAffine_image_unitPrismSet_true, Set.mem_sep_iff]
  constructor
  · rintro ⟨⟨hx, hle⟩, ⟨_, hge⟩⟩
    exact ⟨hx, le_antisymm hle hge⟩
  · rintro ⟨hx, heq⟩
    exact ⟨⟨hx, heq.le⟩, ⟨hx, heq.ge⟩⟩

/-! ### 3. Gluing Two Compatible `PrismTetDecomposition`s into a `CubePrismDecomposition` -/

private def flipIf (b : Bool) (o : CutOrientation) : CutOrientation :=
  if b then o.flip else o

private def extFace0 (divAxis : Fin 3) (side : Bool) : CubeFace :=
  (divAxis + 2, side)

private def extFace1 (divAxis : Fin 3) (o : CutOrientation) (side : Bool) : CubeFace :=
  (divAxis + 1, Bool.xor (decide (o = .rising)) side)

/-- Induced exterior face-cut configuration on the half-prism `side` (with `m` assigned to the
shared interior diagonal face `2`) obtained by splitting cube configuration `c` along `divAxis`. -/
def inducedPrismCutConfig (c : CubeCutConfig) (divAxis : Fin 3) (side : Bool)
    (m : CutOrientation) : PrismCutConfig :=
  let o := c (divAxis, false)
  fun k ↦ match k with
  | 0 => flipIf (Bool.xor (decide (o = .falling)) side) (c (extFace0 divAxis side))
  | 1 => flipIf side (c (extFace1 divAxis o side))
  | 2 => m

@[simp]
theorem inducedPrismCutConfig_two (c : CubeCutConfig) (divAxis : Fin 3) (side : Bool)
    (m : CutOrientation) :
    inducedPrismCutConfig c divAxis side m 2 = m := by
  simp [inducedPrismCutConfig]

private theorem inducedPrismCutConfig_zero_eq (c : CubeCutConfig) (divAxis : Fin 3)
    (side : Bool) (m : CutOrientation) :
    inducedPrismCutConfig c divAxis side m 0 =
      flipIf (Bool.xor (decide (c (divAxis, false) = .falling)) side)
        (c (extFace0 divAxis side)) := by
  simp [inducedPrismCutConfig]

private theorem inducedPrismCutConfig_one_eq (c : CubeCutConfig) (divAxis : Fin 3)
    (side : Bool) (m : CutOrientation) :
    inducedPrismCutConfig c divAxis side m 1 =
      flipIf side (c (extFace1 divAxis (c (divAxis, false)) side)) := by
  simp [inducedPrismCutConfig]

private theorem halfPrismVertexMap_quadFace2_eq (divAxis : Fin 3) (o : CutOrientation) :
    (prismQuadFace 2).image (halfPrismVertexMap divAxis o true) =
      (prismQuadFace 2).image (halfPrismVertexMap divAxis o false) := by
  revert divAxis o
  decide

private theorem halfPrismVertexMap_faceCut2_eq (divAxis : Fin 3) (o m : CutOrientation) :
    (prismFaceCut 2 m.flip).image (halfPrismVertexMap divAxis o true) =
      (prismFaceCut 2 m).image (halfPrismVertexMap divAxis o false) := by
  revert divAxis o m
  decide

private theorem halfPrismVertexMap_faceCut2_mem_cubeSpaceDiagonals
    (divAxis : Fin 3) (o m : CutOrientation) :
    (prismFaceCut 2 m).image (halfPrismVertexMap divAxis o false) ∈ cubeSpaceDiagonals := by
  revert divAxis o m
  decide

private theorem halfPrismVertexMap_range_inter (divAxis : Fin 3) (o : CutOrientation)
    (v₀ v₁ : PrismVertex) :
    halfPrismVertexMap divAxis o false v₀ = halfPrismVertexMap divAxis o true v₁ →
      v₀ ∈ prismQuadFace 2 ∧ v₁ ∈ prismQuadFace 2 := by
  revert divAxis o v₀ v₁
  decide

private theorem prismFaceCut_flip_notMem_allowed (c : PrismCutConfig) (m : CutOrientation)
    (hm : c 2 = m) :
    prismFaceCut 2 m.flip ∉ prismAllowedEdges c := by
  revert c m hm
  decide

private theorem prismQuadFace2_subset_triangle_of_not_diag (m : CutOrientation)
    (u : Finset PrismVertex) (hu : u ⊆ prismQuadFace 2) (hno : ¬(prismFaceCut 2 m.flip ⊆ u)) :
    ∃ B ∈ prismQuadTriangles 2 m, u ⊆ B := by
  revert m u hu hno
  decide

private theorem halfPrismVertexMap_quadTriangles2_match (divAxis : Fin 3) (o m : CutOrientation)
    (B₁ : Finset PrismVertex) (hB₁ : B₁ ∈ prismQuadTriangles 2 m.flip) :
    ∃ B₀ ∈ prismQuadTriangles 2 m,
      B₁.image (halfPrismVertexMap divAxis o true) =
        B₀.image (halfPrismVertexMap divAxis o false) := by
  revert divAxis o m B₁ hB₁
  decide

private theorem prismOrigEdges_image_mem (divAxis : Fin 3) (o : CutOrientation) (side : Bool)
    (e : Finset PrismVertex) (he : e ∈ prismOrigEdges) :
    e.image (halfPrismVertexMap divAxis o side) ∈ cubeOrigEdges ∨
      e.image (halfPrismVertexMap divAxis o side) = cubeFaceCut (divAxis, false) o ∨
      e.image (halfPrismVertexMap divAxis o side) = cubeFaceCut (divAxis, true) o := by
  revert divAxis o side e he
  decide

private theorem prismFaceCut0_image_eq (divAxis : Fin 3) (o : CutOrientation) (side : Bool)
    (cut : CutOrientation) :
    (prismFaceCut 0 (flipIf (Bool.xor (decide (o = .falling)) side) cut)).image
      (halfPrismVertexMap divAxis o side) = cubeFaceCut (extFace0 divAxis side) cut := by
  revert divAxis o side cut
  decide

private theorem prismFaceCut1_image_eq (divAxis : Fin 3) (o : CutOrientation) (side : Bool)
    (cut : CutOrientation) :
    (prismFaceCut 1 (flipIf side cut)).image
      (halfPrismVertexMap divAxis o side) = cubeFaceCut (extFace1 divAxis o side) cut := by
  revert divAxis o side cut
  decide

private theorem cubeFaceCut_subset_cubeFaceVertices_eq (f₁ f₂ : CubeFace) (o : CutOrientation) :
    cubeFaceCut f₁ o ⊆ cubeFaceVertices f₂ → f₁ = f₂ := by
  revert f₁ f₂ o
  decide

private theorem cubeSpaceDiag_not_subset_cubeFaceVertices (d : CubeVertex) (f : CubeFace) :
    ¬(({d, fun i ↦ !d i} : Finset CubeVertex) ⊆ cubeFaceVertices f) := by
  revert d f
  decide

private theorem cubeFaceTriangles_divAxis_cover (divAxis : Fin 3) (o : CutOrientation)
    (b : Bool) (w : CubeVertex)
    (hw : w ∈ cubeFaceVertices (divAxis, b) \ cubeFaceCut (divAxis, b) o) :
    insert w (cubeFaceCut (divAxis, b) o) =
      (prismTriBase b).image (halfPrismVertexMap divAxis o false) ∨
    insert w (cubeFaceCut (divAxis, b) o) =
      (prismTriBase b).image (halfPrismVertexMap divAxis o true) := by
  revert divAxis o b w hw
  decide

private theorem cubeFaceTriangles_quad0_w (divAxis : Fin 3) (o : CutOrientation)
    (side : Bool) (cut : CutOrientation) (w : CubeVertex)
    (hw : w ∈ cubeFaceVertices (extFace0 divAxis side) \
      cubeFaceCut (extFace0 divAxis side) cut) :
    ∃ B' ∈ prismQuadTriangles 0 (flipIf (Bool.xor (decide (o = .falling)) side) cut),
      insert w (cubeFaceCut (extFace0 divAxis side) cut) =
        B'.image (halfPrismVertexMap divAxis o side) := by
  revert divAxis o side cut w hw
  decide

private theorem cubeFaceTriangles_quad1_w (divAxis : Fin 3) (o : CutOrientation)
    (side : Bool) (cut : CutOrientation) (w : CubeVertex)
    (hw : w ∈ cubeFaceVertices (extFace1 divAxis o side) \
      cubeFaceCut (extFace1 divAxis o side) cut) :
    ∃ B' ∈ prismQuadTriangles 1 (flipIf side cut),
      insert w (cubeFaceCut (extFace1 divAxis o side) cut) =
        B'.image (halfPrismVertexMap divAxis o side) := by
  revert divAxis o side cut w hw
  decide

private theorem diagPlaneLinear_sum_eq (divAxis : Fin 3) (o : CutOrientation)
    {s : Finset CubeVertex} {w : CubeVertex → ℝ} (hw1 : ∑ v ∈ s, w v = 1) :
    diagPlaneLinear divAxis o (∑ v ∈ s, w v • cubeEmbed v) =
      ∑ v ∈ s, w v * diagPlaneLinear divAxis o (cubeEmbed v) := by
  cases o <;> simp only [diagPlaneLinear_rising, diagPlaneLinear_falling,
    euclid3_sum_apply, PiLp.smul_apply, smul_eq_mul]
  · simp only [mul_sub, Finset.sum_sub_distrib]
  · calc (∑ v ∈ s, w v * cubeEmbed v (divAxis + 1)) +
          (∑ v ∈ s, w v * cubeEmbed v (divAxis + 2)) - 1
        = (∑ v ∈ s, w v * cubeEmbed v (divAxis + 1)) +
            (∑ v ∈ s, w v * cubeEmbed v (divAxis + 2)) - ∑ v ∈ s, w v := by rw [hw1]
      _ = ∑ v ∈ s, w v * (cubeEmbed v (divAxis + 1) + cubeEmbed v (divAxis + 2) - 1) := by
            simp only [mul_sub, mul_add, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib]

private theorem diagPlaneLinear_halfPrism_nonpos (divAxis : Fin 3) (o : CutOrientation)
    (v : PrismVertex) :
    diagPlaneLinear divAxis o (cubeEmbed (halfPrismVertexMap divAxis o false v)) ≤ 0 := by
  have himg : halfPrismAffine divAxis o false (prismEmbed v) ∈
      halfPrismAffine divAxis o false '' unitPrismSet :=
    ⟨prismEmbed v, prismEmbed_mem_unitPrismSet v, rfl⟩
  rw [halfPrismAffine_prismEmbed, mem_halfPrismAffine_image_unitPrismSet_false] at himg
  exact himg.2

private theorem diagPlaneLinear_halfPrism_nonneg (divAxis : Fin 3) (o : CutOrientation)
    (v : PrismVertex) :
    0 ≤ diagPlaneLinear divAxis o (cubeEmbed (halfPrismVertexMap divAxis o true v)) := by
  have himg : halfPrismAffine divAxis o true (prismEmbed v) ∈
      halfPrismAffine divAxis o true '' unitPrismSet :=
    ⟨prismEmbed v, prismEmbed_mem_unitPrismSet v, rfl⟩
  rw [halfPrismAffine_prismEmbed, mem_halfPrismAffine_image_unitPrismSet_true] at himg
  exact himg.2

private theorem diagPlaneLinear_cubeEmbed_eq_zero_iff (divAxis : Fin 3) (o : CutOrientation)
    (w : CubeVertex) :
    diagPlaneLinear divAxis o (cubeEmbed w) = 0 ↔
      w (divAxis + 2) = match o with
        | .rising => w (divAxis + 1)
        | .falling => !w (divAxis + 1) := by
  cases o <;>
    simp only [diagPlaneLinear_rising, diagPlaneLinear_falling, cubeEmbed_apply] <;>
    cases w (divAxis + 1) <;> cases w (divAxis + 2) <;> norm_num

private theorem diagPlaneLinear_halfPrism_eq_zero_mem (divAxis : Fin 3) (o : CutOrientation)
    (side : Bool) (v : PrismVertex)
    (hz : diagPlaneLinear divAxis o (cubeEmbed (halfPrismVertexMap divAxis o side v)) = 0) :
    halfPrismVertexMap divAxis o side v ∈
      (prismQuadFace 2).image (halfPrismVertexMap divAxis o false) := by
  rw [diagPlaneLinear_cubeEmbed_eq_zero_iff] at hz
  revert divAxis o side v hz
  decide

private theorem convexHull_image_halfPrism_subset (divAxis : Fin 3) (o : CutOrientation)
    (side : Bool) (s' : Finset PrismVertex) :
    convexHull ℝ (cubeEmbed '' ((s'.image (halfPrismVertexMap divAxis o side) :
      Finset CubeVertex) : Set CubeVertex)) ⊆
      halfPrismAffine divAxis o side '' unitPrismSet := by
  refine convexHull_min ?_
    (convex_unitPrismSet.affine_image (halfPrismAffine divAxis o side).toAffineMap)
  rintro _ ⟨w, hw, rfl⟩
  rw [Finset.mem_coe, Finset.mem_image] at hw
  rcases hw with ⟨v, _, rfl⟩
  rw [← halfPrismAffine_prismEmbed]
  exact ⟨prismEmbed v, prismEmbed_mem_unitPrismSet v, rfl⟩

private theorem filter_image_eq {α β : Type*} [DecidableEq β]
    (f : α → β) {s : Finset β} {T : Finset α} (hs : s ⊆ T.image f) :
    s = (T.filter (fun v ↦ f v ∈ s)).image f := by
  ext w
  simp only [Finset.mem_image, Finset.mem_filter]
  refine ⟨fun hw ↦ ?_, by rintro ⟨v, ⟨_, hv⟩, rfl⟩; exact hv⟩
  rcases Finset.mem_image.mp (hs hw) with ⟨v, hv, rfl⟩
  exact ⟨v, ⟨hv, hw⟩, rfl⟩

private theorem mem_convexHull_cubeEmbed_inter_diagRect (divAxis : Fin 3) (o : CutOrientation)
    (side : Bool) (s : Finset CubeVertex) (s' : Finset PrismVertex)
    (hs_eq : s = s'.image (halfPrismVertexMap divAxis o side))
    {x : Euclid3} (hx : x ∈ convexHull ℝ (cubeEmbed '' (s : Set CubeVertex)))
    (hz : diagPlaneLinear divAxis o x = 0) :
    x ∈ convexHull ℝ (cubeEmbed '' ((s ∩ (prismQuadFace 2).image
      (halfPrismVertexMap divAxis o false) : Finset CubeVertex) : Set CubeVertex)) := by
  classical
  let D := (prismQuadFace 2).image (halfPrismVertexMap divAxis o false)
  rw [← Finset.coe_image, Finset.mem_convexHull'] at hx
  rcases hx with ⟨w', hw'0, hw'1, hw'x⟩
  let w : CubeVertex → ℝ := fun v ↦ if v ∈ s then w' (cubeEmbed v) else 0
  have hw0 : ∀ v ∈ s, 0 ≤ w v := fun v hv ↦ by
    simpa [w, hv] using hw'0 (cubeEmbed v) (Finset.mem_image_of_mem _ hv)
  have hw1 : ∑ v ∈ s, w v = 1 := by
    rw [Finset.sum_image (fun u _ v _ h ↦ cubeEmbed_injective h)] at hw'1
    rw [← hw'1]
    exact Finset.sum_congr rfl fun v hv ↦ by simp [w, hv]
  have hwx : ∑ v ∈ s, w v • cubeEmbed v = x := by
    rw [Finset.sum_image (fun u _ v _ h ↦ cubeEmbed_injective h)] at hw'x
    rw [← hw'x]
    exact Finset.sum_congr rfl fun v hv ↦ by simp [w, hv]
  have hsum_zero : ∑ v ∈ s, w v * diagPlaneLinear divAxis o (cubeEmbed v) = 0 := by
    rw [← diagPlaneLinear_sum_eq divAxis o hw1, hwx, hz]
  have hterm_zero : ∀ v ∈ s, w v * diagPlaneLinear divAxis o (cubeEmbed v) = 0 := by
    cases side
    · have hle : ∀ v ∈ s, w v * diagPlaneLinear divAxis o (cubeEmbed v) ≤ 0 := by
        intro v hv
        have hwv := hw0 v hv
        rw [hs_eq, Finset.mem_image] at hv
        rcases hv with ⟨v', _, rfl⟩
        exact mul_nonpos_of_nonneg_of_nonpos hwv (diagPlaneLinear_halfPrism_nonpos divAxis o v')
      exact (Finset.sum_eq_zero_iff_of_nonpos hle).mp hsum_zero
    · have hge : ∀ v ∈ s, 0 ≤ w v * diagPlaneLinear divAxis o (cubeEmbed v) := by
        intro v hv
        have hwv := hw0 v hv
        rw [hs_eq, Finset.mem_image] at hv
        rcases hv with ⟨v', _, rfl⟩
        exact mul_nonneg hwv (diagPlaneLinear_halfPrism_nonneg divAxis o v')
      exact (Finset.sum_eq_zero_iff_of_nonneg hge).mp hsum_zero
  have hw_zero_off : ∀ v ∈ s, v ∉ D → w v = 0 := by
    intro v hv hvD
    rcases mul_eq_zero.mp (hterm_zero v hv) with hwv | hdz
    · exact hwv
    · exfalso
      rw [hs_eq, Finset.mem_image] at hv
      rcases hv with ⟨v', _, rfl⟩
      exact hvD (diagPlaneLinear_halfPrism_eq_zero_mem divAxis o side v' hdz)
  let sD := s ∩ D
  let liftW : Euclid3 → ℝ := fun y ↦ ∑ v ∈ sD, if cubeEmbed v = y then w v else 0
  have hlift : ∀ u ∈ sD, liftW (cubeEmbed u) = w u := by
    intro u hu
    simp only [liftW, cubeEmbed_injective.eq_iff]
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hne
      simp [hne]
    · intro hu'
      exact False.elim (hu' hu)
  rw [← Finset.coe_image, Finset.mem_convexHull']
  refine ⟨liftW, ?_, ?_, ?_⟩
  · intro y hy
    rcases Finset.mem_image.mp hy with ⟨u, hu, rfl⟩
    rw [hlift u hu]
    exact hw0 u (Finset.mem_inter.mp hu).1
  · rw [Finset.sum_image (fun u _ v _ h ↦ cubeEmbed_injective h)]
    have hsub : ∑ v ∈ sD, liftW (cubeEmbed v) = ∑ v ∈ sD, w v :=
      Finset.sum_congr rfl fun v hv ↦ hlift v hv
    rw [hsub, Finset.sum_subset Finset.inter_subset_left, hw1]
    intro v hv hvsD
    exact hw_zero_off v hv fun hvD ↦ hvsD (Finset.mem_inter.mpr ⟨hv, hvD⟩)
  · rw [Finset.sum_image (fun u _ v _ h ↦ cubeEmbed_injective h)]
    have hsub : ∑ v ∈ sD, liftW (cubeEmbed v) • cubeEmbed v = ∑ v ∈ sD, w v • cubeEmbed v :=
      Finset.sum_congr rfl fun v hv ↦ by rw [hlift v hv]
    rw [hsub, Finset.sum_subset Finset.inter_subset_left, hwx]
    intro v hv hvsD
    simp [hw_zero_off v hv fun hvD ↦ hvsD (Finset.mem_inter.mpr ⟨hv, hvD⟩)]

private theorem image_cubeEmbed_eq_affine_image_prismEmbed (divAxis : Fin 3) (o : CutOrientation)
    (side : Bool) (T' : Finset PrismVertex) :
    (T'.image (halfPrismVertexMap divAxis o side)).image cubeEmbed =
      (T'.image prismEmbed).image (halfPrismAffine divAxis o side) := by
  ext y
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨w, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨prismEmbed v, ⟨v, hv, rfl⟩, halfPrismAffine_prismEmbed divAxis o side v⟩
  · rintro ⟨p, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨halfPrismVertexMap divAxis o side v, ⟨v, hv, rfl⟩,
      (halfPrismAffine_prismEmbed divAxis o side v).symm⟩

private theorem set_image_cubeEmbed_eq_affine_image_prismEmbed (divAxis : Fin 3)
    (o : CutOrientation) (side : Bool) (s' : Finset PrismVertex) :
    cubeEmbed '' ((s'.image (halfPrismVertexMap divAxis o side) : Finset CubeVertex) :
      Set CubeVertex) =
      halfPrismAffine divAxis o side '' (prismEmbed '' (s' : Set PrismVertex)) := by
  rw [← Finset.coe_image, ← Finset.coe_image, ← Finset.coe_image,
    image_cubeEmbed_eq_affine_image_prismEmbed]

private theorem affineIndependent_lifted_tet (divAxis : Fin 3) (o : CutOrientation)
    (side : Bool) {T' : Finset PrismVertex}
    (hindep : AffineIndependent ℝ ((↑) : ↥(T'.image prismEmbed : Set Euclid3) → Euclid3)) :
    AffineIndependent ℝ ((↑) : ↥((T'.image (halfPrismVertexMap divAxis o side)).image
      cubeEmbed : Set Euclid3) → Euclid3) := by
  rw [image_cubeEmbed_eq_affine_image_prismEmbed]
  let A := halfPrismAffine divAxis o side
  let S' := T'.image prismEmbed
  let e : ↥(S' : Set Euclid3) ≃ ↥((S'.image A : Finset Euclid3) : Set Euclid3) :=
    Equiv.ofBijective
      (fun p ↦ ⟨A p.1, Finset.mem_coe.mpr (Finset.mem_image_of_mem _ p.2)⟩)
      ⟨fun p q h ↦ Subtype.ext (A.injective (Subtype.mk.inj h)), by
        rintro ⟨y, hy⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨p, hp, rfl⟩
        exact ⟨⟨p, hp⟩, rfl⟩⟩
  have hcomp : ((↑) : ↥((S'.image A : Finset Euclid3) : Set Euclid3) → Euclid3) ∘ e =
      A ∘ ((↑) : ↥(S' : Set Euclid3) → Euclid3) := rfl
  rw [← affineIndependent_equiv e, hcomp, A.affineIndependent_iff]
  exact hindep

private theorem convexHull_halfPrismAffine_image (divAxis : Fin 3) (o : CutOrientation)
    (side : Bool) (u : Set Euclid3) :
    convexHull ℝ (halfPrismAffine divAxis o side '' u) =
      halfPrismAffine divAxis o side '' convexHull ℝ u := by
  simpa using ((halfPrismAffine divAxis o side).toAffineMap.image_convexHull u).symm

private theorem image_finset_injective {α β : Type*} [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) :
    Function.Injective (fun T : Finset α ↦ T.image f) := by
  intro A B hAB
  have hAB' : A.image f = B.image f := hAB
  ext v
  constructor <;> intro hv
  · have hfv : f v ∈ B.image f := by
      rw [← hAB']
      exact Finset.mem_image_of_mem f hv
    rcases Finset.mem_image.mp hfv with ⟨w, hw, hwv⟩
    rwa [← hf hwv]
  · have hfv : f v ∈ A.image f := by
      rw [hAB']
      exact Finset.mem_image_of_mem f hv
    rcases Finset.mem_image.mp hfv with ⟨w, hw, hwv⟩
    rwa [← hf hwv]

private theorem inter_convexHull_same_prism (divAxis : Fin 3) (o : CutOrientation)
    (side : Bool) {c_side : PrismCutConfig} (D_side : PrismTetDecomposition c_side)
    {T₁' T₂' : Finset PrismVertex} (hT₁' : T₁' ∈ D_side.tets) (hT₂' : T₂' ∈ D_side.tets)
    {s t : Finset CubeVertex}
    (hs : s ⊆ T₁'.image (halfPrismVertexMap divAxis o side))
    (ht : t ⊆ T₂'.image (halfPrismVertexMap divAxis o side)) :
    convexHull ℝ (cubeEmbed '' (s : Set CubeVertex)) ∩
      convexHull ℝ (cubeEmbed '' (t : Set CubeVertex)) ⊆
      convexHull ℝ (cubeEmbed '' ((s ∩ t : Finset CubeVertex) : Set CubeVertex)) := by
  let f := halfPrismVertexMap divAxis o side
  let A := halfPrismAffine divAxis o side
  have hf_inj : Function.Injective f := halfPrismVertexMap_injective divAxis o side
  let s' := T₁'.filter (fun v ↦ f v ∈ s)
  let t' := T₂'.filter (fun v ↦ f v ∈ t)
  have hs_eq : s = s'.image f := filter_image_eq f hs
  have ht_eq : t = t'.image f := filter_image_eq f ht
  have hst_eq : s ∩ t = (s' ∩ t').image f := by
    rw [hs_eq, ht_eq, Finset.image_inter _ _ hf_inj]
  rw [hst_eq, hs_eq, ht_eq]
  rw [set_image_cubeEmbed_eq_affine_image_prismEmbed,
    set_image_cubeEmbed_eq_affine_image_prismEmbed,
    set_image_cubeEmbed_eq_affine_image_prismEmbed]
  rw [convexHull_halfPrismAffine_image, convexHull_halfPrismAffine_image,
    convexHull_halfPrismAffine_image]
  intro x ⟨hx₁, hx₂⟩
  rcases hx₁ with ⟨y₁, hy₁, rfl⟩
  rcases hx₂ with ⟨y₂, hy₂, heq⟩
  have hy_eq : y₁ = y₂ := A.injective heq.symm
  subst hy_eq
  exact ⟨y₁, D_side.inter_convexHull T₁' hT₁' T₂' hT₂' s' (Finset.filter_subset _ _) t'
    (Finset.filter_subset _ _) ⟨hy₁, hy₂⟩, rfl⟩

/-- Glue two non-degenerate triangular prism decompositions `D₀` and `D₁` along the diagonal
cutting plane `(divAxis, c (divAxis, false))` with shared main space diagonal `m` into a valid
6-tetrahedron `CubePrismDecomposition c`. -/
noncomputable def cubePrismDecompositionOfPair {c : CubeCutConfig} (divAxis : Fin 3)
    (hsame : HasSameOppOrientation c divAxis) (m : CutOrientation)
    (hc₀ : ¬IsDegeneratePrismConfig (inducedPrismCutConfig c divAxis false m))
    (hc₁ : ¬IsDegeneratePrismConfig (inducedPrismCutConfig c divAxis true m.flip)) :
    CubePrismDecomposition c :=
  let o := c (divAxis, false)
  let c₀ := inducedPrismCutConfig c divAxis false m
  let c₁ := inducedPrismCutConfig c divAxis true m.flip
  let D₀ := canonicalPrismDecomposition hc₀
  let D₁ := canonicalPrismDecomposition hc₁
  let f₀ := halfPrismVertexMap divAxis o false
  let f₁ := halfPrismVertexMap divAxis o true
  let tets₀ := D₀.tets.image (fun T ↦ T.image f₀)
  let tets₁ := D₁.tets.image (fun T ↦ T.image f₁)
  let mainDiag := (prismFaceCut 2 m).image f₀
  have hsame_eq : c (divAxis, true) = o := hsame.symm
  have hf₀_inj : Function.Injective f₀ := halfPrismVertexMap_injective divAxis o false
  have hf₁_inj : Function.Injective f₁ := halfPrismVertexMap_injective divAxis o true
  have hdisj : Disjoint tets₀ tets₁ := by
    rw [Finset.disjoint_left]
    intro T hT₀ hT₁
    rcases Finset.mem_image.mp hT₀ with ⟨T₀, hT₀', rfl⟩
    rcases Finset.mem_image.mp hT₁ with ⟨T₁, _, hEq⟩
    have hsub_q : T₀ ⊆ prismQuadFace 2 := fun v hv ↦ by
      rcases Finset.mem_image.mp (hEq ▸ Finset.mem_image_of_mem _ hv) with ⟨w, _, hvw⟩
      exact (halfPrismVertexMap_range_inter divAxis o v w hvw.symm).1
    have hT₀_eq : T₀ = prismQuadFace 2 :=
      Finset.eq_of_subset_of_card_le hsub_q
        (by rw [D₀.card_eq_four T₀ hT₀', card_prismQuadFace])
    have hallow := D₀.edges_allowed T₀ hT₀' (prismFaceCut 2 m.flip)
      (hT₀_eq ▸ prismFaceCut_subset_quadFace 2 m.flip) (card_prismFaceCut 2 m.flip)
    exact prismFaceCut_flip_notMem_allowed c₀ m (inducedPrismCutConfig_two c divAxis false m)
      hallow
  have hedges_all : ∀ T ∈ tets₀ ∪ tets₁, ∀ e ⊆ T, e.card = 2 →
      e ∈ cubeOrigEdges ∪ cubeConfigCuts c ∪ {mainDiag} := by
    have hmem_cuts : ∀ f : CubeFace, cubeFaceCut f (c f) ∈ cubeConfigCuts c :=
      fun f ↦ Finset.mem_image_of_mem _ (Finset.mem_univ f)
    have hside : ∀ side : Bool, ∀ c_s : PrismCutConfig, ∀ D_s : PrismTetDecomposition c_s,
        c_s 0 = inducedPrismCutConfig c divAxis side (if side then m.flip else m) 0 →
        c_s 1 = inducedPrismCutConfig c divAxis side (if side then m.flip else m) 1 →
        c_s 2 = (if side then m.flip else m) →
        ∀ T ∈ D_s.tets.image (fun T' ↦ T'.image (halfPrismVertexMap divAxis o side)),
          ∀ e ⊆ T, e.card = 2 → e ∈ cubeOrigEdges ∪ cubeConfigCuts c ∪ {mainDiag} := by
      intro side c_s D_s hc0 hc1 hc2 T hT e he hecard
      have hf_inj := halfPrismVertexMap_injective divAxis o side
      rcases Finset.mem_image.mp hT with ⟨T', hT', rfl⟩
      let e' := T'.filter (fun v ↦ halfPrismVertexMap divAxis o side v ∈ e)
      have he_eq : e = e'.image (halfPrismVertexMap divAxis o side) := filter_image_eq _ he
      have he'_card : e'.card = 2 := by
        rw [← Finset.card_image_of_injective e' hf_inj, ← he_eq, hecard]
      have he'_allow := D_s.edges_allowed T' hT' e' (Finset.filter_subset _ _) he'_card
      rw [he_eq]
      rcases Finset.mem_union.mp he'_allow with he'_orig | he'_cut
      · rcases prismOrigEdges_image_mem divAxis o side e' he'_orig with h0 | h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ h0)
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (h1 ▸ hmem_cuts (divAxis, false)))
        · exact Finset.mem_union_left _
            (Finset.mem_union_right _ (h2 ▸ hsame_eq ▸ hmem_cuts (divAxis, true)))
      · rcases Finset.mem_image.mp he'_cut with ⟨k, _, he'k⟩
        rw [← he'k]
        have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
        rcases hk with rfl | rfl | rfl
        · rw [hc0, inducedPrismCutConfig_zero_eq, prismFaceCut0_image_eq]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (hmem_cuts _))
        · rw [hc1, inducedPrismCutConfig_one_eq, prismFaceCut1_image_eq]
          exact Finset.mem_union_left _ (Finset.mem_union_right _ (hmem_cuts _))
        · rw [hc2]
          cases side
          · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl)
          · simp only [↓reduceIte]
            rw [halfPrismVertexMap_faceCut2_eq]
            exact Finset.mem_union_right _ (Finset.mem_singleton.mpr rfl)
    intro T hT e he hecard
    rcases Finset.mem_union.mp hT with hT₀ | hT₁
    · exact hside false c₀ D₀.toPrismTetDecomposition rfl rfl
        (inducedPrismCutConfig_two c divAxis false m) T hT₀ e he hecard
    · exact hside true c₁ D₁.toPrismTetDecomposition rfl rfl
        (inducedPrismCutConfig_two c divAxis true m.flip) T hT₁ e he hecard
  { tets := tets₀ ∪ tets₁
    card_tets := by
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (image_finset_injective hf₀_inj),
        Finset.card_image_of_injective _ (image_finset_injective hf₁_inj),
        D₀.card_tets, D₁.card_tets]
    divAxis := divAxis
    same_opp := hsame
    mainDiag := mainDiag
    mainDiag_mem := halfPrismVertexMap_faceCut2_mem_cubeSpaceDiagonals divAxis o m
    edges_allowed := hedges_all
    card_eq_four := by
      intro T hT
      rcases Finset.mem_union.mp hT with hT₀ | hT₁
      · rcases Finset.mem_image.mp hT₀ with ⟨T₀, hT₀', rfl⟩
        rw [Finset.card_image_of_injective _ hf₀_inj]
        exact D₀.card_eq_four T₀ hT₀'
      · rcases Finset.mem_image.mp hT₁ with ⟨T₁, hT₁', rfl⟩
        rw [Finset.card_image_of_injective _ hf₁_inj]
        exact D₁.card_eq_four T₁ hT₁'
    boundary_edges_conform := by
      intro T hT f e he hface hecard
      rcases Finset.mem_union.mp (hedges_all T hT e he hecard) with h12 | hdiag
      · rcases Finset.mem_union.mp h12 with horig | hcuts
        · exact Or.inl horig
        · rcases Finset.mem_image.mp hcuts with ⟨f', _, rfl⟩
          have hff := cubeFaceCut_subset_cubeFaceVertices_eq f' f (c f') hface
          subst hff
          exact Or.inr rfl
      · rw [Finset.mem_singleton] at hdiag
        subst hdiag
        exfalso
        have hmem := halfPrismVertexMap_faceCut2_mem_cubeSpaceDiagonals divAxis o m
        rcases Finset.mem_image.mp hmem with ⟨d, _, hd_eq⟩
        exact cubeSpaceDiag_not_subset_cubeFaceVertices d f (hd_eq ▸ hface)
    boundary_covered := by
      intro B hB
      rcases Finset.mem_biUnion.mp hB with ⟨f, _, hBf⟩
      rcases Finset.mem_image.mp hBf with ⟨w, hw, rfl⟩
      rcases f with ⟨j, b⟩
      have cover_side : ∀ side : Bool, ∀ c_s : PrismCutConfig, ∀ D_s : PrismTetDecomposition c_s,
          (if side then D_s.tets.image (fun T' ↦ T'.image f₁) else
            D_s.tets.image (fun T' ↦ T'.image f₀)) ⊆ tets₀ ∪ tets₁ →
          ∀ B' ∈ prismBoundaryTriangles c_s,
            ∃ T ∈ tets₀ ∪ tets₁, B'.image (halfPrismVertexMap divAxis o side) ⊆ T := by
        intro side c_s D_s hsub B' hB'
        rcases D_s.boundary_covered B' hB' with ⟨T', hT', hsub'⟩
        refine ⟨T'.image (halfPrismVertexMap divAxis o side), hsub ?_,
          Finset.image_subset_image hsub'⟩
        cases side <;> exact Finset.mem_image_of_mem _ hT'
      have cover₀ := cover_side false c₀ D₀.toPrismTetDecomposition Finset.subset_union_left
      have cover₁ := cover_side true c₁ D₁.toPrismTetDecomposition Finset.subset_union_right
      by_cases hj0 : j = divAxis
      · subst hj0
        have hw' : w ∈ cubeFaceVertices (j, b) \ cubeFaceCut (j, b) o := by
          cases b <;> simpa [hsame_eq] using hw
        have hcov := cubeFaceTriangles_divAxis_cover j o b w hw'
        have h_eq : insert w (cubeFaceCut (j, b) (c (j, b))) =
            insert w (cubeFaceCut (j, b) o) := by
          cases b <;> simp [hsame_eq, o]
        rw [h_eq]
        rcases hcov with h0 | h1
        · rw [h0]
          exact cover₀ (prismTriBase b) (prismTriBase_mem_prismBoundaryTriangles c₀ b)
        · rw [h1]
          exact cover₁ (prismTriBase b) (prismTriBase_mem_prismBoundaryTriangles c₁ b)
      · have hj_cases : j = divAxis + 1 ∨ j = divAxis + 2 := by
          fin_cases divAxis <;> fin_cases j <;> simp_all
        rcases hj_cases with rfl | rfl
        · have hsub_ext : ∃ side : Bool, (divAxis + 1, b) = extFace1 divAxis o side := by
            cases o <;> cases b <;>
              first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩
          rcases hsub_ext with ⟨side, hface_eq⟩
          rw [hface_eq] at hw ⊢
          rcases cubeFaceTriangles_quad1_w divAxis o side (c (extFace1 divAxis o side)) w hw with
            ⟨B', hB', hins⟩
          rw [hins]
          cases side
          · have hB'' : B' ∈ prismQuadTriangles 1 (c₀ 1) := by
              simpa [c₀, inducedPrismCutConfig_one_eq] using hB'
            exact cover₀ B' (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨1, Finset.mem_univ _, hB''⟩))
          · have hB'' : B' ∈ prismQuadTriangles 1 (c₁ 1) := by
              simpa [c₁, inducedPrismCutConfig_one_eq] using hB'
            exact cover₁ B' (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨1, Finset.mem_univ _, hB''⟩))
        · have hface_eq : (divAxis + 2, b) = extFace0 divAxis b := rfl
          rw [hface_eq] at hw ⊢
          rcases cubeFaceTriangles_quad0_w divAxis o b (c (extFace0 divAxis b)) w hw with
            ⟨B', hB', hins⟩
          rw [hins]
          cases b
          · have hB'' : B' ∈ prismQuadTriangles 0 (c₀ 0) := by
              simpa [c₀, inducedPrismCutConfig_zero_eq] using hB'
            exact cover₀ B' (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨0, Finset.mem_univ _, hB''⟩))
          · have hB'' : B' ∈ prismQuadTriangles 0 (c₁ 0) := by
              simpa [c₁, inducedPrismCutConfig_zero_eq] using hB'
            exact cover₁ B' (Finset.mem_union_right _ (Finset.mem_biUnion.mpr
              ⟨0, Finset.mem_univ _, hB''⟩))
    affineIndependent := by
      intro T hT
      rcases Finset.mem_union.mp hT with hT₀ | hT₁
      · rcases Finset.mem_image.mp hT₀ with ⟨T₀, hT₀', rfl⟩
        exact affineIndependent_lifted_tet divAxis o false (D₀.affineIndependent T₀ hT₀')
      · rcases Finset.mem_image.mp hT₁ with ⟨T₁, hT₁', rfl⟩
        exact affineIndependent_lifted_tet divAxis o true (D₁.affineIndependent T₁ hT₁')
    inter_convexHull := by
      have hcross : ∀ T₁' ∈ D₀.tets, ∀ T₂' ∈ D₁.tets,
          ∀ s ⊆ T₁'.image f₀, ∀ t ⊆ T₂'.image f₁,
            convexHull ℝ (cubeEmbed '' (s : Set CubeVertex)) ∩
              convexHull ℝ (cubeEmbed '' (t : Set CubeVertex)) ⊆
              convexHull ℝ (cubeEmbed '' ((s ∩ t : Finset CubeVertex) : Set CubeVertex)) := by
        intro T₁' hT₁' T₂' hT₂' s hs t ht x ⟨hxs, hxt⟩
        let s' := T₁'.filter (fun v ↦ f₀ v ∈ s)
        let t' := T₂'.filter (fun v ↦ f₁ v ∈ t)
        have hs_eq : s = s'.image f₀ := filter_image_eq f₀ hs
        have ht_eq : t = t'.image f₁ := filter_image_eq f₁ ht
        have hx₀ := convexHull_image_halfPrism_subset divAxis o false s' (hs_eq ▸ hxs)
        have hx₁ := convexHull_image_halfPrism_subset divAxis o true t' (ht_eq ▸ hxt)
        rw [mem_halfPrismAffine_image_unitPrismSet_false] at hx₀
        rw [mem_halfPrismAffine_image_unitPrismSet_true] at hx₁
        have hz : diagPlaneLinear divAxis o x = 0 := le_antisymm hx₀.2 hx₁.2
        have hxsD := mem_convexHull_cubeEmbed_inter_diagRect divAxis o false s s' hs_eq hxs hz
        have hxtD := mem_convexHull_cubeEmbed_inter_diagRect divAxis o true t t' ht_eq hxt hz
        let D := (prismQuadFace 2).image f₀
        let u' := t' ∩ prismQuadFace 2
        have htD_eq : t ∩ D = u'.image f₁ := by
          change t ∩ (prismQuadFace 2).image (halfPrismVertexMap divAxis o false) =
            (t' ∩ prismQuadFace 2).image (halfPrismVertexMap divAxis o true)
          rw [ht_eq, ← halfPrismVertexMap_quadFace2_eq divAxis o, Finset.image_inter _ _ hf₁_inj]
        have hno_diag : ¬(prismFaceCut 2 m.flip.flip ⊆ u') := fun hsub ↦
          prismFaceCut_flip_notMem_allowed c₁ m.flip
            (inducedPrismCutConfig_two c divAxis true m.flip)
            (D₁.edges_allowed T₂' hT₂' _ (hsub.trans (Finset.inter_subset_left.trans
              (Finset.filter_subset _ _))) (card_prismFaceCut 2 m.flip.flip))
        rcases prismQuadFace2_subset_triangle_of_not_diag m.flip u' Finset.inter_subset_right
          hno_diag with ⟨B₁, hB₁, hu'B₁⟩
        rcases halfPrismVertexMap_quadTriangles2_match divAxis o m B₁ hB₁ with ⟨B₀, hB₀, hB_eq⟩
        have hB₀_mem : B₀ ∈ prismBoundaryTriangles c₀ :=
          Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨2, Finset.mem_univ _,
            by simpa [c₀, inducedPrismCutConfig_two] using hB₀⟩)
        rcases D₀.boundary_covered B₀ hB₀_mem with ⟨T₃', hT₃', hB₀T₃'⟩
        have htD_sub : t ∩ D ⊆ T₃'.image f₀ := by
          rw [htD_eq]
          exact (Finset.image_subset_image hu'B₁).trans
            (hB_eq ▸ Finset.image_subset_image hB₀T₃')
        have hx_same := inter_convexHull_same_prism divAxis o false
          D₀.toPrismTetDecomposition hT₁' hT₃'
          (Finset.inter_subset_left.trans hs) htD_sub ⟨hxsD, hxtD⟩
        exact convexHull_mono (Set.image_mono (Finset.coe_subset.mpr
          (Finset.inter_subset_inter Finset.inter_subset_left Finset.inter_subset_left))) hx_same
      intro T₁ hT₁ T₂ hT₂ s hs t ht
      rcases Finset.mem_union.mp hT₁ with hT₁₀ | hT₁₁ <;>
        rcases Finset.mem_union.mp hT₂ with hT₂₀ | hT₂₁
      · rcases Finset.mem_image.mp hT₁₀ with ⟨T₁', hT₁', rfl⟩
        rcases Finset.mem_image.mp hT₂₀ with ⟨T₂', hT₂', rfl⟩
        exact inter_convexHull_same_prism divAxis o false
          D₀.toPrismTetDecomposition hT₁' hT₂' hs ht
      · rcases Finset.mem_image.mp hT₁₀ with ⟨T₁', hT₁', rfl⟩
        rcases Finset.mem_image.mp hT₂₁ with ⟨T₂', hT₂', rfl⟩
        exact hcross T₁' hT₁' T₂' hT₂' s hs t ht
      · rcases Finset.mem_image.mp hT₁₁ with ⟨T₁', hT₁', rfl⟩
        rcases Finset.mem_image.mp hT₂₀ with ⟨T₂', hT₂', rfl⟩
        rw [Set.inter_comm, Finset.inter_comm]
        exact hcross T₂' hT₂' T₁' hT₁' t ht s hs
      · rcases Finset.mem_image.mp hT₁₁ with ⟨T₁', hT₁', rfl⟩
        rcases Finset.mem_image.mp hT₂₁ with ⟨T₂', hT₂', rfl⟩
        exact inter_convexHull_same_prism divAxis o true
          D₁.toPrismTetDecomposition hT₁' hT₂' hs ht
    union_convexHull := by
      have hhalf : ∀ side : Bool, ∀ c_s : PrismCutConfig, ∀ D_s : PrismTetDecomposition c_s,
          (⋃ T ∈ D_s.tets.image (fun T' ↦ T'.image (halfPrismVertexMap divAxis o side)),
            convexHull ℝ (cubeEmbed '' (T : Set CubeVertex))) =
            halfPrismAffine divAxis o side '' unitPrismSet := by
        intro side c_s D_s
        calc (⋃ T ∈ D_s.tets.image (fun T' ↦ T'.image (halfPrismVertexMap divAxis o side)),
                convexHull ℝ (cubeEmbed '' (T : Set CubeVertex)))
            = ⋃ T' ∈ D_s.tets, convexHull ℝ (cubeEmbed ''
                ((T'.image (halfPrismVertexMap divAxis o side) : Finset CubeVertex) :
                  Set CubeVertex)) := by simp
          _ = ⋃ T' ∈ D_s.tets, (halfPrismAffine divAxis o side) ''
                convexHull ℝ (prismEmbed '' (T' : Set PrismVertex)) := by
                refine Set.iUnion₂_congr fun T' _ ↦ ?_
                rw [set_image_cubeEmbed_eq_affine_image_prismEmbed,
                  convexHull_halfPrismAffine_image]
          _ = (halfPrismAffine divAxis o side) ''
                (⋃ T' ∈ D_s.tets, convexHull ℝ (prismEmbed '' (T' : Set PrismVertex))) := by
                simp only [Set.image_iUnion]
          _ = halfPrismAffine divAxis o side '' unitPrismSet := by rw [D_s.union_convexHull]
      have hunion_split :
          (⋃ T ∈ tets₀ ∪ tets₁, convexHull ℝ (cubeEmbed '' (T : Set CubeVertex))) =
            (⋃ T ∈ tets₀, convexHull ℝ (cubeEmbed '' (T : Set CubeVertex))) ∪
              (⋃ T ∈ tets₁, convexHull ℝ (cubeEmbed '' (T : Set CubeVertex))) := by
        ext x
        simp [or_and_right, exists_or]
      rw [hunion_split, hhalf false c₀ D₀.toPrismTetDecomposition,
        hhalf true c₁ D₁.toPrismTetDecomposition, union_halfPrism_unitPrismSet] }

@[simp]
theorem cubePrismDecompositionOfPair_divAxis {c : CubeCutConfig} (divAxis : Fin 3)
    (hsame : HasSameOppOrientation c divAxis) (m : CutOrientation)
    (hc₀ : ¬IsDegeneratePrismConfig (inducedPrismCutConfig c divAxis false m))
    (hc₁ : ¬IsDegeneratePrismConfig (inducedPrismCutConfig c divAxis true m.flip)) :
    (cubePrismDecompositionOfPair divAxis hsame m hc₀ hc₁).divAxis = divAxis := by
  simp [cubePrismDecompositionOfPair]

@[simp]
theorem cubePrismDecompositionOfPair_mainDiag {c : CubeCutConfig} (divAxis : Fin 3)
    (hsame : HasSameOppOrientation c divAxis) (m : CutOrientation)
    (hc₀ : ¬IsDegeneratePrismConfig (inducedPrismCutConfig c divAxis false m))
    (hc₁ : ¬IsDegeneratePrismConfig (inducedPrismCutConfig c divAxis true m.flip)) :
    (cubePrismDecompositionOfPair divAxis hsame m hc₀ hc₁).mainDiag =
      (prismFaceCut 2 m).image (halfPrismVertexMap divAxis (c (divAxis, false)) false) := by
  simp [cubePrismDecompositionOfPair]

/-! ### 4. Main Characterization Theorem -/

/-- Every prism-decomposable cube cut configuration admits a dividing axis `divAxis` with matching
opposite cuts and a main diagonal orientation `m` making both induced half-prisms non-degenerate. -/
theorem exists_valid_prismCutPair_of_isPrismDecomposable {c : CubeCutConfig}
    (hc : IsPrismDecomposable c) :
    ∃ divAxis : Fin 3, ∃ m : CutOrientation,
      HasSameOppOrientation c divAxis ∧
      ¬IsDegeneratePrismConfig (inducedPrismCutConfig c divAxis false m) ∧
      ¬IsDegeneratePrismConfig (inducedPrismCutConfig c divAxis true m.flip) := by
  revert c hc
  decide

/-- Canonical 6-tetrahedron prism decomposition of the unit cube for any prism-decomposable
face-cut configuration `c` (`IsPrismDecomposable c`). -/
noncomputable def canonicalCubePrismDecomposition {c : CubeCutConfig}
    (hc : IsPrismDecomposable c) : CubePrismDecomposition c :=
  let h := exists_valid_prismCutPair_of_isPrismDecomposable hc
  cubePrismDecompositionOfPair h.choose h.choose_spec.choose_spec.1 h.choose_spec.choose
    h.choose_spec.choose_spec.2.1 h.choose_spec.choose_spec.2.2

theorem canonicalCubePrismDecomposition_simplicialComplex_space {c : CubeCutConfig}
    (hc : IsPrismDecomposable c) :
    (canonicalCubePrismDecomposition hc).toCubeTetDecomposition.toSimplicialComplex.space =
      unitCubeSet :=
  (canonicalCubePrismDecomposition hc).toSimplicialComplex_space

private def edgeAllowedFast (c : CubeCutConfig) (d v u : CubeVertex) : Prop :=
  cubeHammingDist v u = 1 ∨
    (∃ f : CubeFace, v ∈ cubeFaceCut f (c f) ∧ u ∈ cubeFaceCut f (c f)) ∨
    ({v, u} : Finset CubeVertex) = {d, fun i ↦ !d i}

private instance instDecidableEdgeAllowedFast (c : CubeCutConfig) (d v u : CubeVertex) :
    Decidable (edgeAllowedFast c d v u) :=
  inferInstanceAs
    (Decidable (cubeHammingDist v u = 1 ∨
      (∃ f : CubeFace, v ∈ cubeFaceCut f (c f) ∧ u ∈ cubeFaceCut f (c f)) ∨
      ({v, u} : Finset CubeVertex) = {d, fun i ↦ !d i}))

private theorem edgeAllowedFast_of_mem (c : CubeCutConfig) (d v u : CubeVertex) (hne : v ≠ u)
    (h : ({v, u} : Finset CubeVertex) ∈
      cubeOrigEdges ∪ cubeConfigCuts c ∪ {({d, fun i ↦ !d i} : Finset CubeVertex)}) :
    edgeAllowedFast c d v u := by
  rcases Finset.mem_union.mp h with h12 | hdiag
  · rcases Finset.mem_union.mp h12 with horig | hcuts
    · left
      have : ∀ a b : CubeVertex, a ≠ b → ({a, b} : Finset CubeVertex) ∈ cubeOrigEdges →
          cubeHammingDist a b = 1 := by decide
      exact this v u hne horig
    · right
      left
      rcases Finset.mem_image.mp hcuts with ⟨f, _, hfeq⟩
      exact ⟨f, hfeq ▸ Finset.mem_insert_self v {u},
        hfeq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u)⟩
  · right
    right
    exact Finset.mem_singleton.mp hdiag

private theorem degenerate_blocks_all_mainDiags :
    ∀ (c : CubeCutConfig) (divAxis : Fin 3),
      HasSameOppOrientation c divAxis → IsCubeDegenerate c →
      ∀ d : CubeVertex,
        ∃ w : CubeVertex,
          w ∈ cubeFaceVertices (divAxis, false) \
              cubeFaceCut (divAxis, false) (c (divAxis, false)) ∧
          ∀ v : CubeVertex,
            v ∉ insert w (cubeFaceCut (divAxis, false) (c (divAxis, false))) →
            ∃ u : CubeVertex,
              u ∈ insert w (cubeFaceCut (divAxis, false) (c (divAxis, false))) ∧
              ¬edgeAllowedFast c d v u := by
  decide

private theorem card_cubeFaceTriangle (f : CubeFace) (o : CutOrientation) (w : CubeVertex)
    (hw : w ∈ cubeFaceVertices f \ cubeFaceCut f o) :
    (insert w (cubeFaceCut f o)).card = 3 := by
  revert f o w hw
  decide

/-- Any cube face-cut configuration `c` admitting a 6-tetrahedron `CubePrismDecomposition c` must
satisfy `IsPrismDecomposable c` (some axis has matching opposite cuts and `c` is not
prism-degenerate). -/
theorem isPrismDecomposable_of_cubePrismDecomposition {c : CubeCutConfig}
    (D : CubePrismDecomposition c) : IsPrismDecomposable c := by
  refine ⟨⟨D.divAxis, D.same_opp⟩, fun hdeg ↦ ?_⟩
  rcases Finset.mem_image.mp D.mainDiag_mem with ⟨d, _, hd_eq⟩
  rcases degenerate_blocks_all_mainDiags c D.divAxis D.same_opp hdeg d with ⟨w, hw, hfail⟩
  let B := insert w (cubeFaceCut (D.divAxis, false) (c (D.divAxis, false)))
  have hB_face : B ∈ cubeFaceTriangles (D.divAxis, false) (c (D.divAxis, false)) :=
    Finset.mem_image_of_mem _ hw
  have hB_mem : B ∈ cubeBoundaryTriangles c :=
    Finset.mem_biUnion.mpr ⟨(D.divAxis, false), Finset.mem_univ _, hB_face⟩
  rcases D.boundary_covered B hB_mem with ⟨T, hT, hBT⟩
  have hB_card : B.card = 3 := card_cubeFaceTriangle (D.divAxis, false) (c (D.divAxis, false)) w hw
  have hdiff : (T \ B).card = 1 := by
    rw [Finset.card_sdiff_of_subset hBT, D.card_eq_four T hT, hB_card]
  rcases Finset.card_eq_one.mp hdiff with ⟨v, hv_eq⟩
  rcases Finset.mem_sdiff.mp (hv_eq ▸ Finset.mem_singleton_self v) with ⟨hvT, hvB⟩
  rcases hfail v hvB with ⟨u, huB, hnot_allow⟩
  have hvu_sub : ({v, u} : Finset CubeVertex) ⊆ T := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact hvT
    · exact hBT huB
  have hvu_ne : v ≠ u := fun heq ↦ hvB (heq ▸ huB)
  have hallow := D.edges_allowed T hT {v, u} hvu_sub (Finset.card_pair hvu_ne)
  rw [← hd_eq] at hallow
  exact hnot_allow (edgeAllowedFast_of_mem c d v u hvu_ne hallow)

/-- A 6-tetrahedron prism decomposition of the unit cube conforming to face-cut configuration `c`
exists if and only if `c` is prism-decomposable (`IsPrismDecomposable c`, 44 of the 64
configurations). -/
theorem nonempty_cubePrismDecomposition_iff (c : CubeCutConfig) :
    Nonempty (CubePrismDecomposition c) ↔ IsPrismDecomposable c :=
  ⟨fun ⟨D⟩ ↦ isPrismDecomposable_of_cubePrismDecomposition D,
    fun hc ↦ ⟨canonicalCubePrismDecomposition hc⟩⟩

end Papers.arxiv_2208_07128
