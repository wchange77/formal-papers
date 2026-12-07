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
public import Papers.arxiv_2208_07128.MeshAlgorithm
public import Papers.arxiv_2208_07128.MeshDefs
public import Papers.arxiv_2208_07128.NeighborFlipping
public import Papers.arxiv_2208_07128.PredeterminedCuts

import Mathlib.Tactic.FinCases

/-!
# Periodic Torus, Twisted Möbius Mesh, and Algorithm 1–3 Errata Counterexamples

Formalizes the unstructured mesh counterexamples and compiled-preprint discrepancy proofs for
Section 3.3.2 and Section 3.4 of Timalsina and Knepley, *Tetrahedralization of a Hexahedral Mesh*
(`arXiv:2208.07128v1`), under standard Lean axioms:

1. **4-Cube Periodic Torus Counterexamples (`torusFourMesh`)**:
   - `torusDegenerateConfig`: globally conforming face-cut configuration on the 4-cube periodic
     torus (`Fin 2 × Fin 2`) where cell `(0, 0)` is `IsCubeDegenerate` (`IsEmpty
     (CubeTetDecomposition _)`) while both neighbors `(1, 0)` and `(0, 1)` are
     `IsPrismDecomposable` with `HasDiffOppOrientation` on their shared axes, blocking flips.
   - `torusGreedyState` and `torusGreedyState_forces_steiner`: a `WellFormed` state after 3 greedy
     `sixTetsPrism` choices where the 4th cell `(1, 1)` hits `IsPartialCubeDegenerate` with no
     valid neighbor flip (`findValidFlipFace = none`), forcing `.twelveTetsSteiner`.
2. **Non-Axis-Aligned Twisted 2-Cell Möbius Loop (`mobiusTwoMesh`)**:
   - Realizes an orientation-reversing gluing across `mobiusUntwistedEquiv` (`invertOrient = false`)
     and `mobiusTwistedEquiv` (`invertOrient = true`) on `HexMesh Bool`.
   - `mobiusTwoMesh_run_fiveTets`: starting from initial boundary cuts on cell `true`, visiting
     `false` first induces a Möbius parity obstruction on `true`; `hexToTetStep` flips axis `0`
     of `false` via `applyNeighborFlipState` and resolves `true` into `.fiveTets` with global
     conformity and shared face-cut/triangle identification via `CubeFaceEdgeEquiv`.
3. **Compiled-Source Discrepancies for Algorithms 1–3 (`main.tex`, lines 495–545)**:
   - `alg1FiveCutMismatch_erratum` (Alg. 1, L495–499: 5-cut parity mismatch).
   - `alg2NoUncutPair_erratum` (Alg. 2, L516–518: no uncut opposite pair).
   - `alg3SingleFlipCounterexample_erratum` (Alg. 3, L536: flipping `C'` alone breaks `H'`).
   - `alg3AllDiffMajorityFlip_erratum` (Alg. 3, L531–538: $N = 6$ majority-axis flip fails).
   - `card_steinerInteriorEdges` (Alg. 3, L541: 8 interior Steiner edges vs *"six"* typo).

## Source correspondence
- Section 3.4 (`\label{sec:main}`, lines 486–548, Algorithms 1–3).
-/

public section

namespace Papers.arxiv_2208_07128

open Finset Set

/-! ### 1. Four-Cube Periodic Torus Counterexamples (`torusFourMesh`) -/

/-- Cell index carrier `(x, y) : Fin 2 × Fin 2` for the 4-cube periodic torus mesh. -/
abbrev TorusCell : Type := Fin 2 × Fin 2

theorem card_torusCell : Fintype.card TorusCell = 4 := by decide

/-- Periodic 2×2 torus adjacency along axes `0` and `1` with exterior boundary along axis `2`. -/
def torusAdj (c : TorusCell) (f : CubeFace) : Option (HexGluing TorusCell) :=
  match f.1 with
  | 0 => some ⟨(c.1 + 1, c.2), oppCubeFace f, false⟩
  | 1 => some ⟨(c.1, c.2 + 1), oppCubeFace f, false⟩
  | 2 => none

private theorem oppCubeFace_eq (f : CubeFace) : oppCubeFace f = (f.1, !f.2) := by rfl

private theorem torusAdj_symm_aux (c : TorusCell) (f : CubeFace) (glu : HexGluing TorusCell)
    (h : torusAdj c f = some glu) :
    torusAdj glu.neighbor glu.face = some ⟨c, f, glu.invertOrient⟩ := by
  rcases c with ⟨x, y⟩
  rcases f with ⟨i, b⟩
  fin_cases i <;> fin_cases x <;> fin_cases y <;> cases b <;>
    simp only [torusAdj, oppCubeFace_eq] at h <;> cases h <;> rfl

private theorem torusAdj_irrefl_aux (c : TorusCell) (f : CubeFace) (glu : HexGluing TorusCell)
    (h : torusAdj c f = some glu) : glu.neighbor ≠ c := by
  rcases c with ⟨x, y⟩
  rcases f with ⟨i, b⟩
  fin_cases i <;> fin_cases x <;> fin_cases y <;> cases b <;>
    simp only [torusAdj] at h <;> cases h <;> decide

/-- The 4-cube periodic torus `HexMesh TorusCell`. -/
def torusFourMesh : HexMesh TorusCell where
  adj := torusAdj
  adj_symm := torusAdj_symm_aux
  adj_irrefl := torusAdj_irrefl_aux

@[simp]
theorem torusFourMesh_adj_apply (c : TorusCell) (f : CubeFace) :
    torusFourMesh.adj c f = torusAdj c f := by rfl

/-- Globally conforming cut assignment on `torusFourMesh`: `(0, 0)` (and `(1, 1)`) is
prism-degenerate while its axis-adjacent neighbors `(1, 0)` and `(0, 1)` are prism-decomposable
with `HasDiffOppOrientation` on their shared axes, blocking neighbor flips. -/
def torusDegenerateConfig (c : TorusCell) : CubeCutConfig :=
  fun f ↦ match f.1 with
    | 0 => if Bool.xor (c.1 == 0) f.2 then .falling else .rising
    | 1 => if Bool.xor (c.2 == 0) f.2 then .rising else .falling
    | 2 => .rising

@[simp]
theorem torusDegenerateConfig_apply (c : TorusCell) (f : CubeFace) :
    torusDegenerateConfig c f = match f.1 with
      | 0 => if Bool.xor (c.1 == 0) f.2 then .falling else .rising
      | 1 => if Bool.xor (c.2 == 0) f.2 then .rising else .falling
      | 2 => .rising := by rfl

theorem torusFourMesh_isConforming_torusDegenerateConfig :
    torusFourMesh.IsConforming torusDegenerateConfig := by
  rw [HexMesh.isConforming_iff]
  rintro ⟨x, y⟩ ⟨i, b⟩ glu hadj
  fin_cases i <;> fin_cases x <;> fin_cases y <;> cases b <;>
    simp only [torusFourMesh_adj_apply, torusAdj, oppCubeFace_eq] at hadj <;> cases hadj <;> rfl

theorem isCubeDegenerate_torusDegenerateConfig :
    IsCubeDegenerate (torusDegenerateConfig (0, 0)) := by
  simp only [isCubeDegenerate_iff, hasDiffOppOrientation_iff, torusDegenerateConfig_apply]
  decide

theorem isEmpty_cubeTetDecomposition_torusDegenerateConfig :
    IsEmpty (CubeTetDecomposition (torusDegenerateConfig (0, 0))) :=
  isEmpty_cubeTetDecomposition_of_isCubeDegenerate isCubeDegenerate_torusDegenerateConfig

theorem hasDiffOppOrientation_torusDegenerateConfig :
    HasDiffOppOrientation (torusDegenerateConfig (1, 0)) 0 ∧
      HasDiffOppOrientation (torusDegenerateConfig (0, 1)) 1 ∧
      IsPrismDecomposable (torusDegenerateConfig (1, 0)) ∧
      IsPrismDecomposable (torusDegenerateConfig (0, 1)) := by
  simp only [hasDiffOppOrientation_iff, isPrismDecomposable_iff, isCubeDegenerate_iff,
    hasSameOppOrientation_iff, torusDegenerateConfig_apply]
  decide

/-- Three greedy `IsPrismDecomposable` cell configurations on `(0, 0)`, `(1, 0)`, and `(0, 1)`
of `torusFourMesh` whose glued interfaces trap the 4th cell `(1, 1)`. -/
def torusGreedyThreeConfig : TorusCell → CubeCutConfig
  | (0, 0) => fun _ ↦ .rising
  | (1, 0) => fun f ↦ match f with
    | (1, false) => .rising
    | (1, true) => .falling
    | _ => .rising
  | (0, 1) => fun f ↦ match f with
    | (0, false) => .falling
    | (0, true) => .rising
    | _ => .rising
  | (1, 1) => fun _ ↦ .rising

@[simp]
theorem torusGreedyThreeConfig_00 (f : CubeFace) :
    torusGreedyThreeConfig (0, 0) f = .rising := by rfl

@[simp]
theorem torusGreedyThreeConfig_10 (f : CubeFace) :
    torusGreedyThreeConfig (1, 0) f = match f with
      | (1, false) => .rising
      | (1, true) => .falling
      | _ => .rising := by rfl

@[simp]
theorem torusGreedyThreeConfig_01 (f : CubeFace) :
    torusGreedyThreeConfig (0, 1) f = match f with
      | (0, false) => .falling
      | (0, true) => .rising
      | _ => .rising := by rfl

theorem isPrismDecomposable_torusGreedyThreeConfig :
    IsPrismDecomposable (torusGreedyThreeConfig (0, 0)) ∧
      IsPrismDecomposable (torusGreedyThreeConfig (1, 0)) ∧
      IsPrismDecomposable (torusGreedyThreeConfig (0, 1)) := by
  simp only [isPrismDecomposable_iff, isCubeDegenerate_iff, hasSameOppOrientation_iff,
    hasDiffOppOrientation_iff, torusGreedyThreeConfig_00, torusGreedyThreeConfig_10,
    torusGreedyThreeConfig_01]
  decide

theorem torusGreedyThreeConfig_pairwise_conforming :
    ∀ c₁ ∈ ({(0, 0), (1, 0), (0, 1)} : Finset TorusCell),
      ∀ c₂ ∈ ({(0, 0), (1, 0), (0, 1)} : Finset TorusCell),
        ∀ f : CubeFace, ∀ glu : HexGluing TorusCell,
          torusFourMesh.adj c₁ f = some glu → glu.neighbor = c₂ →
            torusGreedyThreeConfig c₁ f =
              cutOrientEquiv glu.invertOrient (torusGreedyThreeConfig c₂ glu.face) := by
  intro c₁ hc₁ c₂ hc₂ f glu hadj hgn
  rcases c₁ with ⟨x₁, y₁⟩
  rcases c₂ with ⟨x₂, y₂⟩
  rcases f with ⟨i, b⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc₁ hc₂
  fin_cases x₁ <;> fin_cases y₁ <;> fin_cases x₂ <;> fin_cases y₂ <;>
    fin_cases i <;> cases b <;>
    simp only [torusFourMesh_adj_apply, torusAdj, oppCubeFace_eq] at hadj <;>
    cases hadj <;> simp_all

/-- Induced partial cuts on cell `(1, 1)` after marking `(0, 0)`, `(1, 0)`, and `(0, 1)` with
`torusGreedyThreeConfig`: axis `0` is `(R, F)` (parity `false`) and axis `1` is `(F, R)`
(parity `true`). -/
def torusGreedyFourthPartial : PartialCubeCutConfig := fun f ↦ match f with
  | (0, false) => some .rising
  | (0, true) => some .falling
  | (1, false) => some .falling
  | (1, true) => some .rising
  | (2, _) => none

@[simp]
theorem torusGreedyFourthPartial_apply (f : CubeFace) :
    torusGreedyFourthPartial f = match f with
      | (0, false) => some .rising
      | (0, true) => some .falling
      | (1, false) => some .falling
      | (1, true) => some .rising
      | (2, _) => none := by rfl

private theorem torusGreedyTrap_step3_deg :
    IsPartialCubeDegenerate torusGreedyFourthPartial := by
  simp only [isPartialCubeDegenerate_iff, torusGreedyFourthPartial_apply]
  decide

/-- On the greedy 3-cell partial assignment of `torusFourMesh`, `(1, 1)` is
`IsPartialCubeDegenerate` and admits no valid neighbor flip. -/
theorem torusGreedyTrap_step3 :
    IsPartialCubeDegenerate torusGreedyFourthPartial ∧
      ¬HasSameOppOrientation (torusGreedyThreeConfig (0, 1)) 0 ∧
      ¬HasSameOppOrientation (torusGreedyThreeConfig (1, 0)) 1 := by
  refine ⟨torusGreedyTrap_step3_deg, ?_, ?_⟩ <;>
    · simp only [hasSameOppOrientation_iff, torusGreedyThreeConfig_01, torusGreedyThreeConfig_10]
      decide

/-- Predetermined cut map on `torusFourMesh` after marking `(0, 0)`, `(1, 0)`, and `(0, 1)` with
`torusGreedyThreeConfig`. -/
def torusGreedyPred (c : TorusCell) : PartialCubeCutConfig :=
  if c = (1, 1) then torusGreedyFourthPartial else fun f ↦ some (torusGreedyThreeConfig c f)

/-- Explicit `WellFormed` state representing `torusFourMesh` after the 3 greedy `sixTetsPrism`
assignments on `(0, 0)`, `(1, 0)`, and `(0, 1)`. -/
def torusGreedyState : HexMeshState torusFourMesh where
  marked := {(0, 0), (1, 0), (0, 1)}
  predetermined := torusGreedyPred
  chosenConfig := torusGreedyThreeConfig
  method := fun _ ↦ .sixTetsPrism

@[simp]
theorem torusGreedyState_marked : torusGreedyState.marked = {(0, 0), (1, 0), (0, 1)} := by rfl

@[simp]
theorem torusGreedyState_predetermined (c : TorusCell) :
    torusGreedyState.predetermined c = torusGreedyPred c := by rfl

@[simp]
theorem torusGreedyState_chosenConfig (c : TorusCell) :
    torusGreedyState.chosenConfig c = torusGreedyThreeConfig c := by rfl

private theorem torusGreedyState_wellFormed : torusGreedyState.WellFormed where
  marked_total := by
    intro h hh f
    simp only [torusGreedyState_marked, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl <;> rfl
  marked_five := by
    intro h _ hm
    cases hm
  marked_prism := by
    intro h hh _
    simp only [torusGreedyState_marked, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl | rfl
    · exact isPrismDecomposable_torusGreedyThreeConfig.1
    · exact isPrismDecomposable_torusGreedyThreeConfig.2.1
    · exact isPrismDecomposable_torusGreedyThreeConfig.2.2
  partial_conforming := by
    rw [HexMesh.isPartialConforming_iff]
    rintro ⟨x, y⟩ ⟨i, b⟩ glu hadj o hcut
    fin_cases x <;> fin_cases y <;> fin_cases i <;> cases b <;>
      simp only [torusFourMesh_adj_apply, torusAdj, oppCubeFace_eq] at hadj <;>
      cases hadj <;> simp_all [torusGreedyState_predetermined, torusGreedyPred]

/-- Running `hexToTetStep` on cell `(1, 1)` of `torusGreedyState` hits `IsPartialCubeDegenerate`
with `findValidFlipFace = none` and forces `.twelveTetsSteiner`. -/
theorem torusGreedyState_forces_steiner :
    torusGreedyState.WellFormed ∧
      (hexToTetStep torusFourMesh (fun _ _ ↦ none) torusGreedyState (1, 1)).method (1, 1) =
        .twelveTetsSteiner := by
  refine ⟨torusGreedyState_wellFormed, ?_⟩
  have hn_mem : ((1, 1) : TorusCell) ∉ torusGreedyState.marked := by decide
  have hn5 : ¬CanCompleteToFiveTet (torusGreedyState.predetermined (1, 1)) := by
    rw [torusGreedyState_predetermined, canCompleteToFiveTet_iff]
    simp only [torusGreedyPred, ↓reduceIte, torusGreedyFourthPartial_apply]
    decide
  have hdeg : IsPartialCubeDegenerate (torusGreedyState.predetermined (1, 1)) := by
    simpa only [torusGreedyState_predetermined, torusGreedyPred, ↓reduceIte] using
      torusGreedyTrap_step3_deg
  have hno_flip :
      ∀ f : CubeFace, ∀ glu : HexGluing TorusCell,
        ¬IsValidDegenerateFlip torusFourMesh (fun _ _ ↦ none) torusGreedyState (1, 1) f glu := by
    rintro ⟨i, b⟩ glu hval
    have hadj := hval.1
    have hsame := hval.2.2.1
    fin_cases i
    · dsimp only [torusFourMesh_adj_apply, torusAdj] at hadj
      cases hadj
      exact torusGreedyTrap_step3.2.1 hsame
    · dsimp only [torusFourMesh_adj_apply, torusAdj] at hadj
      cases hadj
      exact torusGreedyTrap_step3.2.2 hsame
    · dsimp only [torusFourMesh_adj_apply, torusAdj] at hadj
      cases hadj
  have hfind_none :
      findValidFlipFace torusFourMesh (fun _ _ ↦ none) torusGreedyState (1, 1) = none := by
    rw [findValidFlipFace_def, List.findSome?_eq_none_iff]
    intro f _
    cases hadj : torusFourMesh.adj (1, 1) f with
    | none => rfl
    | some glu =>
      dsimp only
      rw [ite_eq_right_iff]
      intro hval
      exact absurd hval (hno_flip f glu)
  rw [hexToTetStep_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hn_mem),
    ite_eq_right_iff.mpr (fun h ↦ absurd h hn5),
    ite_eq_left_iff.mpr (fun h ↦ absurd hdeg h), hfind_none, markCellState_def]
  simp

/-! ### 2. Non-Axis-Aligned Twisted 2-Cell Möbius Loop (`mobiusTwoMesh`) -/

private def mobiusUntwistedMap (v : CubeVertex) : CubeVertex := ![false, v 0, v 2]
private def mobiusUntwistedInv (w : CubeVertex) : CubeVertex := ![w 1, false, w 2]

private theorem mobiusUntwistedMap_mem :
    ∀ v ∈ cubeFaceVertices (1, false), mobiusUntwistedMap v ∈ cubeFaceVertices (0, false) := by
  decide

private theorem mobiusUntwistedInv_mem :
    ∀ w ∈ cubeFaceVertices (0, false), mobiusUntwistedInv w ∈ cubeFaceVertices (1, false) := by
  decide

private theorem mobiusUntwisted_left :
    ∀ v ∈ cubeFaceVertices (1, false), mobiusUntwistedInv (mobiusUntwistedMap v) = v := by
  decide

private theorem mobiusUntwisted_right :
    ∀ w ∈ cubeFaceVertices (0, false), mobiusUntwistedMap (mobiusUntwistedInv w) = w := by
  decide

private theorem mobiusUntwisted_edge :
    ∀ u ∈ cubeFaceVertices (1, false), ∀ v ∈ cubeFaceVertices (1, false),
      ({u, v} : Finset CubeVertex) ∈ cubeOrigEdges ↔
        ({mobiusUntwistedMap u, mobiusUntwistedMap v} : Finset CubeVertex) ∈ cubeOrigEdges := by
  decide

/-- Non-axis-aligned orientation-preserving gluing `CubeFaceEdgeEquiv (1, false) (0, false)`
mapping `![x₀, false, x₂] ↦ ![false, x₀, x₂]`. -/
def mobiusUntwistedEquiv : CubeFaceEdgeEquiv (1, false) (0, false) where
  toEquiv :=
    { toFun := fun v ↦ ⟨mobiusUntwistedMap v.1, mobiusUntwistedMap_mem v.1 v.2⟩
      invFun := fun w ↦ ⟨mobiusUntwistedInv w.1, mobiusUntwistedInv_mem w.1 w.2⟩
      left_inv := fun v ↦ Subtype.ext (mobiusUntwisted_left v.1 v.2)
      right_inv := fun w ↦ Subtype.ext (mobiusUntwisted_right w.1 w.2) }
  map_origEdge_iff u v := mobiusUntwisted_edge u.1 u.2 v.1 v.2

private theorem mem_mobiusUntwistedMapOnFace_iff (w : CubeVertex) :
    w ∈ mobiusUntwistedEquiv.mapOnFace (cubeFaceCut (1, false) .rising) ↔
      w ∈ cubeFaceCut (0, false) .rising := by
  rw [CubeFaceEdgeEquiv.mem_mapOnFace]
  dsimp only [mobiusUntwistedEquiv, mobiusUntwistedMap]
  revert w
  decide

@[simp]
theorem mobiusUntwistedEquiv_invertOrient : mobiusUntwistedEquiv.invertOrient = false := by
  have heq : mobiusUntwistedEquiv.mapOnFace (cubeFaceCut (1, false) .rising) =
      cubeFaceCut (0, false) .rising := Finset.ext mem_mobiusUntwistedMapOnFace_iff
  have hc := mobiusUntwistedEquiv.mapOnFace_cubeFaceCut .rising
  rw [heq] at hc
  cases hinv : mobiusUntwistedEquiv.invertOrient
  · rfl
  · simp only [hinv, cutOrientEquiv_true, CutOrientation.flip_rising] at hc
    exact absurd hc (by decide)

private def mobiusTwistedMap (v : CubeVertex) : CubeVertex := ![true, v 0, !v 2]
private def mobiusTwistedInv (w : CubeVertex) : CubeVertex := ![w 1, true, !w 2]

private theorem mobiusTwistedMap_mem :
    ∀ v ∈ cubeFaceVertices (1, true), mobiusTwistedMap v ∈ cubeFaceVertices (0, true) := by
  decide

private theorem mobiusTwistedInv_mem :
    ∀ w ∈ cubeFaceVertices (0, true), mobiusTwistedInv w ∈ cubeFaceVertices (1, true) := by
  decide

private theorem mobiusTwisted_left :
    ∀ v ∈ cubeFaceVertices (1, true), mobiusTwistedInv (mobiusTwistedMap v) = v := by
  decide

private theorem mobiusTwisted_right :
    ∀ w ∈ cubeFaceVertices (0, true), mobiusTwistedMap (mobiusTwistedInv w) = w := by
  decide

private theorem mobiusTwisted_edge :
    ∀ u ∈ cubeFaceVertices (1, true), ∀ v ∈ cubeFaceVertices (1, true),
      ({u, v} : Finset CubeVertex) ∈ cubeOrigEdges ↔
        ({mobiusTwistedMap u, mobiusTwistedMap v} : Finset CubeVertex) ∈ cubeOrigEdges := by
  decide

/-- Twisted orientation-reversing gluing `CubeFaceEdgeEquiv (1, true) (0, true)` mapping
`![x₀, true, x₂] ↦ ![true, x₀, !x₂]` (`invertOrient = true`). -/
def mobiusTwistedEquiv : CubeFaceEdgeEquiv (1, true) (0, true) where
  toEquiv :=
    { toFun := fun v ↦ ⟨mobiusTwistedMap v.1, mobiusTwistedMap_mem v.1 v.2⟩
      invFun := fun w ↦ ⟨mobiusTwistedInv w.1, mobiusTwistedInv_mem w.1 w.2⟩
      left_inv := fun v ↦ Subtype.ext (mobiusTwisted_left v.1 v.2)
      right_inv := fun w ↦ Subtype.ext (mobiusTwisted_right w.1 w.2) }
  map_origEdge_iff u v := mobiusTwisted_edge u.1 u.2 v.1 v.2

private theorem mem_mobiusTwistedMapOnFace_iff (w : CubeVertex) :
    w ∈ mobiusTwistedEquiv.mapOnFace (cubeFaceCut (1, true) .rising) ↔
      w ∈ cubeFaceCut (0, true) .falling := by
  rw [CubeFaceEdgeEquiv.mem_mapOnFace]
  dsimp only [mobiusTwistedEquiv, mobiusTwistedMap]
  revert w
  decide

@[simp]
theorem mobiusTwistedEquiv_invertOrient : mobiusTwistedEquiv.invertOrient = true := by
  have heq : mobiusTwistedEquiv.mapOnFace (cubeFaceCut (1, true) .rising) =
      cubeFaceCut (0, true) .falling := Finset.ext mem_mobiusTwistedMapOnFace_iff
  have hc := mobiusTwistedEquiv.mapOnFace_cubeFaceCut .rising
  rw [heq] at hc
  cases hinv : mobiusTwistedEquiv.invertOrient
  · simp only [hinv, cutOrientEquiv_false] at hc
    exact absurd hc (by decide)
  · rfl

private def mobiusAdj (h : Bool) (f : CubeFace) : Option (HexGluing Bool) :=
  match h, f with
  | false, (0, false) => some (HexGluing.ofFaceEquiv true mobiusUntwistedEquiv.symm)
  | false, (0, true) => some (HexGluing.ofFaceEquiv true mobiusTwistedEquiv.symm)
  | true, (1, false) => some (HexGluing.ofFaceEquiv false mobiusUntwistedEquiv)
  | true, (1, true) => some (HexGluing.ofFaceEquiv false mobiusTwistedEquiv)
  | _, _ => none

private theorem mobiusAdj_symm :
    ∀ h : Bool, ∀ f : CubeFace, ∀ glu : HexGluing Bool,
      mobiusAdj h f = some glu →
        mobiusAdj glu.neighbor glu.face = some ⟨h, f, glu.invertOrient⟩ := by
  intro h f glu hadj
  rcases f with ⟨i, b⟩
  cases h <;> fin_cases i <;> cases b <;>
    simp only [mobiusAdj, HexGluing.ofFaceEquiv_eq] at hadj <;>
    cases hadj <;> simp [mobiusAdj]

private theorem mobiusAdj_irrefl :
    ∀ h : Bool, ∀ f : CubeFace, ∀ glu : HexGluing Bool,
      mobiusAdj h f = some glu → glu.neighbor ≠ h := by
  intro h f glu hadj
  rcases f with ⟨i, b⟩
  cases h <;> fin_cases i <;> cases b <;>
    simp only [mobiusAdj, HexGluing.ofFaceEquiv_eq] at hadj <;>
    cases hadj <;> decide

/-- Non-axis-aligned twisted 2-cell Möbius loop `HexMesh Bool` gluing faces
`(1, false) ↔ (0, false)` without orientation reversal and `(1, true) ↔ (0, true)` with
orientation reversal. -/
def mobiusTwoMesh : HexMesh Bool where
  adj := mobiusAdj
  adj_symm := mobiusAdj_symm
  adj_irrefl := mobiusAdj_irrefl

@[simp]
theorem mobiusTwoMesh_adj_false_00 :
    mobiusTwoMesh.adj false (0, false) = some ⟨true, (1, false), false⟩ := by
  simp [mobiusTwoMesh, mobiusAdj]

@[simp]
theorem mobiusTwoMesh_adj_false_01 :
    mobiusTwoMesh.adj false (0, true) = some ⟨true, (1, true), true⟩ := by
  simp [mobiusTwoMesh, mobiusAdj]

@[simp]
theorem mobiusTwoMesh_adj_true_10 :
    mobiusTwoMesh.adj true (1, false) = some ⟨false, (0, false), false⟩ := by
  simp [mobiusTwoMesh, mobiusAdj]

@[simp]
theorem mobiusTwoMesh_adj_true_11 :
    mobiusTwoMesh.adj true (1, true) = some ⟨false, (0, true), true⟩ := by
  simp [mobiusTwoMesh, mobiusAdj]

theorem mobiusTwoMesh_adj_eq_none {h : Bool} {f : CubeFace}
    (hn : ¬(h = false ∧ f.1 = 0 ∨ h = true ∧ f.1 = 1)) :
    mobiusTwoMesh.adj h f = none := by
  rcases f with ⟨i, b⟩
  cases h <;> fin_cases i <;> cases b <;> simp_all [mobiusTwoMesh, mobiusAdj]

/-- Initial boundary cuts on `mobiusTwoMesh`: cell `false` has no cuts, while cell `true` has
exterior axis-`2` cuts `(2, false) = .falling` and `(2, true) = .rising`. -/
def mobiusInitialCuts : Bool → PartialCubeCutConfig
  | false => fun _ ↦ none
  | true => fun f ↦ match f with
    | (2, false) => some .falling
    | (2, true) => some .rising
    | _ => none

@[simp]
theorem mobiusInitialCuts_false (f : CubeFace) : mobiusInitialCuts false f = none := by rfl

@[simp]
theorem mobiusInitialCuts_true (f : CubeFace) :
    mobiusInitialCuts true f = match f with
      | (2, false) => some .falling
      | (2, true) => some .rising
      | _ => none := by rfl

theorem mobiusTwoMesh_isPartialConforming_initial :
    mobiusTwoMesh.IsPartialConforming mobiusInitialCuts := by
  rw [HexMesh.isPartialConforming_iff]
  intro h f glu hadj o hcut
  rcases f with ⟨i, b⟩
  cases h <;> fin_cases i <;> cases b <;>
    simp only [mobiusTwoMesh, mobiusAdj, mobiusInitialCuts_false,
      mobiusInitialCuts_true] at hadj hcut <;>
    cases hadj <;> cases hcut

private theorem mobius_s1_pred_true :
    propagateCuts mobiusTwoMesh mobiusInitialCuts false (completeSameOpp (fun _ ↦ none)) true =
      fun f ↦ match f with
        | (1, false) => some .rising
        | (1, true) => some .falling
        | (2, false) => some .falling
        | (2, true) => some .rising
        | _ => none := by
  ext f
  rw [propagateCuts_apply]
  rcases f with ⟨i, b⟩
  fin_cases i <;> cases b <;>
    simp [mobiusTwoMesh_adj_eq_none, completeSameOpp_apply, Bool.true_eq_false]

private theorem mobius_s1_flip_pred_true (s₁ : HexMeshState mobiusTwoMesh)
    (hs1 : s₁.predetermined true = fun f ↦ match f with
      | (1, false) => some .rising
      | (1, true) => some .falling
      | (2, false) => some .falling
      | (2, true) => some .rising
      | _ => none) :
    flipNeighborPred mobiusTwoMesh s₁.predetermined false 0 true =
      fun f ↦ match f with
        | (1, false) => some .falling
        | (1, true) => some .rising
        | (2, false) => some .falling
        | (2, true) => some .rising
        | _ => none := by
  ext f
  rw [flipNeighborPred_apply]
  rcases f with ⟨i, b⟩
  fin_cases i <;> cases b <;>
    simp [hs1, mobiusTwoMesh_adj_eq_none, Bool.true_eq_false]

/-- Running `runHexToTet mobiusTwoMesh mobiusInitialCuts [false, true]` marks `false` as a 6-tet
prism, detects a Möbius-induced degeneracy on `true`, flips axis `0` of `false` via
`applyNeighborFlipState`, resolves `true` into `.fiveTets` (`uniformCutConfig true`), and yields
globally conforming face cuts identifying shared cuts and triangles under `mobiusUntwistedEquiv`
and `mobiusTwistedEquiv`. -/
theorem mobiusTwoMesh_run_fiveTets :
    let sf := runHexToTet mobiusTwoMesh mobiusInitialCuts [false, true]
    sf.method false = .sixTetsPrism ∧
      sf.method true = .fiveTets ∧
      sf.chosenConfig true = uniformCutConfig true ∧
      mobiusTwoMesh.IsConforming sf.chosenConfig ∧
      mobiusUntwistedEquiv.mapOnFace (cubeFaceCut (1, false) (sf.chosenConfig true (1, false))) =
        cubeFaceCut (0, false) (sf.chosenConfig false (0, false)) ∧
      (cubeFaceTriangles (1, false) (sf.chosenConfig true (1, false))).image
          mobiusUntwistedEquiv.mapOnFace =
        cubeFaceTriangles (0, false) (sf.chosenConfig false (0, false)) ∧
      mobiusTwistedEquiv.mapOnFace (cubeFaceCut (1, true) (sf.chosenConfig true (1, true))) =
        cubeFaceCut (0, true) (sf.chosenConfig false (0, true)) ∧
      (cubeFaceTriangles (1, true) (sf.chosenConfig true (1, true))).image
          mobiusTwistedEquiv.mapOnFace =
        cubeFaceTriangles (0, true) (sf.chosenConfig false (0, true)) := by
  let s₀ := initHexMeshState mobiusTwoMesh mobiusInitialCuts
  let s₁ := hexToTetStep mobiusTwoMesh mobiusInitialCuts s₀ false
  have hstep1 :
      s₁.method false = .sixTetsPrism ∧
        s₁.chosenConfig false = completeSameOpp (fun _ ↦ none) ∧
        s₁.predetermined =
          propagateCuts mobiusTwoMesh mobiusInitialCuts false (completeSameOpp (fun _ ↦ none)) := by
    have hnone : mobiusInitialCuts false = fun _ ↦ none := funext mobiusInitialCuts_false
    have hnum : (s₀.predetermined false).numCuts ≤ 3 := by
      rw [show s₀.predetermined false = fun _ ↦ none from
        (congr_fun (initHexMeshState_predetermined mobiusTwoMesh mobiusInitialCuts) false).trans
          hnone]
      decide
    rcases hexToTetStep_of_numCuts_le_three mobiusTwoMesh mobiusInitialCuts
      (s := s₀) (h := false) (by simp [s₀]) hnum with ⟨hm, hc, hp, _⟩
    rw [initHexMeshState_predetermined, hnone] at hc hp
    exact ⟨hm, hc, hp⟩
  have hs1_marked : s₁.marked = {false} := by
    simp [s₁, s₀, hexToTetStep_marked]
  have hs1_pred_true :
      s₁.predetermined true = fun f ↦ match f with
        | (1, false) => some .rising
        | (1, true) => some .falling
        | (2, false) => some .falling
        | (2, true) => some .rising
        | _ => none := by
    rw [hstep1.2.2]
    exact mobius_s1_pred_true
  have ht_nmem : true ∉ s₁.marked := by simp [hs1_marked]
  have ht_n5 : ¬CanCompleteToFiveTet (s₁.predetermined true) := by
    rw [canCompleteToFiveTet_iff, hs1_pred_true]
    decide
  have ht_deg : IsPartialCubeDegenerate (s₁.predetermined true) := by
    rw [isPartialCubeDegenerate_iff, hs1_pred_true]
    decide
  have hvalid :
      IsValidDegenerateFlip mobiusTwoMesh mobiusInitialCuts s₁ true (1, false)
        ⟨false, (0, false), false⟩ := by
    rw [isValidDegenerateFlip_iff]
    refine ⟨mobiusTwoMesh_adj_true_10, by simp [hs1_marked], ?_, ?_, ?_, ?_⟩
    · simp [hasSameOppOrientation_iff, hstep1.2.1, completeSameOpp_apply]
    · intro glu'' hadj''
      simp only [oppCubeFace_eq, Bool.not_false] at hadj''
      rw [mobiusTwoMesh_adj_false_01, Option.some.injEq] at hadj''
      subst hadj''
      simp [hs1_marked]
    · intro g _; rfl
    · rw [mobius_s1_flip_pred_true s₁ hs1_pred_true, isPartialCubeDegenerate_iff]
      decide
  have hfind :
      findValidFlipFace mobiusTwoMesh mobiusInitialCuts s₁ true =
        some ((1, false), ⟨false, (0, false), false⟩) := by
    rw [findValidFlipFace_def, List.findSome?_cons, mobiusTwoMesh_adj_eq_none (by decide)]
    dsimp only
    rw [List.findSome?_cons, mobiusTwoMesh_adj_eq_none (by decide)]
    dsimp only
    rw [List.findSome?_cons, mobiusTwoMesh_adj_true_10]
    dsimp only
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hvalid hn)]
  let s₁' := applyNeighborFlipState mobiusTwoMesh s₁ false 0
  have hp_after :
      s₁'.predetermined true = fun f ↦ match f with
        | (1, false) => some .falling
        | (1, true) => some .rising
        | (2, false) => some .falling
        | (2, true) => some .rising
        | _ => none := by
    dsimp only [s₁']
    rw [applyNeighborFlipState_def]
    exact mobius_s1_flip_pred_true s₁ hs1_pred_true
  have h5_after : CanCompleteToFiveTet (s₁'.predetermined true) := by
    rw [canCompleteToFiveTet_iff, hp_after]
    decide
  let sf := runHexToTet mobiusTwoMesh mobiusInitialCuts [false, true]
  have hsf_eq : sf = hexToTetStep mobiusTwoMesh mobiusInitialCuts s₁ true := by
    dsimp only [sf]
    rw [runHexToTet_def]
    rfl
  have hsf_step2 :
      sf = markCellState mobiusTwoMesh s₁' true (algFiveTetCompletion (s₁'.predetermined true))
        .fiveTets := by
    rw [hsf_eq, hexToTetStep_def]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h ht_nmem),
      ite_eq_right_iff.mpr (fun h ↦ absurd h ht_n5),
      ite_eq_left_iff.mpr (fun h ↦ absurd ht_deg h), hfind]
    dsimp only
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd h5_after h)]
  have hm_false : sf.method false = .sixTetsPrism := by
    rw [hsf_step2, markCellState_def]
    dsimp only
    rw [Function.update_of_ne Bool.false_ne_true]
    dsimp only [s₁']
    rw [applyNeighborFlipState_def]
    exact hstep1.1
  have hm_true : sf.method true = .fiveTets := by
    rw [hsf_step2, markCellState_def]
    simp
  have hc_true : sf.chosenConfig true = uniformCutConfig true := by
    rw [hsf_step2, markCellState_def]
    dsimp only
    rw [Function.update_self, hp_after]
    have hn_false : ¬CanCompleteToFiveTetParity (fun f : CubeFace ↦ match f with
        | (1, false) => some .falling
        | (1, true) => some .rising
        | (2, false) => some .falling
        | (2, true) => some .rising
        | _ => none) false := by decide
    ext f
    rw [algFiveTetCompletion_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hn_false),
      completeUniformParity_apply, uniformCutConfig_apply]
    rcases f with ⟨i, b⟩
    fin_cases i <;> cases b <;> simp
  have hconf : mobiusTwoMesh.IsConforming sf.chosenConfig :=
    runHexToTet_isConforming mobiusTwoMesh_isPartialConforming_initial (fun b ↦ by cases b <;> simp)
  have hm0 := HexMesh.shared_face_match_of_isConforming hconf mobiusTwoMesh_adj_true_10
    mobiusUntwistedEquiv mobiusUntwistedEquiv_invertOrient
  have hm1 := HexMesh.shared_face_match_of_isConforming hconf mobiusTwoMesh_adj_true_11
    mobiusTwistedEquiv mobiusTwistedEquiv_invertOrient
  exact ⟨hm_false, hm_true, hc_true, hconf, hm0.1, hm0.2, hm1.1, hm1.2⟩

/-! ### 3. Algorithm 1–3 Compiled-Preprint Errata Counterexamples (`main.tex` L495–545) -/

/-- Algorithm 1 (`main.tex`, lines 495–499) fails at $N = 5$ (`partialFiveCutMismatchExample`):
two diff-opp pairs share vertices (parity `false`), yet the 5th cut selects parity `true`, so no
extension admits a 5-tet decomposition, while `algPrismDecomposition` gives a valid 6-tet prism
decomposition. -/
theorem alg1FiveCutMismatch_erratum :
    partialFiveCutMismatchExample.numCuts = 5 ∧
      partialFiveCutMismatchExample.HasPredeterminedDiffOpp 0 ∧
      partialFiveCutMismatchExample.HasPredeterminedDiffOpp 1 ∧
      ¬CanCompleteToFiveTet partialFiveCutMismatchExample ∧
      (∀ c : CubeCutConfig, partialFiveCutMismatchExample.ExtendsTo c →
        IsEmpty (CubeFiveTetDecomposition c)) ∧
      (partialFiveCutMismatchExample.ExtendsTo
          (algPrismDecomposition partialFiveCutMismatchExample) ∧
        IsPrismDecomposable (algPrismDecomposition partialFiveCutMismatchExample) ∧
        Nonempty (CubePrismDecomposition
          (algPrismDecomposition partialFiveCutMismatchExample))) := by
  have hndeg : ¬IsPartialCubeDegenerate partialFiveCutMismatchExample := by
    simp only [isPartialCubeDegenerate_iff, partialFiveCutMismatchExample_apply]; decide
  have hn5 : ¬CanCompleteToFiveTet partialFiveCutMismatchExample := by
    rw [canCompleteToFiveTet_iff]
    rintro ⟨q, _, hq⟩
    cases q
    · have h2 := hq (2, false) .falling (by simp)
      cases h2
    · have h0 := hq (0, false) .rising (by simp)
      cases h0
  refine ⟨partialFiveCutMismatchExample_numCuts,
    ⟨.rising, .falling, by decide, by simp, by simp⟩,
    ⟨.rising, .falling, by decide, by simp, by simp⟩,
    hn5,
    fun c hext ↦ partialFiveCutMismatchExample_isEmpty_fiveTet hext,
    extendsTo_algPrismDecomposition _,
    isPrismDecomposable_algPrismDecomposition_of_not_fiveTet hn5 hndeg,
    ?_⟩
  rw [algPrismDecomposition_def]
  exact partialFiveCutMismatchExample_nonempty_prism.2

/-- Algorithm 2 (`main.tex`, lines 516–518) assumes an uncut opposite pair exists whenever no
predetermined same-orientation opposite pair exists, refuted by `partialFourCutOneDiffExample`
(`N = 4`, Figure `one-different`). -/
theorem alg2NoUncutPair_erratum :
    partialFourCutOneDiffExample.numCuts = 4 ∧
      (¬∃ i : Fin 3, partialFourCutOneDiffExample.HasPredeterminedSameOpp i) ∧
      (¬∃ i : Fin 3,
        partialFourCutOneDiffExample (i, false) = none ∧
        partialFourCutOneDiffExample (i, true) = none) ∧
      ¬CanCompleteToFiveTet partialFourCutOneDiffExample ∧
      IsPrismDecomposable (algPrismDecomposition partialFourCutOneDiffExample) ∧
      Nonempty (CubePrismDecomposition (algPrismDecomposition partialFourCutOneDiffExample)) := by
  have hn5 : ¬CanCompleteToFiveTet partialFourCutOneDiffExample := by
    rw [canCompleteToFiveTet_iff]
    rintro ⟨_, ⟨i, j, hij, ⟨_, _, _, _, hi1⟩, ⟨_, _, _, _, hj1⟩⟩, _⟩
    fin_cases i <;> fin_cases j <;> simp at hij hi1 hj1
  refine ⟨partialFourCutOneDiffExample_numCuts,
    partialFourCutOneDiffExample_not_sameOpp,
    partialFourCutOneDiffExample_not_uncutPair,
    hn5, ?_, ?_⟩ <;>
    · rw [algPrismDecomposition_def]
      first
      | exact partialFourCutOneDiffExample_completeSameOpp_prism.1
      | exact partialFourCutOneDiffExample_completeSameOpp_prism.2

/-- Marked neighbor configuration for Algorithm 3 (`main.tex`, line 536) counterexample: axis `1` is
`(R, R)` while axes `0` and `2` are `(R, F)`. -/
def alg3SingleFlipCounterexample : CubeCutConfig := fun f ↦ match f with
  | (1, false) | (1, true) | (0, false) | (2, false) => .rising
  | (0, true) | (2, true) => .falling

@[simp]
theorem alg3SingleFlipCounterexample_apply (f : CubeFace) :
    alg3SingleFlipCounterexample f = match f with
      | (1, false) | (1, true) | (0, false) | (2, false) => .rising
      | (0, true) | (2, true) => .falling := by rfl

/-- Algorithm 3 (`main.tex`, line 536) erratum: flipping **only** the opposite face
`C' = (1, false)` of marked neighbor `H'` (`flipSingleFace`) turns `H'` degenerate
(`IsEmpty (CubePrismDecomposition _)`) while leaving the shared cut `C = (1, true)` unchanged,
whereas flipping the opposite pair (`flipOppositePair 1`) preserves `IsPrismDecomposable` on `H'`
and reverses the shared cut. -/
theorem alg3SingleFlipCounterexample_erratum :
    IsPrismDecomposable alg3SingleFlipCounterexample ∧
      HasSameOppOrientation alg3SingleFlipCounterexample 1 ∧
      IsCubeDegenerate (flipSingleFace (1, false) alg3SingleFlipCounterexample) ∧
      IsEmpty (CubePrismDecomposition (flipSingleFace (1, false) alg3SingleFlipCounterexample)) ∧
      (flipSingleFace (1, false) alg3SingleFlipCounterexample) (1, true) =
        alg3SingleFlipCounterexample (1, true) ∧
      IsPrismDecomposable (flipOppositePair 1 alg3SingleFlipCounterexample) ∧
      Nonempty (CubePrismDecomposition (flipOppositePair 1 alg3SingleFlipCounterexample)) ∧
      (flipOppositePair 1 alg3SingleFlipCounterexample) (1, true) =
        (alg3SingleFlipCounterexample (1, true)).flip := by
  have hp0 : IsPrismDecomposable alg3SingleFlipCounterexample := by
    simp only [isPrismDecomposable_iff, isCubeDegenerate_iff, hasSameOppOrientation_iff,
      hasDiffOppOrientation_iff, alg3SingleFlipCounterexample_apply]
    decide
  have hdeg1 : IsCubeDegenerate (flipSingleFace (1, false) alg3SingleFlipCounterexample) := by
    simp only [isCubeDegenerate_iff, hasDiffOppOrientation_iff, flipSingleFace_apply,
      alg3SingleFlipCounterexample_apply]
    decide
  have hp_opp : IsPrismDecomposable (flipOppositePair 1 alg3SingleFlipCounterexample) :=
    (isPrismDecomposable_flipOppositePair_iff_of_same
      (by simp [hasSameOppOrientation_iff])).mpr hp0
  exact ⟨hp0,
    by simp [hasSameOppOrientation_iff],
    hdeg1,
    by
      rw [← not_nonempty_iff, nonempty_cubePrismDecomposition_iff, isPrismDecomposable_iff]
      exact fun h ↦ h.2 hdeg1,
    by simp,
    hp_opp,
    (nonempty_cubePrismDecomposition_iff _).mpr hp_opp,
    by simp⟩

/-- Algorithm 3 (`main.tex`, lines 531–538) erratum at $N = 6$: flipping a face on either
majority-parity axis (`0` or `1`) of `allDiffDegenerateExample` still leaves the cube degenerate;
only the minority-parity axis (`2`) resolves degeneracy. -/
theorem alg3AllDiffMajorityFlip_erratum :
    IsCubeDegenerate allDiffDegenerateExample ∧
      IsCubeDegenerate (flipSingleFace (0, false) allDiffDegenerateExample) ∧
      IsCubeDegenerate (flipSingleFace (1, false) allDiffDegenerateExample) ∧
      IsPrismDecomposable (flipSingleFace (2, false) allDiffDegenerateExample) := by
  refine ⟨isCubeDegenerate_allDiffDegenerateExample,
    isCubeDegenerate_flipSingleFace_allDiffDegenerateExample_zero_false, ?_,
    isPrismDecomposable_flipSingleFace_allDiffDegenerateExample_two_false⟩
  simp only [isCubeDegenerate_iff, hasDiffOppOrientation_iff, flipSingleFace_apply,
    allDiffDegenerateExample_apply]
  decide

/-- The interior Steiner edges connecting the Steiner point `none : SteinerVertex` to each of the
8 original cube vertices `some v`. -/
def steinerInteriorEdges : Finset (Finset SteinerVertex) :=
  Finset.univ.image (fun v : CubeVertex ↦ ({none, some v} : Finset SteinerVertex))

/-- Algorithm 3 (`main.tex`, line 541) mentions *"six new interior edges"*, whereas linking each of
the 8 vertices of $H$ to the Steiner point $P$ creates **8** interior edges (cf. Section 3.3.2,
line 467 and Figure 12). -/
theorem card_steinerInteriorEdges : steinerInteriorEdges.card = 8 := by
  rw [steinerInteriorEdges, Finset.card_image_of_injective]
  · exact card_cubeVertex
  · intro u v huv
    dsimp only at huv
    have hmem : (some u : SteinerVertex) ∈ ({none, some v} : Finset SteinerVertex) := by
      rw [← huv]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with h | h
    · cases h
    · exact Option.some.inj h

end Papers.arxiv_2208_07128
