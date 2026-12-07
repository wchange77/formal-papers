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

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2208_07128.CubeDefs
public import Papers.arxiv_2208_07128.CubePrismSplitting
public import Papers.arxiv_2208_07128.Defs
public import Papers.arxiv_2208_07128.FiveTetDecomposition
public import Papers.arxiv_2208_07128.GridMesh
public import Papers.arxiv_2208_07128.MeshDefs
public import Papers.arxiv_2208_07128.NeighborFlipping
public import Papers.arxiv_2208_07128.PredeterminedCuts
public import Papers.arxiv_2208_07128.SteinerDecomposition

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Main Hexahedral-to-Tetrahedral Mesh Triangulation Algorithm

Formalizes the sharp repaired Algorithms 1–3 (`Hex-to-Tet`, `Prism-Decomposition`,
`Degenerate-Case`) on generalized unstructured face-glued hexahedral meshes `HexMesh` (from
`MeshDefs.lean`), together with Euclidean grid mesh realization and lexicographic optimality, for
Timalsina and Knepley, *Tetrahedralization of a Hexahedral Mesh* (`arXiv:2208.07128v1`), under
standard Lean axioms:

1. **5-Tetrahedron & 6-Tetrahedron Subroutines (`CanCompleteToFiveTet`, `algPrismDecomposition`)**:
   - Exact sharp guards and completion procedures for the 5-tet (`algFiveTetCompletion`) and 6-tet
     prism (`algPrismDecomposition`) branches of Algorithm 1 and Algorithm 2.
2. **Generalized Unstructured Neighbor Flip (`IsValidDegenerateFlip`, `findValidFlipFace`)**:
   - Searches glued marked neighbors `(f, glu)` of a degenerate cell across arbitrary dihedral face
     gluings `glu : HexGluing H`, flipping both opposite faces along axis `glu.face.1` of
     `glu.neighbor` (`applyNeighborFlipState`) while guarding against initial predetermined cuts
     `p₀` and marked opposite neighbors, and resolving into either 5-tet or 6-tet post-flip.
3. **Full Execution (`hexToTetStep`, `runHexToTet`) and Optimality Theorems**:
   - Proves termination (`runHexToTet_marked_eq_univ`), state well-formedness
     (`wellFormed_runHexToTet`), 100% initial-cut preservation (`runHexToTet_extends_initial`),
     global face conformity (`runHexToTet_isConforming`), per-element `{5, 6, 12}`-tet bounds,
     Euclidean `Geometry.SimplicialComplex ℝ Euclid3` assembly (`gridRunHexToTetSimplicialComplex`),
     subcubic Steiner-free optimality (`runHexToTet_subcubic_steinerFree`), and lexicographic
     marching-tetrahedra optimality (`runHexToTet_gridLexOrder_marchingTet`).

## Source correspondence
- Section 3.4 (`\label{sec:main}`, lines 485–548, Algorithms 1–3) and Section 3.3.1
  (`\label{sec: flips}`, line 449).
-/

public section

namespace Papers.arxiv_2208_07128

open Finset Set

/-! ### 1. Sharp 5-Tetrahedron and 6-Tetrahedron Subroutines (Algorithms 1 & 2) -/

/-- Decidability of a predetermined matching opposite face pair along axis `i`. -/
instance instDecidableHasPredeterminedSameOpp (p : PartialCubeCutConfig) (i : Fin 3) :
    Decidable (p.HasPredeterminedSameOpp i) :=
  inferInstanceAs
    (Decidable (∃ o : CutOrientation, p (i, false) = some o ∧ p (i, true) = some o))

/-- Decidability of a predetermined differently oriented opposite face pair along axis `i`. -/
instance instDecidableHasPredeterminedDiffOpp (p : PartialCubeCutConfig) (i : Fin 3) :
    Decidable (p.HasPredeterminedDiffOpp i) :=
  inferInstanceAs (Decidable (∃ o₁ o₂ : CutOrientation,
    o₁ ≠ o₂ ∧ p (i, false) = some o₁ ∧ p (i, true) = some o₂))

/-- Guard testing whether `p` has two distinct opposite diff-opp pairs and all predetermined cuts
of `p` share vertex parity `q`. -/
@[expose] def CanCompleteToFiveTetParity (p : PartialCubeCutConfig) (q : Bool) : Prop :=
  (∃ i j : Fin 3, i ≠ j ∧ p.HasPredeterminedDiffOpp i ∧ p.HasPredeterminedDiffOpp j) ∧
    ∀ f : CubeFace, ∀ o : CutOrientation, p f = some o → cubeFaceCutParity f o = q

/-- Decidability of `CanCompleteToFiveTetParity p q`. -/
instance instDecidableCanCompleteToFiveTetParity
    (p : PartialCubeCutConfig) (q : Bool) :
    Decidable (CanCompleteToFiveTetParity p q) :=
  inferInstanceAs (Decidable ((∃ i j : Fin 3, i ≠ j ∧
      p.HasPredeterminedDiffOpp i ∧ p.HasPredeterminedDiffOpp j) ∧
    ∀ f : CubeFace, ∀ o : CutOrientation, p f = some o → cubeFaceCutParity f o = q))

@[simp]
theorem canCompleteToFiveTetParity_iff (p : PartialCubeCutConfig) (q : Bool) :
    CanCompleteToFiveTetParity p q ↔
      (∃ i j : Fin 3, i ≠ j ∧ p.HasPredeterminedDiffOpp i ∧ p.HasPredeterminedDiffOpp j) ∧
        ∀ f : CubeFace, ∀ o : CutOrientation, p f = some o → cubeFaceCutParity f o = q := by rfl

/-- Sharp 5-tetrahedron completion guard for a partial configuration `p`: at least two opposite
pairs have predetermined cuts of different orientations and all predetermined cuts of `p` share
the same vertex parity `q`. -/
@[expose] def CanCompleteToFiveTet (p : PartialCubeCutConfig) : Prop :=
  ∃ q : Bool, CanCompleteToFiveTetParity p q

/-- Decidability of `CanCompleteToFiveTet p`. -/
instance instDecidableCanCompleteToFiveTet (p : PartialCubeCutConfig) :
    Decidable (CanCompleteToFiveTet p) :=
  inferInstanceAs (Decidable (∃ q : Bool, CanCompleteToFiveTetParity p q))

@[simp]
theorem canCompleteToFiveTet_iff (p : PartialCubeCutConfig) :
    CanCompleteToFiveTet p ↔
      ∃ q : Bool,
        (∃ i j : Fin 3, i ≠ j ∧ p.HasPredeterminedDiffOpp i ∧ p.HasPredeterminedDiffOpp j) ∧
          ∀ f : CubeFace, ∀ o : CutOrientation, p f = some o → cubeFaceCutParity f o = q := by rfl

/-- Complete a partial configuration `p` satisfying `CanCompleteToFiveTet p` into a uniform-parity
5-tetrahedron configuration. -/
def algFiveTetCompletion (p : PartialCubeCutConfig) : CubeCutConfig :=
  if CanCompleteToFiveTetParity p false then completeUniformParity false p
  else completeUniformParity true p

theorem algFiveTetCompletion_def (p : PartialCubeCutConfig) :
    algFiveTetCompletion p =
      if CanCompleteToFiveTetParity p false then completeUniformParity false p
      else completeUniformParity true p := by rfl

/-- `algFiveTetCompletion p` extends `p`. -/
theorem extendsTo_algFiveTetCompletion (p : PartialCubeCutConfig) :
    p.ExtendsTo (algFiveTetCompletion p) := by
  dsimp only [algFiveTetCompletion]
  split_ifs
  · exact extendsTo_completeUniformParity false p
  · exact extendsTo_completeUniformParity true p

private theorem hasUniformCutParity_completeUniformParity_of_all {p : PartialCubeCutConfig}
    {q : Bool} (hq : ∀ f : CubeFace, ∀ o : CutOrientation,
      p f = some o → cubeFaceCutParity f o = q) :
    HasUniformCutParity (completeUniformParity q p) q := by
  rw [hasUniformCutParity_iff]
  intro f
  rw [completeUniformParity_apply]
  cases hpf : p f with
  | none => exact (hasUniformCutParity_iff _ q).mp (hasUniformCutParity_uniformCutConfig q) f
  | some o => exact hq f o hpf

/-- Under `CanCompleteToFiveTet p`, `algFiveTetCompletion p` has uniform cut parity (`false` or
`true`), yielding a valid 5-tetrahedron decomposition. -/
theorem hasUniformCutParity_algFiveTetCompletion {p : PartialCubeCutConfig}
    (h5 : CanCompleteToFiveTet p) :
    HasUniformCutParity (algFiveTetCompletion p) false ∨
      HasUniformCutParity (algFiveTetCompletion p) true := by
  dsimp only [algFiveTetCompletion]
  split_ifs with hf
  · exact Or.inl (hasUniformCutParity_completeUniformParity_of_all hf.2)
  · rcases h5 with ⟨q, hq⟩
    cases q
    · exact absurd hq hf
    · exact Or.inr (hasUniformCutParity_completeUniformParity_of_all hq.2)

private theorem card_four_oppFaces {i j : Fin 3} (hij : i ≠ j) :
    ({(i, false), (i, true), (j, false), (j, true)} : Finset CubeFace).card = 4 := by
  revert i j hij; decide

/-- Any partial configuration satisfying `CanCompleteToFiveTet p` has at least 4 predetermined
face cuts. -/
theorem numCuts_ge_four_of_canCompleteToFiveTet {p : PartialCubeCutConfig}
    (h5 : CanCompleteToFiveTet p) : 4 ≤ p.numCuts := by
  rcases h5 with ⟨_, ⟨i, j, hij, ⟨oi₀, oi₁, _, hi0, hi1⟩, ⟨oj₀, oj₁, _, hj0, hj1⟩⟩, _⟩
  have hsub : {(i, false), (i, true), (j, false), (j, true)} ⊆ p.cutFaces := by
    intro f hf
    rw [PartialCubeCutConfig.mem_cutFaces]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl | rfl | rfl <;> simp [hi0, hi1, hj0, hj1]
  exact (card_four_oppFaces hij).symm.trans_le (Finset.card_le_card hsub)

/-- When `p.numCuts = 4`, `CanCompleteToFiveTet p` is equivalent to having two opposite diff-opp
pairs that are non-degenerate (meeting at shared vertices). -/
theorem canCompleteToFiveTet_iff_of_numCuts_eq_four {p : PartialCubeCutConfig}
    (h4 : p.numCuts = 4) :
    CanCompleteToFiveTet p ↔
      (∃ i j : Fin 3, i ≠ j ∧ p.HasPredeterminedDiffOpp i ∧ p.HasPredeterminedDiffOpp j) ∧
        ¬IsPartialCubeDegenerate p := by
  constructor
  · rintro ⟨q, hpairs, hq⟩
    exact ⟨hpairs, fun hdeg ↦ not_isCubeDegenerate_of_hasUniformCutParity
      (hasUniformCutParity_completeUniformParity_of_all hq)
      (isCubeDegenerate_of_extendsTo (extendsTo_completeUniformParity q p) hdeg)⟩
  · rintro ⟨⟨i, j, hij, hi, hj⟩, hndeg⟩
    rcases (exists_fiveTetDecomposition_iff p).mp
      (exists_fiveTetDecomposition_of_four_cuts_meeting_diffOpp h4 hij hi hj hndeg) with ⟨q, hq⟩
    exact ⟨q, ⟨i, j, hij, hi, hj⟩, hq⟩

/-- Sharp prism-completion procedure completing any uncut face to match its opposite face when
predetermined and defaulting uncut opposite pairs to `.rising`. -/
def algPrismDecomposition (p : PartialCubeCutConfig) : CubeCutConfig := completeSameOpp p

theorem algPrismDecomposition_def (p : PartialCubeCutConfig) :
    algPrismDecomposition p = completeSameOpp p := by rfl

@[simp]
theorem algPrismDecomposition_apply (p : PartialCubeCutConfig) (f : CubeFace) :
    algPrismDecomposition p f = completeSameOpp p f := by rfl

/-- `algPrismDecomposition p` extends `p`. -/
theorem extendsTo_algPrismDecomposition (p : PartialCubeCutConfig) :
    p.ExtendsTo (algPrismDecomposition p) := extendsTo_completeSameOpp p

/-- Whenever `p` is non-degenerate and does not have all three opposite pairs predetermined with
different orientations, `algPrismDecomposition p` produces a valid 6-tetrahedron prism
configuration. -/
theorem isPrismDecomposable_algPrismDecomposition {p : PartialCubeCutConfig}
    (hndeg : ¬IsPartialCubeDegenerate p)
    (hnotall : ¬∀ i : Fin 3, p.HasPredeterminedDiffOpp i) :
    IsPrismDecomposable (algPrismDecomposition p) := by
  rw [algPrismDecomposition_def, isPrismDecomposable_iff]
  refine ⟨?_, (isCubeDegenerate_completeSameOpp_iff p).not.mpr hndeg⟩
  by_contra hnosame
  exact hnotall fun i ↦
    (hasDiffOppOrientation_completeSameOpp_iff p i).mp fun hsame ↦ hnosame ⟨i, hsame⟩

/-- Whenever `¬CanCompleteToFiveTet p` and `¬IsPartialCubeDegenerate p`, `algPrismDecomposition p`
is guaranteed to satisfy `IsPrismDecomposable`. -/
theorem isPrismDecomposable_algPrismDecomposition_of_not_fiveTet {p : PartialCubeCutConfig}
    (h5 : ¬CanCompleteToFiveTet p) (hndeg : ¬IsPartialCubeDegenerate p) :
    IsPrismDecomposable (algPrismDecomposition p) := by
  refine isPrismDecomposable_algPrismDecomposition hndeg (fun hall ↦ h5 ?_)
  have hc_ndeg := (isCubeDegenerate_completeSameOpp_iff p).not.mpr hndeg
  have hc_noprism : ¬IsPrismDecomposable (completeSameOpp p) := by
    rw [isPrismDecomposable_iff]
    rintro ⟨⟨i, hi⟩, _⟩
    exact ((hasDiffOppOrientation_completeSameOpp_iff p i).mpr (hall i)) hi
  rcases cubeCutConfig_trichotomy (completeSameOpp p) with hp | (huf | hut) | hd
  · exact absurd hp hc_noprism
  · exact ⟨false, ⟨0, 1, by decide, hall 0, hall 1⟩, fun f o hpf ↦
      (extendsTo_completeSameOpp p f o hpf) ▸ (hasUniformCutParity_iff _ false).mp huf f⟩
  · exact ⟨true, ⟨0, 1, by decide, hall 0, hall 1⟩, fun f o hpf ↦
      (extendsTo_completeSameOpp p f o hpf) ▸ (hasUniformCutParity_iff _ true).mp hut f⟩
  · exact absurd hd hc_ndeg

/-! ### 2. Partial Face Flip and Generalized Neighbor Flip Search (Algorithm 3) -/

/-- Flip a single predetermined face `f` of a partial configuration `p`. -/
def flipPartialFace (f : CubeFace) (p : PartialCubeCutConfig) : PartialCubeCutConfig :=
  fun g ↦ if g = f then (p g).map CutOrientation.flip else p g

@[simp]
theorem flipPartialFace_apply (f : CubeFace) (p : PartialCubeCutConfig) (g : CubeFace) :
    flipPartialFace f p g = if g = f then (p g).map CutOrientation.flip else p g := by rfl

private theorem fin3_eq_three {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (k : Fin 3) : k = a ∨ k = b ∨ k = c := by revert a b c hab hac hbc k; decide

/-- When `p.numCuts ≤ 5`, flipping any face `f` on a predetermined diff-opp axis of `p` yields
a non-degenerate partial configuration (`¬IsPartialCubeDegenerate (flipPartialFace f p)`). -/
theorem not_isPartialCubeDegenerate_flipPartialFace_of_numCuts_le_five
    {p : PartialCubeCutConfig} (h5 : p.numCuts ≤ 5)
    {f : CubeFace} (hdiff : p.HasPredeterminedDiffOpp f.1) :
    ¬IsPartialCubeDegenerate (flipPartialFace f p) := by
  have hno_diff_f : ¬(flipPartialFace f p).HasPredeterminedDiffOpp f.1 := by
    rcases f with ⟨i, b⟩
    rcases hdiff with ⟨o₀, o₁, hne, hi0, hi1⟩
    rintro ⟨u₀, u₁, hune, hu0, hu1⟩
    cases b <;> cases o₀ <;> cases o₁ <;> simp_all [flipPartialFace_apply]
  rw [isPartialCubeDegenerate_iff]
  rintro ⟨a, b, hab, oa₀, oa₁, ob₀, ob₁, hna, hnb, ha0, ha1, hb0, hb1, _⟩
  have haf : a ≠ f.1 := fun heq ↦ hno_diff_f (heq ▸ ⟨oa₀, oa₁, hna, ha0, ha1⟩)
  have hbf : b ≠ f.1 := fun heq ↦ hno_diff_f (heq ▸ ⟨ob₀, ob₁, hnb, hb0, hb1⟩)
  rcases hdiff with ⟨of₀, of₁, _, hf0, hf1⟩
  have hsome_of_ne : ∀ {x : Fin 3} (hx : x ≠ f.1) (s : Bool) {ox : CutOrientation},
      flipPartialFace f p (x, s) = some ox → (p (x, s)).isSome := by
    intro x hx s ox hfp
    have hne : (x, s) ≠ f := fun heq ↦ hx (congrArg Prod.fst heq)
    simp only [flipPartialFace_apply, hne, ↓reduceIte] at hfp
    simp [hfp]
  have hall_some : ∀ g : CubeFace, g ∈ p.cutFaces := by
    rintro ⟨k, s⟩
    rw [PartialCubeCutConfig.mem_cutFaces]
    rcases fin3_eq_three hab haf hbf k with rfl | rfl | rfl
    · cases s <;> [exact hsome_of_ne haf false ha0; exact hsome_of_ne haf true ha1]
    · cases s <;> [exact hsome_of_ne hbf false hb0; exact hsome_of_ne hbf true hb1]
    · cases s <;> simp [hf0, hf1]
  have h6 : p.numCuts = 6 := by
    change p.cutFaces.card = 6
    rw [Finset.eq_univ_iff_forall.mpr hall_some]
    exact card_cubeFace
  omega

/-- Valid single-hop neighbor-flip candidate `(f, glu)` for an unmarked degenerate cell `h`:
`glu.neighbor` is a marked neighbor across `f` with matching opposite cuts along axis `glu.face.1`,
any neighbor across `oppCubeFace glu.face` on `glu.neighbor` is unmarked, neither flipped face of
`glu.neighbor` was user-predetermined in `p₀`, and flipping `glu.neighbor` along `glu.face.1`
resolves `IsPartialCubeDegenerate` on `h`. -/
@[expose] def IsValidDegenerateFlip {H : Type*} [DecidableEq H] (M : HexMesh H)
    (p₀ : H → PartialCubeCutConfig) (s : HexMeshState M) (h : H)
    (f : CubeFace) (glu : HexGluing H) : Prop :=
  M.adj h f = some glu ∧
    glu.neighbor ∈ s.marked ∧
    HasSameOppOrientation (s.chosenConfig glu.neighbor) glu.face.1 ∧
    (∀ glu'' : HexGluing H,
      M.adj glu.neighbor (oppCubeFace glu.face) = some glu'' → glu''.neighbor ∉ s.marked) ∧
    (∀ g : CubeFace, g.1 = glu.face.1 → p₀ glu.neighbor g = none) ∧
    ¬IsPartialCubeDegenerate (flipNeighborPred M s.predetermined glu.neighbor glu.face.1 h)

@[simp]
theorem isValidDegenerateFlip_iff {H : Type*} [DecidableEq H] (M : HexMesh H)
    (p₀ : H → PartialCubeCutConfig) (s : HexMeshState M) (h : H)
    (f : CubeFace) (glu : HexGluing H) :
    IsValidDegenerateFlip M p₀ s h f glu ↔
      M.adj h f = some glu ∧
        glu.neighbor ∈ s.marked ∧
        HasSameOppOrientation (s.chosenConfig glu.neighbor) glu.face.1 ∧
        (∀ glu'' : HexGluing H,
          M.adj glu.neighbor (oppCubeFace glu.face) = some glu'' → glu''.neighbor ∉ s.marked) ∧
        (∀ g : CubeFace, g.1 = glu.face.1 → p₀ glu.neighbor g = none) ∧
        ¬IsPartialCubeDegenerate (flipNeighborPred M s.predetermined glu.neighbor glu.face.1 h) :=
  Iff.rfl

/-- Decidability of `IsValidDegenerateFlip`. -/
instance instDecidableIsValidDegenerateFlip {H : Type*} [DecidableEq H] (M : HexMesh H)
    (p₀ : H → PartialCubeCutConfig) (s : HexMeshState M) (h : H)
    (f : CubeFace) (glu : HexGluing H) :
    Decidable (IsValidDegenerateFlip M p₀ s h f glu) :=
  let _dAdj : Decidable (∀ glu'' : HexGluing H,
      M.adj glu.neighbor (oppCubeFace glu.face) = some glu'' → glu''.neighbor ∉ s.marked) :=
    match M.adj glu.neighbor (oppCubeFace glu.face) with
    | none => isTrue (by intro _ hc; cases hc)
    | some glu'' =>
      if hm : glu''.neighbor ∉ s.marked then isTrue (by intro _ hc; cases hc; exact hm)
      else isFalse (fun hall ↦ hm (hall glu'' rfl))
  decidable_of_iff
    (M.adj h f = some glu ∧
      glu.neighbor ∈ s.marked ∧
      HasSameOppOrientation (s.chosenConfig glu.neighbor) glu.face.1 ∧
      (∀ glu'' : HexGluing H,
        M.adj glu.neighbor (oppCubeFace glu.face) = some glu'' → glu''.neighbor ∉ s.marked) ∧
      (∀ g : CubeFace, g.1 = glu.face.1 → p₀ glu.neighbor g = none) ∧
      ¬IsPartialCubeDegenerate (flipNeighborPred M s.predetermined glu.neighbor glu.face.1 h))
    (isValidDegenerateFlip_iff M p₀ s h f glu).symm

/-- Deterministic search over all 6 faces of `h` returning `some (f, glu)` when a valid neighbor
flip exists and `none` otherwise. -/
@[expose] def findValidFlipFace {H : Type*} [DecidableEq H] (M : HexMesh H)
    (p₀ : H → PartialCubeCutConfig) (s : HexMeshState M) (h : H) :
    Option (CubeFace × HexGluing H) :=
  ([(0, false), (0, true), (1, false), (1, true), (2, false), (2, true)] :
    List CubeFace).findSome? fun f ↦
      match M.adj h f with
      | some glu => if IsValidDegenerateFlip M p₀ s h f glu then some (f, glu) else none
      | none => none

theorem findValidFlipFace_def {H : Type*} [DecidableEq H] (M : HexMesh H)
    (p₀ : H → PartialCubeCutConfig) (s : HexMeshState M) (h : H) :
    findValidFlipFace M p₀ s h =
      ([(0, false), (0, true), (1, false), (1, true), (2, false), (2, true)] :
        List CubeFace).findSome? fun f ↦
          match M.adj h f with
          | some glu => if IsValidDegenerateFlip M p₀ s h f glu then some (f, glu) else none
          | none => none := by rfl

private theorem mem_sixFaces (f : CubeFace) :
    f ∈ ([(0, false), (0, true), (1, false), (1, true), (2, false), (2, true)] : List CubeFace) :=
  by revert f; decide

/-- If `findValidFlipFace` returns `some (f, glu)`, then `IsValidDegenerateFlip` holds. -/
theorem isValidDegenerateFlip_of_findValidFlipFace {H : Type*} [DecidableEq H] {M : HexMesh H}
    {p₀ : H → PartialCubeCutConfig} {s : HexMeshState M} {h : H}
    {f : CubeFace} {glu : HexGluing H}
    (heq : findValidFlipFace M p₀ s h = some (f, glu)) :
    IsValidDegenerateFlip M p₀ s h f glu := by
  dsimp only [findValidFlipFace] at heq
  rcases List.findSome?_eq_some_iff.mp heq with ⟨_, g, _, _, hg, _⟩
  cases hadj : M.adj h g with
  | none => rw [hadj] at hg; cases hg
  | some glu' =>
    rw [hadj] at hg
    dsimp only at hg
    split_ifs at hg with hval
    cases hg
    exact hval

/-- If `findValidFlipFace` returns `none`, then no face of `h` admits a valid neighbor flip. -/
theorem not_isValidDegenerateFlip_of_findValidFlipFace_none {H : Type*} [DecidableEq H]
    {M : HexMesh H} {p₀ : H → PartialCubeCutConfig} {s : HexMeshState M} {h : H}
    (heq : findValidFlipFace M p₀ s h = none) (f : CubeFace) (glu : HexGluing H) :
    ¬IsValidDegenerateFlip M p₀ s h f glu := by
  intro hval
  dsimp only [findValidFlipFace] at heq
  have hnone := List.findSome?_eq_none_iff.mp heq f (mem_sixFaces f)
  rw [hval.1] at hnone
  dsimp only at hnone
  split_ifs at hnone

/-! ### 3. Execution (`hexToTetStep`, `runHexToTet`), Conformity, and Optimality Theorems -/

/-- Apply an opposite-pair flip along axis `i` to marked neighbor `h'` in mesh state `s`. -/
def applyNeighborFlipState {H : Type*} [DecidableEq H] (M : HexMesh H)
    (s : HexMeshState M) (h' : H) (i : Fin 3) : HexMeshState M where
  marked := s.marked
  predetermined := flipNeighborPred M s.predetermined h' i
  chosenConfig := Function.update s.chosenConfig h' (flipOppositePair i (s.chosenConfig h'))
  method := s.method

theorem applyNeighborFlipState_def {H : Type*} [DecidableEq H] (M : HexMesh H)
    (s : HexMeshState M) (h' : H) (i : Fin 3) :
    applyNeighborFlipState M s h' i =
      ⟨s.marked, flipNeighborPred M s.predetermined h' i,
        Function.update s.chosenConfig h' (flipOppositePair i (s.chosenConfig h')),
        s.method⟩ := by rfl

/-- Mark an unmarked cell `h` with total configuration `c` and subdivision method `m`,
propagating `c` across glued faces of `M`. -/
def markCellState {H : Type*} [DecidableEq H] (M : HexMesh H)
    (s : HexMeshState M) (h : H) (c : CubeCutConfig) (m : HexTetMethod) : HexMeshState M where
  marked := insert h s.marked
  predetermined := propagateCuts M s.predetermined h c
  chosenConfig := Function.update s.chosenConfig h c
  method := Function.update s.method h m

theorem markCellState_def {H : Type*} [DecidableEq H] (M : HexMesh H)
    (s : HexMeshState M) (h : H) (c : CubeCutConfig) (m : HexTetMethod) :
    markCellState M s h c m =
      ⟨insert h s.marked, propagateCuts M s.predetermined h c,
        Function.update s.chosenConfig h c, Function.update s.method h m⟩ := by rfl

private theorem cubeFace_eq_or_opp :
    ∀ a b : CubeFace, a.1 = b.1 → a = b ∨ a = oppCubeFace b := by decide

private theorem wellFormed_applyNeighborFlipState {H : Type*} [DecidableEq H] {M : HexMesh H}
    {p₀ : H → PartialCubeCutConfig} {s : HexMeshState M} {h : H} {f : CubeFace}
    {glu : HexGluing H} (hs : s.WellFormed) (hh : h ∉ s.marked)
    (hval : IsValidDegenerateFlip M p₀ s h f glu) :
    (applyNeighborFlipState M s glu.neighbor glu.face.1).WellFormed where
  marked_total := by
    intro m hm_mem g
    dsimp only [applyNeighborFlipState]
    by_cases hm : m = glu.neighbor
    · subst hm
      simp only [flipNeighborPred_apply, ↓reduceIte, Function.update_self,
        flipOppositePair_apply, hs.marked_total _ hm_mem]
      split_ifs <;> rfl
    · simp only [flipNeighborPred_apply, hm, ↓reduceIte, Function.update_of_ne hm]
      cases hadjm : M.adj m g with
      | none => exact hs.marked_total m hm_mem g
      | some glu_m =>
        dsimp only
        have hno : ¬(glu_m.neighbor = glu.neighbor ∧ glu_m.face.1 = glu.face.1) := by
          rintro ⟨hn_eq, hf_eq⟩
          rcases cubeFace_eq_or_opp glu_m.face glu.face hf_eq with hfeq | hfopp
          · have hinj := M.adj_target_inj hadjm hval.1 hn_eq hfeq
            exact hh (hinj.1 ▸ hm_mem)
          · have hadj_sym := M.adj_symm m g glu_m hadjm
            rw [hn_eq, hfopp] at hadj_sym
            exact hval.2.2.2.1 ⟨m, g, glu_m.invertOrient⟩ hadj_sym hm_mem
        simp only [hno, ↓reduceIte]
        exact hs.marked_total m hm_mem g
  marked_five := by
    intro m hm_mem hm5
    by_cases hm : m = glu.neighbor
    · subst hm
      rcases hs.marked_five glu.neighbor hm_mem hm5 with huf | hut
      · exact absurd hval.2.2.1 ((hasUniformCutParity_iff_all_diff _ false).mp huf glu.face.1).1
      · exact absurd hval.2.2.1 ((hasUniformCutParity_iff_all_diff _ true).mp hut glu.face.1).1
    · simp only [applyNeighborFlipState, Function.update_of_ne hm]
      exact hs.marked_five m hm_mem hm5
  marked_prism := by
    intro m hm_mem hmp
    by_cases hm : m = glu.neighbor
    · subst hm
      simp only [applyNeighborFlipState, Function.update_self]
      exact (isPrismDecomposable_flipOppositePair_iff_of_same hval.2.2.1).mpr
        (hs.marked_prism glu.neighbor hm_mem hmp)
    · simp only [applyNeighborFlipState, Function.update_of_ne hm]
      exact hs.marked_prism m hm_mem hmp
  partial_conforming :=
    isPartialConforming_flipNeighborPred hs.partial_conforming glu.neighbor glu.face.1

private theorem extendsInitial_applyNeighborFlipState {H : Type*} [DecidableEq H]
    {M : HexMesh H} {p₀ : H → PartialCubeCutConfig} {s : HexMeshState M} {h : H}
    {f : CubeFace} {glu : HexGluing H} (hp₀ : M.IsPartialConforming p₀)
    (hext₀ : s.ExtendsInitial p₀) (hval : IsValidDegenerateFlip M p₀ s h f glu) :
    (applyNeighborFlipState M s glu.neighbor glu.face.1).ExtendsInitial p₀ := by
  rw [HexMeshState.extendsInitial_iff] at hext₀ ⊢
  rw [HexMesh.isPartialConforming_iff] at hp₀
  intro x g o hx₀
  have hsx := hext₀ x g o hx₀
  dsimp only [applyNeighborFlipState]
  rw [flipNeighborPred_apply]
  by_cases hx : x = glu.neighbor
  · subst hx
    simp only [↓reduceIte]
    by_cases hg : g.1 = glu.face.1
    · rw [hval.2.2.2.2.1 g hg] at hx₀
      cases hx₀
    · simp only [hg, ↓reduceIte]
      exact hsx
  · simp only [hx, ↓reduceIte]
    cases hadjx : M.adj x g with
    | none => exact hsx
    | some glu_x =>
      dsimp only
      have hno : ¬(glu_x.neighbor = glu.neighbor ∧ glu_x.face.1 = glu.face.1) := by
        rintro ⟨hn_eq, hf_eq⟩
        have hp' := hp₀ x g glu_x hadjx o hx₀
        rw [hn_eq] at hp'
        rw [hval.2.2.2.2.1 glu_x.face hf_eq] at hp'
        cases hp'
      simp only [hno, ↓reduceIte]
      exact hsx

private theorem wellFormed_markCellState {H : Type*} [DecidableEq H] {M : HexMesh H}
    {s : HexMeshState M} {h : H} {c : CubeCutConfig} {m : HexTetMethod}
    (hs : s.WellFormed) (hh : h ∉ s.marked) (hext : (s.predetermined h).ExtendsTo c)
    (h5 : m = .fiveTets → HasUniformCutParity c false ∨ HasUniformCutParity c true)
    (hp : m = .sixTetsPrism → IsPrismDecomposable c) :
    (markCellState M s h c m).WellFormed where
  marked_total := by
    intro x hx f
    rcases Finset.mem_insert.mp hx with rfl | hxm
    · simp [markCellState]
    · have hxh : x ≠ h := fun heq ↦ hh (heq ▸ hxm)
      simp only [markCellState, Function.update_of_ne hxh]
      exact propagateCuts_mono hs.partial_conforming hext (hs.marked_total x hxm f)
  marked_five := by
    intro x hx hm5
    rcases Finset.mem_insert.mp hx with rfl | hxm
    · simp only [markCellState, Function.update_self] at hm5 ⊢
      exact h5 hm5
    · have hxh : x ≠ h := fun heq ↦ hh (heq ▸ hxm)
      simp only [markCellState, Function.update_of_ne hxh] at hm5 ⊢
      exact hs.marked_five x hxm hm5
  marked_prism := by
    intro x hx hmp
    rcases Finset.mem_insert.mp hx with rfl | hxm
    · simp only [markCellState, Function.update_self] at hmp ⊢
      exact hp hmp
    · have hxh : x ≠ h := fun heq ↦ hh (heq ▸ hxm)
      simp only [markCellState, Function.update_of_ne hxh] at hmp ⊢
      exact hs.marked_prism x hxm hmp
  partial_conforming := isPartialConforming_propagateCuts hs.partial_conforming h c

private theorem extendsInitial_markCellState {H : Type*} [DecidableEq H] {M : HexMesh H}
    {p₀ : H → PartialCubeCutConfig} {s : HexMeshState M} {h : H} {c : CubeCutConfig}
    {m : HexTetMethod} (hs : s.WellFormed) (hext₀ : s.ExtendsInitial p₀)
    (hext : (s.predetermined h).ExtendsTo c) :
    (markCellState M s h c m).ExtendsInitial p₀ := by
  rw [HexMeshState.extendsInitial_iff] at hext₀ ⊢
  exact fun x g o hx₀ ↦ propagateCuts_mono hs.partial_conforming hext (hext₀ x g o hx₀)

/-- Single step of the repaired `Hex-to-Tet` algorithm on cell `h` of unstructured mesh `M` under
initial user-predetermined constraints `p₀`. After a neighbor flip, checks `CanCompleteToFiveTet`
before falling back to `algPrismDecomposition` so Möbius or self-adjacent wraparounds can also
resolve into 5 tetrahedra. -/
def hexToTetStep {H : Type*} [DecidableEq H] (M : HexMesh H)
    (p₀ : H → PartialCubeCutConfig) (s : HexMeshState M) (h : H) : HexMeshState M :=
  if h ∈ s.marked then s
  else if CanCompleteToFiveTet (s.predetermined h) then
    markCellState M s h (algFiveTetCompletion (s.predetermined h)) .fiveTets
  else if IsPartialCubeDegenerate (s.predetermined h) then
    match findValidFlipFace M p₀ s h with
    | some (_, glu) =>
      let s₁ := applyNeighborFlipState M s glu.neighbor glu.face.1
      if CanCompleteToFiveTet (s₁.predetermined h) then
        markCellState M s₁ h (algFiveTetCompletion (s₁.predetermined h)) .fiveTets
      else
        markCellState M s₁ h (algPrismDecomposition (s₁.predetermined h)) .sixTetsPrism
    | none =>
      markCellState M s h (completeSameOpp (s.predetermined h)) .twelveTetsSteiner
  else
    markCellState M s h (algPrismDecomposition (s.predetermined h)) .sixTetsPrism

theorem hexToTetStep_def {H : Type*} [DecidableEq H] (M : HexMesh H)
    (p₀ : H → PartialCubeCutConfig) (s : HexMeshState M) (h : H) :
    hexToTetStep M p₀ s h =
      if h ∈ s.marked then s
      else if CanCompleteToFiveTet (s.predetermined h) then
        markCellState M s h (algFiveTetCompletion (s.predetermined h)) .fiveTets
      else if IsPartialCubeDegenerate (s.predetermined h) then
        match findValidFlipFace M p₀ s h with
        | some (_, glu) =>
          let s₁ := applyNeighborFlipState M s glu.neighbor glu.face.1
          if CanCompleteToFiveTet (s₁.predetermined h) then
            markCellState M s₁ h (algFiveTetCompletion (s₁.predetermined h)) .fiveTets
          else
            markCellState M s₁ h (algPrismDecomposition (s₁.predetermined h)) .sixTetsPrism
        | none =>
          markCellState M s h (completeSameOpp (s.predetermined h)) .twelveTetsSteiner
      else
        markCellState M s h (algPrismDecomposition (s.predetermined h)) .sixTetsPrism := by rfl

@[simp]
theorem hexToTetStep_marked {H : Type*} [DecidableEq H] (M : HexMesh H)
    (p₀ : H → PartialCubeCutConfig) (s : HexMeshState M) (h : H) :
    (hexToTetStep M p₀ s h).marked = insert h s.marked := by
  dsimp only [hexToTetStep]
  split_ifs with hm
  · exact (Finset.insert_eq_of_mem hm).symm
  · rfl
  · cases findValidFlipFace M p₀ s h with
    | none => rfl
    | some fglu =>
      rcases fglu with ⟨_, glu⟩
      dsimp only
      split_ifs <;> rfl
  · rfl

/-- Processing an unmarked cell `h ∉ s.marked` strictly increases `s.marked.card` by `1`. -/
theorem hexToTetStep_card_marked {H : Type*} [DecidableEq H] (M : HexMesh H)
    (p₀ : H → PartialCubeCutConfig) {s : HexMeshState M} {h : H} (hh : h ∉ s.marked) :
    (hexToTetStep M p₀ s h).marked.card = s.marked.card + 1 := by
  rw [hexToTetStep_marked, Finset.card_insert_of_notMem hh]

/-- `hexToTetStep` preserves `HexMeshState.WellFormed`. -/
theorem wellFormed_hexToTetStep {H : Type*} [DecidableEq H] {M : HexMesh H}
    {p₀ : H → PartialCubeCutConfig} {s : HexMeshState M} (hs : s.WellFormed) (h : H) :
    (hexToTetStep M p₀ s h).WellFormed := by
  dsimp only [hexToTetStep]
  split_ifs with hm h5 hdeg
  · exact hs
  · exact wellFormed_markCellState hs hm (extendsTo_algFiveTetCompletion _)
      (fun _ ↦ hasUniformCutParity_algFiveTetCompletion h5) (by intro hc; cases hc)
  · cases hfind : findValidFlipFace M p₀ s h with
    | none =>
      exact wellFormed_markCellState hs hm (extendsTo_completeSameOpp _)
        (by intro hc; cases hc) (by intro hc; cases hc)
    | some fglu =>
      rcases fglu with ⟨f, glu⟩
      have hval := isValidDegenerateFlip_of_findValidFlipFace hfind
      have hs₁ := wellFormed_applyNeighborFlipState hs hm hval
      dsimp only
      split_ifs with h5'
      · exact wellFormed_markCellState hs₁ hm (extendsTo_algFiveTetCompletion _)
          (fun _ ↦ hasUniformCutParity_algFiveTetCompletion h5') (by intro hc; cases hc)
      · exact wellFormed_markCellState hs₁ hm (extendsTo_algPrismDecomposition _)
          (by intro hc; cases hc)
          (fun _ ↦ isPrismDecomposable_algPrismDecomposition_of_not_fiveTet h5' hval.2.2.2.2.2)
  · exact wellFormed_markCellState hs hm (extendsTo_algPrismDecomposition _)
      (by intro hc; cases hc)
      (fun _ ↦ isPrismDecomposable_algPrismDecomposition_of_not_fiveTet h5 hdeg)

/-- `hexToTetStep` preserves all user-predetermined initial face cuts `p₀`. -/
theorem extendsInitial_hexToTetStep {H : Type*} [DecidableEq H] {M : HexMesh H}
    {p₀ : H → PartialCubeCutConfig} {s : HexMeshState M} (hp₀ : M.IsPartialConforming p₀)
    (hs : s.WellFormed) (hext₀ : s.ExtendsInitial p₀) (h : H) :
    (hexToTetStep M p₀ s h).ExtendsInitial p₀ := by
  dsimp only [hexToTetStep]
  split_ifs with hm h5 hdeg
  · exact hext₀
  · exact extendsInitial_markCellState hs hext₀ (extendsTo_algFiveTetCompletion _)
  · cases hfind : findValidFlipFace M p₀ s h with
    | none => exact extendsInitial_markCellState hs hext₀ (extendsTo_completeSameOpp _)
    | some fglu =>
      rcases fglu with ⟨f, glu⟩
      have hval := isValidDegenerateFlip_of_findValidFlipFace hfind
      have hs₁ := wellFormed_applyNeighborFlipState hs hm hval
      have hext₁ := extendsInitial_applyNeighborFlipState hp₀ hext₀ hval
      dsimp only
      split_ifs
      · exact extendsInitial_markCellState hs₁ hext₁ (extendsTo_algFiveTetCompletion _)
      · exact extendsInitial_markCellState hs₁ hext₁ (extendsTo_algPrismDecomposition _)
  · exact extendsInitial_markCellState hs hext₀ (extendsTo_algPrismDecomposition _)

/-- Complete `Hex-to-Tet` mesh triangulation procedure iterating `hexToTetStep` over `order`. -/
def runHexToTet {H : Type*} [DecidableEq H] (M : HexMesh H)
    (p₀ : H → PartialCubeCutConfig) (order : List H) : HexMeshState M :=
  order.foldl (hexToTetStep M p₀) (initHexMeshState M p₀)

theorem runHexToTet_def {H : Type*} [DecidableEq H] (M : HexMesh H)
    (p₀ : H → PartialCubeCutConfig) (order : List H) :
    runHexToTet M p₀ order = order.foldl (hexToTetStep M p₀) (initHexMeshState M p₀) := by rfl

private theorem foldl_hexToTetStep_marked {H : Type*} [DecidableEq H] (M : HexMesh H)
    (p₀ : H → PartialCubeCutConfig) (l : List H) (s : HexMeshState M) :
    (l.foldl (hexToTetStep M p₀) s).marked = s.marked ∪ l.toFinset := by
  induction l generalizing s with
  | nil => simp
  | cons h hs ih =>
    simp only [List.foldl_cons, ih, hexToTetStep_marked, List.toFinset_cons]
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    tauto

private theorem foldl_hexToTetStep_wellFormed {H : Type*} [DecidableEq H] {M : HexMesh H}
    {p₀ : H → PartialCubeCutConfig} (hp₀ : M.IsPartialConforming p₀) (l : List H)
    {s : HexMeshState M} (hs : s.WellFormed) (hext₀ : s.ExtendsInitial p₀) :
    (l.foldl (hexToTetStep M p₀) s).WellFormed ∧
      (l.foldl (hexToTetStep M p₀) s).ExtendsInitial p₀ := by
  induction l generalizing s with
  | nil => exact ⟨hs, hext₀⟩
  | cons h tl ih =>
    exact ih (wellFormed_hexToTetStep hs h) (extendsInitial_hexToTetStep hp₀ hs hext₀ h)

/-- `runHexToTet M p₀ order` marks precisely `order.toFinset`. -/
@[simp]
theorem runHexToTet_marked {H : Type*} [DecidableEq H] (M : HexMesh H)
    (p₀ : H → PartialCubeCutConfig) (order : List H) :
    (runHexToTet M p₀ order).marked = order.toFinset := by
  rw [runHexToTet_def, foldl_hexToTetStep_marked, initHexMeshState_marked, Finset.empty_union]

/-- Termination and full marking: when `order` visits every cell of `H`, `runHexToTet` marks
`Finset.univ`. -/
theorem runHexToTet_marked_eq_univ {H : Type*} [Fintype H] [DecidableEq H] (M : HexMesh H)
    (p₀ : H → PartialCubeCutConfig) {order : List H} (hfull : ∀ h : H, h ∈ order) :
    (runHexToTet M p₀ order).marked = Finset.univ := by
  rw [runHexToTet_marked]
  ext h
  simp [hfull h]

/-- `runHexToTet` produces a `WellFormed` mesh state whenever `p₀` is face-conforming on `M`. -/
theorem wellFormed_runHexToTet {H : Type*} [DecidableEq H] {M : HexMesh H}
    {p₀ : H → PartialCubeCutConfig} (hp₀ : M.IsPartialConforming p₀) (order : List H) :
    (runHexToTet M p₀ order).WellFormed :=
  (foldl_hexToTetStep_wellFormed hp₀ order (wellFormed_initHexMeshState hp₀)
    (extendsInitial_initHexMeshState M p₀)).1

/-- Initial-cut preservation: `runHexToTet` preserves 100% of user-predetermined cuts in `p₀`. -/
theorem runHexToTet_extends_initial {H : Type*} [DecidableEq H] {M : HexMesh H}
    {p₀ : H → PartialCubeCutConfig} (hp₀ : M.IsPartialConforming p₀) {order : List H}
    (hfull : ∀ h : H, h ∈ order) (h : H) (f : CubeFace) (o : CutOrientation)
    (hinit : p₀ h f = some o) :
    (runHexToTet M p₀ order).chosenConfig h f = o := by
  rcases foldl_hexToTetStep_wellFormed hp₀ order (wellFormed_initHexMeshState hp₀)
    (extendsInitial_initHexMeshState M p₀) with ⟨hwf, hext⟩
  rw [HexMeshState.extendsInitial_iff] at hext
  have hm : h ∈ (runHexToTet M p₀ order).marked := by
    rw [runHexToTet_marked]
    exact List.mem_toFinset.mpr (hfull h)
  exact Option.some.inj ((hwf.marked_total h hm f).symm.trans (hext h f o hinit))

/-- Global face conformity: `runHexToTet` produces a globally face-conforming cut assignment
across all glued interior faces of `M`. -/
theorem runHexToTet_isConforming {H : Type*} [DecidableEq H] {M : HexMesh H}
    {p₀ : H → PartialCubeCutConfig} (hp₀ : M.IsPartialConforming p₀) {order : List H}
    (hfull : ∀ h : H, h ∈ order) :
    M.IsConforming (runHexToTet M p₀ order).chosenConfig :=
  HexMeshState.isConforming_of_all_marked (wellFormed_runHexToTet hp₀ order) fun h ↦ by
    rw [runHexToTet_marked]
    exact List.mem_toFinset.mpr (hfull h)

/-- Canonical per-element 5-, 6-, or 12-tetrahedron geometric decomposition produced by
`runHexToTet` on every cell `h : H`. -/
noncomputable def runHexToTet_elementResult {H : Type*} [DecidableEq H] {M : HexMesh H}
    {p₀ : H → PartialCubeCutConfig} (hp₀ : M.IsPartialConforming p₀) {order : List H}
    (hfull : ∀ h : H, h ∈ order) (h : H) :
    HexElementResult ((runHexToTet M p₀ order).chosenConfig h) :=
  (runHexToTet M p₀ order).elementResult (wellFormed_runHexToTet hp₀ order) h
    (by rw [runHexToTet_marked]; exact List.mem_toFinset.mpr (hfull h))

/-- Every element in `runHexToTet` is decomposed into 5, 6, or 12 tetrahedra. -/
theorem runHexToTet_elementResult_tetCount_mem {H : Type*} [DecidableEq H] {M : HexMesh H}
    {p₀ : H → PartialCubeCutConfig} (hp₀ : M.IsPartialConforming p₀) {order : List H}
    (hfull : ∀ h : H, h ∈ order) (h : H) :
    (runHexToTet_elementResult hp₀ hfull h).method.tetCount ∈ ({5, 6, 12} : Set ℕ) :=
  HexMeshState.elementResult_tetCount_mem _ _ h _

/-- Extend a subtype configuration `cfgSub : ↥cells → CubeCutConfig` to `GridCell → CubeCutConfig`
by defaulting exterior grid coordinates to `.rising`. -/
def extendGridConfig (cells : Finset GridCell) (cfgSub : ↥cells → CubeCutConfig) :
    GridCell → CubeCutConfig :=
  fun g ↦ if hg : g ∈ cells then cfgSub ⟨g, hg⟩ else fun _ ↦ .rising

@[simp]
theorem extendGridConfig_mem {cells : Finset GridCell} (cfgSub : ↥cells → CubeCutConfig)
    {g : GridCell} (hg : g ∈ cells) :
    extendGridConfig cells cfgSub g = cfgSub ⟨g, hg⟩ := by simp [extendGridConfig, hg]

/-- Global Euclidean `Geometry.SimplicialComplex ℝ Euclid3` constructed by running `runHexToTet`
on `gridHexMesh cells`. -/
noncomputable def gridRunHexToTetSimplicialComplex (cells : Finset GridCell)
    (p₀ : ↥cells → PartialCubeCutConfig) (hp₀ : (gridHexMesh cells).IsPartialConforming p₀)
    (order : List ↥cells) (hfull : ∀ g : ↥cells, g ∈ order) :
    Geometry.SimplicialComplex ℝ Euclid3 :=
  let s := runHexToTet (gridHexMesh cells) p₀ order
  gridMeshSimplicialComplex cells (extendGridConfig cells s.chosenConfig)
    ((gridHexMesh_isConforming_iff cells (extendGridConfig cells s.chosenConfig)).mp (by
      have hc := runHexToTet_isConforming hp₀ hfull
      rw [HexMesh.isConforming_iff] at hc ⊢
      intro g₁ f glu hadj
      have hcon := hc g₁ f glu hadj
      rw [extendGridConfig_mem s.chosenConfig g₁.2,
        extendGridConfig_mem s.chosenConfig glu.neighbor.2]
      exact hcon))
    (fun g hg ↦
      extendGridConfig_mem s.chosenConfig hg ▸ runHexToTet_elementResult hp₀ hfull ⟨g, hg⟩)

/-- The underlying geometric space of `gridRunHexToTetSimplicialComplex` equals the union of the
translated unit cubes `⋃ g ∈ cells, translatedUnitCube g`. -/
theorem gridRunHexToTetSimplicialComplex_space (cells : Finset GridCell)
    (p₀ : ↥cells → PartialCubeCutConfig) (hp₀ : (gridHexMesh cells).IsPartialConforming p₀)
    (order : List ↥cells) (hfull : ∀ g : ↥cells, g ∈ order) :
    (gridRunHexToTetSimplicialComplex cells p₀ hp₀ order hfull).space =
      ⋃ g ∈ cells, translatedUnitCube g :=
  gridMeshSimplicialComplex_space _ _ _ _

/-- Steiner-free single-step guarantee: whenever an unmarked cell `h` is visited with
`¬IsPartialCubeDegenerate (s.predetermined h)`, `hexToTetStep` uses 5 or 6 tetrahedra with zero
Steiner points and leaves all other cells' methods and configurations unchanged. -/
theorem hexToTetStep_steinerFree_of_not_degenerate {H : Type*} [DecidableEq H] (M : HexMesh H)
    (p₀ : H → PartialCubeCutConfig) {s : HexMeshState M} {h : H} (hh : h ∉ s.marked)
    (hndeg : ¬IsPartialCubeDegenerate (s.predetermined h)) :
    (hexToTetStep M p₀ s h).method h ≠ .twelveTetsSteiner ∧
      ∀ x : H, x ≠ h →
        (hexToTetStep M p₀ s h).method x = s.method x ∧
          (hexToTetStep M p₀ s h).chosenConfig x = s.chosenConfig x := by
  dsimp only [hexToTetStep]
  rw [ite_eq_right_iff.mpr (fun hm ↦ absurd hm hh),
    ite_eq_right_iff.mpr (fun hd ↦ absurd hd hndeg)]
  split_ifs <;> exact ⟨by simp [markCellState], fun x hx ↦ by
    simp [markCellState, Function.update_of_ne hx]⟩

/-- On a single cube with any non-degenerate initial partial configuration `p₀`, `runHexToTet`
decomposes the cube into 5 or 6 tetrahedra with zero Steiner points. -/
theorem runHexToTet_singleCube_steinerFree {p₀ : Unit → PartialCubeCutConfig}
    (hndeg : ¬IsPartialCubeDegenerate (p₀ ())) :
    (runHexToTet singleCubeHexMesh p₀ [()]).method () ≠ .twelveTetsSteiner :=
  (hexToTetStep_steinerFree_of_not_degenerate singleCubeHexMesh p₀
    (s := initHexMeshState singleCubeHexMesh p₀) (h := ()) (by simp)
    (by simpa only [initHexMeshState_predetermined] using hndeg)).1

/-- Whenever an unmarked cell `h` is visited with at most 3 predetermined face cuts,
`hexToTetStep` assigns `.sixTetsPrism` via `completeSameOpp` with zero Steiner points. -/
theorem hexToTetStep_of_numCuts_le_three {H : Type*} [DecidableEq H] (M : HexMesh H)
    (p₀ : H → PartialCubeCutConfig) {s : HexMeshState M} {h : H} (hh : h ∉ s.marked)
    (h3 : (s.predetermined h).numCuts ≤ 3) :
    (hexToTetStep M p₀ s h).method h = .sixTetsPrism ∧
      (hexToTetStep M p₀ s h).chosenConfig h = completeSameOpp (s.predetermined h) ∧
      (hexToTetStep M p₀ s h).predetermined =
        propagateCuts M s.predetermined h (completeSameOpp (s.predetermined h)) ∧
      ∀ x : H, x ≠ h →
        (hexToTetStep M p₀ s h).method x = s.method x ∧
          (hexToTetStep M p₀ s h).chosenConfig x = s.chosenConfig x := by
  have hn5 : ¬CanCompleteToFiveTet (s.predetermined h) := fun h5 ↦ by
    have := numCuts_ge_four_of_canCompleteToFiveTet h5
    omega
  have hndeg : ¬IsPartialCubeDegenerate (s.predetermined h) := fun hd ↦ by
    have := numCuts_ge_four_of_isPartialCubeDegenerate hd
    omega
  dsimp only [hexToTetStep]
  rw [ite_eq_right_iff.mpr (fun hm ↦ absurd hm hh),
    ite_eq_right_iff.mpr (fun h5 ↦ absurd h5 hn5),
    ite_eq_right_iff.mpr (fun hd ↦ absurd hd hndeg)]
  exact ⟨by simp [markCellState], by simp [markCellState, algPrismDecomposition_def],
    by simp [markCellState, algPrismDecomposition_def],
    fun x hx ↦ by simp [markCellState, Function.update_of_ne hx]⟩

/-- On any mesh where every cell has at most 3 interior neighbors with zero initial cuts,
`runHexToTet` in any cell order decomposes every visited cell into 6 tetrahedra with zero Steiner
points. -/
theorem runHexToTet_subcubic_steinerFree {H : Type*} [DecidableEq H] (M : HexMesh H)
    (hdeg3 : ∀ x : H, (Finset.univ.filter (fun f : CubeFace ↦ (M.adj x f).isSome)).card ≤ 3)
    (order : List H) {h : H} (hh : h ∈ order) :
    (runHexToTet M (fun _ _ ↦ none) order).method h = .sixTetsPrism := by
  suffices hinv : ∀ (l : List H) (s : HexMeshState M),
      (∀ x ∉ s.marked, ∀ f : CubeFace, (s.predetermined x f).isSome → (M.adj x f).isSome) →
      (∀ y ∈ s.marked, s.method y = .sixTetsPrism) →
      let sf := l.foldl (hexToTetStep M (fun _ _ ↦ none)) s
      ∀ y ∈ sf.marked, sf.method y = .sixTetsPrism from
    hinv order (initHexMeshState M (fun _ _ ↦ none)) (by simp) (by simp) h
      (by rw [← runHexToTet_def, runHexToTet_marked]; exact List.mem_toFinset.mpr hh)
  intro l s hpred hm
  induction l generalizing s with
  | nil => exact hm
  | cons g gs ih =>
    by_cases hgm : g ∈ s.marked
    · rw [List.foldl_cons,
        show hexToTetStep M (fun _ _ ↦ none) s g = s by simp [hexToTetStep, hgm]]
      exact ih s hpred hm
    · have hnum3 : (s.predetermined g).numCuts ≤ 3 := by
        have hsub : (s.predetermined g).cutFaces ⊆
            Finset.univ.filter (fun f : CubeFace ↦ (M.adj g f).isSome) := fun f hf ↦ by
          rw [PartialCubeCutConfig.mem_cutFaces] at hf
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ f, hpred g hgm f hf⟩
        exact (Finset.card_le_card hsub).trans (hdeg3 g)
      rcases hexToTetStep_of_numCuts_le_three M (fun _ _ ↦ none) hgm hnum3 with
        ⟨hmg, _, hpg, hother⟩
      let s' := hexToTetStep M (fun _ _ ↦ none) s g
      have hs'_m : s'.marked = insert g s.marked := hexToTetStep_marked _ _ s g
      refine ih s' ?_ ?_
      · intro x hx f hsome
        rw [hs'_m, Finset.mem_insert, not_or] at hx
        rw [hpg, propagateCuts_apply, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hx.1)] at hsome
        have hp_old := hpred x hx.2 f
        cases hadj : M.adj x f with
        | none =>
          rw [hadj] at hsome hp_old
          exact hp_old hsome
        | some glu =>
          rw [hadj] at hsome
          dsimp only at hsome
          split_ifs at hsome
          · rfl
          · rw [hadj] at hp_old
            exact hp_old hsome
      · intro y hy
        rw [hs'_m, Finset.mem_insert] at hy
        rcases hy with rfl | hys
        · exact hmg
        · rw [(hother y (fun heq ↦ hgm (heq ▸ hys))).1]
          exact hm y hys

/-- Lexicographic order (`x`, then `y`, then `z`) on `↥cells`. -/
def gridSubLexLe {cells : Finset GridCell} (a b : ↥cells) : Prop :=
  a.1 0 < b.1 0 ∨ (a.1 0 = b.1 0 ∧ (a.1 1 < b.1 1 ∨ (a.1 1 = b.1 1 ∧ a.1 2 ≤ b.1 2)))

private local instance instDecidableRelGridSubLexLe {cells : Finset GridCell} :
    DecidableRel (@gridSubLexLe cells) := fun a b ↦
  inferInstanceAs (Decidable
    (a.1 0 < b.1 0 ∨ (a.1 0 = b.1 0 ∧ (a.1 1 < b.1 1 ∨ (a.1 1 = b.1 1 ∧ a.1 2 ≤ b.1 2)))))

private local instance instIsTransGridSubLexLe {cells : Finset GridCell} :
    IsTrans ↥cells (@gridSubLexLe cells) where
  trans _ _ _ hab hbc := by dsimp only [gridSubLexLe] at hab hbc ⊢; omega

private local instance instAntisymmGridSubLexLe {cells : Finset GridCell} :
    Std.Antisymm (@gridSubLexLe cells) where
  antisymm a b hab hba := by
    apply Subtype.ext
    ext i
    dsimp only [gridSubLexLe] at hab hba
    fin_cases i <;> dsimp <;> omega

private local instance instTotalGridSubLexLe {cells : Finset GridCell} :
    Std.Total (@gridSubLexLe cells) where
  total _ _ := by dsimp only [gridSubLexLe]; omega

/-- Canonical lexicographically sorted cell ordering on `cells : Finset GridCell`. -/
def gridLexOrder (cells : Finset GridCell) : List ↥cells :=
  (Finset.univ : Finset ↥cells).sort (@gridSubLexLe cells)

/-- `gridLexOrder cells` has no duplicate cells. -/
theorem nodup_gridLexOrder (cells : Finset GridCell) : (gridLexOrder cells).Nodup :=
  Finset.sort_nodup _ _

/-- Every cell `g : ↥cells` appears in `gridLexOrder cells`. -/
theorem mem_gridLexOrder {cells : Finset GridCell} (g : ↥cells) : g ∈ gridLexOrder cells := by
  rw [← List.mem_toFinset, gridLexOrder, Finset.sort_toFinset]
  exact Finset.mem_univ g

private theorem foldl_gridLex_marching {cells : Finset GridCell}
    (l : List ↥cells) (s : HexMeshState (gridHexMesh cells))
    (hl_pair : l.Pairwise (@gridSubLexLe cells)) (hl_nodup : l.Nodup)
    (hdisj : ∀ x ∈ l, x ∉ s.marked) (hprev : ∀ y ∈ s.marked, ∀ x ∈ l, gridSubLexLe y x)
    (hpred : ∀ x ∉ s.marked, ∀ f : CubeFace,
      (s.predetermined x f).isSome →
      ∃ glu : HexGluing ↥cells,
        glu.neighbor ∈ s.marked ∧ (gridHexMesh cells).adj x f = some glu)
    (hmarch : ∀ y ∈ s.marked,
      s.method y = .sixTetsPrism ∧ IsMarchingTetConfig (s.chosenConfig y)) :
    let sf := l.foldl (hexToTetStep (gridHexMesh cells) (fun _ _ ↦ none)) s
    ∀ y ∈ sf.marked, sf.method y = .sixTetsPrism ∧ IsMarchingTetConfig (sf.chosenConfig y) := by
  induction l generalizing s with
  | nil => exact hmarch
  | cons g gs ih =>
    rw [List.pairwise_cons] at hl_pair
    rw [List.nodup_cons] at hl_nodup
    have hg_not_marked : g ∉ s.marked := hdisj g List.mem_cons_self
    have hg_true_none : ∀ i : Fin 3, s.predetermined g (i, true) = none := by
      intro i
      cases hpi : s.predetermined g (i, true) with
      | none => rfl
      | some o =>
        rcases hpred g hg_not_marked (i, true) (by simp [hpi]) with ⟨glu, hy, hadj⟩
        rw [gridHexMesh_adj_eq_some_iff] at hadj
        have hle := hprev glu.neighbor hy g List.mem_cons_self
        dsimp only [gridSubLexLe] at hle
        rw [hadj.1] at hle
        fin_cases i <;> simp [adjGridCell_apply] at hle
    have hg_num3 : (s.predetermined g).numCuts ≤ 3 := by
      have hsub : (s.predetermined g).cutFaces ⊆ {(0, false), (1, false), (2, false)} := by
        rintro ⟨i, b⟩ hmem
        rw [PartialCubeCutConfig.mem_cutFaces] at hmem
        cases b
        · fin_cases i <;> simp
        · rw [hg_true_none i] at hmem; simp at hmem
      calc (s.predetermined g).numCuts = (s.predetermined g).cutFaces.card := rfl
        _ ≤ ({(0, false), (1, false), (2, false)} : Finset CubeFace).card :=
            Finset.card_le_card hsub
        _ = 3 := by decide
    rcases hexToTetStep_of_numCuts_le_three (gridHexMesh cells) (fun _ _ ↦ none)
      hg_not_marked hg_num3 with ⟨hm_g, hc_g, hp_g, hother⟩
    let s' := hexToTetStep (gridHexMesh cells) (fun _ _ ↦ none) s g
    have hs'_marked : s'.marked = insert g s.marked := hexToTetStep_marked _ _ s g
    refine ih s' hl_pair.2 hl_nodup.2 ?_ ?_ ?_ ?_
    · intro x hx hxm
      rw [hs'_marked, Finset.mem_insert] at hxm
      rcases hxm with rfl | hxs
      · exact hl_nodup.1 hx
      · exact hdisj x (List.mem_cons_of_mem g hx) hxs
    · intro y hy x hx
      rw [hs'_marked, Finset.mem_insert] at hy
      rcases hy with rfl | hys
      · exact hl_pair.1 x hx
      · exact hprev y hys x (List.mem_cons_of_mem g hx)
    · intro x hx f hsome
      rw [hs'_marked, Finset.mem_insert, not_or] at hx
      rw [hp_g, propagateCuts_apply, ite_eq_right_iff.mpr (fun heq ↦ absurd heq hx.1)] at hsome
      have hp_old := hpred x hx.2 f
      cases hadj : (gridHexMesh cells).adj x f with
      | none =>
        rw [hadj] at hsome hp_old
        rcases hp_old hsome with ⟨glu, hgy, hadjy⟩
        exact ⟨glu, by rw [hs'_marked]; exact Finset.mem_insert_of_mem hgy, hadjy⟩
      | some glu =>
        rw [hadj] at hsome
        dsimp only at hsome
        split_ifs at hsome with hgn
        · exact ⟨glu, by rw [hs'_marked, hgn]; exact Finset.mem_insert_self g _, rfl⟩
        · rcases hp_old hsome with ⟨glu', hgy, hadjy⟩
          refine ⟨glu', by rw [hs'_marked]; exact Finset.mem_insert_of_mem hgy, ?_⟩
          rw [← hadj]
          exact hadjy
    · intro y hy
      rw [hs'_marked, Finset.mem_insert] at hy
      rcases hy with rfl | hys
      · refine ⟨hm_g, ?_⟩
        rw [hc_g, isMarchingTetConfig_iff]
        intro i
        exact hasSameOppOrientation_completeSameOpp_of_not_both (Or.inr (hg_true_none i))
      · rcases hother y (fun heq ↦ hg_not_marked (heq ▸ hys)) with ⟨hmy, hcy⟩
        rw [hmy, hcy]
        exact hmarch y hys

/-- Steiner-free marching-tetrahedra optimality for arbitrary Euclidean grid meshes: for any
finite `cells : Finset GridCell` with zero initial cuts under `gridLexOrder cells`, `runHexToTet`
decomposes every cell into 6 tetrahedra via a marching-tetrahedra prism configuration with zero
Steiner points. -/
theorem runHexToTet_gridLexOrder_marchingTet (cells : Finset GridCell) (g : ↥cells) :
    let sf := runHexToTet (gridHexMesh cells) (fun _ _ ↦ none) (gridLexOrder cells)
    sf.method g = .sixTetsPrism ∧ IsMarchingTetConfig (sf.chosenConfig g) := by
  have hm := foldl_gridLex_marching (gridLexOrder cells)
    (initHexMeshState (gridHexMesh cells) (fun _ _ ↦ none))
    (Finset.pairwise_sort _ _) (nodup_gridLexOrder cells)
    (by simp) (by simp) (by simp) (by simp)
  exact hm g (by
    change g ∈ (runHexToTet (gridHexMesh cells) (fun _ _ ↦ none) (gridLexOrder cells)).marked
    rw [runHexToTet_marked_eq_univ _ _ mem_gridLexOrder]
    exact Finset.mem_univ g)

end Papers.arxiv_2208_07128
