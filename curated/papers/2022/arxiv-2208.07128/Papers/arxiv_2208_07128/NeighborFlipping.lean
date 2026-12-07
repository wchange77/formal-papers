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

import Mathlib.Tactic.FinCases

/-!
# Neighboring Cube Flipping and Opposite-Pair Invariance

This module formalizes the cut-flipping invariance and single-face resolution results of
Section 3.3.1 of Timalsina and Knepley, *Tetrahedralization of a Hexahedral Mesh*
(`arXiv:2208.07128v1`), under standard Lean axioms:

1. **Invariance Under Opposite-Pair Flipping (Observation 3.1)**:
   - `nonempty_cubePrismDecomposition_flipOppositePair_of_same` and `_iff_of_same` establish the
     sharp repaired form of Observation 3.1: flipping both cuts of an opposite face pair along an
     axis with matching orientation (`HasSameOppOrientation c i`) preserves prism decomposability.
   - `diffOppFlipCounterexample` and `isCubeDegenerate_flipOppositePair_uniformCutConfig` show
     that dropping `HasSameOppOrientation c i` renders Observation 3.1 false.
2. **Single-Face Flip Resolution of Degenerate Cubes (`flipSingleFace`)**:
   - When a degenerate cube has a third axis with matching opposite orientations, flipping any
     face on either differently oriented axis yields `IsPrismDecomposable`.
   - Every `IsCubeDegenerate` cube can be made `IsPrismDecomposable` by a single exterior face
     flip (`exists_flipSingleFace_isPrismDecomposable`), while the $N = 6$ majority-axis example
     `allDiffDegenerateExample` demonstrates that flipping a majority-parity face fails.

## Source correspondence
- Section 3.3.1, Observation 3.1.
-/

public section

namespace Papers.arxiv_2208_07128

open Finset Set

/-! ### 1. Observation 3.1 and Errata Counterexamples -/

private theorem cutOrientation_flip_inj {o₁ o₂ : CutOrientation} :
    o₁.flip = o₂.flip ↔ o₁ = o₂ := by
  cases o₁ <;> cases o₂ <;> simp

private theorem hasDiffOppOrientation_iff_not_same (c : CubeCutConfig) (i : Fin 3) :
    HasDiffOppOrientation c i ↔ ¬HasSameOppOrientation c i :=
  Iff.rfl

/-- Flipping an opposite face pair along axis `i` preserves `HasSameOppOrientation` on every
axis `j : Fin 3`. -/
theorem hasSameOppOrientation_flipOppositePair_iff (c : CubeCutConfig) (i j : Fin 3) :
    HasSameOppOrientation (flipOppositePair i c) j ↔ HasSameOppOrientation c j := by
  by_cases hji : j = i
  · subst hji
    simp [hasSameOppOrientation_iff, flipOppositePair_apply, cutOrientation_flip_inj]
  · simp [hasSameOppOrientation_iff, flipOppositePair_apply, hji]

/-- Flipping an opposite face pair along axis `i` preserves `HasDiffOppOrientation` on every
axis `j : Fin 3`. -/
theorem hasDiffOppOrientation_flipOppositePair_iff (c : CubeCutConfig) (i j : Fin 3) :
    HasDiffOppOrientation (flipOppositePair i c) j ↔ HasDiffOppOrientation c j := by
  rw [hasDiffOppOrientation_iff_not_same, hasDiffOppOrientation_iff_not_same,
    hasSameOppOrientation_flipOppositePair_iff]

/-- Flipping an opposite face pair along an axis `i` with matching opposite orientations
preserves `IsCubeDegenerate`. -/
theorem isCubeDegenerate_flipOppositePair_iff_of_same {c : CubeCutConfig} {i : Fin 3}
    (hsame : HasSameOppOrientation c i) :
    IsCubeDegenerate (flipOppositePair i c) ↔ IsCubeDegenerate c := by
  rw [isCubeDegenerate_iff, isCubeDegenerate_iff]
  constructor
  · rintro ⟨j₁, j₂, hj, hdiff₁, hdiff₂, hpar⟩
    have hj₁ : HasDiffOppOrientation c j₁ :=
      (hasDiffOppOrientation_flipOppositePair_iff c i j₁).mp hdiff₁
    have hj₂ : HasDiffOppOrientation c j₂ :=
      (hasDiffOppOrientation_flipOppositePair_iff c i j₂).mp hdiff₂
    have hne₁ : j₁ ≠ i := fun heq ↦ hj₁ (heq ▸ hsame)
    have hne₂ : j₂ ≠ i := fun heq ↦ hj₂ (heq ▸ hsame)
    simp only [flipOppositePair_apply, hne₁, hne₂, ↓reduceIte] at hpar
    exact ⟨j₁, j₂, hj, hj₁, hj₂, hpar⟩
  · rintro ⟨j₁, j₂, hj, hdiff₁, hdiff₂, hpar⟩
    have hne₁ : j₁ ≠ i := fun heq ↦ hdiff₁ (heq ▸ hsame)
    have hne₂ : j₂ ≠ i := fun heq ↦ hdiff₂ (heq ▸ hsame)
    refine ⟨j₁, j₂, hj,
      (hasDiffOppOrientation_flipOppositePair_iff c i j₁).mpr hdiff₁,
      (hasDiffOppOrientation_flipOppositePair_iff c i j₂).mpr hdiff₂, ?_⟩
    simpa only [flipOppositePair_apply, hne₁, hne₂, ↓reduceIte] using hpar

/-- Flipping an opposite face pair along an axis `i` with matching opposite orientations
preserves `IsPrismDecomposable`. -/
theorem isPrismDecomposable_flipOppositePair_iff_of_same {c : CubeCutConfig} {i : Fin 3}
    (hsame : HasSameOppOrientation c i) :
    IsPrismDecomposable (flipOppositePair i c) ↔ IsPrismDecomposable c := by
  simp only [isPrismDecomposable_iff,
    exists_congr (fun j ↦ hasSameOppOrientation_flipOppositePair_iff c i j),
    isCubeDegenerate_flipOppositePair_iff_of_same hsame]

/-- Observation 3.1 (`\label{thm: opp-adj}`, sharp repaired form): flipping a pair of opposite
face cuts with the same orientation preserves existence of a 6-tetrahedron prism decomposition. -/
theorem nonempty_cubePrismDecomposition_flipOppositePair_of_same {c : CubeCutConfig} {i : Fin 3}
    (hsame : HasSameOppOrientation c i) (hD : Nonempty (CubePrismDecomposition c)) :
    Nonempty (CubePrismDecomposition (flipOppositePair i c)) := by
  rw [nonempty_cubePrismDecomposition_iff] at hD ⊢
  exact (isPrismDecomposable_flipOppositePair_iff_of_same hsame).mpr hD

/-- Bidirectional form of Observation 3.1 for an opposite face pair with matching cut
orientations. -/
theorem nonempty_cubePrismDecomposition_flipOppositePair_iff_of_same {c : CubeCutConfig}
    {i : Fin 3} (hsame : HasSameOppOrientation c i) :
    Nonempty (CubePrismDecomposition (flipOppositePair i c)) ↔
      Nonempty (CubePrismDecomposition c) := by
  simp only [nonempty_cubePrismDecomposition_iff,
    isPrismDecomposable_flipOppositePair_iff_of_same hsame]

/-- Counterexample demonstrating that Observation 3.1 fails when the flipped opposite pair has
differently oriented cuts: axis `0` is `R/R` while axes `1` and `2` are `R/F`. -/
def diffOppFlipCounterexample : CubeCutConfig :=
  fun f ↦ if f.1 = 0 then .rising else if f.2 then .falling else .rising

theorem diffOppFlipCounterexample_def :
    diffOppFlipCounterexample =
      fun f : CubeFace ↦ if f.1 = 0 then .rising else if f.2 then .falling else .rising := by
  rfl

@[simp]
theorem diffOppFlipCounterexample_apply (f : CubeFace) :
    diffOppFlipCounterexample f =
      if f.1 = 0 then .rising else if f.2 then .falling else .rising := by rfl

theorem hasDiffOppOrientation_diffOppFlipCounterexample_one :
    HasDiffOppOrientation diffOppFlipCounterexample 1 := by decide

theorem nonempty_cubePrismDecomposition_diffOppFlipCounterexample :
    Nonempty (CubePrismDecomposition diffOppFlipCounterexample) := by
  rw [nonempty_cubePrismDecomposition_iff]; decide

theorem isCubeDegenerate_flipOppositePair_diffOppFlipCounterexample :
    IsCubeDegenerate (flipOppositePair 1 diffOppFlipCounterexample) := by decide

theorem isEmpty_cubePrismDecomposition_flipOppositePair_diffOppFlipCounterexample :
    IsEmpty (CubePrismDecomposition (flipOppositePair 1 diffOppFlipCounterexample)) := by
  rw [← not_nonempty_iff, nonempty_cubePrismDecomposition_iff, isPrismDecomposable_iff]
  exact fun h ↦ h.2 isCubeDegenerate_flipOppositePair_diffOppFlipCounterexample

/-- Flipping any opposite pair of faces of a 5-tetrahedron uniform-parity configuration
`uniformCutConfig p` yields a prism-degenerate cube configuration. -/
theorem isCubeDegenerate_flipOppositePair_uniformCutConfig (p : Bool) (i : Fin 3) :
    IsCubeDegenerate (flipOppositePair i (uniformCutConfig p)) := by
  have huni := (hasUniformCutParity_iff_all_diff (uniformCutConfig p) p).mp
    (hasUniformCutParity_uniformCutConfig p)
  have hne : i ≠ i + 1 := by fin_cases i <;> decide
  rw [isCubeDegenerate_iff]
  refine ⟨i, i + 1, hne,
    (hasDiffOppOrientation_flipOppositePair_iff _ i i).mpr (huni i).1,
    (hasDiffOppOrientation_flipOppositePair_iff _ i (i + 1)).mpr (huni (i + 1)).1, ?_⟩
  simp only [flipOppositePair_apply, ↓reduceIte, hne.symm, cubeFaceCutParity_flip,
    (huni i).2, (huni (i + 1)).2]
  cases p <;> decide

theorem isEmpty_cubePrismDecomposition_flipOppositePair_uniformCutConfig (p : Bool) (i : Fin 3) :
    IsEmpty (CubePrismDecomposition (flipOppositePair i (uniformCutConfig p))) := by
  rw [← not_nonempty_iff, nonempty_cubePrismDecomposition_iff, isPrismDecomposable_iff]
  exact fun h ↦ h.2 (isCubeDegenerate_flipOppositePair_uniformCutConfig p i)

/-! ### 2. Single-Face Flip Resolution of Degenerate Cubes (`flipSingleFace`) -/

private theorem hasSameOppOrientation_flipSingleFace_self (f₀ : CubeFace) (c : CubeCutConfig) :
    HasSameOppOrientation (flipSingleFace f₀ c) f₀.1 ↔ HasDiffOppOrientation c f₀.1 := by
  rcases f₀ with ⟨i, b⟩
  cases b <;> simp [hasSameOppOrientation_iff, hasDiffOppOrientation_iff, flipSingleFace_apply,
    CutOrientation.eq_flip_iff, eq_comm]

private theorem hasSameOppOrientation_flipSingleFace_ne {f₀ : CubeFace} {j : Fin 3}
    (hj : j ≠ f₀.1) (c : CubeCutConfig) :
    HasSameOppOrientation (flipSingleFace f₀ c) j ↔ HasSameOppOrientation c j := by
  simp [hasSameOppOrientation_iff, flipSingleFace_apply, Prod.ext_iff, hj]

private theorem fin3_all_ne_contradiction {a b c d : Fin 3} (hab : a ≠ b) (hca : c ≠ a)
    (hcb : c ≠ b) (hda : d ≠ a) (hdb : d ≠ b) (hdc : d ≠ c) : False := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all

/-- If a cube configuration has a matching opposite pair along some axis `k`, then flipping a
single face `f₀` along any differently oriented axis produces a `IsPrismDecomposable`
configuration. -/
theorem isPrismDecomposable_flipSingleFace_of_exists_sameOpp {c : CubeCutConfig}
    (hsame : ∃ k : Fin 3, HasSameOppOrientation c k) {f₀ : CubeFace}
    (hdiff : HasDiffOppOrientation c f₀.1) :
    IsPrismDecomposable (flipSingleFace f₀ c) := by
  rcases hsame with ⟨k, hk⟩
  have hkf : k ≠ f₀.1 := fun heq ↦ hdiff (heq ▸ hk)
  have hsame_f₀ : HasSameOppOrientation (flipSingleFace f₀ c) f₀.1 :=
    (hasSameOppOrientation_flipSingleFace_self f₀ c).mpr hdiff
  have hsame_k : HasSameOppOrientation (flipSingleFace f₀ c) k :=
    (hasSameOppOrientation_flipSingleFace_ne hkf c).mpr hk
  rw [isPrismDecomposable_iff, isCubeDegenerate_iff]
  refine ⟨⟨f₀.1, hsame_f₀⟩, ?_⟩
  rintro ⟨j₁, j₂, hj, hj₁, hj₂, _⟩
  exact fin3_all_ne_contradiction hkf
    (fun heq ↦ hj₁ (by rwa [heq])) (fun heq ↦ hj₁ (by rwa [heq]))
    (fun heq ↦ hj₂ (by rwa [heq])) (fun heq ↦ hj₂ (by rwa [heq])) hj.symm

/-- Specialized single-face flip resolution for a degenerate cube whose third axis `k` has
matching opposite face-cut orientations (covering all $N \le 5$ completions and 12 of the 18
degenerate configurations). -/
theorem isPrismDecomposable_flipSingleFace_of_sameOpp_third {c : CubeCutConfig}
    {i j k : Fin 3} (hsame : HasSameOppOrientation c k) (hdiff_i : HasDiffOppOrientation c i)
    (hdiff_j : HasDiffOppOrientation c j) {f₀ : CubeFace} (hf₀ : f₀.1 = i ∨ f₀.1 = j) :
    IsPrismDecomposable (flipSingleFace f₀ c) := by
  refine isPrismDecomposable_flipSingleFace_of_exists_sameOpp ⟨k, hsame⟩ ?_
  rcases hf₀ with h | h <;> rw [h] <;> assumption

private theorem exists_third_fin3 (i j : Fin 3) (hij : i ≠ j) :
    ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by revert i j hij; decide

private theorem fin3_mem_pair_of_ne {i j k a : Fin 3} (hij : i ≠ j) (hki : k ≠ i)
    (hkj : k ≠ j) (ha : a ≠ i) : a = j ∨ a = k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases a <;>
    simp_all

private theorem isPrismDecomposable_flipSingleFace_of_diff_same_par {c : CubeCutConfig}
    {i j k : Fin 3} (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j)
    (hdiff_i : HasDiffOppOrientation c i)
    (hpar : cubeFaceCutParity (j, false) (c (j, false)) =
      cubeFaceCutParity (k, false) (c (k, false)))
    (f₀ : CubeFace) (hf₀ : f₀.1 = i) :
    IsPrismDecomposable (flipSingleFace f₀ c) := by
  have hsame_f₀ : HasSameOppOrientation (flipSingleFace f₀ c) f₀.1 :=
    (hasSameOppOrientation_flipSingleFace_self f₀ c).mpr (hf₀ ▸ hdiff_i)
  rw [isPrismDecomposable_iff, isCubeDegenerate_iff]
  refine ⟨⟨f₀.1, hsame_f₀⟩, ?_⟩
  rintro ⟨a, b, hab, ha, hb, hpar_ab⟩
  have ha_ne : a ≠ i := fun heq ↦ ha (by rwa [heq, ← hf₀])
  have hb_ne : b ≠ i := fun heq ↦ hb (by rwa [heq, ← hf₀])
  have ha_jk : a = j ∨ a = k := fin3_mem_pair_of_ne hij hki hkj ha_ne
  have hb_jk : b = j ∨ b = k := fin3_mem_pair_of_ne hij hki hkj hb_ne
  have hfa : (a, false) ≠ f₀ := fun heq ↦ ha_ne (hf₀ ▸ congrArg Prod.fst heq)
  have hfb : (b, false) ≠ f₀ := fun heq ↦ hb_ne (hf₀ ▸ congrArg Prod.fst heq)
  simp only [flipSingleFace_apply, hfa, hfb, ↓reduceIte] at hpar_ab
  rcases ha_jk with rfl | rfl <;> rcases hb_jk with rfl | rfl
  · exact hab rfl
  · exact hpar_ab hpar
  · exact hpar_ab hpar.symm
  · exact hab rfl

/-- Every prism-degenerate configuration `c` (`IsCubeDegenerate c`) becomes `IsPrismDecomposable`
after flipping a suitable single exterior face cut `f₀`. -/
theorem exists_flipSingleFace_isPrismDecomposable {c : CubeCutConfig} (hc : IsCubeDegenerate c) :
    ∃ f₀ : CubeFace, IsPrismDecomposable (flipSingleFace f₀ c) := by
  rw [isCubeDegenerate_iff] at hc
  rcases hc with ⟨i, j, hij, hdiff_i, hdiff_j, hpar_ij⟩
  rcases exists_third_fin3 i j hij with ⟨k, hki, hkj⟩
  by_cases hk : HasSameOppOrientation c k
  · exact ⟨(i, false), isPrismDecomposable_flipSingleFace_of_exists_sameOpp ⟨k, hk⟩ hdiff_i⟩
  · by_cases hjk :
        cubeFaceCutParity (j, false) (c (j, false)) =
          cubeFaceCutParity (k, false) (c (k, false))
    · exact ⟨(i, false),
        isPrismDecomposable_flipSingleFace_of_diff_same_par hij hki hkj hdiff_i hjk (i, false) rfl⟩
    · have hik :
          cubeFaceCutParity (i, false) (c (i, false)) =
            cubeFaceCutParity (k, false) (c (k, false)) := by
        cases hpi : cubeFaceCutParity (i, false) (c (i, false)) <;>
          cases hpj : cubeFaceCutParity (j, false) (c (j, false)) <;>
          cases hpk : cubeFaceCutParity (k, false) (c (k, false)) <;> simp_all
      exact ⟨(j, false), isPrismDecomposable_flipSingleFace_of_diff_same_par hij.symm hkj hki
        hdiff_j hik (j, false) rfl⟩

/-- Explicit $N = 6$ degenerate configuration with differently oriented opposite cuts on all 3
axes: axes `0` and `1` select parity `false` on `(i, false)` whereas majority-broken axis `2`
selects parity `true` on `(2, false)`. -/
def allDiffDegenerateExample : CubeCutConfig :=
  fun f ↦ if f.1 = 2 then (if f.2 then .rising else .falling) else
    (if f.2 then .falling else .rising)

theorem allDiffDegenerateExample_def :
    allDiffDegenerateExample =
      fun f : CubeFace ↦ if f.1 = 2 then (if f.2 then .rising else .falling) else
        (if f.2 then .falling else .rising) := by rfl

@[simp]
theorem allDiffDegenerateExample_apply (f : CubeFace) :
    allDiffDegenerateExample f =
      if f.1 = 2 then (if f.2 then .rising else .falling) else
        (if f.2 then .falling else .rising) := by rfl

theorem isCubeDegenerate_allDiffDegenerateExample :
    IsCubeDegenerate allDiffDegenerateExample := by decide

theorem isPrismDecomposable_flipSingleFace_allDiffDegenerateExample_two_false :
    IsPrismDecomposable (flipSingleFace (2, false) allDiffDegenerateExample) := by decide

theorem isPrismDecomposable_flipSingleFace_allDiffDegenerateExample_two_true :
    IsPrismDecomposable (flipSingleFace (2, true) allDiffDegenerateExample) := by decide

theorem isCubeDegenerate_flipSingleFace_allDiffDegenerateExample_zero_false :
    IsCubeDegenerate (flipSingleFace (0, false) allDiffDegenerateExample) := by decide

end Papers.arxiv_2208_07128
