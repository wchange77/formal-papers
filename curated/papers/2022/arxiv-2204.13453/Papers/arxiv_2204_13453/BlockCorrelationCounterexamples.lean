module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Donati, Etienne Corman, Maks
   Ovsjanikov, "Deep Orientation-Aware Functional Maps: Tackling Symmetry Issues in Shape
   Matching", arXiv:2204.13453 (v1), https://arxiv.org/abs/2204.13453. Original paper copyright
   (c) 2022 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2204_13453.BlockCorrelationWitnesses
import Mathlib.Geometry.Manifold.BumpFunction
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Instances.AddCircle.Defs
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.MeasureTheory.Integral.ContinuousMap
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Compact Torus Counterexamples to Unqualified Theorem 3 (`README.md#formalization-notes`)

This module constructs the two compact connected Riemannian `2`-manifold counterexamples on
`UnitAddTorus (Fin 2)` showing why both the real-span hypothesis (`DenseRealGradientSpan`, rather
than `ℂ`-span as claimed in `7sup_theorems.tex`, line 60) and the bundle-map locality hypothesis
(`IsBundleMapOver`) in `correlation_of_functional_map_blocks` (Theorem 3, `thm:C_and_Q`) are
indispensable in Donati, Corman, and Ovsjanikov (*Deep Orientation-Aware Functional Maps: Tackling
Symmetry Issues in Shape Matching*, `arXiv:2204.13453v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2204_13453.torusFrame0`, `Papers.arxiv_2204_13453.torusFrame1`: global smooth
  orthonormal coordinate frame fields on `UnitAddTorus (Fin 2)`.
* `Papers.arxiv_2204_13453.torusFlatPullback`, `Papers.arxiv_2204_13453.torusDiagFeat`: flat
  coordinate pullback over `torusSwap` and the diagonal trigonometric features
  `cos(2π(θ₀ + θ₁))`, `sin(2π(θ₀ + θ₁))`.
* `Papers.arxiv_2204_13453.counterexample_theorem3_complexSpan_torusSwap`: compact connected
  counterexample showing that even when `C(F_N) = F_M`, `Q` is a complex-linear bundle map over an
  isometry `φ = torusSwap`, `TransfersGradients` holds, and `{∇ F_{M,r}(p)}` spans `T_p M` over
  `ℂ` at **every** point `p`, `φ` can still be everywhere orientation-reversing with
  `¬ PushforwardInnerEq` and `¬ IsPushforwardMap`.
* `Papers.arxiv_2204_13453.torusMeanShift`,
  `Papers.arxiv_2204_13453.counterexample_theorem3_nonlocal_torus`: compact connected
  counterexample satisfying every hypothesis of Theorem 3 (`DenseRealGradientSpan` everywhere,
  `C = id`, `Q` complex-linear, `TransfersGradients`) except `IsBundleMapOver`, yet violating
  `IsBundleMapOver`, `PushforwardInnerEq`, and `IsPushforwardMap`.

## Source correspondence

* `3meth.tex` (Section 4.3.1, `thm:C_and_Q`) and
  `7sup_theorems.tex` (lines 36–61, esp. line 46 and line 60).

## Formalization Notes

Formal verification of Counterexamples 2 and 3 documented in `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2204_13453

open Bundle Filter MeasureTheory Module Set TauCeti TauCeti.Manifold UnitAddTorus
open scoped ContDiff FlatTorus InnerProductSpace Manifold Matrix Real Topology

/-! ### 1. Global Flat Coordinate Frame on `UnitAddTorus (Fin 2)` -/

section FlatTorusFrame

private def torusNegSinSmooth (m : Fin 2 → ℤ) : C^∞⟮torusModel, torusSpace; ℝ⟯ :=
  ⟨fun z ↦ -torusSinMode m z, (contMDiff_torusSinMode m).neg⟩

private lemma torusNegSinSmooth_apply (m : Fin 2 → ℤ) (z : torusSpace) :
    torusNegSinSmooth m z = -torusSinMode m z := rfl

private def torusCosSmooth (m : Fin 2 → ℤ) : C^∞⟮torusModel, torusSpace; ℝ⟯ :=
  ⟨torusCosMode m, contMDiff_torusCosMode m⟩

private lemma torusCosSmooth_apply (m : Fin 2 → ℤ) (z : torusSpace) :
    torusCosSmooth m z = torusCosMode m z := rfl

private def torusSinSmooth (m : Fin 2 → ℤ) : C^∞⟮torusModel, torusSpace; ℝ⟯ :=
  ⟨torusSinMode m, contMDiff_torusSinMode m⟩

private lemma torusSinSmooth_apply (m : Fin 2 → ℤ) (z : torusSpace) :
    torusSinSmooth m z = torusSinMode m z := rfl

/-- Constant smooth coordinate vector field `z ↦ ![1, 0]` on `UnitAddTorus (Fin 2)`. -/
def torusFrame0 : SmoothVectorField torusModel torusSpace :=
  (2 * π)⁻¹ •
    (torusNegSinSmooth ![1, 0] • mgradientField torusModel (torusCosSmooth ![1, 0]) +
     torusCosSmooth ![1, 0] • mgradientField torusModel (torusSinSmooth ![1, 0]))

/-- Pointwise evaluation of `torusFrame0`. -/
@[simp]
theorem torusFrame0_apply (p : torusSpace) : torusFrame0 p = ![1, 0] := by
  obtain ⟨x, rfl⟩ := UnitAddTorus.surjective_ofEuclidean 2 p
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have hcos : torusCosMode ![1, 0] (UnitAddTorus.ofEuclidean 2 x) = Real.cos (2 * π * x 0) := by
    simpa using congrFun (torusCosMode_ofEuclidean ![1, 0]) x
  have hsin : torusSinMode ![1, 0] (UnitAddTorus.ofEuclidean 2 x) = Real.sin (2 * π * x 0) := by
    simpa using congrFun (torusSinMode_ofEuclidean ![1, 0]) x
  have hgcos : TauCeti.Manifold.mgradient torusModel (torusCosMode ![1, 0])
      (UnitAddTorus.ofEuclidean 2 x) = ![-(2 * π) * Real.sin (2 * π * x 0), 0] := by
    simpa using mgradient_torusCosMode ![1, 0] x
  have hgsin : TauCeti.Manifold.mgradient torusModel (torusSinMode ![1, 0])
      (UnitAddTorus.ofEuclidean 2 x) = ![(2 * π) * Real.cos (2 * π * x 0), 0] := by
    simpa using mgradient_torusSinMode ![1, 0] x
  rw [torusFrame0, ContMDiffSection.coe_smul, Pi.smul_apply, ContMDiffSection.coe_add,
    Pi.add_apply, ContMDiffSection.smul_apply, ContMDiffSection.smul_apply,
    mgradientField_apply, mgradientField_apply, torusNegSinSmooth_apply, torusCosSmooth_apply]
  change (2 * π)⁻¹ •
      ((-torusSinMode ![1, 0] (UnitAddTorus.ofEuclidean 2 x)) •
          TauCeti.Manifold.mgradient torusModel (torusCosMode ![1, 0])
            (UnitAddTorus.ofEuclidean 2 x) +
        torusCosMode ![1, 0] (UnitAddTorus.ofEuclidean 2 x) •
          TauCeti.Manifold.mgradient torusModel (torusSinMode ![1, 0])
            (UnitAddTorus.ofEuclidean 2 x)) = ![1, 0]
  rw [hcos, hsin, hgcos, hgsin]
  funext i
  fin_cases i
  · have hsc := Real.sin_sq_add_cos_sq (2 * π * x 0)
    change (2 * π)⁻¹ * (-Real.sin (2 * π * x 0) * (-(2 * π) * Real.sin (2 * π * x 0)) +
      Real.cos (2 * π * x 0) * ((2 * π) * Real.cos (2 * π * x 0))) = 1
    field_simp [hpi]
    linarith
  · change (2 * π)⁻¹ * (-Real.sin (2 * π * x 0) * 0 + Real.cos (2 * π * x 0) * 0) = 0
    ring

/-- Constant smooth coordinate vector field `z ↦ ![0, 1]` on `UnitAddTorus (Fin 2)`. -/
def torusFrame1 : SmoothVectorField torusModel torusSpace :=
  (2 * π)⁻¹ •
    (torusNegSinSmooth ![0, 1] • mgradientField torusModel (torusCosSmooth ![0, 1]) +
     torusCosSmooth ![0, 1] • mgradientField torusModel (torusSinSmooth ![0, 1]))

/-- Pointwise evaluation of `torusFrame1`. -/
@[simp]
theorem torusFrame1_apply (p : torusSpace) : torusFrame1 p = ![0, 1] := by
  obtain ⟨x, rfl⟩ := UnitAddTorus.surjective_ofEuclidean 2 p
  have hpi : (2 * π : ℝ) ≠ 0 := by positivity
  have hcos : torusCosMode ![0, 1] (UnitAddTorus.ofEuclidean 2 x) = Real.cos (2 * π * x 1) := by
    simpa using congrFun (torusCosMode_ofEuclidean ![0, 1]) x
  have hsin : torusSinMode ![0, 1] (UnitAddTorus.ofEuclidean 2 x) = Real.sin (2 * π * x 1) := by
    simpa using congrFun (torusSinMode_ofEuclidean ![0, 1]) x
  have hgcos : TauCeti.Manifold.mgradient torusModel (torusCosMode ![0, 1])
      (UnitAddTorus.ofEuclidean 2 x) = ![0, -(2 * π) * Real.sin (2 * π * x 1)] := by
    simpa using mgradient_torusCosMode ![0, 1] x
  have hgsin : TauCeti.Manifold.mgradient torusModel (torusSinMode ![0, 1])
      (UnitAddTorus.ofEuclidean 2 x) = ![0, (2 * π) * Real.cos (2 * π * x 1)] := by
    simpa using mgradient_torusSinMode ![0, 1] x
  rw [torusFrame1, ContMDiffSection.coe_smul, Pi.smul_apply, ContMDiffSection.coe_add,
    Pi.add_apply, ContMDiffSection.smul_apply, ContMDiffSection.smul_apply,
    mgradientField_apply, mgradientField_apply, torusNegSinSmooth_apply, torusCosSmooth_apply]
  change (2 * π)⁻¹ •
      ((-torusSinMode ![0, 1] (UnitAddTorus.ofEuclidean 2 x)) •
          TauCeti.Manifold.mgradient torusModel (torusCosMode ![0, 1])
            (UnitAddTorus.ofEuclidean 2 x) +
        torusCosMode ![0, 1] (UnitAddTorus.ofEuclidean 2 x) •
          TauCeti.Manifold.mgradient torusModel (torusSinMode ![0, 1])
            (UnitAddTorus.ofEuclidean 2 x)) = ![0, 1]
  rw [hcos, hsin, hgcos, hgsin]
  funext i
  fin_cases i
  · change (2 * π)⁻¹ * (-Real.sin (2 * π * x 1) * 0 + Real.cos (2 * π * x 1) * 0) = 0
    ring
  · have hsc := Real.sin_sq_add_cos_sq (2 * π * x 1)
    change (2 * π)⁻¹ * (-Real.sin (2 * π * x 1) * (-(2 * π) * Real.sin (2 * π * x 1)) +
      Real.cos (2 * π * x 1) * ((2 * π) * Real.cos (2 * π * x 1))) = 1
    field_simp [hpi]
    linarith

private def torusCoordFun (i : Fin 2) (X : SmoothVectorField torusModel torusSpace) :
    C^∞⟮torusModel, torusSpace; ℝ⟯ :=
  match i with
  | 0 => ⟨fun z ↦ inner ℝ (X z) (torusFrame0 z), X.contMDiff.inner_bundle torusFrame0.contMDiff⟩
  | 1 => ⟨fun z ↦ inner ℝ (X z) (torusFrame1 z), X.contMDiff.inner_bundle torusFrame1.contMDiff⟩

private lemma torusCoordFun_zero_apply (X : SmoothVectorField torusModel torusSpace)
    (z : torusSpace) : torusCoordFun 0 X z = X z 0 := by
  change inner ℝ (X z) (torusFrame0 z) = X z 0
  rw [UnitAddTorus.inner_flatTorus, torusFrame0_apply, Fin.sum_univ_two]
  simp

private lemma torusCoordFun_one_apply (X : SmoothVectorField torusModel torusSpace)
    (z : torusSpace) : torusCoordFun 1 X z = X z 1 := by
  change inner ℝ (X z) (torusFrame1 z) = X z 1
  rw [UnitAddTorus.inner_flatTorus, torusFrame1_apply, Fin.sum_univ_two]
  simp

end FlatTorusFrame

/-! ### 2. Counterexample 2: `ℂ`-Span Holds Everywhere Under `torusSwap` -/

section ComplexSpanCounterexample

private lemma torusSwap_symm_apply (y : torusSpace) :
    torusSwap.toDiffeomorph.symm y = torusSwap y := by
  have h := torusSwap.toDiffeomorph.apply_symm_apply y
  apply torusSwap.toDiffeomorph.injective
  change torusSwap.toDiffeomorph (torusSwap.toDiffeomorph.symm y) =
    torusSwap.toDiffeomorph (torusSwap y)
  rw [h]
  ext j
  change y j = torusSwap (torusSwap y) j
  simp [torusSwap_apply]

/-- Flat-coordinate pullback of smooth vector fields along `torusSwap`:
`(torusFlatPullback X) y = X (torusSwap y)` in flat coordinates `Fin 2 → ℝ`. -/
def torusFlatPullback (X : SmoothVectorField torusModel torusSpace) :
    SmoothVectorField torusModel torusSpace :=
  ((torusCoordFun 0 X).comp torusSwap.toDiffeomorph.toContMDiffMap) • torusFrame0 +
  ((torusCoordFun 1 X).comp torusSwap.toDiffeomorph.toContMDiffMap) • torusFrame1

/-- Pointwise evaluation of `torusFlatPullback`. -/
@[simp]
theorem torusFlatPullback_apply (X : SmoothVectorField torusModel torusSpace) (y : torusSpace) :
    torusFlatPullback X y = X (torusSwap y) := by
  rw [torusFlatPullback, ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.smul_apply,
    ContMDiffSection.smul_apply, torusFrame0_apply, torusFrame1_apply, ContMDiffMap.comp_apply,
    ContMDiffMap.comp_apply]
  funext i
  fin_cases i
  · change torusCoordFun 0 X (torusSwap y) * 1 + torusCoordFun 1 X (torusSwap y) * 0 =
      X (torusSwap y) 0
    rw [torusCoordFun_zero_apply]
    ring
  · change torusCoordFun 0 X (torusSwap y) * 0 + torusCoordFun 1 X (torusSwap y) * 1 =
      X (torusSwap y) 1
    rw [torusCoordFun_one_apply]
    ring

/-- `torusFlatPullback` is complex-linear with respect to `torusOrientation`. -/
theorem isComplexLinearMap_torusFlatPullback :
    IsComplexLinearMap torusOrientation torusOrientation torusFlatPullback := by
  rw [isComplexLinearMap_iff]
  refine ⟨fun X Y ↦ ?_, fun z X ↦ ?_⟩
  · ext y
    rw [torusFlatPullback_apply, ContMDiffSection.coe_add, Pi.add_apply,
      ContMDiffSection.coe_add, Pi.add_apply, torusFlatPullback_apply, torusFlatPullback_apply]
    rfl
  · ext y
    rw [torusFlatPullback_apply, complexSmul_apply, complexSmul_apply, complexSmulTangent_def,
      complexSmulTangent_def, torusOrientation_almostComplexStructure_apply,
      torusOrientation_almostComplexStructure_apply, torusFlatPullback_apply]
    funext i
    fin_cases i <;> rfl

/-- `torusFlatPullback` is a `C^∞(T²; ℝ)`-linear bundle map over `torusSwap`. -/
theorem isBundleMapOver_torusFlatPullback :
    IsBundleMapOver torusSwap.toDiffeomorph torusFlatPullback := by
  rw [isBundleMapOver_iff]
  intro h X
  ext y
  rw [torusFlatPullback_apply, ContMDiffSection.smul_apply, ContMDiffSection.smul_apply,
    ContMDiffMap.comp_apply, torusFlatPullback_apply]
  have hsymm : (torusSwap.toDiffeomorph.symm : torusSpace → torusSpace) y = torusSwap y :=
    torusSwap_symm_apply y
  change h (torusSwap y) • X (torusSwap y) =
    h ((torusSwap.toDiffeomorph.symm : torusSpace → torusSpace) y) • X (torusSwap y)
  rw [hsymm]

/-- Symmetric diagonal trigonometric features `cos(2π(θ₀ + θ₁))` and `sin(2π(θ₀ + θ₁))` on
`UnitAddTorus (Fin 2)`. -/
def torusDiagFeat : Fin 2 → C^∞⟮torusModel, torusSpace; ℝ⟯ :=
  ![⟨torusCosMode ![1, 1], contMDiff_torusCosMode ![1, 1]⟩,
    ⟨torusSinMode ![1, 1], contMDiff_torusSinMode ![1, 1]⟩]

private lemma torusSwap_ofEuclidean (x : EuclideanSpace ℝ (Fin 2)) :
    torusSwap (UnitAddTorus.ofEuclidean 2 x) =
      UnitAddTorus.ofEuclidean 2 ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 1, x 0]) := by
  ext j
  rw [torusSwap_apply, UnitAddTorus.ofEuclidean_apply, UnitAddTorus.ofEuclidean_apply]
  fin_cases j <;> rfl

/-- **Counterexample 2 (`ℂ`-span vs `ℝ`-span error in `7sup_theorems.tex`, line 60)**:
on the compact connected flat 2-torus `UnitAddTorus (Fin 2)`, with `φ = torusSwap`,
`Q = torusFlatPullback`, and `F_M = F_N = torusDiagFeat`:
1. `C(F_N) = F_M` (`pullbackFunctionalMap torusSwap.toDiffeomorph (F_N r) = F_M r`),
2. `Q` is a complex-linear bundle map over `φ`,
3. `Q` exactly transfers the descriptor gradients (`TransfersGradients`),
4. `{∇ F_{M,r}(p)}` spans the full tangent space `T_p T²` over `ℂ` at **every** point `p`,
yet:
5. `φ = torusSwap` is everywhere orientation-reversing (not orientation-preserving),
6. `(C, Q)` fails Eq.~\eqref{eq:defdT} (`¬ PushforwardInnerEq`), and
7. `Q` is not the pushforward of any smooth diffeomorphism (`¬ IsPushforwardMap`). -/
theorem counterexample_theorem3_complexSpan_torusSwap :
    let F_M := torusDiagFeat
    let F_N := torusDiagFeat
    let Q := torusFlatPullback
    (∀ r, pullbackFunctionalMap torusSwap.toDiffeomorph (F_N r) = F_M r) ∧
      IsComplexLinearMap torusOrientation torusOrientation Q ∧
      IsBundleMapOver torusSwap.toDiffeomorph Q ∧
      TransfersGradients torusModel torusModel Q F_M F_N ∧
      (∀ (p : torusSpace) (v : TangentSpace torusModel p),
        ∃ c : Fin 2 → ℂ,
          v = complexSmulTangent torusOrientation p (c 0)
                (TauCeti.Manifold.mgradient torusModel (F_M 0) p) +
              complexSmulTangent torusOrientation p (c 1)
                (TauCeti.Manifold.mgradient torusModel (F_M 1) p)) ∧
      (∀ p, torusOrientation.IsOrientationReversingAt torusOrientation
          torusSwap.toDiffeomorph p ∧
        ¬ torusOrientation.IsOrientationPreservingAt torusOrientation
          torusSwap.toDiffeomorph p) ∧
      ¬ PushforwardInnerEq torusModel torusModel Q torusSwap.toDiffeomorph ∧
      ¬ IsPushforwardMap torusModel torusModel Q := by
  intro F_M F_N Q
  have hC : ∀ r, pullbackFunctionalMap torusSwap.toDiffeomorph (F_N r) = F_M r := by
    intro r
    ext z
    obtain ⟨x, rfl⟩ := UnitAddTorus.surjective_ofEuclidean 2 z
    rw [pullbackFunctionalMap_apply]
    change (F_N r) (torusSwap (UnitAddTorus.ofEuclidean 2 x)) =
      (F_M r) (UnitAddTorus.ofEuclidean 2 x)
    rw [torusSwap_ofEuclidean]
    fin_cases r
    · have h1 := congrFun (torusCosMode_ofEuclidean ![1, 1])
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 1, x 0])
      have h2 := congrFun (torusCosMode_ofEuclidean ![1, 1]) x
      change torusCosMode ![1, 1] _ = torusCosMode ![1, 1] _
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one,
        one_mul] at h1 h2
      rw [h1, h2]
      change Real.cos (2 * π * (x.ofLp 1 + x.ofLp 0)) = Real.cos (2 * π * (x.ofLp 0 + x.ofLp 1))
      rw [add_comm (x.ofLp 1)]
    · have h1 := congrFun (torusSinMode_ofEuclidean ![1, 1])
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 1, x 0])
      have h2 := congrFun (torusSinMode_ofEuclidean ![1, 1]) x
      change torusSinMode ![1, 1] _ = torusSinMode ![1, 1] _
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one,
        one_mul] at h1 h2
      rw [h1, h2]
      change Real.sin (2 * π * (x.ofLp 1 + x.ofLp 0)) = Real.sin (2 * π * (x.ofLp 0 + x.ofLp 1))
      rw [add_comm (x.ofLp 1)]
  have hQ_grad : TransfersGradients torusModel torusModel Q F_M F_N := by
    rw [transfersGradients_iff]
    intro r
    ext y
    obtain ⟨x, rfl⟩ := UnitAddTorus.surjective_ofEuclidean 2 y
    rw [mgradientField_apply]
    change torusFlatPullback (mgradientField torusModel (F_M r))
        (UnitAddTorus.ofEuclidean 2 x) =
      TauCeti.Manifold.mgradient torusModel (F_N r) (UnitAddTorus.ofEuclidean 2 x)
    rw [torusFlatPullback_apply, mgradientField_apply, torusSwap_ofEuclidean]
    have hphase : (1 : ℝ) * ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 1, x 0]).ofLp 0 +
        (1 : ℝ) * ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 1, x 0]).ofLp 1 =
        (1 : ℝ) * x.ofLp 0 + (1 : ℝ) * x.ofLp 1 := by
      change (1 : ℝ) * x.ofLp 1 + (1 : ℝ) * x.ofLp 0 = (1 : ℝ) * x.ofLp 0 + (1 : ℝ) * x.ofLp 1
      ring
    fin_cases r
    · have h1 := mgradient_torusCosMode ![1, 1] ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 1, x 0])
      have h2 := mgradient_torusCosMode ![1, 1] x
      simp_rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_one]
        at h1 h2
      change TauCeti.Manifold.mgradient torusModel (torusCosMode ![1, 1])
          (UnitAddTorus.ofEuclidean 2 ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 1, x 0])) =
        TauCeti.Manifold.mgradient torusModel (torusCosMode ![1, 1])
          (UnitAddTorus.ofEuclidean 2 x)
      rw [h1, h2]
      funext i
      rw [hphase]
    · have h1 := mgradient_torusSinMode ![1, 1] ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 1, x 0])
      have h2 := mgradient_torusSinMode ![1, 1] x
      simp_rw [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Int.cast_one]
        at h1 h2
      change TauCeti.Manifold.mgradient torusModel (torusSinMode ![1, 1])
          (UnitAddTorus.ofEuclidean 2 ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 1, x 0])) =
        TauCeti.Manifold.mgradient torusModel (torusSinMode ![1, 1])
          (UnitAddTorus.ofEuclidean 2 x)
      rw [h1, h2]
      funext i
      rw [hphase]
  refine ⟨hC, isComplexLinearMap_torusFlatPullback, isBundleMapOver_torusFlatPullback,
    hQ_grad, ?_, ?_, ?_, ?_⟩
  · intro p v
    obtain ⟨x, rfl⟩ := UnitAddTorus.surjective_ofEuclidean 2 p
    have hpi : (2 * π : ℝ) ≠ 0 := by positivity
    let α := 2 * π * (x 0 + x 1)
    have hg0 : TauCeti.Manifold.mgradient torusModel (F_M 0) (UnitAddTorus.ofEuclidean 2 x) =
        ![-(2 * π) * Real.sin α, -(2 * π) * Real.sin α] := by
      simpa [F_M, torusDiagFeat, α] using mgradient_torusCosMode ![1, 1] x
    have hg1 : TauCeti.Manifold.mgradient torusModel (F_M 1) (UnitAddTorus.ofEuclidean 2 x) =
        ![(2 * π) * Real.cos α, (2 * π) * Real.cos α] := by
      simpa [F_M, torusDiagFeat, α] using mgradient_torusSinMode ![1, 1] x
    let r₀ : ℝ := -(Real.sin α / (2 * π))
    let r₁ : ℝ := Real.cos α / (2 * π)
    let d : TangentSpace torusModel (UnitAddTorus.ofEuclidean 2 x) := ![1, 1]
    have hv11 : d =
        r₀ • TauCeti.Manifold.mgradient torusModel (F_M 0) (UnitAddTorus.ofEuclidean 2 x) +
          r₁ • TauCeti.Manifold.mgradient torusModel (F_M 1) (UnitAddTorus.ofEuclidean 2 x) := by
      rw [hg0, hg1]
      funext i
      have hsc := Real.sin_sq_add_cos_sq α
      fin_cases i
      · change (1 : ℝ) = (-(Real.sin α / (2 * π))) * (-(2 * π) * Real.sin α) +
          (Real.cos α / (2 * π)) * ((2 * π) * Real.cos α)
        field_simp [hpi]
        linarith
      · change (1 : ℝ) = (-(Real.sin α / (2 * π))) * (-(2 * π) * Real.sin α) +
          (Real.cos α / (2 * π)) * ((2 * π) * Real.cos α)
        field_simp [hpi]
        linarith
    let c : ℂ := (((v 0 + v 1) / 2 : ℝ) : ℂ) + (((v 1 - v 0) / 2 : ℝ) : ℂ) * Complex.I
    have hc_eq : complexSmulTangent torusOrientation (UnitAddTorus.ofEuclidean 2 x) c d = v := by
      rw [complexSmulTangent_def, torusOrientation_almostComplexStructure_apply]
      have hre : c.re = (v 0 + v 1) / 2 := by simp [c]
      have him : c.im = (v 1 - v 0) / 2 := by simp [c]
      rw [hre, him]
      funext i
      fin_cases i
      · change ((v 0 + v 1) / 2) * (1 : ℝ) + ((v 1 - v 0) / 2) * (-(1 : ℝ)) = v 0
        ring
      · change ((v 0 + v 1) / 2) * (1 : ℝ) + ((v 1 - v 0) / 2) * (1 : ℝ) = v 1
        ring
    refine ⟨![c * (r₀ : ℂ), c * (r₁ : ℂ)], ?_⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_complexSmulTangent, complexSmulTangent_real,
      ← complexSmulTangent_add, ← hv11, hc_eq]
  · intro p
    have hrev : torusOrientation.IsOrientationReversingAt torusOrientation
        torusSwap.toDiffeomorph p := by
      rw [torusOrientation_def]
      exact (isOrientationReversingSymmetry_iff
        (TauCeti.torusOrientation (fun _ : Fin 2 ↦ (1 : ℝ))) torusSwap).mp
        isOrientationReversingSymmetry_torusSwap p
    refine ⟨hrev, fun hpres ↦
      TauCeti.Manifold.Orientation.not_isOrientationPreservingAt_and_isOrientationReversingAt
        torusOrientation torusOrientation torusSwap.toDiffeomorph p ⟨hpres, hrev⟩⟩
  · intro hinner
    let f : C^∞⟮torusModel, torusSpace; ℝ⟯ :=
      ⟨torusSinMode ![1, 0], contMDiff_torusSinMode ![1, 0]⟩
    have hpt := (pushforwardInnerEq_iff Q torusSwap.toDiffeomorph).mp hinner torusFrame0 f 0
    have hcomp : (f : torusSpace → ℝ) ∘ torusSwap.toDiffeomorph = torusSinMode ![0, 1] := by
      ext z
      obtain ⟨x, rfl⟩ := UnitAddTorus.surjective_ofEuclidean 2 z
      change torusSinMode ![1, 0] (torusSwap (UnitAddTorus.ofEuclidean 2 x)) =
        torusSinMode ![0, 1] (UnitAddTorus.ofEuclidean 2 x)
      rw [torusSwap_ofEuclidean]
      have h1 := congrFun (torusSinMode_ofEuclidean ![1, 0])
        ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 1, x 0])
      have h2 := congrFun (torusSinMode_ofEuclidean ![0, 1]) x
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Int.cast_one,
        Int.cast_zero, one_mul, zero_mul, add_zero, zero_add] at h1 h2
      rw [h1, h2]
      rfl
    have h0 : (0 : torusSpace) = UnitAddTorus.ofEuclidean 2 0 := by simp
    have hL : inner ℝ (torusFrame0 0)
        (TauCeti.Manifold.mgradient torusModel ((f : torusSpace → ℝ) ∘ torusSwap.toDiffeomorph) 0) =
        0 := by
      rw [hcomp, h0, UnitAddTorus.inner_flatTorus, torusFrame0_apply, mgradient_torusSinMode,
        Fin.sum_univ_two]
      simp
    have hR : inner ℝ (Q torusFrame0 (torusSwap.toDiffeomorph 0))
        (TauCeti.Manifold.mgradient torusModel f (torusSwap.toDiffeomorph 0)) = 2 * π := by
      have hsw0 : torusSwap.toDiffeomorph 0 = (0 : torusSpace) := by
        ext j
        change torusSwap 0 j = (0 : torusSpace) j
        rw [torusSwap_apply]
        simp
      have hQ0 : Q torusFrame0 (0 : torusSpace) = ![1, 0] := by
        funext i
        change torusFlatPullback torusFrame0 0 i = ![1, 0] i
        rw [torusFlatPullback_apply, torusFrame0_apply]
      rw [hsw0, h0, UnitAddTorus.inner_flatTorus, ← h0, hQ0, h0, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero]
      have hf_coe : (f : torusSpace → ℝ) = torusSinMode ![1, 0] := rfl
      have hmg0 : TauCeti.Manifold.mgradient torusModel (f : torusSpace → ℝ)
          (UnitAddTorus.ofEuclidean 2 0) 0 = 2 * π := by
        have hmg := mgradient_torusSinMode ![1, 0] 0
        change TauCeti.Manifold.mgradient torusModel (torusSinMode ![1, 0])
            (UnitAddTorus.ofEuclidean 2 0) = _ at hmg
        rw [hf_coe]
        simpa [Real.cos_zero] using
          congrArg (fun v : TangentSpace torusModel (UnitAddTorus.ofEuclidean 2 0) ↦ v 0) hmg
      exact hmg0
    rw [hL, hR] at hpt
    have hpi : 0 < 2 * π := by positivity
    linarith
  · rw [isPushforwardMap_iff]
    rintro ⟨ψ, hψ⟩
    have hsymm_eq : ∀ y : torusSpace, ψ.symm y = torusSwap y := by
      intro y
      by_contra hne
      have hs : {z : torusSpace | z ≠ ψ.symm y} ∈ 𝓝 (torusSwap y) :=
        isOpen_ne.mem_nhds (Ne.symm hne)
      obtain ⟨β, hβ, -⟩ :=
        (SmoothBumpFunction.nhds_basis_support (I := torusModel) hs).mem_iff.mp hs
      let h : C^∞⟮torusModel, torusSpace; ℝ⟯ := ⟨β, β.contMDiff⟩
      have h1 : h (torusSwap y) = 1 := β.eq_one
      have h0 : h (ψ.symm y) = 0 := by
        apply Function.notMem_support.mp
        intro hmem
        exact hβ (subset_closure hmem) rfl
      have hQ_y : Q (h • torusFrame0) y = Q torusFrame0 y := by
        funext i
        change torusFlatPullback (h • torusFrame0) y i = torusFlatPullback torusFrame0 y i
        rw [torusFlatPullback_apply, ContMDiffSection.smul_apply, h1, one_smul,
          torusFlatPullback_apply]
      have hψ_y : Q (h • torusFrame0) y = 0 := by
        rw [hψ, pushforwardVectorField_apply, ContMDiffSection.smul_apply, h0, zero_smul,
          ContinuousLinearMap.map_zero]
        rfl
      have hbad : Q torusFrame0 y = 0 := hQ_y.symm.trans hψ_y
      have hframe : Q torusFrame0 y = ![1, 0] := by
        funext i
        change torusFlatPullback torusFrame0 y i = ![1, 0] i
        rw [torusFlatPullback_apply, torusFrame0_apply]
      rw [hframe] at hbad
      have hbad0 := congrArg (fun w : TangentSpace torusModel y ↦ w 0) hbad
      change (1 : ℝ) = 0 at hbad0
      norm_num at hbad0
    have hψ_eq : ∀ x : torusSpace, ψ x = torusSwap x := fun x ↦ by
      have h1 := hsymm_eq (ψ x)
      rw [ψ.symm_apply_apply] at h1
      have h2 := congrArg torusSwap h1
      have hinv : torusSwap (torusSwap (ψ x)) = ψ x := by
        ext j
        simp [torusSwap_apply]
      rw [hinv] at h2
      exact h2.symm
    have hψ_diffeo : ψ = torusSwap.toDiffeomorph := Diffeomorph.ext fun x ↦ by
      rw [hψ_eq x, torusSwap.coe_toDiffeomorph]
    subst hψ_diffeo
    have hQ0 := congrArg (fun S : SmoothVectorField torusModel torusSpace ↦ S 0 0)
      (congrFun hψ torusFrame0)
    have hL : Q torusFrame0 0 = ![1, 0] := by
      funext i
      change torusFlatPullback torusFrame0 0 i = ![1, 0] i
      rw [torusFlatPullback_apply, torusFrame0_apply]
    have hsymm0 : torusSwap.toDiffeomorph.symm 0 = 0 := by
      rw [torusSwap_symm_apply]
      ext j
      rw [torusSwap_apply]
      simp
    have hsw_eq : (torusSwap.toDiffeomorph : torusSpace → torusSpace) =
        fun x j ↦ x (Equiv.swap 0 1 j) := by
      funext x j
      rw [torusSwap.coe_toDiffeomorph]
      exact torusSwap_apply x j
    have hmf_swap : mfderiv torusModel torusModel torusSwap.toDiffeomorph 0 (torusFrame0 0) =
        ![0, 1] := by
      have hmf : mfderiv torusModel torusModel
          (fun x : torusSpace ↦ fun j : Fin 2 ↦ x (Equiv.swap 0 1 j)) 0 =
          ContinuousLinearMap.pi fun j : Fin 2 ↦
            ContinuousLinearMap.proj (R := ℝ) (Equiv.swap 0 1 j) :=
        (TauCeti.hasMFDerivAt_pi fun j ↦
          TauCeti.hasMFDerivAt_apply (Equiv.swap 0 1 j) 0).mfderiv
      rw [hsw_eq, hmf]
      funext j
      change (torusFrame0 0) (Equiv.swap 0 1 j) = ![0, 1] j
      rw [torusFrame0_apply]
      fin_cases j <;> simp
    rw [hL, pushforwardVectorField_apply, hsymm0, hmf_swap] at hQ0
    change (1 : ℝ) = 0 at hQ0
    norm_num at hQ0

end ComplexSpanCounterexample

/-! ### 3. Counterexample 3: Nonlocal Complex-Linear Operator Failing `IsBundleMapOver` -/

section NonlocalCounterexample

private lemma integral_mFourier_witness (n : Fin 2 → ℤ) :
    ∫ z : torusSpace, UnitAddTorus.mFourier n z = if n = 0 then 1 else 0 := by
  have h := TauCeti.UnitAddTorus.mFourierCoeff_eq_integral_volume
    (fun _ : torusSpace ↦ (1 : ℂ)) (-n)
  have h1 : (fun _ : torusSpace ↦ (1 : ℂ)) = ⇑(UnitAddTorus.mFourier (0 : Fin 2 → ℤ)) := by
    ext z
    simp [UnitAddTorus.mFourier_zero]
  rw [h1, TauCeti.UnitAddTorus.mFourierCoeff_mFourier] at h
  simp only [neg_neg, smul_eq_mul, mul_one] at h
  rw [← h, Pi.single_apply]
  by_cases hn : n = 0
  · subst hn; simp
  · have hn' : -n ≠ 0 := neg_ne_zero.mpr hn
    simp [hn, hn']

private lemma integral_torusCosMode (n : Fin 2 → ℤ) :
    ∫ z : torusSpace, torusCosMode n z = if n = 0 then 1 else 0 := by
  have hc := Complex.reCLM.integral_comp_comm (μ := (volume : Measure torusSpace))
    (UnitAddTorus.mFourier n).continuous.integrable_of_compactSpace
  simp_rw [torusCosMode_apply]
  rw [show (fun z : torusSpace ↦ (UnitAddTorus.mFourier n z).re) =
      fun z ↦ Complex.reCLM (UnitAddTorus.mFourier n z) from rfl, hc,
    Complex.reCLM_apply, integral_mFourier_witness]
  by_cases hn : n = 0 <;> simp [hn]

private lemma integral_torusSinMode (n : Fin 2 → ℤ) :
    ∫ z : torusSpace, torusSinMode n z = 0 := by
  have hc := Complex.imCLM.integral_comp_comm (μ := (volume : Measure torusSpace))
    (UnitAddTorus.mFourier n).continuous.integrable_of_compactSpace
  simp_rw [torusSinMode_apply]
  rw [show (fun z : torusSpace ↦ (UnitAddTorus.mFourier n z).im) =
      fun z ↦ Complex.imCLM (UnitAddTorus.mFourier n z) from rfl, hc,
    Complex.imCLM_apply, integral_mFourier_witness]
  by_cases hn : n = 0 <;> simp [hn]

private def torusMeanCoord (i : Fin 2) (X : SmoothVectorField torusModel torusSpace) :
    C^∞⟮torusModel, torusSpace; ℝ⟯ :=
  ⟨fun _ ↦ ∫ z : torusSpace, X z i, contMDiff_const⟩

private lemma torusMeanCoord_apply (i : Fin 2) (X : SmoothVectorField torusModel torusSpace)
    (y : torusSpace) : torusMeanCoord i X y = ∫ z : torusSpace, X z i := rfl

/-- Nonlocal complex-linear operator `X ↦ X + ∫_{T²} X(z) dz` on smooth vector fields of
`UnitAddTorus (Fin 2)`. -/
def torusMeanShift (X : SmoothVectorField torusModel torusSpace) :
    SmoothVectorField torusModel torusSpace :=
  X + (torusMeanCoord 0 X • torusFrame0 + torusMeanCoord 1 X • torusFrame1)

/-- Pointwise evaluation of `torusMeanShift`. -/
@[simp]
theorem torusMeanShift_apply (X : SmoothVectorField torusModel torusSpace) (y : torusSpace) :
    torusMeanShift X y = ![X y 0 + ∫ z : torusSpace, X z 0, X y 1 + ∫ z : torusSpace, X z 1] := by
  rw [torusMeanShift, ContMDiffSection.coe_add, Pi.add_apply, ContMDiffSection.coe_add,
    Pi.add_apply, ContMDiffSection.smul_apply, ContMDiffSection.smul_apply, torusFrame0_apply,
    torusFrame1_apply, torusMeanCoord_apply, torusMeanCoord_apply]
  funext i
  fin_cases i
  · change X y 0 + ((∫ z : torusSpace, X z 0) * 1 + (∫ z : torusSpace, X z 1) * 0) =
      X y 0 + ∫ z : torusSpace, X z 0
    ring
  · change X y 1 + ((∫ z : torusSpace, X z 0) * 0 + (∫ z : torusSpace, X z 1) * 1) =
      X y 1 + ∫ z : torusSpace, X z 1
    ring

private lemma integrable_torusCoord (X : SmoothVectorField torusModel torusSpace) (i : Fin 2) :
    Integrable (fun z : torusSpace ↦ X z i) volume := by
  have hcont : Continuous fun z : torusSpace ↦ X z i := by
    fin_cases i
    · change Continuous fun z : torusSpace ↦ X z 0
      have h := (torusCoordFun 0 X).contMDiff.continuous
      have heq : (fun z : torusSpace ↦ torusCoordFun 0 X z) = fun z ↦ X z 0 :=
        funext (torusCoordFun_zero_apply X)
      rwa [← heq]
    · change Continuous fun z : torusSpace ↦ X z 1
      have h := (torusCoordFun 1 X).contMDiff.continuous
      have heq : (fun z : torusSpace ↦ torusCoordFun 1 X z) = fun z ↦ X z 1 :=
        funext (torusCoordFun_one_apply X)
      rwa [← heq]
  exact hcont.integrable_of_compactSpace

/-- `torusMeanShift` is complex-linear with respect to `torusOrientation`. -/
theorem isComplexLinearMap_torusMeanShift :
    IsComplexLinearMap torusOrientation torusOrientation torusMeanShift := by
  rw [isComplexLinearMap_iff_add_real_I]
  refine ⟨fun X Y ↦ ?_, fun r X ↦ ?_, fun X ↦ ?_⟩
  · ext y
    funext i
    have h0 := integral_add (integrable_torusCoord X 0) (integrable_torusCoord Y 0)
    have h1 := integral_add (integrable_torusCoord X 1) (integrable_torusCoord Y 1)
    have hp0 : (fun z : torusSpace ↦ (X + Y) z 0) = fun z ↦ X z 0 + Y z 0 := rfl
    have hp1 : (fun z : torusSpace ↦ (X + Y) z 1) = fun z ↦ X z 1 + Y z 1 := rfl
    rw [ContMDiffSection.coe_add, Pi.add_apply, torusMeanShift_apply, torusMeanShift_apply,
      torusMeanShift_apply]
    fin_cases i
    · change (X y 0 + Y y 0) + ∫ z : torusSpace, (X + Y) z 0 =
        (X y 0 + ∫ z : torusSpace, X z 0) + (Y y 0 + ∫ z : torusSpace, Y z 0)
      rw [hp0, h0]
      ring
    · change (X y 1 + Y y 1) + ∫ z : torusSpace, (X + Y) z 1 =
        (X y 1 + ∫ z : torusSpace, X z 1) + (Y y 1 + ∫ z : torusSpace, Y z 1)
      rw [hp1, h1]
      ring
  · ext y
    funext i
    have hp0 : (fun z : torusSpace ↦ (r • X) z 0) = fun z ↦ r * X z 0 := rfl
    have hp1 : (fun z : torusSpace ↦ (r • X) z 1) = fun z ↦ r * X z 1 := rfl
    rw [ContMDiffSection.coe_smul, Pi.smul_apply, torusMeanShift_apply, torusMeanShift_apply]
    fin_cases i
    · change r * X y 0 + ∫ z : torusSpace, (r • X) z 0 = r * (X y 0 + ∫ z : torusSpace, X z 0)
      rw [hp0, integral_const_mul]
      ring
    · change r * X y 1 + ∫ z : torusSpace, (r • X) z 1 = r * (X y 1 + ∫ z : torusSpace, X z 1)
      rw [hp1, integral_const_mul]
      ring
  · ext y
    funext i
    rw [complexSmul_apply]
    change (torusMeanShift (complexSmul torusOrientation Complex.I X)) y i =
      (complexSmulTangent torusOrientation y Complex.I (torusMeanShift X y)) i
    rw [complexSmulTangent_def, torusOrientation_almostComplexStructure_apply]
    simp_rw [torusMeanShift_apply]
    rw [complexSmul_apply, complexSmulTangent_def, torusOrientation_almostComplexStructure_apply]
    have hp0 : (fun z : torusSpace ↦ (complexSmul torusOrientation Complex.I X) z 0) =
        fun z ↦ -(X z 1) := funext fun z ↦ by
      rw [complexSmul_apply, complexSmulTangent_def,
        torusOrientation_almostComplexStructure_apply]
      change (0 : ℝ) * X z 0 + (1 : ℝ) * (-(X z 1)) = -(X z 1)
      ring
    have hp1 : (fun z : torusSpace ↦ (complexSmul torusOrientation Complex.I X) z 1) =
        fun z ↦ X z 0 := funext fun z ↦ by
      rw [complexSmul_apply, complexSmulTangent_def,
        torusOrientation_almostComplexStructure_apply]
      change (0 : ℝ) * X z 1 + (1 : ℝ) * X z 0 = X z 0
      ring
    fin_cases i
    · change (0 : ℝ) * X y 0 + 1 * (-(X y 1)) +
          ∫ z : torusSpace, (complexSmul torusOrientation Complex.I X) z 0 =
        (0 : ℝ) * (X y 0 + ∫ z : torusSpace, X z 0) +
          1 * (-(X y 1 + ∫ z : torusSpace, X z 1))
      rw [hp0, integral_neg]
      ring
    · change (0 : ℝ) * X y 1 + 1 * (X y 0) +
          ∫ z : torusSpace, (complexSmul torusOrientation Complex.I X) z 1 =
        (0 : ℝ) * (X y 1 + ∫ z : torusSpace, X z 1) +
          1 * (X y 0 + ∫ z : torusSpace, X z 0)
      rw [hp1]
      ring

private lemma integral_mgradient_torusCosMode_zero (m : Fin 2 → ℤ) (i : Fin 2) :
    ∫ z : torusSpace, TauCeti.Manifold.mgradient torusModel (torusCosMode m) z i = 0 := by
  have hpt : ∀ z : torusSpace,
      TauCeti.Manifold.mgradient torusModel (torusCosMode m) z i =
        -(2 * π * m i) * torusSinMode m z := fun z ↦ by
    obtain ⟨x, rfl⟩ := UnitAddTorus.surjective_ofEuclidean 2 z
    have hsin : torusSinMode m (UnitAddTorus.ofEuclidean 2 x) =
        Real.sin (2 * π * ((m 0 : ℝ) * x 0 + (m 1 : ℝ) * x 1)) := by
      simpa using congrFun (torusSinMode_ofEuclidean m) x
    rw [mgradient_torusCosMode, hsin]
    fin_cases i <;> simp
  simp_rw [hpt, integral_const_mul, integral_torusSinMode, mul_zero]

private lemma integral_mgradient_torusSinMode_zero {m : Fin 2 → ℤ} (hm : m ≠ 0) (i : Fin 2) :
    ∫ z : torusSpace, TauCeti.Manifold.mgradient torusModel (torusSinMode m) z i = 0 := by
  have hpt : ∀ z : torusSpace,
      TauCeti.Manifold.mgradient torusModel (torusSinMode m) z i =
        (2 * π * m i) * torusCosMode m z := fun z ↦ by
    obtain ⟨x, rfl⟩ := UnitAddTorus.surjective_ofEuclidean 2 z
    have hcos : torusCosMode m (UnitAddTorus.ofEuclidean 2 x) =
        Real.cos (2 * π * ((m 0 : ℝ) * x 0 + (m 1 : ℝ) * x 1)) := by
      simpa using congrFun (torusCosMode_ofEuclidean m) x
    rw [mgradient_torusSinMode, hcos]
    fin_cases i <;> simp
  simp_rw [hpt, integral_const_mul, integral_torusCosMode]
  simp [hm]

/-- **Counterexample 3 (nonlocal `Q` failing `IsBundleMapOver`)**:
on the compact connected flat 2-torus `UnitAddTorus (Fin 2)` with `φ = id`
(`RiemannianIsometry.refl`), `F_M = F_N = torusFourTrigFeat`, and `Q = torusMeanShift`:
1. `C(F_N) = F_M`,
2. `Q` is complex-linear (`IsComplexLinearMap`),
3. `Q` exactly transfers the descriptor gradients (`TransfersGradients`),
4. `DenseRealGradientSpan` holds everywhere on `UnitAddTorus (Fin 2)`,
yet `IsBundleMapOver` fails and therefore:
5. `¬ IsBundleMapOver φ.toDiffeomorph Q`,
6. `¬ PushforwardInnerEq torusModel torusModel Q φ.toDiffeomorph`, and
7. `¬ IsPushforwardMap torusModel torusModel Q`. -/
theorem counterexample_theorem3_nonlocal_torus :
    let φ := TauCeti.RiemannianIsometry.refl torusModel torusSpace
    let F_M := torusFourTrigFeat
    let F_N := torusFourTrigFeat
    let Q := torusMeanShift
    (∀ r, pullbackFunctionalMap φ.toDiffeomorph (F_N r) = F_M r) ∧
      IsComplexLinearMap torusOrientation torusOrientation Q ∧
      TransfersGradients torusModel torusModel Q F_M F_N ∧
      DenseRealGradientSpan torusModel F_M ∧
      ¬ IsBundleMapOver φ.toDiffeomorph Q ∧
      ¬ PushforwardInnerEq torusModel torusModel Q φ.toDiffeomorph ∧
      ¬ IsPushforwardMap torusModel torusModel Q := by
  intro φ F_M F_N Q
  have hC : ∀ r, pullbackFunctionalMap φ.toDiffeomorph (F_N r) = F_M r := fun r ↦ by
    ext z
    rw [pullbackFunctionalMap_apply, φ.coe_toDiffeomorph, TauCeti.RiemannianIsometry.refl_apply]
  have hQ_grad : TransfersGradients torusModel torusModel Q F_M F_N := by
    rw [transfersGradients_iff]
    intro r
    ext y
    funext i
    change Q (mgradientField torusModel (F_M r)) y i =
      (mgradientField torusModel (F_N r)) y i
    rw [torusMeanShift_apply]
    simp_rw [mgradientField_apply]
    have hi0 : ∫ z : torusSpace, TauCeti.Manifold.mgradient torusModel (F_M r) z 0 = 0 := by
      fin_cases r
      · change ∫ z : torusSpace, TauCeti.Manifold.mgradient torusModel
          (torusFourTrigFeat 0 : torusSpace → ℝ) z 0 = 0
        rw [torusFourTrigFeat_zero]
        exact integral_mgradient_torusCosMode_zero ![1, 0] 0
      · change ∫ z : torusSpace, TauCeti.Manifold.mgradient torusModel
          (torusFourTrigFeat 1 : torusSpace → ℝ) z 0 = 0
        rw [torusFourTrigFeat_one]
        exact integral_mgradient_torusSinMode_zero (by decide) 0
      · change ∫ z : torusSpace, TauCeti.Manifold.mgradient torusModel
          (torusFourTrigFeat 2 : torusSpace → ℝ) z 0 = 0
        rw [torusFourTrigFeat_two]
        exact integral_mgradient_torusCosMode_zero ![0, 1] 0
      · change ∫ z : torusSpace, TauCeti.Manifold.mgradient torusModel
          (torusFourTrigFeat 3 : torusSpace → ℝ) z 0 = 0
        rw [torusFourTrigFeat_three]
        exact integral_mgradient_torusSinMode_zero (by decide) 0
    have hi1 : ∫ z : torusSpace, TauCeti.Manifold.mgradient torusModel (F_M r) z 1 = 0 := by
      fin_cases r
      · change ∫ z : torusSpace, TauCeti.Manifold.mgradient torusModel
          (torusFourTrigFeat 0 : torusSpace → ℝ) z 1 = 0
        rw [torusFourTrigFeat_zero]
        exact integral_mgradient_torusCosMode_zero ![1, 0] 1
      · change ∫ z : torusSpace, TauCeti.Manifold.mgradient torusModel
          (torusFourTrigFeat 1 : torusSpace → ℝ) z 1 = 0
        rw [torusFourTrigFeat_one]
        exact integral_mgradient_torusSinMode_zero (by decide) 1
      · change ∫ z : torusSpace, TauCeti.Manifold.mgradient torusModel
          (torusFourTrigFeat 2 : torusSpace → ℝ) z 1 = 0
        rw [torusFourTrigFeat_two]
        exact integral_mgradient_torusCosMode_zero ![0, 1] 1
      · change ∫ z : torusSpace, TauCeti.Manifold.mgradient torusModel
          (torusFourTrigFeat 3 : torusSpace → ℝ) z 1 = 0
        rw [torusFourTrigFeat_three]
        exact integral_mgradient_torusSinMode_zero (by decide) 1
    fin_cases i
    · change TauCeti.Manifold.mgradient torusModel (F_M r) y 0 +
          ∫ z : torusSpace, TauCeti.Manifold.mgradient torusModel (F_M r) z 0 =
        TauCeti.Manifold.mgradient torusModel (F_N r) y 0
      rw [hi0, add_zero]
    · change TauCeti.Manifold.mgradient torusModel (F_M r) y 1 +
          ∫ z : torusSpace, TauCeti.Manifold.mgradient torusModel (F_M r) z 1 =
        TauCeti.Manifold.mgradient torusModel (F_N r) y 1
      rw [hi1, add_zero]
  have hcutoff : ∀ p : torusSpace, ∃ χ : C^∞⟮torusModel, torusSpace; ℝ⟯,
      χ p = 0 ∧ (∀ z, 0 ≤ χ z) ∧ 0 < ∫ z : torusSpace, χ z := by
    intro p
    let x₀ : torusSpace :=
      p + UnitAddTorus.ofEuclidean 2 ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, 0])
    obtain ⟨χ, hχ_smooth, hχ_range, hχ_in, hχ_out⟩ :=
      UnitAddTorus.exists_contMDiff_cutoff_torusBall x₀ (r₁ := 1 / 8) (r₂ := 1 / 4)
        (by norm_num) (by norm_num) (by norm_num)
    refine ⟨⟨χ, hχ_smooth⟩, hχ_out p ?_, fun z ↦ (hχ_range z).1, ?_⟩
    · intro hp
      rw [UnitAddTorus.torusBall_def] at hp
      rcases hp with ⟨v, hv, hvp⟩
      have hzero : UnitAddTorus.ofEuclidean 2
          ((EuclideanSpace.equiv (Fin 2) ℝ).symm ![1 / 2, 0] + v) = 0 := by
        rw [UnitAddTorus.ofEuclidean_add]
        exact add_left_cancel (a := p) (by simpa [x₀, add_assoc] using hvp)
      have h0 := congrFun hzero 0
      rw [UnitAddTorus.ofEuclidean_apply] at h0
      change (((1 / 2 + v.ofLp 0 : ℝ) : _root_.AddCircle (1 : ℝ))) = 0 at h0
      rw [_root_.AddCircle.coe_eq_zero_iff] at h0
      rcases h0 with ⟨k, hk⟩
      have hv0 : |v.ofLp 0| < 1 / 4 := by
        have hle : ‖v.ofLp 0‖ ≤ ‖v‖ := PiLp.norm_apply_le v 0
        have hball : ‖v‖ < 1 / 4 := by simpa [Metric.mem_ball, dist_zero_right] using hv
        exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using hle) hball
      have hk1 : |(k : ℝ)| < 1 := by
        have hkeq : (k : ℝ) = 1 / 2 + v.ofLp 0 := by simpa [zsmul_eq_mul] using hk
        rw [hkeq]
        rw [abs_lt] at hv0 ⊢
        constructor <;> linarith
      have hk0 : k = 0 := Int.abs_lt_one_iff.mp (by exact_mod_cast hk1)
      rw [hk0, zero_smul] at hk
      rw [abs_lt] at hv0
      linarith
    · have hset_eq : ∫ z in UnitAddTorus.torusBall x₀ (1 / 8), χ z =
          ∫ z in UnitAddTorus.torusBall x₀ (1 / 8), (1 : ℝ) :=
        MeasureTheory.setIntegral_congr_fun (UnitAddTorus.measurableSet_torusBall x₀ (1 / 8))
          (fun z hz ↦ hχ_in z hz)
      have hle : ∫ z in UnitAddTorus.torusBall x₀ (1 / 8), χ z ≤ ∫ z : torusSpace, χ z :=
        MeasureTheory.setIntegral_le_integral hχ_smooth.continuous.integrable_of_compactSpace
          (Filter.Eventually.of_forall fun z ↦ (hχ_range z).1)
      have hvol_eq : volume (UnitAddTorus.torusBall x₀ (1 / 8)) =
          volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (1 / 8)) :=
        UnitAddTorus.volume_torusBall x₀ (by norm_num)
      have hpos_m : 0 < volume (UnitAddTorus.torusBall x₀ (1 / 8)) := by
        rw [hvol_eq]
        exact Metric.measure_ball_pos volume 0 (by norm_num)
      have hlt_m : volume (UnitAddTorus.torusBall x₀ (1 / 8)) < ⊤ := by
        rw [hvol_eq]
        exact MeasureTheory.measure_ball_lt_top
      have hreal_pos : 0 < (volume (UnitAddTorus.torusBall x₀ (1 / 8))).toReal :=
        ENNReal.toReal_pos hpos_m.ne' hlt_m.ne
      have hone : ∫ _ in UnitAddTorus.torusBall x₀ (1 / 8), (1 : ℝ) =
          (volume (UnitAddTorus.torusBall x₀ (1 / 8))).toReal := by
        simp [Measure.real]
      change 0 < ∫ z : torusSpace, χ z
      linarith
  refine ⟨hC, isComplexLinearMap_torusMeanShift, hQ_grad,
    denseRealGradientSpan_torusFourTrigFeat, ?_, ?_, ?_⟩
  · intro hbundle
    obtain ⟨χ, hχ0, -, hχ_pos⟩ := hcutoff 0
    have h0 := congrArg (fun S : SmoothVectorField torusModel torusSpace ↦ S 0 0)
      ((isBundleMapOver_iff _ _).mp hbundle χ torusFrame0)
    rw [torusMeanShift_apply] at h0
    simp_rw [ContMDiffSection.smul_apply, ContMDiffMap.comp_apply] at h0
    have hsymm : (φ.toDiffeomorph.symm : torusSpace → torusSpace) 0 = 0 := by
      rw [← φ.coe_symm]
      dsimp only [φ]
      rw [TauCeti.RiemannianIsometry.symm_refl, TauCeti.RiemannianIsometry.refl_apply]
    change χ 0 * torusFrame0 0 0 + ∫ z : torusSpace, χ z * torusFrame0 z 0 =
      χ ((φ.toDiffeomorph.symm : torusSpace → torusSpace) 0) * Q torusFrame0 0 0 at h0
    rw [hsymm, hχ0, zero_mul] at h0
    simp only [torusFrame0_apply, Matrix.cons_val_zero, mul_one, zero_add] at h0
    linarith
  · intro hinner
    let f : C^∞⟮torusModel, torusSpace; ℝ⟯ :=
      ⟨torusSinMode ![1, 0], contMDiff_torusSinMode ![1, 0]⟩
    have hpt := (pushforwardInnerEq_iff Q φ.toDiffeomorph).mp hinner torusFrame0 f 0
    have h0 : (0 : torusSpace) = UnitAddTorus.ofEuclidean 2 0 := by simp
    have hphi0 : φ.toDiffeomorph 0 = (0 : torusSpace) := by
      rw [φ.coe_toDiffeomorph]
      exact TauCeti.RiemannianIsometry.refl_apply torusModel torusSpace 0
    have hf_comp : (f : torusSpace → ℝ) ∘ φ.toDiffeomorph = torusSinMode ![1, 0] := by
      ext z
      change f (φ.toDiffeomorph z) = torusSinMode ![1, 0] z
      rw [φ.coe_toDiffeomorph, TauCeti.RiemannianIsometry.refl_apply]
      rfl
    have hmg : TauCeti.Manifold.mgradient torusModel f (UnitAddTorus.ofEuclidean 2 0) =
        ![2 * π, 0] := by
      change TauCeti.Manifold.mgradient torusModel (torusSinMode ![1, 0])
        (UnitAddTorus.ofEuclidean 2 0) = ![2 * π, 0]
      rw [mgradient_torusSinMode]
      funext i
      fin_cases i <;> simp [Real.cos_zero]
    have hL : inner ℝ (torusFrame0 0)
        (TauCeti.Manifold.mgradient torusModel ((f : torusSpace → ℝ) ∘ φ.toDiffeomorph) 0) =
        2 * π := by
      rw [hf_comp, h0, UnitAddTorus.inner_flatTorus, torusFrame0_apply, mgradient_torusSinMode,
        Fin.sum_univ_two]
      simp [Real.cos_zero]
    have hQ_0 : Q torusFrame0 (UnitAddTorus.ofEuclidean 2 0) = ![2, 0] := by
      rw [← h0, torusMeanShift_apply]
      have hint0 : ∫ z : torusSpace, torusFrame0 z 0 = 1 := by
        simp_rw [torusFrame0_apply, Matrix.cons_val_zero, MeasureTheory.integral_const,
          smul_eq_mul, mul_one, Measure.real, ← UnitAddTorus.riemannianVolume_flatMetric_eq_volume,
          UnitAddTorus.riemannianVolume_flatMetric_univ, ENNReal.toReal_one]
      have hint1 : ∫ z : torusSpace, torusFrame0 z 1 = 0 := by
        simp_rw [torusFrame0_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
          MeasureTheory.integral_zero]
      funext i
      fin_cases i
      · change torusFrame0 0 0 + ∫ z : torusSpace, torusFrame0 z 0 = 2
        rw [torusFrame0_apply, hint0]
        norm_num
      · change torusFrame0 0 1 + ∫ z : torusSpace, torusFrame0 z 1 = 0
        rw [torusFrame0_apply, hint1]
        norm_num
    have hR : inner ℝ (Q torusFrame0 (φ.toDiffeomorph 0))
        (TauCeti.Manifold.mgradient torusModel f (φ.toDiffeomorph 0)) = 4 * π := by
      rw [hphi0, h0, UnitAddTorus.inner_flatTorus, hQ_0, hmg, Fin.sum_univ_two]
      simp
      ring
    rw [hL, hR] at hpt
    have hpi : 0 < π := Real.pi_pos
    linarith
  · rw [isPushforwardMap_iff]
    rintro ⟨ψ, hψ⟩
    obtain ⟨χ, hχp, hχ_nonneg, hχ_pos⟩ := hcutoff (ψ.symm 0)
    have h0 := congrArg (fun S : SmoothVectorField torusModel torusSpace ↦ S 0 0)
      (congrFun hψ (χ • torusFrame0))
    have hR : pushforwardVectorField ψ (χ • torusFrame0) 0 0 = 0 := by
      rw [pushforwardVectorField_apply, ContMDiffSection.smul_apply, hχp, zero_smul,
        ContinuousLinearMap.map_zero]
      rfl
    have hL : Q (χ • torusFrame0) 0 0 = χ 0 + ∫ z : torusSpace, χ z := by
      rw [torusMeanShift_apply]
      simp_rw [ContMDiffSection.smul_apply]
      change χ 0 * torusFrame0 0 0 + ∫ z : torusSpace, χ z * torusFrame0 z 0 =
        χ 0 + ∫ z : torusSpace, χ z
      simp_rw [torusFrame0_apply, Matrix.cons_val_zero, mul_one]
    rw [hL, hR] at h0
    have hle : 0 < χ 0 + ∫ z : torusSpace, χ z := add_pos_of_nonneg_of_pos (hχ_nonneg 0) hχ_pos
    linarith

end NonlocalCounterexample

end Papers.arxiv_2204_13453
