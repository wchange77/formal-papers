module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Fioresi and J. Petkovic,
   "A precortical module for robust CNNs to light variations",
   arXiv:2202.07432 (v1), https://arxiv.org/abs/2202.07432. Original paper copyright (c) 2022 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Geometry.Manifold.Instances.Sphere
public import Mathlib.Topology.FiberBundle.IsHomeomorphicTrivialBundle
public import Papers.arxiv_2202_07432.RetinaTransform
public import TauCeti.Geometry.Manifold.FiberBundle.Basic
public import TauCeti.Geometry.Manifold.LocallyFlat.Basic
public import TauCeti.Geometry.Manifold.RegularValue.ManifoldLevel
public import TauCeti.Geometry.Manifold.SmoothEmbedding.Graph

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import TauCeti.Geometry.Manifold.Immersion.LocalDiffeomorph
import TauCeti.Geometry.Manifold.LocallyFlat.Smooth

/-!
# Primary Visual Cortex V1 and the Orientation Bundle (`arXiv:2202.07432v1`, Sections 3 & 4)

This module formalizes the geometric model of the primary visual hemicortex `V1` and the
orientation map from Section 3 (`\label{vp-sec}`, lines 429--503) and Section 4 (`\label{v1-sec}`,
lines 504--659) of R. Fioresi and J. Petkovic, *"A precortical module for robust CNNs to light
variations"* (`arXiv:2202.07432v1`):

1. **Vector field `Z(θ) = -sin θ ∂_x + cos θ ∂_y` and regular locus (`\label{def-or}`)**:
   - Models `S¹` via the analytic Lie group `Circle` (`Metric.sphere (0 : ℂ) 1`), defines the
     unit tangent direction `orientationTangent u = (-u.im, u.re)`, the smooth vector field
     `cortexVectorField` on `Euc2 × Circle`, and its directional action
     `directionalField F p u = fderiv ℝ F p (orientationTangent u)` satisfying
     `directionalField F p (Circle.exp θ) = -sin θ ∂_x F(p) + cos θ ∂_y F(p)`.
   - Defines regular points `IsRegularPlanarPoint F p` (`dF(p) ≠ (0, 0)`), proves equivalence with
     `TauCeti.IsRegularPoint 𝓘(ℝ, Euc2) 𝓘(ℝ, ℝ) F p`, and constructs the regular locus
     `regularLocus F D = {p ∈ D | IsRegularPlanarPoint F p}` and open manifolds
     `ambientRegularOpen F hF` and `interiorRegularOpen F hF D`.
2. **Existence, uniqueness, smoothness, and submanifold structure (`\label{border-prop}`)**:
   - **Part (1)**: Proves `existsUnique_max_directionalField`, showing that at every regular point
     `p`, `ζ_p(u) = Z(u) F(p)` attains its unique global maximum on `Circle` at
     `orientationAt F p hreg = (∂_y F(p) - i ∂_x F(p)) / ‖∇F(p)‖` with value `‖∇F(p)‖`.
   - **Part (2)**: Defines the orientation map `orientationMap F D : regularLocus F D → Circle`
     and proves continuity on `regularLocus F D`, `C^∞` smoothness on the open regular locus
     `ambientRegularOpen F hF` and `interiorRegularOpen F hF D`, and `MDifferentiableOn` regularity.
   - **Part (3)**: Formalizes both the implicit-function / regular-level-set characterization
     (`isRegularValue_angularDerivLevelFn`, `isManifold_angularDerivLevelFiber`,
     `isSmoothEmbedding_angularDerivLevelFiber`) on `{q : Euc2 × Circle | 0 < Z(q.2) F(q.1)}` and
     the smooth, locally flat graph embedding (`isSmoothEmbedding_ambientOrientation_graph`,
     `isLocallyFlat_ambientOrientation_graph`, `isEmbedding_orientationMap_graph`).
3. **Radial-bump level-circle example (`\label{fig:direction_derivative}`)**:
   - Analyzes `radialBumpField p = -1 / (1 + ((1 / 25) * (x² + y²))^100)`, proving `C^∞`
     smoothness, characterizing its regular locus `{p | p ≠ 0}`, proving that `Θ(x, y)` is the
     unit tangent `(y / √(x² + y²), -x / √(x² + y²))` orthogonal to `(x, y)`, and evaluating the
     directional field at `π/4`, `3π/4`, `5π/4`, and `7π/4`.
4. **Retinotopic map and orientation bundle `E = V × S¹ → V`**:
   - Models `V1` via `OrientationBundle V := Bundle.Trivial V Circle` and
     `TauCeti.ManifoldTotalSpace Circle (OrientationBundle V_open)` (diffeomorphic to
     `V_open × Circle`), transports the Lipschitz ganglionic field along the retinotopic
     isometry `R_ret : E ≃ᵢ V` and retinal-ganglionic isometry `G : E ≃ᵢ Ẽ`, and constructs the
     induced orientation section `orientationSection`.

## Main declarations

* `Papers.arxiv_2202_07432.PrecorticalVision.partialX`,
  `Papers.arxiv_2202_07432.PrecorticalVision.partialY`,
  `Papers.arxiv_2202_07432.PrecorticalVision.IsRegularPlanarPoint`,
  `Papers.arxiv_2202_07432.PrecorticalVision.regularLocus`
* `Papers.arxiv_2202_07432.PrecorticalVision.orientationTangent`,
  `Papers.arxiv_2202_07432.PrecorticalVision.directionalField`,
  `Papers.arxiv_2202_07432.PrecorticalVision.directionalField_circleExp`,
  `Papers.arxiv_2202_07432.PrecorticalVision.cortexVectorField`
* `Papers.arxiv_2202_07432.PrecorticalVision.gradNorm`,
  `Papers.arxiv_2202_07432.PrecorticalVision.orientationAt`,
  `Papers.arxiv_2202_07432.PrecorticalVision.existsUnique_max_directionalField`
* `Papers.arxiv_2202_07432.PrecorticalVision.orientationMap`,
  `Papers.arxiv_2202_07432.PrecorticalVision.ambientOrientation`,
  `Papers.arxiv_2202_07432.PrecorticalVision.contMDiff_ambientOrientation`,
  `Papers.arxiv_2202_07432.PrecorticalVision.continuous_orientationMap`
* `Papers.arxiv_2202_07432.PrecorticalVision.angularDerivField`,
  `Papers.arxiv_2202_07432.PrecorticalVision.isRegularValue_angularDerivLevelFn`,
  `Papers.arxiv_2202_07432.PrecorticalVision.isSmoothEmbedding_angularDerivLevelFiber`,
  `Papers.arxiv_2202_07432.PrecorticalVision.isSmoothEmbedding_ambientOrientation_graph`,
  `Papers.arxiv_2202_07432.PrecorticalVision.isLocallyFlat_ambientOrientation_graph`
* `Papers.arxiv_2202_07432.PrecorticalVision.radialBumpField`,
  `Papers.arxiv_2202_07432.PrecorticalVision.orientationAt_radialBumpField_eq`,
  `Papers.arxiv_2202_07432.PrecorticalVision.radialBump_tangent_orthogonal`
* `Papers.arxiv_2202_07432.PrecorticalVision.OrientationBundle`,
  `Papers.arxiv_2202_07432.PrecorticalVision.orientationSection`,
  `Papers.arxiv_2202_07432.PrecorticalVision.contMDiff_manifoldOrientationSection`,
  `Papers.arxiv_2202_07432.PrecorticalVision.retinotopicCorticalField`

## Source correspondence

* Section 3 (lines 429--460):
  `Papers.arxiv_2202_07432.PrecorticalVision.retinotopicCorticalField`,
  `Papers.arxiv_2202_07432.PrecorticalVision.lipschitzWith_retinotopicCorticalField`.
* Section 4, Definition 4.1:
  `Papers.arxiv_2202_07432.PrecorticalVision.directionalField`,
  `Papers.arxiv_2202_07432.PrecorticalVision.regularLocus`,
  `Papers.arxiv_2202_07432.PrecorticalVision.orientationMap`.
* Section 4, Proposition 4.2, (1)--(3):
  `Papers.arxiv_2202_07432.PrecorticalVision.existsUnique_max_directionalField`,
  `Papers.arxiv_2202_07432.PrecorticalVision.contMDiff_ambientOrientation`,
  `Papers.arxiv_2202_07432.PrecorticalVision.continuous_orientationMap`,
  `Papers.arxiv_2202_07432.PrecorticalVision.isSmoothEmbedding_angularDerivLevelFiber`,
  `Papers.arxiv_2202_07432.PrecorticalVision.isSmoothEmbedding_ambientOrientation_graph`,
  `Papers.arxiv_2202_07432.PrecorticalVision.isLocallyFlat_ambientOrientation_graph`.
* Section 4, Figure 3:
  `Papers.arxiv_2202_07432.PrecorticalVision.radialBumpField`,
  `Papers.arxiv_2202_07432.PrecorticalVision.orientationAt_radialBumpField_eq`,
  `Papers.arxiv_2202_07432.PrecorticalVision.radialBump_tangent_orthogonal`.
* Section 4, Orientation bundle (lines 650--659):
  `Papers.arxiv_2202_07432.PrecorticalVision.OrientationBundle`,
  `Papers.arxiv_2202_07432.PrecorticalVision.orientationSection`,
  `Papers.arxiv_2202_07432.PrecorticalVision.contMDiff_manifoldOrientationSection`.
-/

@[expose] public section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold Topology

namespace Papers.arxiv_2202_07432.PrecorticalVision

attribute [local instance] finrank_real_complex_fact'

/-! ### Cartesian Partial Derivatives and Regular Locus -/

/-- Partial derivative `∂_x F(p)` of a planar function `F : Euc2 → ℝ` at `p`. -/
noncomputable def partialX (F : Euc2 → ℝ) (p : Euc2) : ℝ :=
  fderiv ℝ F p (euclideanVec 1 0)

/-- Partial derivative `∂_y F(p)` of a planar function `F : Euc2 → ℝ` at `p`. -/
noncomputable def partialY (F : Euc2 → ℝ) (p : Euc2) : ℝ :=
  fderiv ℝ F p (euclideanVec 0 1)

theorem partialX_def (F : Euc2 → ℝ) (p : Euc2) :
    partialX F p = fderiv ℝ F p (euclideanVec 1 0) :=
  rfl

theorem partialY_def (F : Euc2 → ℝ) (p : Euc2) :
    partialY F p = fderiv ℝ F p (euclideanVec 0 1) :=
  rfl

private lemma coordX_eq_apply (p : Euc2) : coordX p = p 0 :=
  (euclideanVec_apply_zero (coordX p) (coordY p)).symm.trans
    (congrArg (fun q : Euc2 ↦ q 0) (euclideanVec_coordX_coordY p))

private lemma coordY_eq_apply (p : Euc2) : coordY p = p 1 :=
  (euclideanVec_apply_one (coordX p) (coordY p)).symm.trans
    (congrArg (fun q : Euc2 ↦ q 1) (euclideanVec_coordX_coordY p))

private noncomputable def coordXCLM : Euc2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (0 : Fin 2)).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap

private noncomputable def coordYCLM : Euc2 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) (1 : Fin 2)).comp
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap

private lemma coordXCLM_apply (p : Euc2) : coordXCLM p = coordX p :=
  (coordX_eq_apply p).symm

private lemma coordYCLM_apply (p : Euc2) : coordYCLM p = coordY p :=
  (coordY_eq_apply p).symm

private lemma euclideanVec_decomp (v : Euc2) :
    v = coordX v • euclideanVec 1 0 + coordY v • euclideanVec 0 1 := by
  ext i
  fin_cases i <;> simp [coordX_eq_apply, coordY_eq_apply]

/-- Linear expansion of `fderiv ℝ F p` in terms of `∂_x F(p)` and `∂_y F(p)`. -/
theorem fderiv_apply_eq_partial (F : Euc2 → ℝ) (p v : Euc2) :
    fderiv ℝ F p v = coordX v * partialX F p + coordY v * partialY F p := by
  conv_lhs => rw [euclideanVec_decomp v]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rfl

/-- Smoothness (`C^∞`) of `∂_x F` when `F : Euc2 → ℝ` is `C^∞`. -/
theorem contDiff_partialX {F : Euc2 → ℝ} (hF : ContDiff ℝ ⊤ F) :
    ContDiff ℝ ⊤ (partialX F) :=
  (ContinuousLinearMap.apply ℝ ℝ (euclideanVec 1 0)).contDiff.comp
    (hF.fderiv_right (by simp))

/-- Smoothness (`C^∞`) of `∂_y F` when `F : Euc2 → ℝ` is `C^∞`. -/
theorem contDiff_partialY {F : Euc2 → ℝ} (hF : ContDiff ℝ ⊤ F) :
    ContDiff ℝ ⊤ (partialY F) :=
  (ContinuousLinearMap.apply ℝ ℝ (euclideanVec 0 1)).contDiff.comp
    (hF.fderiv_right (by simp))

/-- A point `p ∈ ℝ²` is a regular point of `F : Euc2 → ℝ` (`dF(p) ≠ (0, 0)`) when at least one
first partial derivative `∂_x F(p)` or `∂_y F(p)` is nonzero. -/
def IsRegularPlanarPoint (F : Euc2 → ℝ) (p : Euc2) : Prop :=
  partialX F p ≠ 0 ∨ partialY F p ≠ 0

theorem isRegularPlanarPoint_def (F : Euc2 → ℝ) (p : Euc2) :
    IsRegularPlanarPoint F p ↔ partialX F p ≠ 0 ∨ partialY F p ≠ 0 :=
  Iff.rfl

/-- `IsRegularPlanarPoint F p` holds iff the Fréchet derivative `fderiv ℝ F p` is nonzero. -/
theorem isRegularPlanarPoint_iff_fderiv_ne_zero (F : Euc2 → ℝ) (p : Euc2) :
    IsRegularPlanarPoint F p ↔ fderiv ℝ F p ≠ 0 := by
  constructor
  · rintro (hx | hy) hzero
    · exact hx (by simp [partialX, hzero])
    · exact hy (by simp [partialY, hzero])
  · intro hne
    by_contra hnot
    rw [IsRegularPlanarPoint, not_or, not_ne_iff, not_ne_iff] at hnot
    apply hne
    ext v
    rw [fderiv_apply_eq_partial F p v, hnot.1, hnot.2]
    simp

/-- `IsRegularPlanarPoint F p` is equivalent to manifold regularity
`TauCeti.IsRegularPoint 𝓘(ℝ, Euc2) 𝓘(ℝ, ℝ) F p`. -/
theorem isRegularPlanarPoint_iff_tauCeti (F : Euc2 → ℝ) (p : Euc2) :
    IsRegularPlanarPoint F p ↔ TauCeti.IsRegularPoint 𝓘(ℝ, Euc2) 𝓘(ℝ, ℝ) F p := by
  rw [isRegularPlanarPoint_iff_fderiv_ne_zero, TauCeti.isRegularPoint_iff_surjective_fderiv]
  exact (not_congr (ContinuousLinearMap.coe_inj (f := fderiv ℝ F p) (g := 0))).symm.trans
    (LinearMap.surjective_iff_ne_zero (f := (fderiv ℝ F p).toLinearMap)).symm

/-- The regular locus `reg(D) ⊂ D` of `F` on a planar domain `D` (`\label{def-or}`). -/
def regularLocus (F : Euc2 → ℝ) (D : Set Euc2) : Set Euc2 :=
  {p ∈ D | IsRegularPlanarPoint F p}

theorem regularLocus_def (F : Euc2 → ℝ) (D : Set Euc2) :
    regularLocus F D = {p ∈ D | IsRegularPlanarPoint F p} :=
  rfl

@[simp]
theorem mem_regularLocus_iff (F : Euc2 → ℝ) (D : Set Euc2) (p : Euc2) :
    p ∈ regularLocus F D ↔ p ∈ D ∧ IsRegularPlanarPoint F p :=
  Iff.rfl

/-- The ambient open regular locus `{p ∈ ℝ² | dF(p) ≠ (0, 0)}`. -/
def ambientRegularLocus (F : Euc2 → ℝ) : Set Euc2 :=
  {p : Euc2 | IsRegularPlanarPoint F p}

theorem ambientRegularLocus_def (F : Euc2 → ℝ) :
    ambientRegularLocus F = {p : Euc2 | IsRegularPlanarPoint F p} :=
  rfl

@[simp]
theorem mem_ambientRegularLocus_iff (F : Euc2 → ℝ) (p : Euc2) :
    p ∈ ambientRegularLocus F ↔ IsRegularPlanarPoint F p :=
  Iff.rfl

theorem isOpen_ambientRegularLocus {F : Euc2 → ℝ} (hF : ContDiff ℝ ⊤ F) :
    IsOpen (ambientRegularLocus F) := by
  have hx : IsOpen {p : Euc2 | partialX F p ≠ 0} :=
    isOpen_ne.preimage (contDiff_partialX hF).continuous
  have hy : IsOpen {p : Euc2 | partialY F p ≠ 0} :=
    isOpen_ne.preimage (contDiff_partialY hF).continuous
  exact hx.union hy

/-- The ambient regular locus as an open submanifold `TopologicalSpace.Opens Euc2`. -/
noncomputable def ambientRegularOpen (F : Euc2 → ℝ) (hF : ContDiff ℝ ⊤ F) :
    TopologicalSpace.Opens Euc2 :=
  ⟨ambientRegularLocus F, isOpen_ambientRegularLocus hF⟩

@[simp]
theorem mem_ambientRegularOpen_iff (F : Euc2 → ℝ) (hF : ContDiff ℝ ⊤ F) (p : Euc2) :
    p ∈ ambientRegularOpen F hF ↔ IsRegularPlanarPoint F p :=
  Iff.rfl

/-- The interior regular locus `interior D ∩ reg(D)` as an open submanifold of `Euc2`. -/
noncomputable def interiorRegularOpen (F : Euc2 → ℝ) (hF : ContDiff ℝ ⊤ F) (D : Set Euc2) :
    TopologicalSpace.Opens Euc2 :=
  ⟨interior D ∩ ambientRegularLocus F, isOpen_interior.inter (isOpen_ambientRegularLocus hF)⟩

@[simp]
theorem mem_interiorRegularOpen_iff (F : Euc2 → ℝ) (hF : ContDiff ℝ ⊤ F) (D : Set Euc2)
    (p : Euc2) :
    p ∈ interiorRegularOpen F hF D ↔ p ∈ interior D ∧ IsRegularPlanarPoint F p :=
  Iff.rfl

/-! ### Directional Vector Field `Z(θ) = -sin θ ∂_x + cos θ ∂_y` on `D × S¹` -/

/-- Tangent direction `(-sin θ, cos θ)` in `ℝ²` corresponding to `u = (cos θ, sin θ) ∈ S¹`. -/
noncomputable def orientationTangent (u : Circle) : Euc2 :=
  euclideanVec (-(u : ℂ).im) (u : ℂ).re

theorem orientationTangent_def (u : Circle) :
    orientationTangent u = euclideanVec (-(u : ℂ).im) (u : ℂ).re :=
  rfl

@[simp]
theorem coordX_orientationTangent (u : Circle) :
    coordX (orientationTangent u) = -(u : ℂ).im := by
  simp [orientationTangent]

@[simp]
theorem coordY_orientationTangent (u : Circle) :
    coordY (orientationTangent u) = (u : ℂ).re := by
  simp [orientationTangent]

@[simp]
theorem orientationTangent_circleExp (θ : ℝ) :
    orientationTangent (Circle.exp θ) = euclideanVec (-Real.sin θ) (Real.cos θ) := by
  ext i
  fin_cases i <;>
    simp [orientationTangent, Circle.coe_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Action `Z(u) F(p)` of the directional vector field `Z(θ) = -sin θ ∂_x + cos θ ∂_y` on `F` at
`(p, u) ∈ ℝ² × S¹`. -/
noncomputable def directionalField (F : Euc2 → ℝ) (p : Euc2) (u : Circle) : ℝ :=
  fderiv ℝ F p (orientationTangent u)

theorem directionalField_def (F : Euc2 → ℝ) (p : Euc2) (u : Circle) :
    directionalField F p u = fderiv ℝ F p (orientationTangent u) :=
  rfl

/-- Coordinate expansion `Z(u) F(p) = -u.im · ∂_x F(p) + u.re · ∂_y F(p)`. -/
theorem directionalField_eq (F : Euc2 → ℝ) (p : Euc2) (u : Circle) :
    directionalField F p u = -(u : ℂ).im * partialX F p + (u : ℂ).re * partialY F p := by
  unfold directionalField
  rw [fderiv_apply_eq_partial, coordX_orientationTangent, coordY_orientationTangent]

/-- Angle evaluation `Z(θ) F(p) = -sin θ ∂_x F(p) + cos θ ∂_y F(p)` for `u = Circle.exp θ`. -/
theorem directionalField_circleExp (F : Euc2 → ℝ) (p : Euc2) (θ : ℝ) :
    directionalField F p (Circle.exp θ) =
      -Real.sin θ * partialX F p + Real.cos θ * partialY F p := by
  rw [directionalField_eq, Circle.coe_exp, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [-Complex.ofReal_cos, -Complex.ofReal_sin]

/-- The horizontal tangent vector field `Z(p, u) = (orientationTangent u, 0)` on the product
manifold `Euc2 × Circle`. -/
noncomputable def cortexVectorField (q : Euc2 × Circle) :
    TangentSpace (𝓘(ℝ, Euc2).prod (𝓡 1)) q :=
  (orientationTangent q.2, 0)

theorem cortexVectorField_def (q : Euc2 × Circle) :
    cortexVectorField q = (orientationTangent q.2, 0) :=
  rfl

private lemma contMDiff_circle_re :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ⊤ (fun u : Circle ↦ (u : ℂ).re) :=
  Complex.reCLM.contDiff.contMDiff.comp contMDiff_coe_sphere

private lemma contMDiff_circle_im :
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ⊤ (fun u : Circle ↦ (u : ℂ).im) :=
  Complex.imCLM.contDiff.contMDiff.comp contMDiff_coe_sphere

/-- Smoothness (`C^∞`) of `directionalField F` on `Euc2 × Circle` when `F` is `C^∞`. -/
theorem contMDiff_directionalField {F : Euc2 → ℝ} (hF : ContDiff ℝ ⊤ F) :
    ContMDiff (𝓘(ℝ, Euc2).prod (𝓡 1)) 𝓘(ℝ, ℝ) ⊤
      (fun q : Euc2 × Circle ↦ directionalField F q.1 q.2) := by
  have heq : (fun q : Euc2 × Circle ↦ directionalField F q.1 q.2) =
      fun q : Euc2 × Circle ↦
        -(q.2 : ℂ).im * partialX F q.1 + (q.2 : ℂ).re * partialY F q.1 := by
    ext q
    exact directionalField_eq F q.1 q.2
  rw [heq]
  have him : ContMDiff (𝓘(ℝ, Euc2).prod (𝓡 1)) 𝓘(ℝ, ℝ) ⊤ (fun q : Euc2 × Circle ↦ -(q.2 : ℂ).im) :=
    (contMDiff_circle_im.comp contMDiff_snd).neg
  have hre : ContMDiff (𝓘(ℝ, Euc2).prod (𝓡 1)) 𝓘(ℝ, ℝ) ⊤ (fun q : Euc2 × Circle ↦ (q.2 : ℂ).re) :=
    contMDiff_circle_re.comp contMDiff_snd
  have hpx : ContMDiff (𝓘(ℝ, Euc2).prod (𝓡 1)) 𝓘(ℝ, ℝ) ⊤ (fun q : Euc2 × Circle ↦ partialX F q.1) :=
    (contDiff_partialX hF).contMDiff.comp contMDiff_fst
  have hpy : ContMDiff (𝓘(ℝ, Euc2).prod (𝓡 1)) 𝓘(ℝ, ℝ) ⊤ (fun q : Euc2 × Circle ↦ partialY F q.1) :=
    (contDiff_partialY hF).contMDiff.comp contMDiff_fst
  exact (him.mul hpx).add (hre.mul hpy)

/-- Differentiating `q ↦ F q.1` on `Euc2 × Circle` along `cortexVectorField q` yields
`directionalField F q.1 q.2`. -/
theorem mfderiv_fst_cortexVectorField {F : Euc2 → ℝ} (hF : ContDiff ℝ ⊤ F) (q : Euc2 × Circle) :
    mfderiv (𝓘(ℝ, Euc2).prod (𝓡 1)) 𝓘(ℝ, ℝ) (fun z : Euc2 × Circle ↦ F z.1) q
      (cortexVectorField q) = directionalField F q.1 q.2 := by
  have hFd : DifferentiableAt ℝ F q.1 := hF.differentiable (by simp) q.1
  change mfderiv (𝓘(ℝ, Euc2).prod (𝓡 1)) 𝓘(ℝ, ℝ) (F ∘ Prod.fst) q (cortexVectorField q) = _
  rw [mfderiv_comp_apply q hFd.mdifferentiableAt
    (mdifferentiableAt_fst (I := 𝓘(ℝ, Euc2)) (I' := 𝓡 1)) (cortexVectorField q)]
  rw [mfderiv_fst (I := 𝓘(ℝ, Euc2)) (I' := 𝓡 1), mfderiv_eq_fderiv]
  rfl

/-! ### Proposition 4.2(1): Unique Maximizer on `S¹` -/

/-- Euclidean gradient norm `‖∇F(p)‖ = √((∂_x F(p))² + (∂_y F(p))²)`. -/
noncomputable def gradNorm (F : Euc2 → ℝ) (p : Euc2) : ℝ :=
  Real.sqrt (partialX F p ^ 2 + partialY F p ^ 2)

theorem gradNorm_def (F : Euc2 → ℝ) (p : Euc2) :
    gradNorm F p = Real.sqrt (partialX F p ^ 2 + partialY F p ^ 2) :=
  rfl

theorem gradNorm_nonneg (F : Euc2 → ℝ) (p : Euc2) : 0 ≤ gradNorm F p :=
  Real.sqrt_nonneg _

theorem gradNorm_sq (F : Euc2 → ℝ) (p : Euc2) :
    gradNorm F p ^ 2 = partialX F p ^ 2 + partialY F p ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem gradNorm_pos_iff (F : Euc2 → ℝ) (p : Euc2) :
    0 < gradNorm F p ↔ IsRegularPlanarPoint F p := by
  unfold gradNorm IsRegularPlanarPoint
  rw [Real.sqrt_pos]
  constructor
  · intro hpos
    by_contra hnot
    rw [not_or, not_ne_iff, not_ne_iff] at hnot
    rw [hnot.1, hnot.2] at hpos
    norm_num at hpos
  · rintro (hx | hy)
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)

private lemma circle_re_sq_add_im_sq (u : Circle) :
    (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
  have h := u.normSq_coe
  rw [Complex.normSq_apply] at h
  linarith [sq (u : ℂ).re, sq (u : ℂ).im]

/-- Complex unit-circle candidate `(∂_y F(p) - i ∂_x F(p)) / ‖∇F(p)‖`. -/
noncomputable def gradRotComplex (F : Euc2 → ℝ) (p : Euc2) : ℂ :=
  ((partialY F p : ℂ) - (partialX F p : ℂ) * Complex.I) / (gradNorm F p : ℂ)

theorem gradRotComplex_def (F : Euc2 → ℝ) (p : Euc2) :
    gradRotComplex F p =
      ((partialY F p : ℂ) - (partialX F p : ℂ) * Complex.I) / (gradNorm F p : ℂ) :=
  rfl

private lemma gradRotComplex_eq_add_mul_I (F : Euc2 → ℝ) (p : Euc2) :
    gradRotComplex F p =
      ((partialY F p / gradNorm F p : ℝ) : ℂ) +
        ((-partialX F p / gradNorm F p : ℝ) : ℂ) * Complex.I := by
  unfold gradRotComplex
  rw [sub_div, ← Complex.ofReal_div, mul_div_right_comm, ← Complex.ofReal_div]
  push_cast
  ring

@[simp]
theorem gradRotComplex_re (F : Euc2 → ℝ) (p : Euc2) :
    (gradRotComplex F p).re = partialY F p / gradNorm F p := by
  rw [gradRotComplex_eq_add_mul_I]
  simp

@[simp]
theorem gradRotComplex_im (F : Euc2 → ℝ) (p : Euc2) :
    (gradRotComplex F p).im = -partialX F p / gradNorm F p := by
  rw [gradRotComplex_eq_add_mul_I]
  simp

/-- At any regular point `p`, `gradRotComplex F p` lies on the unit circle `Metric.sphere 0 1`. -/
theorem gradRotComplex_mem_sphere {F : Euc2 → ℝ} {p : Euc2} (hreg : IsRegularPlanarPoint F p) :
    gradRotComplex F p ∈ Metric.sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm]
  have hr : 0 < gradNorm F p := (gradNorm_pos_iff F p).mpr hreg
  have hnsq : Complex.normSq (gradRotComplex F p) = 1 := by
    rw [Complex.normSq_apply, gradRotComplex_re, gradRotComplex_im]
    have hsq : gradNorm F p ^ 2 = partialX F p ^ 2 + partialY F p ^ 2 := gradNorm_sq F p
    field_simp [hr.ne']
    linarith
  rw [Complex.normSq_eq_norm_sq] at hnsq
  nlinarith [norm_nonneg (gradRotComplex F p)]

/-- The unique maximizing orientation `Θ(p) ∈ S¹` at a regular point `p` of `F`. -/
noncomputable def orientationAt (F : Euc2 → ℝ) (p : Euc2) (hreg : IsRegularPlanarPoint F p) :
    Circle :=
  ⟨gradRotComplex F p, gradRotComplex_mem_sphere hreg⟩

theorem orientationAt_def (F : Euc2 → ℝ) (p : Euc2) (hreg : IsRegularPlanarPoint F p) :
    orientationAt F p hreg = ⟨gradRotComplex F p, gradRotComplex_mem_sphere hreg⟩ :=
  rfl

@[simp]
theorem coe_orientationAt_re {F : Euc2 → ℝ} {p : Euc2} (hreg : IsRegularPlanarPoint F p) :
    ((orientationAt F p hreg : Circle) : ℂ).re = partialY F p / gradNorm F p :=
  gradRotComplex_re F p

@[simp]
theorem coe_orientationAt_im {F : Euc2 → ℝ} {p : Euc2} (hreg : IsRegularPlanarPoint F p) :
    ((orientationAt F p hreg : Circle) : ℂ).im = -partialX F p / gradNorm F p :=
  gradRotComplex_im F p

/-- Upper bound `Z(u) F(p) ≤ ‖∇F(p)‖` for every `u ∈ S¹`. -/
theorem directionalField_le_gradNorm (F : Euc2 → ℝ) (p : Euc2) (u : Circle) :
    directionalField F p u ≤ gradNorm F p := by
  rw [directionalField_eq]
  have hu := circle_re_sq_add_im_sq u
  have hsq : (-(u : ℂ).im * partialX F p + (u : ℂ).re * partialY F p) ^ 2 ≤
      partialX F p ^ 2 + partialY F p ^ 2 := by
    have hid :
        (-(u : ℂ).im * partialX F p + (u : ℂ).re * partialY F p) ^ 2 +
          ((u : ℂ).re * partialX F p + (u : ℂ).im * partialY F p) ^ 2 =
        ((u : ℂ).re ^ 2 + (u : ℂ).im ^ 2) * (partialX F p ^ 2 + partialY F p ^ 2) := by
      ring
    rw [hu, one_mul] at hid
    nlinarith [sq_nonneg ((u : ℂ).re * partialX F p + (u : ℂ).im * partialY F p)]
  calc -(u : ℂ).im * partialX F p + (u : ℂ).re * partialY F p
      ≤ |-(u : ℂ).im * partialX F p + (u : ℂ).re * partialY F p| := le_abs_self _
    _ = Real.sqrt ((-(u : ℂ).im * partialX F p + (u : ℂ).re * partialY F p) ^ 2) :=
        (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (partialX F p ^ 2 + partialY F p ^ 2) := Real.sqrt_le_sqrt hsq

/-- At `u = orientationAt F p hreg`, the directional field attains `‖∇F(p)‖`. -/
theorem directionalField_orientationAt {F : Euc2 → ℝ} {p : Euc2}
    (hreg : IsRegularPlanarPoint F p) :
    directionalField F p (orientationAt F p hreg) = gradNorm F p := by
  have hr : gradNorm F p ≠ 0 := (gradNorm_pos_iff F p).mpr hreg |>.ne'
  rw [directionalField_eq, coe_orientationAt_im, coe_orientationAt_re]
  have hsq : gradNorm F p ^ 2 = partialX F p ^ 2 + partialY F p ^ 2 := gradNorm_sq F p
  field_simp [hr]
  linarith

/-- Characterization of global maximizers of `u ↦ Z(u) F(p)` on `Circle` at a regular point `p`. -/
theorem isMaxOn_directionalField_iff {F : Euc2 → ℝ} {p : Euc2}
    (hreg : IsRegularPlanarPoint F p) (u : Circle) :
    IsMaxOn (directionalField F p) Set.univ u ↔ u = orientationAt F p hreg := by
  have hr_pos : 0 < gradNorm F p := (gradNorm_pos_iff F p).mpr hreg
  have hr : gradNorm F p ≠ 0 := hr_pos.ne'
  constructor
  · intro hmax
    have hge : gradNorm F p ≤ directionalField F p u := by
      have h : directionalField F p (orientationAt F p hreg) ≤ directionalField F p u :=
        hmax (Set.mem_univ _)
      rwa [directionalField_orientationAt hreg] at h
    have hle : directionalField F p u ≤ gradNorm F p := directionalField_le_gradNorm F p u
    have heq : directionalField F p u = gradNorm F p := le_antisymm hle hge
    rw [directionalField_eq] at heq
    have hu := circle_re_sq_add_im_sq u
    have hgrad_sq : gradNorm F p ^ 2 = partialX F p ^ 2 + partialY F p ^ 2 := gradNorm_sq F p
    have hdist_sq :
        ((u : ℂ).re - partialY F p / gradNorm F p) ^ 2 +
          ((u : ℂ).im + partialX F p / gradNorm F p) ^ 2 = 0 := by
      have hid :
          gradNorm F p ^ 2 *
              (((u : ℂ).re - partialY F p / gradNorm F p) ^ 2 +
                ((u : ℂ).im + partialX F p / gradNorm F p) ^ 2) =
            gradNorm F p ^ 2 * ((u : ℂ).re ^ 2 + (u : ℂ).im ^ 2) +
              (partialX F p ^ 2 + partialY F p ^ 2) -
              2 * gradNorm F p *
                (-(u : ℂ).im * partialX F p + (u : ℂ).re * partialY F p) := by
        field_simp [hr]
        ring
      rw [hu, mul_one, ← hgrad_sq, heq] at hid
      have hmul : gradNorm F p ^ 2 *
          (((u : ℂ).re - partialY F p / gradNorm F p) ^ 2 +
            ((u : ℂ).im + partialX F p / gradNorm F p) ^ 2) = 0 := by linarith
      exact (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero 2 hr)
    have hre_zero : (u : ℂ).re - partialY F p / gradNorm F p = 0 := by
      nlinarith [sq_nonneg ((u : ℂ).re - partialY F p / gradNorm F p),
        sq_nonneg ((u : ℂ).im + partialX F p / gradNorm F p)]
    have him_zero : (u : ℂ).im + partialX F p / gradNorm F p = 0 := by
      nlinarith [sq_nonneg ((u : ℂ).re - partialY F p / gradNorm F p),
        sq_nonneg ((u : ℂ).im + partialX F p / gradNorm F p)]
    apply Circle.ext
    apply Complex.ext
    · rw [coe_orientationAt_re hreg]
      linarith
    · rw [coe_orientationAt_im hreg, neg_div]
      linarith
  · rintro rfl v _
    rw [directionalField_orientationAt hreg]
    exact directionalField_le_gradNorm F p v

/-- Proposition 4.2(1) (`\label{border-prop}`): At any regular point `p` of `F`, there exists a
unique `u ∈ S¹` maximizing `ζ_p(u) = Z(u) F(p)`. -/
theorem existsUnique_max_directionalField {F : Euc2 → ℝ} {p : Euc2}
    (hreg : IsRegularPlanarPoint F p) :
    ∃! u : Circle, IsMaxOn (directionalField F p) Set.univ u := by
  refine ⟨orientationAt F p hreg, (isMaxOn_directionalField_iff hreg _).mpr rfl, ?_⟩
  intro u hu
  exact (isMaxOn_directionalField_iff hreg u).mp hu

/-! ### Proposition 4.2(2): Orientation Map `Θ : reg(D) → S¹` and Smoothness -/

/-- The orientation map `Θ : reg(D) → S¹` (`\label{def-or}`), assigning to each regular point
`(x, y) ∈ reg(D)` the unique `u ∈ S¹` maximizing `Z(u) F(x, y)`. -/
noncomputable def orientationMap (F : Euc2 → ℝ) (D : Set Euc2) (p : regularLocus F D) : Circle :=
  orientationAt F p.1 p.2.2

theorem orientationMap_def (F : Euc2 → ℝ) (D : Set Euc2) (p : regularLocus F D) :
    orientationMap F D p = orientationAt F p.1 p.2.2 :=
  rfl

/-- `orientationMap F D p` maximizes `u ↦ Z(u) F(p)` over `S¹`. -/
theorem orientationMap_spec {F : Euc2 → ℝ} {D : Set Euc2} (p : regularLocus F D) :
    IsMaxOn (directionalField F p.1) Set.univ (orientationMap F D p) :=
  (isMaxOn_directionalField_iff p.2.2 _).mpr rfl

/-- Any maximizer of `u ↦ Z(u) F(p)` on `S¹` equals `orientationMap F D p`. -/
theorem orientationMap_eq_of_isMaxOn {F : Euc2 → ℝ} {D : Set Euc2} (p : regularLocus F D)
    {u : Circle} (hu : IsMaxOn (directionalField F p.1) Set.univ u) :
    orientationMap F D p = u :=
  ((isMaxOn_directionalField_iff p.2.2 u).mp hu).symm

/-- The orientation map defined on the ambient open regular locus `ambientRegularOpen F hF`. -/
noncomputable def ambientOrientation (F : Euc2 → ℝ) (hF : ContDiff ℝ ⊤ F)
    (p : ambientRegularOpen F hF) : Circle :=
  orientationAt F p.1 p.2

theorem ambientOrientation_def (F : Euc2 → ℝ) (hF : ContDiff ℝ ⊤ F)
    (p : ambientRegularOpen F hF) :
    ambientOrientation F hF p = orientationAt F p.1 p.2 :=
  rfl

/-- Smoothness (`C^∞`) of `gradRotComplex F` on `ambientRegularLocus F` when `F` is `C^∞`. -/
theorem contDiffOn_gradRotComplex {F : Euc2 → ℝ} (hF : ContDiff ℝ ⊤ F) :
    ContDiffOn ℝ ⊤ (gradRotComplex F) (ambientRegularLocus F) := by
  have hpx : ContDiff ℝ ⊤ (fun p : Euc2 ↦ (partialX F p : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_partialX hF)
  have hpy : ContDiff ℝ ⊤ (fun p : Euc2 ↦ (partialY F p : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_partialY hF)
  have hnum : ContDiff ℝ ⊤ (fun p : Euc2 ↦ (partialY F p : ℂ) - (partialX F p : ℂ) * Complex.I) :=
    hpy.sub (hpx.mul contDiff_const)
  have hsq : ContDiff ℝ ⊤ (fun p : Euc2 ↦ partialX F p ^ 2 + partialY F p ^ 2) :=
    ((contDiff_partialX hF).pow 2).add ((contDiff_partialY hF).pow 2)
  have hnorm_on : ContDiffOn ℝ ⊤ (gradNorm F) (ambientRegularLocus F) := by
    refine hsq.contDiffOn.sqrt fun p hp ↦ ?_
    exact ((gradNorm_pos_iff F p).mpr hp |> Real.sqrt_pos.mp).ne'
  have hden_on : ContDiffOn ℝ ⊤ (fun p : Euc2 ↦ (gradNorm F p : ℂ)) (ambientRegularLocus F) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn hnorm_on
  have hdiv : (fun p : Euc2 ↦ ((partialY F p : ℂ) - (partialX F p : ℂ) * Complex.I) /
      (gradNorm F p : ℂ)) =
      (fun p : Euc2 ↦ ((partialY F p : ℂ) - (partialX F p : ℂ) * Complex.I) *
        (gradNorm F p : ℂ)⁻¹) :=
    funext fun p ↦ div_eq_mul_inv _ _
  change ContDiffOn ℝ ⊤
    (fun p : Euc2 ↦ ((partialY F p : ℂ) - (partialX F p : ℂ) * Complex.I) /
      (gradNorm F p : ℂ)) (ambientRegularLocus F)
  rw [hdiv]
  exact hnum.contDiffOn.mul (hden_on.inv fun p hp ↦
    Complex.ofReal_ne_zero.mpr ((gradNorm_pos_iff F p).mpr hp).ne')

/-- Proposition 4.2(2) (`\label{border-prop}`): On the open regular manifold
`ambientRegularOpen F hF`, the orientation map `Θ` is `C^∞` smooth (`ContMDiff`). -/
theorem contMDiff_ambientOrientation {F : Euc2 → ℝ} (hF : ContDiff ℝ ⊤ F) :
    ContMDiff 𝓘(ℝ, Euc2) (𝓡 1) ⊤ (ambientOrientation F hF) := by
  have hval : ContMDiff 𝓘(ℝ, Euc2) 𝓘(ℝ, ℂ) ⊤
      (fun p : ambientRegularOpen F hF ↦ gradRotComplex F p.1) :=
    (contDiffOn_gradRotComplex hF).contMDiffOn.comp_contMDiff
      (Manifold.IsSmoothEmbedding.of_opens (ambientRegularOpen F hF)).contMDiff fun p ↦ p.2
  exact hval.codRestrict_sphere (fun p ↦ gradRotComplex_mem_sphere p.2)

/-- Proposition 4.2(2) on `interiorRegularOpen F hF D`: `Θ` is `C^∞` smooth on the open regular
interior of any domain `D`. -/
theorem contMDiff_orientationMap_interior {F : Euc2 → ℝ} (hF : ContDiff ℝ ⊤ F) (D : Set Euc2) :
    ContMDiff 𝓘(ℝ, Euc2) (𝓡 1) ⊤
      (fun p : interiorRegularOpen F hF D ↦
        orientationMap F D ⟨p.1, interior_subset p.2.1, p.2.2⟩) := by
  have hle : interiorRegularOpen F hF D ≤ ambientRegularOpen F hF := fun _ hp ↦ hp.2
  exact (contMDiff_ambientOrientation hF).comp (contMDiff_inclusion hle)

/-- Proposition 4.2(2) on `regularLocus F D`: `Θ : reg(D) → S¹` is continuous. -/
theorem continuous_orientationMap {F : Euc2 → ℝ} (hF : ContDiff ℝ ⊤ F) (D : Set Euc2) :
    Continuous (orientationMap F D) := by
  let incl : regularLocus F D → ambientRegularOpen F hF := fun p ↦ ⟨p.1, p.2.2⟩
  have hincl : Continuous incl := continuous_subtype_val.subtype_mk _
  exact (contMDiff_ambientOrientation hF).continuous.comp hincl

/-! ### Proposition 4.2(3): Submanifold Structure via Regular Level Sets & Smooth Graphs -/

/-- Angular derivative `∂_θ (Z(θ) F(p)) = -cos θ ∂_x F(p) - sin θ ∂_y F(p)` written on
`Euc2 × Circle`. -/
noncomputable def angularDerivField (F : Euc2 → ℝ) (q : Euc2 × Circle) : ℝ :=
  -(q.2 : ℂ).re * partialX F q.1 - (q.2 : ℂ).im * partialY F q.1

theorem angularDerivField_def (F : Euc2 → ℝ) (q : Euc2 × Circle) :
    angularDerivField F q = -(q.2 : ℂ).re * partialX F q.1 - (q.2 : ℂ).im * partialY F q.1 :=
  rfl

/-- Smoothness (`C^∞`) of `angularDerivField F` on `Euc2 × Circle`. -/
theorem contMDiff_angularDerivField {F : Euc2 → ℝ} (hF : ContDiff ℝ ⊤ F) :
    ContMDiff (𝓘(ℝ, Euc2).prod (𝓡 1)) 𝓘(ℝ, ℝ) ⊤ (angularDerivField F) := by
  unfold angularDerivField
  have hre : ContMDiff (𝓘(ℝ, Euc2).prod (𝓡 1)) 𝓘(ℝ, ℝ) ⊤ (fun q : Euc2 × Circle ↦ -(q.2 : ℂ).re) :=
    (contMDiff_circle_re.comp contMDiff_snd).neg
  have him : ContMDiff (𝓘(ℝ, Euc2).prod (𝓡 1)) 𝓘(ℝ, ℝ) ⊤ (fun q : Euc2 × Circle ↦ (q.2 : ℂ).im) :=
    contMDiff_circle_im.comp contMDiff_snd
  have hpx : ContMDiff (𝓘(ℝ, Euc2).prod (𝓡 1)) 𝓘(ℝ, ℝ) ⊤ (fun q : Euc2 × Circle ↦ partialX F q.1) :=
    (contDiff_partialX hF).contMDiff.comp contMDiff_fst
  have hpy : ContMDiff (𝓘(ℝ, Euc2).prod (𝓡 1)) 𝓘(ℝ, ℝ) ⊤ (fun q : Euc2 × Circle ↦ partialY F q.1) :=
    (contDiff_partialY hF).contMDiff.comp contMDiff_fst
  exact (hre.mul hpx).sub (him.mul hpy)

private lemma angularDerivField_rotate (F : Euc2 → ℝ) (p : Euc2) (u : Circle) (t : ℝ) :
    angularDerivField F (p, Circle.exp t * u) =
      Real.cos t * angularDerivField F (p, u) -
        Real.sin t * (-(u : ℂ).im * partialX F p + (u : ℂ).re * partialY F p) := by
  unfold angularDerivField
  have hmul : ((Circle.exp t * u : Circle) : ℂ) =
      ((Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I) * (u : ℂ) := by
    rw [Circle.coe_mul, Circle.coe_exp, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hre : ((Circle.exp t * u : Circle) : ℂ).re =
      Real.cos t * (u : ℂ).re - Real.sin t * (u : ℂ).im := by
    rw [hmul, Complex.mul_re]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
  have him : ((Circle.exp t * u : Circle) : ℂ).im =
      Real.sin t * (u : ℂ).re + Real.cos t * (u : ℂ).im := by
    rw [hmul, Complex.mul_im]
    simp [-Complex.ofReal_cos, -Complex.ofReal_sin]
    ring
  rw [hre, him]
  ring

/-- The open subset `W = {(p, u) ∈ ℝ² × S¹ | Z(u) F(p) > 0}` separating the maximizing branch
`u = Θ(p)` from the antipodal minimizing branch `u = -Θ(p)`. -/
noncomputable def posDirectionalOpen (F : Euc2 → ℝ) (hF : ContDiff ℝ ⊤ F) :
    TopologicalSpace.Opens (Euc2 × Circle) :=
  ⟨{q : Euc2 × Circle | 0 < directionalField F q.1 q.2},
    isOpen_lt continuous_const (contMDiff_directionalField hF).continuous⟩

theorem posDirectionalOpen_def (F : Euc2 → ℝ) (hF : ContDiff ℝ ⊤ F) :
    (posDirectionalOpen F hF : Set (Euc2 × Circle)) =
      {q : Euc2 × Circle | 0 < directionalField F q.1 q.2} :=
  rfl

@[simp]
theorem mem_posDirectionalOpen_iff (F : Euc2 → ℝ) (hF : ContDiff ℝ ⊤ F) (q : Euc2 × Circle) :
    q ∈ posDirectionalOpen F hF ↔ 0 < directionalField F q.1 q.2 :=
  Iff.rfl

/-- Restriction of `∂_θ (Z(θ) F)` to `posDirectionalOpen F hF`. -/
noncomputable def angularDerivLevelFn (F : Euc2 → ℝ) (hF : ContDiff ℝ ⊤ F)
    (q : posDirectionalOpen F hF) : ℝ :=
  angularDerivField F q.1

theorem angularDerivLevelFn_def (F : Euc2 → ℝ) (hF : ContDiff ℝ ⊤ F)
    (q : posDirectionalOpen F hF) :
    angularDerivLevelFn F hF q = angularDerivField F q.1 :=
  rfl

@[simp]
theorem angularDerivLevelFn_apply (F : Euc2 → ℝ) (hF : ContDiff ℝ ⊤ F)
    (q : posDirectionalOpen F hF) :
    angularDerivLevelFn F hF q = angularDerivField F q.1 :=
  rfl

theorem contMDiff_angularDerivLevelFn {F : Euc2 → ℝ} (hF : ContDiff ℝ ⊤ F) :
    ContMDiff (𝓘(ℝ, Euc2).prod (𝓡 1)) 𝓘(ℝ, ℝ) ⊤ (angularDerivLevelFn F hF) :=
  (contMDiff_angularDerivField hF).comp
    (Manifold.IsSmoothEmbedding.of_opens (posDirectionalOpen F hF)).contMDiff

/-- Implicit-function / regular-value nondegeneracy: `0 : ℝ` is a regular value of
`angularDerivLevelFn F hF` on `posDirectionalOpen F hF` (since `∂²_θ (Z(θ) F) = -Z(θ) F < 0`). -/
theorem isRegularValue_angularDerivLevelFn {F : Euc2 → ℝ} (hF : ContDiff ℝ ⊤ F) :
    TauCeti.IsRegularValue (𝓘(ℝ, Euc2).prod (𝓡 1)) 𝓘(ℝ, ℝ) (angularDerivLevelFn F hF) 0 := by
  classical
  rw [TauCeti.isRegularValue_iff]
  intro q _
  let W := posDirectionalOpen F hF
  let φ : ℝ → Euc2 × Circle := fun t ↦ (q.1.1, Circle.exp t * q.1.2)
  have hφ : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc2).prod (𝓡 1)) ⊤ φ :=
    contMDiff_const.prodMk (contMDiff_circleExp.mul contMDiff_const)
  have hφ0 : φ 0 = q.1 := by simp [φ]
  have hev : ∀ᶠ t : ℝ in 𝓝 0, φ t ∈ W := by
    apply (W.isOpen.preimage hφ.continuous).mem_nhds
    simp [hφ0]
  let γ : ℝ → W := fun t ↦ if ht : φ t ∈ W then ⟨φ t, ht⟩ else q
  have hγ0 : γ 0 = q := by
    exact Subtype.ext (by simp [γ, hφ0])
  have hval_ev : (Subtype.val ∘ γ : ℝ → Euc2 × Circle) =ᶠ[𝓝 0] φ := by
    filter_upwards [hev] with t ht
    simp [γ, ht]
  have hγ_mdiff : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc2).prod (𝓡 1)) γ 0 := by
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc2).prod (𝓡 1)) ∞ (Subtype.val ∘ γ) 0 :=
      ((hφ.contMDiffAt).congr_of_eventuallyEq hval_ev).of_le le_top
    exact ((ContMDiffAt.subtypeVal_comp_iff W γ 0).mp h1).mdifferentiableAt (by decide)
  have hg_mdiff : MDifferentiableAt (𝓘(ℝ, Euc2).prod (𝓡 1)) 𝓘(ℝ, ℝ)
      (angularDerivLevelFn F hF) q :=
    (contMDiff_angularDerivLevelFn hF q).mdifferentiableAt (by decide)
  let c₀ : ℝ := angularDerivField F q.1
  let ζ₀ : ℝ := -(q.1.2 : ℂ).im * partialX F q.1.1 + (q.1.2 : ℂ).re * partialY F q.1.1
  have hζ₀_pos : 0 < ζ₀ := by
    have hdir := q.2
    change 0 < directionalField F q.1.1 q.1.2 at hdir
    rwa [directionalField_eq] at hdir
  have hcomp_ev : (angularDerivLevelFn F hF ∘ γ) =ᶠ[𝓝 0]
      (fun t : ℝ ↦ Real.cos t * c₀ - Real.sin t * ζ₀) := by
    filter_upwards [hev] with t ht
    simp only [Function.comp_apply, angularDerivLevelFn, γ, dite_eq_left ht, φ]
    exact angularDerivField_rotate F q.1.1 q.1.2 t
  have hderiv : HasDerivAt (fun t : ℝ ↦ Real.cos t * c₀ - Real.sin t * ζ₀) (-ζ₀) 0 := by
    have hc := (Real.hasDerivAt_cos 0).mul_const c₀
    have hs := (Real.hasDerivAt_sin 0).mul_const ζ₀
    convert hc.sub hs using 1
    simp
  have hderiv_comp : HasDerivAt (angularDerivLevelFn F hF ∘ γ) (-ζ₀) 0 :=
    hderiv.congr_of_eventuallyEq hcomp_ev
  have hreg_comp : TauCeti.IsRegularPoint 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (angularDerivLevelFn F hF ∘ γ) 0 := by
    rw [TauCeti.isRegularPoint_iff_surjective_fderiv, hderiv_comp.hasFDerivAt.fderiv]
    intro y
    refine ⟨-(y / ζ₀), ?_⟩
    change -(y / ζ₀) * (-ζ₀) = y
    rw [neg_mul_neg]
    exact div_mul_cancel₀ y hζ₀_pos.ne'
  rw [TauCeti.isRegularPoint_iff] at hreg_comp ⊢
  rw [mfderiv_comp_of_eq hg_mdiff hγ_mdiff hγ0, ContinuousLinearMap.coe_comp] at hreg_comp
  have hsurj := Function.Surjective.of_comp hreg_comp
  rwa [hγ0] at hsurj

/-- Proposition 4.2(3) (regular level set): The zero locus
`{q : posDirectionalOpen F hF // angularDerivLevelFn F hF q = 0}` is a `C^∞` manifold modelled on
`Fin 2 → ℝ`. -/
theorem isManifold_angularDerivLevelFiber {F : Euc2 → ℝ} (hF : ContDiff ℝ ⊤ F) :
    let := TauCeti.regularFiberChartedSpace (le_top : (1 : ℕ∞ω) ≤ ⊤)
      (contMDiff_angularDerivLevelFn hF)
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ)))
      (isRegularValue_angularDerivLevelFn hF)
    IsManifold 𝓘(ℝ, Fin (Module.finrank ℝ (Euc2 × EuclideanSpace ℝ (Fin 1)) -
      Module.finrank ℝ ℝ) → ℝ) ⊤
      {q : posDirectionalOpen F hF // angularDerivLevelFn F hF q = 0} :=
  TauCeti.isManifold_regularFiber le_top (contMDiff_angularDerivLevelFn hF)
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ)))
    (isRegularValue_angularDerivLevelFn hF)

/-- Proposition 4.2(3) (regular submanifold embedding): The regular zero locus embeds smoothly
into `posDirectionalOpen F hF` (and hence into `Euc2 × Circle`). -/
theorem isSmoothEmbedding_angularDerivLevelFiber {F : Euc2 → ℝ} (hF : ContDiff ℝ ⊤ F) :
    let := TauCeti.regularFiberChartedSpace (le_top : (1 : ℕ∞ω) ≤ ⊤)
      (contMDiff_angularDerivLevelFn hF)
      (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ)))
      (isRegularValue_angularDerivLevelFn hF)
    Manifold.IsSmoothEmbedding
      𝓘(ℝ, Fin (Module.finrank ℝ (Euc2 × EuclideanSpace ℝ (Fin 1)) -
        Module.finrank ℝ ℝ) → ℝ)
      (𝓘(ℝ, Euc2).prod (𝓡 1)) ⊤
      (fun x : {q : posDirectionalOpen F hF // angularDerivLevelFn F hF q = 0} ↦ x.1.1) := by
  let := TauCeti.regularFiberChartedSpace (le_top : (1 : ℕ∞ω) ≤ ⊤)
    (contMDiff_angularDerivLevelFn hF)
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ)))
    (isRegularValue_angularDerivLevelFn hF)
  have h1 := TauCeti.isSmoothEmbedding_coe_regularFiber le_top (contMDiff_angularDerivLevelFn hF)
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ)))
    (isRegularValue_angularDerivLevelFn hF)
  exact TauCeti.isSmoothEmbedding_subtypeVal_comp_iff.mpr h1

/-- Exact set-theoretic identification between the regular level set
`{q ∈ posDirectionalOpen F hF | angularDerivLevelFn F hF q = 0}` and the graph of `Θ` over
regular points. -/
theorem mem_angularDerivLevel_iff_orientationAt (F : Euc2 → ℝ) (p : Euc2) (u : Circle) :
    (0 < directionalField F p u ∧ angularDerivField F (p, u) = 0) ↔
      ∃ hreg : IsRegularPlanarPoint F p, u = orientationAt F p hreg := by
  constructor
  · rintro ⟨hpos, hang⟩
    have hreg : IsRegularPlanarPoint F p := by
      by_contra hnot
      rw [IsRegularPlanarPoint, not_or, not_ne_iff, not_ne_iff] at hnot
      rw [directionalField_eq, hnot.1, hnot.2] at hpos
      simp at hpos
    refine ⟨hreg, ?_⟩
    have hu := circle_re_sq_add_im_sq u
    have hgrad_sq : gradNorm F p ^ 2 = partialX F p ^ 2 + partialY F p ^ 2 := gradNorm_sq F p
    have hdir : -(u : ℂ).im * partialX F p + (u : ℂ).re * partialY F p = directionalField F p u :=
      (directionalField_eq F p u).symm
    have hang' : (u : ℂ).re * partialX F p + (u : ℂ).im * partialY F p = 0 := by
      unfold angularDerivField at hang
      linarith
    have hid :
        (-(u : ℂ).im * partialX F p + (u : ℂ).re * partialY F p) ^ 2 +
          ((u : ℂ).re * partialX F p + (u : ℂ).im * partialY F p) ^ 2 =
        ((u : ℂ).re ^ 2 + (u : ℂ).im ^ 2) * (partialX F p ^ 2 + partialY F p ^ 2) := by
      ring
    rw [hu, one_mul, hdir, hang', zero_pow two_ne_zero, add_zero, ← hgrad_sq] at hid
    have hdir_eq : directionalField F p u = gradNorm F p := by
      nlinarith [gradNorm_nonneg F p]
    exact (isMaxOn_directionalField_iff hreg u).mp (fun v _ ↦ by
      rw [hdir_eq]; exact directionalField_le_gradNorm F p v)
  · rintro ⟨hreg, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [directionalField_orientationAt hreg]
      exact (gradNorm_pos_iff F p).mpr hreg
    · unfold angularDerivField
      rw [coe_orientationAt_re hreg, coe_orientationAt_im hreg]
      ring

/-- Proposition 4.2(3) (smooth graph embedding): On `ambientRegularOpen F hF`, the graph
`p ↦ (p, Θ(p))` is a `C^∞` smooth embedding into `ambientRegularOpen F hF × Circle`. -/
theorem isSmoothEmbedding_ambientOrientation_graph {F : Euc2 → ℝ} (hF : ContDiff ℝ ⊤ F) :
    Manifold.IsSmoothEmbedding 𝓘(ℝ, Euc2) (𝓘(ℝ, Euc2).prod (𝓡 1)) ⊤
      (fun p : ambientRegularOpen F hF ↦ (p, ambientOrientation F hF p)) :=
  (contMDiff_ambientOrientation hF).isSmoothEmbedding_graph

/-- Proposition 4.2(3) (local flatness): The graph `p ↦ (p, Θ(p))` on `ambientRegularOpen F hF`
is a locally flat embedding of codimension `1`. -/
theorem isLocallyFlat_ambientOrientation_graph {F : Euc2 → ℝ} (hF : ContDiff ℝ ⊤ F) :
    TauCeti.IsLocallyFlat Euc2 (EuclideanSpace ℝ (Fin 1))
      (fun p : ambientRegularOpen F hF ↦ (p, ambientOrientation F hF p)) := by
  let h_emb := isSmoothEmbedding_ambientOrientation_graph hF
  rcases isEmpty_or_nonempty (ambientRegularOpen F hF) with h_empty | ⟨⟨x₀⟩⟩
  · exact TauCeti.isLocallyFlat_iff_isSliceEmbedding.mpr ⟨h_emb.isEmbedding, fun x ↦ isEmptyElim x⟩
  · let L := (h_emb.isImmersion.isImmersionOfComplement_complement x₀).equiv
    have : FiniteDimensional ℝ (Euc2 × h_emb.isImmersion.complement) :=
      L.symm.toLinearEquiv.finiteDimensional
    have : FiniteDimensional ℝ h_emb.isImmersion.complement :=
      Module.Finite.of_surjective (LinearMap.snd ℝ Euc2 _) Prod.snd_surjective
    have hfr : Module.finrank ℝ h_emb.isImmersion.complement =
        Module.finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by
      have hdim := L.toLinearEquiv.finrank_eq
      rw [Module.finrank_prod, Module.finrank_prod] at hdim
      omega
    exact (TauCeti.IsLocallyFlat.of_isSmoothEmbedding h_emb).transHomeomorph
      (ContinuousLinearEquiv.ofFinrankEq hfr).toHomeomorph (by simp)

/-- Proposition 4.2(3) (topological graph embedding on `reg(D)`): For any domain `D ⊂ ℝ²`,
`p ↦ (p, Θ(p))` is a topological embedding of `regularLocus F D` into `D × Circle`. -/
theorem isEmbedding_orientationMap_graph {F : Euc2 → ℝ} (hF : ContDiff ℝ ⊤ F) (D : Set Euc2) :
    Topology.IsEmbedding
      (fun p : regularLocus F D ↦ ((⟨p.1, p.2.1⟩ : D), orientationMap F D p)) := by
  have h1 : Topology.IsEmbedding
      (fun p : regularLocus F D ↦ (p, orientationMap F D p)) :=
    isEmbedding_graph (continuous_orientationMap hF D)
  have hsub : Topology.IsEmbedding (fun p : regularLocus F D ↦ (⟨p.1, p.2.1⟩ : D)) :=
    (Topology.IsEmbedding.of_comp_iff .subtypeVal).mp Topology.IsEmbedding.subtypeVal
  have h2 : Topology.IsEmbedding
      (fun q : regularLocus F D × Circle ↦ ((⟨q.1.1, q.1.2.1⟩ : D), q.2)) :=
    hsub.prodMap Topology.IsEmbedding.id
  exact h2.comp h1

/-! ### Figure 3 Example: Radial Bump Function and Level-Circle Tangents -/

/-- The radial bump image `F(x, y) = -1 / (1 + (0.04 x² + 0.04 y²)^100)` from Figure 3
(`\label{fig:direction_derivative}`). -/
noncomputable def radialBumpField (p : Euc2) : ℝ :=
  -(1 / (1 + ((1 / 25 : ℝ) * (coordX p ^ 2 + coordY p ^ 2)) ^ 100))

theorem radialBumpField_def (p : Euc2) :
    radialBumpField p =
      -(1 / (1 + ((1 / 25 : ℝ) * (coordX p ^ 2 + coordY p ^ 2)) ^ 100)) :=
  rfl

/-- Radial derivative scaling factor `8 (0.04(x² + y²))^99 / (1 + (0.04(x² + y²))^100)²`
associated with `radialBumpField`. -/
noncomputable def radialBumpFactor (p : Euc2) : ℝ :=
  8 * ((1 / 25 : ℝ) * (coordX p ^ 2 + coordY p ^ 2)) ^ 99 /
    (1 + ((1 / 25 : ℝ) * (coordX p ^ 2 + coordY p ^ 2)) ^ 100) ^ 2

theorem radialBumpFactor_def (p : Euc2) :
    radialBumpFactor p =
      8 * ((1 / 25 : ℝ) * (coordX p ^ 2 + coordY p ^ 2)) ^ 99 /
        (1 + ((1 / 25 : ℝ) * (coordX p ^ 2 + coordY p ^ 2)) ^ 100) ^ 2 :=
  rfl

private lemma radialBump_denom_ge_one (p : Euc2) :
    1 ≤ 1 + ((1 / 25 : ℝ) * (coordX p ^ 2 + coordY p ^ 2)) ^ 100 := by
  have hnonneg : 0 ≤ ((1 / 25 : ℝ) * (coordX p ^ 2 + coordY p ^ 2)) ^ 100 := by positivity
  linarith

/-- Smoothness (`C^∞`) of `radialBumpField` on `Euc2`. -/
theorem contDiff_radialBumpField : ContDiff ℝ ⊤ radialBumpField := by
  have hx : ContDiff ℝ ⊤ coordX := by
    simpa only [funext coordXCLM_apply] using coordXCLM.contDiff
  have hy : ContDiff ℝ ⊤ coordY := by
    simpa only [funext coordYCLM_apply] using coordYCLM.contDiff
  have hs : ContDiff ℝ ⊤ (fun p : Euc2 ↦ (1 / 25 : ℝ) * (coordX p ^ 2 + coordY p ^ 2)) :=
    contDiff_const.mul ((hx.pow 2).add (hy.pow 2))
  have hden :
      ContDiff ℝ ⊤ (fun p : Euc2 ↦ 1 + ((1 / 25 : ℝ) * (coordX p ^ 2 + coordY p ^ 2)) ^ 100) :=
    contDiff_const.add (hs.pow 100)
  exact (contDiff_const.div hden
    (fun p ↦ (zero_lt_one.trans_le (radialBump_denom_ge_one p)).ne')).neg

private lemma hasFDerivAt_radialBumpField (p : Euc2) :
    HasFDerivAt radialBumpField
      ((radialBumpFactor p * coordX p) • coordXCLM +
        (radialBumpFactor p * coordY p) • coordYCLM) p := by
  have hx : HasFDerivAt coordX coordXCLM p := by
    simpa only [funext coordXCLM_apply] using coordXCLM.hasFDerivAt
  have hy : HasFDerivAt coordY coordYCLM p := by
    simpa only [funext coordYCLM_apply] using coordYCLM.hasFDerivAt
  have hx2 : HasFDerivAt (fun q : Euc2 ↦ coordX q ^ 2) ((2 * coordX p) • coordXCLM) p := by
    convert hx.pow 2 using 1
    ext v
    simp
  have hy2 : HasFDerivAt (fun q : Euc2 ↦ coordY q ^ 2) ((2 * coordY p) • coordYCLM) p := by
    convert hy.pow 2 using 1
    ext v
    simp
  have hs : HasFDerivAt (fun q : Euc2 ↦ (1 / 25 : ℝ) * (coordX q ^ 2 + coordY q ^ 2))
      ((1 / 25 : ℝ) • ((2 * coordX p) • coordXCLM + (2 * coordY p) • coordYCLM)) p :=
    (hx2.add hy2).const_mul (1 / 25 : ℝ)
  have hspow :
      HasFDerivAt (fun q : Euc2 ↦ 1 + ((1 / 25 : ℝ) * (coordX q ^ 2 + coordY q ^ 2)) ^ 100)
        ((100 * ((1 / 25 : ℝ) * (coordX p ^ 2 + coordY p ^ 2)) ^ 99) • ((1 / 25 : ℝ) •
          ((2 * coordX p) • coordXCLM + (2 * coordY p) • coordYCLM))) p := by
    have hp := hs.pow 100
    simpa [Nat.cast_ofNat] using hp.const_add (1 : ℝ)
  have hden_ne : 1 + ((1 / 25 : ℝ) * (coordX p ^ 2 + coordY p ^ 2)) ^ 100 ≠ 0 :=
    (zero_lt_one.trans_le (radialBump_denom_ge_one p)).ne'
  have hinv := ((hasDerivAt_inv hden_ne).comp_hasFDerivAt p hspow).neg
  have hfun :
      (-(fun y : ℝ ↦ y⁻¹) ∘
        fun q : Euc2 ↦ 1 + ((1 / 25 : ℝ) * (coordX q ^ 2 + coordY q ^ 2)) ^ 100) =
        radialBumpField := by
    ext q
    simp [radialBumpField]
  rw [hfun] at hinv
  convert hinv using 1
  ext v
  simp only [neg_apply, smul_apply, add_apply, smul_eq_mul, coordXCLM_apply, coordYCLM_apply]
  unfold radialBumpFactor
  generalize (1 / 25 : ℝ) * (coordX p ^ 2 + coordY p ^ 2) = s
  change 8 * s ^ 99 / (1 + s ^ 100) ^ 2 * coordX p * coordX v +
      8 * s ^ 99 / (1 + s ^ 100) ^ 2 * coordY p * coordY v =
    -(-((1 + s ^ 100) ^ 2)⁻¹ *
      (100 * s ^ 99 * ((1 / 25) * (2 * coordX p * coordX v + 2 * coordY p * coordY v))))
  ring

/-- Partial derivative `∂_x F(x, y)` of the Figure 3 radial bump function. -/
theorem partialX_radialBumpField (p : Euc2) :
    partialX radialBumpField p = radialBumpFactor p * coordX p := by
  unfold partialX
  rw [(hasFDerivAt_radialBumpField p).fderiv]
  simp [coordXCLM_apply, coordYCLM_apply]

/-- Partial derivative `∂_y F(x, y)` of the Figure 3 radial bump function. -/
theorem partialY_radialBumpField (p : Euc2) :
    partialY radialBumpField p = radialBumpFactor p * coordY p := by
  unfold partialY
  rw [(hasFDerivAt_radialBumpField p).fderiv]
  simp [coordXCLM_apply, coordYCLM_apply]

/-- Every point `p ≠ 0` is a regular point of `radialBumpField`, while the origin `0` is a
critical point. -/
theorem isRegularPlanarPoint_radialBumpField_iff (p : Euc2) :
    IsRegularPlanarPoint radialBumpField p ↔ p ≠ 0 := by
  have hp_zero : p = 0 ↔ coordX p = 0 ∧ coordY p = 0 := by
    constructor
    · rintro rfl; exact ⟨by simp [coordX_eq_apply], by simp [coordY_eq_apply]⟩
    · rintro ⟨hx, hy⟩
      rw [← euclideanVec_coordX_coordY p, hx, hy]
      ext i; fin_cases i <;> simp
  constructor
  · intro hreg hp0
    rw [hp_zero] at hp0
    rcases hreg with hx | hy
    · apply hx; rw [partialX_radialBumpField, hp0.1, mul_zero]
    · apply hy; rw [partialY_radialBumpField, hp0.2, mul_zero]
  · intro hpne
    have hxy : coordX p ≠ 0 ∨ coordY p ≠ 0 := by
      by_contra hnot
      rw [not_or, not_ne_iff, not_ne_iff] at hnot
      exact hpne (hp_zero.mpr hnot)
    have hs_pos : 0 < (1 / 25 : ℝ) * (coordX p ^ 2 + coordY p ^ 2) := by
      rcases hxy with hx | hy
      · have : 0 < coordX p ^ 2 := sq_pos_of_ne_zero hx
        nlinarith [sq_nonneg (coordY p)]
      · have : 0 < coordY p ^ 2 := sq_pos_of_ne_zero hy
        nlinarith [sq_nonneg (coordX p)]
    have hc_pos : 0 < radialBumpFactor p := by
      unfold radialBumpFactor
      positivity
    rcases hxy with hx | hy
    · left; rw [partialX_radialBumpField]; exact mul_ne_zero hc_pos.ne' hx
    · right; rw [partialY_radialBumpField]; exact mul_ne_zero hc_pos.ne' hy

/-- At every nonzero point `(x, y)`, the optimal orientation `Θ(x, y)` of `radialBumpField` is
the unit tangent `(y / √(x² + y²), -x / √(x² + y²))` to the level circle `x² + y² = r²`. -/
theorem orientationAt_radialBumpField_eq {p : Euc2} (hp : p ≠ 0) :
    let hreg := (isRegularPlanarPoint_radialBumpField_iff p).mpr hp
    ((orientationAt radialBumpField p hreg : Circle) : ℂ).re =
        coordY p / Real.sqrt (coordX p ^ 2 + coordY p ^ 2) ∧
      ((orientationAt radialBumpField p hreg : Circle) : ℂ).im =
        -coordX p / Real.sqrt (coordX p ^ 2 + coordY p ^ 2) := by
  intro hreg
  have hxy : coordX p ≠ 0 ∨ coordY p ≠ 0 := by
    by_contra hnot
    rw [not_or, not_ne_iff, not_ne_iff] at hnot
    apply hp
    rw [← euclideanVec_coordX_coordY p, hnot.1, hnot.2]
    ext i; fin_cases i <;> simp
  have hr2_pos : 0 < coordX p ^ 2 + coordY p ^ 2 := by
    rcases hxy with hx | hy
    · have : 0 < coordX p ^ 2 := sq_pos_of_ne_zero hx; nlinarith [sq_nonneg (coordY p)]
    · have : 0 < coordY p ^ 2 := sq_pos_of_ne_zero hy; nlinarith [sq_nonneg (coordX p)]
  have hs_pos : 0 < (1 / 25 : ℝ) * (coordX p ^ 2 + coordY p ^ 2) := by positivity
  have hc_pos : 0 < radialBumpFactor p := by
    unfold radialBumpFactor
    positivity
  have hgrad : gradNorm radialBumpField p =
      radialBumpFactor p * Real.sqrt (coordX p ^ 2 + coordY p ^ 2) := by
    unfold gradNorm
    rw [partialX_radialBumpField, partialY_radialBumpField]
    have hfactor : (radialBumpFactor p * coordX p) ^ 2 + (radialBumpFactor p * coordY p) ^ 2 =
        radialBumpFactor p ^ 2 * (coordX p ^ 2 + coordY p ^ 2) := by ring
    rw [hfactor, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hc_pos.le]
  rw [coe_orientationAt_re hreg, coe_orientationAt_im hreg,
    partialX_radialBumpField, partialY_radialBumpField, hgrad]
  constructor
  · exact mul_div_mul_left (coordY p) _ hc_pos.ne'
  · have : -(radialBumpFactor p * coordX p) = radialBumpFactor p * (-coordX p) := by ring
    rw [this]
    exact mul_div_mul_left (-coordX p) _ hc_pos.ne'

/-- Orthogonality of the perceived tangent orientation `Θ(x, y)` to the radial position vector
`(x, y)` on every level circle of `radialBumpField` (Figure 3). -/
theorem radialBump_tangent_orthogonal {p : Euc2} (hp : p ≠ 0) :
    let hreg := (isRegularPlanarPoint_radialBumpField_iff p).mpr hp
    ((orientationAt radialBumpField p hreg : Circle) : ℂ).re * coordX p +
      ((orientationAt radialBumpField p hreg : Circle) : ℂ).im * coordY p = 0 := by
  intro hreg
  obtain ⟨hre, him⟩ := orientationAt_radialBumpField_eq hp
  rw [hre, him]
  ring

/-- Evaluation of the directional operator `Z(θ) F` on `radialBumpField` at the four angles
`π/4`, `3π/4`, `5π/4`, and `7π/4` displayed in Figure 3 (`\label{fig:direction_derivative}`). -/
theorem directionalField_radialBumpField_quarter_angles (p : Euc2) :
    directionalField radialBumpField p (Circle.exp (Real.pi / 4)) =
        radialBumpFactor p * (Real.sqrt 2 / 2) * (-coordX p + coordY p) ∧
      directionalField radialBumpField p (Circle.exp (3 * Real.pi / 4)) =
        radialBumpFactor p * (Real.sqrt 2 / 2) * (-coordX p - coordY p) ∧
      directionalField radialBumpField p (Circle.exp (5 * Real.pi / 4)) =
        radialBumpFactor p * (Real.sqrt 2 / 2) * (coordX p - coordY p) ∧
      directionalField radialBumpField p (Circle.exp (7 * Real.pi / 4)) =
        radialBumpFactor p * (Real.sqrt 2 / 2) * (coordX p + coordY p) := by
  have hsin3 : Real.sin (3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [this, Real.sin_pi_sub, Real.sin_pi_div_four]
  have hcos3 : Real.cos (3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    have : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
    rw [this, Real.cos_pi_sub, Real.cos_pi_div_four]
  have hsin5 : Real.sin (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    have : 5 * Real.pi / 4 = Real.pi / 4 + Real.pi := by ring
    rw [this, Real.sin_add_pi, Real.sin_pi_div_four]
  have hcos5 : Real.cos (5 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    have : 5 * Real.pi / 4 = Real.pi / 4 + Real.pi := by ring
    rw [this, Real.cos_add_pi, Real.cos_pi_div_four]
  have hsin7 : Real.sin (7 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
    have : 7 * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 := by ring
    rw [this, Real.sin_two_pi_sub, Real.sin_pi_div_four]
  have hcos7 : Real.cos (7 * Real.pi / 4) = Real.sqrt 2 / 2 := by
    have : 7 * Real.pi / 4 = 2 * Real.pi - Real.pi / 4 := by ring
    rw [this, Real.cos_two_pi_sub, Real.cos_pi_div_four]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [directionalField_circleExp, Real.sin_pi_div_four, Real.cos_pi_div_four,
      partialX_radialBumpField, partialY_radialBumpField]
    ring
  · rw [directionalField_circleExp, hsin3, hcos3,
      partialX_radialBumpField, partialY_radialBumpField]
    ring
  · rw [directionalField_circleExp, hsin5, hcos5,
      partialX_radialBumpField, partialY_radialBumpField]
    ring
  · rw [directionalField_circleExp, hsin7, hcos7,
      partialX_radialBumpField, partialY_radialBumpField]
    ring

/-! ### Primary Visual Cortex `V1` and the Orientation Bundle `E = V × S¹ → V` -/

/-- The orientation fiber bundle `E := V × S¹ → V` modeling the primary visual hemicortex `V1`
over a cortical domain `V` (`\label{v1-sec}`, lines 650--659). -/
abbrev OrientationBundle (B : Type) : B → Type :=
  Bundle.Trivial B Circle

/-- Total space `Bundle.TotalSpace Circle (OrientationBundle B)` of the orientation bundle. -/
abbrev OrientationTotalSpace (B : Type) : Type :=
  Bundle.TotalSpace Circle (OrientationBundle B)

/-- Topological triviality of the orientation bundle `E = V × S¹ → V`. -/
theorem isHomeomorphicTrivialFiberBundle_orientationBundle (V : Set Euc2) :
    IsHomeomorphicTrivialFiberBundle Circle (π Circle (OrientationBundle V)) :=
  ⟨Bundle.Trivial.homeomorphProd V Circle, fun _ ↦ rfl⟩

/-- Smooth (`C^∞`) fiber-bundle structure (`TauCeti.ContMDiffFiberBundle`) on the orientation
bundle over any open cortical domain `U : TopologicalSpace.Opens Euc2`. -/
noncomputable instance instContMDiffFiberBundleOrientationBundle
    (U : TopologicalSpace.Opens Euc2) :
    TauCeti.ContMDiffFiberBundle ⊤ Circle (OrientationBundle U) 𝓘(ℝ, Euc2) (𝓡 1) :=
  TauCeti.ContMDiffFiberBundle.trivial ⊤ U Circle 𝓘(ℝ, Euc2) (𝓡 1)

/-- Canonical `C^∞` diffeomorphism identifying the charted total space of the orientation bundle
over an open cortical domain `U` with `U × Circle`. -/
noncomputable def orientationTotalSpaceDiffeomorphProd (U : TopologicalSpace.Opens Euc2) :
    TauCeti.ManifoldTotalSpace Circle (OrientationBundle U) ≃ₘ^⊤⟮𝓘(ℝ, Euc2).prod (𝓡 1),
      𝓘(ℝ, Euc2).prod (𝓡 1)⟯ U × Circle :=
  TauCeti.ManifoldTotalSpace.diffeomorphProd ⊤ U Circle 𝓘(ℝ, Euc2) (𝓡 1)

theorem orientationTotalSpaceDiffeomorphProd_def (U : TopologicalSpace.Opens Euc2) :
    orientationTotalSpaceDiffeomorphProd U =
      TauCeti.ManifoldTotalSpace.diffeomorphProd ⊤ U Circle 𝓘(ℝ, Euc2) (𝓡 1) :=
  rfl

/-- Section of the orientation bundle over `regularLocus F V` induced by a smooth cortical
activation field `F`. -/
noncomputable def orientationSection (F : Euc2 → ℝ) (V : Set Euc2)
    (p : regularLocus F V) : OrientationTotalSpace (regularLocus F V) :=
  ⟨p, orientationMap F V p⟩

theorem orientationSection_def (F : Euc2 → ℝ) (V : Set Euc2) (p : regularLocus F V) :
    orientationSection F V p = ⟨p, orientationMap F V p⟩ :=
  rfl

@[simp]
theorem orientationSection_proj (F : Euc2 → ℝ) (V : Set Euc2) (p : regularLocus F V) :
    (orientationSection F V p).proj = p :=
  rfl

@[simp]
theorem orientationSection_snd (F : Euc2 → ℝ) (V : Set Euc2) (p : regularLocus F V) :
    (orientationSection F V p).2 = orientationMap F V p :=
  rfl

/-- Continuity of `orientationSection F V` for any `C^∞` field `F`. -/
theorem continuous_orientationSection {F : Euc2 → ℝ} (hF : ContDiff ℝ ⊤ F) (V : Set Euc2) :
    Continuous (orientationSection F V) :=
  (Bundle.Trivial.homeomorphProd (regularLocus F V) Circle).symm.continuous.comp
    (continuous_id.prodMk (continuous_orientationMap hF V))

/-- Smooth (`C^∞`) section of the charted orientation bundle total space
`TauCeti.ManifoldTotalSpace Circle (OrientationBundle (interiorRegularOpen F hF V))`. -/
noncomputable def manifoldOrientationSection {F : Euc2 → ℝ} (hF : ContDiff ℝ ⊤ F)
    (V : Set Euc2) (p : interiorRegularOpen F hF V) :
    TauCeti.ManifoldTotalSpace Circle (OrientationBundle (interiorRegularOpen F hF V)) :=
  TauCeti.ManifoldTotalSpace.homeomorph Circle
    (OrientationBundle (interiorRegularOpen F hF V))
    ⟨p, orientationMap F V ⟨p.1, interior_subset p.2.1, p.2.2⟩⟩

theorem manifoldOrientationSection_def {F : Euc2 → ℝ} (hF : ContDiff ℝ ⊤ F)
    (V : Set Euc2) (p : interiorRegularOpen F hF V) :
    manifoldOrientationSection hF V p =
      TauCeti.ManifoldTotalSpace.homeomorph Circle
        (OrientationBundle (interiorRegularOpen F hF V))
        ⟨p, orientationMap F V ⟨p.1, interior_subset p.2.1, p.2.2⟩⟩ :=
  rfl

/-- Smoothness (`C^∞`) of `manifoldOrientationSection` into the charted orientation bundle
total space (`\label{v1-sec}`, lines 656--659). -/
theorem contMDiff_manifoldOrientationSection {F : Euc2 → ℝ} (hF : ContDiff ℝ ⊤ F)
    (V : Set Euc2) :
    ContMDiff 𝓘(ℝ, Euc2) (𝓘(ℝ, Euc2).prod (𝓡 1)) ⊤ (manifoldOrientationSection hF V) := by
  have heq : manifoldOrientationSection hF V =
      (orientationTotalSpaceDiffeomorphProd (interiorRegularOpen F hF V)).symm ∘
        fun p : interiorRegularOpen F hF V ↦
          (p, orientationMap F V ⟨p.1, interior_subset p.2.1, p.2.2⟩) := by
    funext p
    dsimp only [Function.comp_def, manifoldOrientationSection, orientationTotalSpaceDiffeomorphProd]
    exact (TauCeti.ManifoldTotalSpace.diffeomorphProd_symm_apply (n := ⊤)
      (B := interiorRegularOpen F hF V) (F := Circle) 𝓘(ℝ, Euc2) (𝓡 1)
      (p, orientationMap F V ⟨p.1, interior_subset p.2.1, p.2.2⟩)).symm
  rw [heq]
  exact (orientationTotalSpaceDiffeomorphProd (interiorRegularOpen F hF V)).symm.contMDiff.comp
    (contMDiff_id.prodMk (contMDiff_orientationMap_interior hF V))

/-- Transport of a receptorial activation field `R : E → ℝ` to the cortical domain `V` via the
retinal-ganglionic isometry `G : E ≃ᵢ Ẽ` and the retinotopic isometry `retinotopicMap : E ≃ᵢ V`
(`\label{vp-sec}`, lines 432--435 & `\label{v1-sec}`, lines 653--658). -/
noncomputable def retinotopicCorticalField
    {E Etilde V : Set Euc2} (G : E ≃ᵢ Etilde) (retinotopicMap : E ≃ᵢ V)
    (ρ ε : ℝ) (onCenter : Bool) (R : E → ℝ) (v : V) : ℝ :=
  ganglionicActivation G ρ ε onCenter R (G (retinotopicMap.symm v))

theorem retinotopicCorticalField_def
    {E Etilde V : Set Euc2} (G : E ≃ᵢ Etilde) (retinotopicMap : E ≃ᵢ V)
    (ρ ε : ℝ) (onCenter : Bool) (R : E → ℝ) (v : V) :
    retinotopicCorticalField G retinotopicMap ρ ε onCenter R v =
      ganglionicActivation G ρ ε onCenter R (G (retinotopicMap.symm v)) :=
  rfl

@[simp]
theorem retinotopicCorticalField_apply
    {E Etilde V : Set Euc2} (G : E ≃ᵢ Etilde) (retinotopicMap : E ≃ᵢ V)
    (ρ ε : ℝ) (onCenter : Bool) (R : E → ℝ) (e : E) :
    retinotopicCorticalField G retinotopicMap ρ ε onCenter R (retinotopicMap e) =
      ganglionicActivation G ρ ε onCenter R (G e) := by
  simp [retinotopicCorticalField]

/-- The transported cortical activation field on `V` inherits Lipschitz regularity from the
ganglionic activation field along `G` and `retinotopicMap`. -/
theorem lipschitzWith_retinotopicCorticalField
    {E Etilde V : Set Euc2} (G : E ≃ᵢ Etilde) (retinotopicMap : E ≃ᵢ V)
    {R : E → ℝ} (hRm : AEStronglyMeasurable (extendByZero E R) volume)
    {N M : ℝ} (hNM : IsBoundedBetween R N M)
    {ρ ε : ℝ} (hε : 0 ≤ ε) (hερ : ε ≤ ρ) (onCenter : Bool) :
    LipschitzWith (2 * Real.pi * (3 * ρ - 2 * ε) * (max M 0 - min N 0)).toNNReal
      (retinotopicCorticalField G retinotopicMap ρ ε onCenter R) := by
  have hL : 0 ≤ 2 * Real.pi * (3 * ρ - 2 * ε) * (max M 0 - min N 0) := by
    have h1 : 0 ≤ 3 * ρ - 2 * ε := by linarith
    have h2 : 0 ≤ max M 0 - min N 0 := by linarith [min_le_right N 0, le_max_right M 0]
    positivity
  rw [lipschitzWith_iff_dist_le_mul]
  intro v₁ v₂
  rw [Real.dist_eq, Real.coe_toNNReal _ hL]
  have hdist : dist (G (retinotopicMap.symm v₁)) (G (retinotopicMap.symm v₂)) = dist v₁ v₂ := by
    rw [G.dist_eq, retinotopicMap.symm.dist_eq]
  rw [← hdist]
  exact abs_ganglionicActivation_sub_le G hRm hNM hε hερ onCenter
    (G (retinotopicMap.symm v₁)) (G (retinotopicMap.symm v₂))

end Papers.arxiv_2202_07432.PrecorticalVision

