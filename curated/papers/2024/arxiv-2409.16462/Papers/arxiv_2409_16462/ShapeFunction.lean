module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Javier Bernal and Jim Lawrence, "Partial Elastic Shape Registration of 3D Surfaces using Dynamic
Programming", arXiv:2409.16462v1, https://arxiv.org/abs/2409.16462v1 (2023 NIST Technical Note
2274, DOI: 10.6028/NIST.TN.2274). Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2409_16462.TopologyAndArea

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-!
# Shape Functions and Elastic Shape Distance of 3D Surfaces

This module formalizes Sections 3 and 4, together with the continuous optimization reformulation in
Section 7, of Javier Bernal and Jim Lawrence,
"Partial Elastic Shape Registration of 3D Surfaces using Dynamic Programming"
(`arXiv:2409.16462v1`).

## Main declarations

- `Papers.arxiv_2409_16462.curveShapeFunction`, `Papers.arxiv_2409_16462.curveReparamAct`,
  `Papers.arxiv_2409_16462.curveShapeFunction_comp`,
  `Papers.arxiv_2409_16462.integral_norm_sq_curveShapeFunction`, and
  `Papers.arxiv_2409_16462.integral_norm_sq_curveReparamAct_sub`: the square-root velocity shape
  function of a curve `β : ℝ → EuclideanSpace ℝ (Fin d)`, its transformation under
  orientation-preserving reparametrization, and `L²` isometry on `[0, 1]`.
- `Papers.arxiv_2409_16462.surfaceShapeFunction` and `Papers.arxiv_2409_16462.reparamAct`: the
  surface shape function `q = n / √‖n‖` (taking value `0` where `n = 0`) and the reparametrization
  action `(q, h)(p) = √(det D_E h(p)) • q(h(p))`.
- `Papers.arxiv_2409_16462.integral_norm_sq_surfaceShapeFunction`:
  `∬_D ‖q‖² = surfaceArea c D`.
- `Papers.arxiv_2409_16462.surfaceShapeFunction_comp`: the shape function of `c ∘ h` equals
  `(q, h)` when `0 ≤ jacobianDet h E p`.
- `Papers.arxiv_2409_16462.jacobianDet_comp`, `Papers.arxiv_2409_16462.jacobianDet_inv`,
  `Papers.arxiv_2409_16462.reparamAct_comp`, and `Papers.arxiv_2409_16462.reparamAct_inv`:
  composition and inverse laws `((q, h), h⁻¹) = q` for the reparametrization action.
- `Papers.arxiv_2409_16462.shapeL2Dist`, `Papers.arxiv_2409_16462.shapeL2Dist_reparamAct`, and
  `Papers.arxiv_2409_16462.shapeL2Dist_surfaceShapeFunction_comp`: `L²` distance on shape functions
  and its invariance under orientation-preserving `C¹` reparametrization.
- `Papers.arxiv_2409_16462.rotateVec`, `Papers.arxiv_2409_16462.rotateVec_euclidCross`,
  `Papers.arxiv_2409_16462.shapeL2Dist_rotateVec`,
  `Papers.arxiv_2409_16462.surfaceShapeFunction_rotate`, and
  `Papers.arxiv_2409_16462.reparamAct_rotateVec`: `SO(3)` action on `EuclideanSpace ℝ (Fin 3)`,
  preservation of the Euclidean cross product, `L²` rotational isometry, compatibility with surface
  shape functions, and commutativity `(R q, h) = R (q, h)`.
- `Papers.arxiv_2409_16462.IsOrientationPreservingC1Homeo`,
  `Papers.arxiv_2409_16462.elasticShapeDistNoRot`, and `Papers.arxiv_2409_16462.elasticShapeDist`:
  the group `Σ₀(D)` of orientation-preserving `C¹` homeomorphisms of `D` (closed under identity,
  inverse, and composition) and the elastic shape pseudometrics (with nonnegativity, self-distance
  zero, symmetry, triangle inequality, and rotation/reparametrization invariance).
- `Papers.arxiv_2409_16462.setIntegral_unitSquare_eq_intervalIntegral`,
  `Papers.arxiv_2409_16462.shapeL2Dist_unitSquare_eq_sqrt_iterated_intervalIntegral`,
  `Papers.arxiv_2409_16462.shapeL2Dist_rotateVec_right_eq_left`, and
  `Papers.arxiv_2409_16462.elasticShapeDist_eq_sInf_rotate_left`: Fubini iterated-integral identity
  on `[0, 1] × [0, 1]` and the Section 7 reformulation rotating the first surface while
  reparametrizing the second.
- `Papers.arxiv_2409_16462.quadraticSurfaceWitness` and
  `Papers.arxiv_2409_16462.quadraticReparamWitness`: non-flat regular surface
  `c(u, v) = (u, v, u²)` and non-identity orientation-preserving `C¹` diffeomorphism
  `h(r, t) = ((r + r²) / 2, t)` on `unitSquare` witnessing non-vacuity of the hypotheses.

## Source correspondence

- Section 3, curve shape function background (lines 286–312):
  `Papers.arxiv_2409_16462.curveShapeFunction`,
  `Papers.arxiv_2409_16462.integral_norm_sq_curveShapeFunction`,
  `Papers.arxiv_2409_16462.curveReparamAct`, `Papers.arxiv_2409_16462.curveShapeFunction_comp`,
  `Papers.arxiv_2409_16462.integral_norm_sq_curveReparamAct_sub`.
- Section 3, surface shape function definition and area identity (lines 314–332):
  `Papers.arxiv_2409_16462.surfaceShapeFunction`,
  `Papers.arxiv_2409_16462.surfaceShapeFunction_eq_zero_of_normalVec_eq_zero`,
  `Papers.arxiv_2409_16462.integral_norm_sq_surfaceShapeFunction`.
- Section 3, Theorem 4 (lines 333–365):
  `Papers.arxiv_2409_16462.reparamAct`, `Papers.arxiv_2409_16462.surfaceShapeFunction_comp`,
  `Papers.arxiv_2409_16462.surfaceShapeFunction_comp_on`.
- Section 3, inverse action and Theorem 5 (lines 367–408):
  `Papers.arxiv_2409_16462.jacobianDet_inv`, `Papers.arxiv_2409_16462.reparamAct_inv`,
  `Papers.arxiv_2409_16462.shapeL2Dist`, `Papers.arxiv_2409_16462.shapeL2Dist_reparamAct`,
  `Papers.arxiv_2409_16462.shapeL2Dist_surfaceShapeFunction_comp`.
- Section 4, rotation isometry, cross-product lemma, commutativity, and elastic shape distance
  (lines 421–521):
  `Papers.arxiv_2409_16462.IsOrientationPreservingC1Homeo`,
  `Papers.arxiv_2409_16462.elasticShapeDistNoRot`, `Papers.arxiv_2409_16462.rotateVec`,
  `Papers.arxiv_2409_16462.shapeL2Dist_rotateVec`, `Papers.arxiv_2409_16462.rotateVec_euclidCross`,
  `Papers.arxiv_2409_16462.surfaceShapeFunction_rotate`,
  `Papers.arxiv_2409_16462.reparamAct_rotateVec`, `Papers.arxiv_2409_16462.elasticShapeDist`,
  `Papers.arxiv_2409_16462.setIntegral_unitSquare_eq_intervalIntegral`,
  `Papers.arxiv_2409_16462.shapeL2Dist_unitSquare_eq_sqrt_iterated_intervalIntegral`.
- Section 7, dual rotation-reparametrization objective (lines 747–757):
  `Papers.arxiv_2409_16462.shapeL2Dist_rotateVec_right_eq_left`,
  `Papers.arxiv_2409_16462.elasticShapeDist_eq_sInf_rotate_left`.
-/

public section

open scoped ENNReal Matrix NNReal RealInnerProductSpace
open MeasureTheory Set Topology

namespace Papers.arxiv_2409_16462

/-! ### Helper scaling lemmas for `v / √‖v‖` -/

private theorem inv_sqrt_norm_smul_norm_sq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : ‖(Real.sqrt ‖v‖)⁻¹ • v‖ ^ 2 = ‖v‖ := by
  by_cases hv : v = 0
  · simp [hv]
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), mul_pow, inv_pow,
      Real.sq_sqrt hpos.le, sq, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]

private theorem inv_sqrt_norm_smul_smul_nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ℝ} (ha : 0 ≤ a) (v : E) :
    (Real.sqrt ‖a • v‖)⁻¹ • (a • v) = Real.sqrt a • ((Real.sqrt ‖v‖)⁻¹ • v) := by
  rcases ha.eq_or_lt with rfl | hapos
  · simp
  · rw [norm_smul, Real.norm_of_nonneg hapos.le, Real.sqrt_mul hapos.le, mul_inv,
      smul_smul, smul_smul]
    congr 1
    have hsq : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt hapos.le
    have hne : Real.sqrt a ≠ 0 := (Real.sqrt_pos.mpr hapos).ne'
    calc
      (Real.sqrt a)⁻¹ * (Real.sqrt ‖v‖)⁻¹ * a
          = (Real.sqrt a)⁻¹ * (Real.sqrt a * Real.sqrt a) * (Real.sqrt ‖v‖)⁻¹ := by
              rw [hsq]; ring
      _ = Real.sqrt a * (Real.sqrt ‖v‖)⁻¹ := by
              rw [inv_mul_cancel_left₀ hne]

/-! ### Section 3: Curve shape function in `ℝ^d` -/

/-- The square-root velocity shape function `q(t) = β'(t) / √‖β'(t)‖` of a curve
`β : ℝ → EuclideanSpace ℝ (Fin d)` (evaluating to `0` whenever `β'(t) = 0`). -/
noncomputable def curveShapeFunction {d : ℕ} (β : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt ‖deriv β t‖)⁻¹ • deriv β t

theorem curveShapeFunction_def {d : ℕ} (β : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    curveShapeFunction β t = (Real.sqrt ‖deriv β t‖)⁻¹ • deriv β t := by
  rfl

@[simp]
theorem curveShapeFunction_eq_zero_of_deriv_eq_zero {d : ℕ} {β : ℝ → EuclideanSpace ℝ (Fin d)}
    {t : ℝ} (h : deriv β t = 0) : curveShapeFunction β t = 0 := by
  simp [curveShapeFunction_def, h]

@[simp]
theorem norm_sq_curveShapeFunction {d : ℕ} (β : ℝ → EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    ‖curveShapeFunction β t‖ ^ 2 = ‖deriv β t‖ :=
  inv_sqrt_norm_smul_norm_sq (deriv β t)

/-- The `L²` squared norm of the curve shape function over `[0, 1]` equals the curve length
`∫ t in 0..1, ‖deriv β t‖`. -/
theorem integral_norm_sq_curveShapeFunction {d : ℕ} (β : ℝ → EuclideanSpace ℝ (Fin d)) :
    ∫ t in (0 : ℝ)..1, ‖curveShapeFunction β t‖ ^ 2 = ∫ t in (0 : ℝ)..1, ‖deriv β t‖ := by
  simp only [norm_sq_curveShapeFunction]

/-- Action of a 1D reparametrization `γ : ℝ → ℝ` on a curve shape function `q`:
`(q, γ)(t) = √(γ'(t)) • q(γ(t))`. -/
noncomputable def curveReparamAct {d : ℕ} (q : ℝ → EuclideanSpace ℝ (Fin d)) (γ : ℝ → ℝ)
    (t : ℝ) : EuclideanSpace ℝ (Fin d) :=
  Real.sqrt (deriv γ t) • q (γ t)

theorem curveReparamAct_def {d : ℕ} (q : ℝ → EuclideanSpace ℝ (Fin d)) (γ : ℝ → ℝ) (t : ℝ) :
    curveReparamAct q γ t = Real.sqrt (deriv γ t) • q (γ t) := by
  rfl

/-- Reparametrization formula for the curve shape function: for `γ'(t) ≥ 0`, the shape function
of `β ∘ γ` at `t` is `(q, γ)(t)`. -/
theorem curveShapeFunction_comp {d : ℕ} {β : ℝ → EuclideanSpace ℝ (Fin d)} {γ : ℝ → ℝ} {t : ℝ}
    (hβ : DifferentiableAt ℝ β (γ t)) (hγ : DifferentiableAt ℝ γ t) (hγ' : 0 ≤ deriv γ t) :
    curveShapeFunction (β ∘ γ) t = curveReparamAct (curveShapeFunction β) γ t := by
  rw [curveShapeFunction_def, deriv.scomp t hβ hγ, inv_sqrt_norm_smul_smul_nonneg hγ',
    ← curveShapeFunction_def, ← curveReparamAct_def]

/-- `L²` isometry of the 1D reparametrization action on `[0, 1]`: if `γ` maps `[0, 1]` bijectively
onto `[0, 1]` with `0 ≤ deriv γ t` on `[0, 1]`, then
`∫_0^1 ‖(q₁, γ)(t) - (q₂, γ)(t)‖² dt = ∫_0^1 ‖q₁(s) - q₂(s)‖² ds`. -/
theorem integral_norm_sq_curveReparamAct_sub {d : ℕ}
    (q₁ q₂ : ℝ → EuclideanSpace ℝ (Fin d)) {γ : ℝ → ℝ}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt γ (deriv γ t) t)
    (hbij : BijOn γ (Icc (0 : ℝ) 1) (Icc (0 : ℝ) 1))
    (hnonneg : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ deriv γ t) :
    ∫ t in (0 : ℝ)..1, ‖curveReparamAct q₁ γ t - curveReparamAct q₂ γ t‖ ^ 2 =
      ∫ s in (0 : ℝ)..1, ‖q₁ s - q₂ s‖ ^ 2 := by
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  have hderivW : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt γ (deriv γ t) (Icc 0 1) t :=
    fun t ht ↦ (hγ t ht).hasDerivWithinAt
  have hcongr : EqOn (fun t ↦ ‖curveReparamAct q₁ γ t - curveReparamAct q₂ γ t‖ ^ 2)
      (fun t ↦ |deriv γ t| • ‖q₁ (γ t) - q₂ (γ t)‖ ^ 2) (Icc 0 1) := by
    intro t ht
    change ‖curveReparamAct q₁ γ t - curveReparamAct q₂ γ t‖ ^ 2 =
      |deriv γ t| • ‖q₁ (γ t) - q₂ (γ t)‖ ^ 2
    rw [curveReparamAct_def, curveReparamAct_def, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hnonneg t ht),
      abs_of_nonneg (hnonneg t ht), smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Icc hcongr,
    ← integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hderivW hbij.injOn
      (fun s ↦ ‖q₁ s - q₂ s‖ ^ 2), hbij.image_eq]

/-! ### Section 3: Surface shape function and Theorem 4 -/

/-- The shape function `q(p) = n(p) / √‖n(p)‖` of a surface parametrization
`c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)` on domain `D`, where `n(p) = normalVec c D p`
(evaluating to `0` at points where `normalVec c D p = 0`). -/
noncomputable def surfaceShapeFunction (c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (D : Set (ℝ × ℝ)) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (Real.sqrt ‖normalVec c D p‖)⁻¹ • normalVec c D p

theorem surfaceShapeFunction_def (c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (D : Set (ℝ × ℝ))
    (p : ℝ × ℝ) :
    surfaceShapeFunction c D p = (Real.sqrt ‖normalVec c D p‖)⁻¹ • normalVec c D p := by
  rfl

/-- At points where the normal vector vanishes, the surface shape function is `0`. -/
@[simp]
theorem surfaceShapeFunction_eq_zero_of_normalVec_eq_zero {c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {D : Set (ℝ × ℝ)} {p : ℝ × ℝ} (h : normalVec c D p = 0) :
    surfaceShapeFunction c D p = 0 := by
  simp [surfaceShapeFunction_def, h]

/-- Pointwise identity `‖q(p)‖² = ‖(∂c/∂u) × (∂c/∂v)‖`. -/
@[simp]
theorem norm_sq_surfaceShapeFunction (c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (D : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    ‖surfaceShapeFunction c D p‖ ^ 2 = ‖normalVec c D p‖ :=
  inv_sqrt_norm_smul_norm_sq (normalVec c D p)

/-- The `L²` squared norm `∬_D ‖q(u, v)‖² du dv` of the surface shape function equals the
surface area `surfaceArea c D`. -/
theorem integral_norm_sq_surfaceShapeFunction (c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (D : Set (ℝ × ℝ)) :
    ∫ p in D, ‖surfaceShapeFunction c D p‖ ^ 2 = surfaceArea c D := by
  simp only [norm_sq_surfaceShapeFunction, surfaceArea_def]

/-- Action `(q, h)` of a planar reparametrization `h : ℝ × ℝ → ℝ × ℝ` on a shape function
`q : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)` over domain `E`:
`(q, h)(p) = √(jacobianDet h E p) • q(h(p))`. -/
noncomputable def reparamAct (q : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (h : ℝ × ℝ → ℝ × ℝ) (E : Set (ℝ × ℝ)) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Real.sqrt (jacobianDet h E p) • q (h p)

theorem reparamAct_def (q : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (h : ℝ × ℝ → ℝ × ℝ) (E : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    reparamAct q h E p = Real.sqrt (jacobianDet h E p) • q (h p) := by
  rfl

/-- **Reparametrization of the surface shape function** (pointwise form): if `h : E → D` and `c`
are differentiable within their domains and `0 ≤ jacobianDet h E p`, then the shape function of
`c ∘ h` on `E` at `p` equals `(q, h)(p)`. -/
theorem surfaceShapeFunction_comp {c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {h : ℝ × ℝ → ℝ × ℝ}
    {D E : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hh : DifferentiableWithinAt ℝ h E p) (hc : DifferentiableWithinAt ℝ c D (h p))
    (hmaps : MapsTo h E D) (hE : UniqueDiffWithinAt ℝ E p)
    (hjac : 0 ≤ jacobianDet h E p) :
    surfaceShapeFunction (c ∘ h) E p = reparamAct (surfaceShapeFunction c D) h E p := by
  rw [surfaceShapeFunction_def, normalVec_comp hh hc hmaps hE,
    inv_sqrt_norm_smul_smul_nonneg hjac, ← surfaceShapeFunction_def, ← reparamAct_def]

/-- **Reparametrization of the surface shape function** (domain-wide `EqOn` form): on `E`,
the shape function of `c ∘ h` agrees with `reparamAct (surfaceShapeFunction c D) h E`. -/
theorem surfaceShapeFunction_comp_on {c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {h : ℝ × ℝ → ℝ × ℝ} {D E : Set (ℝ × ℝ)}
    (hh : DifferentiableOn ℝ h E) (hc : DifferentiableOn ℝ c D)
    (hmaps : MapsTo h E D) (hE : UniqueDiffOn ℝ E)
    (hjac : ∀ p ∈ E, 0 ≤ jacobianDet h E p) :
    EqOn (surfaceShapeFunction (c ∘ h) E) (reparamAct (surfaceShapeFunction c D) h E) E :=
  fun p hp ↦ surfaceShapeFunction_comp (hh p hp) (hc (h p) (hmaps hp)) hmaps (hE p hp) (hjac p hp)

/-! ### Inverse action `((q, h), h⁻¹) = q` and Theorem 5 (`L²` isometry) -/

/-- Multiplicativity of the Jacobian determinant under composition. -/
theorem jacobianDet_comp {h₁ h₂ : ℝ × ℝ → ℝ × ℝ} {D₁ D₂ : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hh₂ : DifferentiableWithinAt ℝ h₂ D₂ p) (hh₁ : DifferentiableWithinAt ℝ h₁ D₁ (h₂ p))
    (hmaps : MapsTo h₂ D₂ D₁) (hD₂ : UniqueDiffWithinAt ℝ D₂ p) :
    jacobianDet (h₁ ∘ h₂) D₂ p = jacobianDet h₁ D₁ (h₂ p) * jacobianDet h₂ D₂ p := by
  rw [jacobianDet_def, jacobianDet_def, jacobianDet_def,
    fderivWithin_comp p hh₁ hh₂ hmaps hD₂, ContinuousLinearMap.det]
  change LinearMap.det ((fderivWithin ℝ h₁ D₁ (h₂ p)).toLinearMap.comp
    (fderivWithin ℝ h₂ D₂ p).toLinearMap) = _
  exact LinearMap.det_comp _ _

/-- Jacobian determinant of the identity map on a unique-derivative point is `1`. -/
theorem jacobianDet_id {D : Set (ℝ × ℝ)} {p : ℝ × ℝ} (hD : UniqueDiffWithinAt ℝ D p) :
    jacobianDet id D p = 1 := by
  rw [jacobianDet_def, fderivWithin_id hD]
  exact LinearMap.det_id

/-- Product form of the inverse-function Jacobian determinant identity: if `hInv` is a left
inverse to `h` on `E` mapping `D` into `E`, then
`jacobianDet hInv D (h p) * jacobianDet h E p = 1`. -/
theorem jacobianDet_inv_mul {h hInv : ℝ × ℝ → ℝ × ℝ} {D E : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hp : p ∈ E) (hmaps : MapsTo h E D)
    (hleft : LeftInvOn hInv h E)
    (hh : DifferentiableWithinAt ℝ h E p)
    (hhInv : DifferentiableWithinAt ℝ hInv D (h p))
    (hE : UniqueDiffWithinAt ℝ E p) :
    jacobianDet hInv D (h p) * jacobianDet h E p = 1 := by
  have hcomp_prod : jacobianDet (hInv ∘ h) E p = jacobianDet hInv D (h p) * jacobianDet h E p :=
    jacobianDet_comp hh hhInv hmaps hE
  have hid_eq : fderivWithin ℝ (hInv ∘ h) E p = fderivWithin ℝ id E p :=
    fderivWithin_congr (fun q hq ↦ hleft hq) (hleft hp)
  have hcomp_one : jacobianDet (hInv ∘ h) E p = 1 := by
    rw [jacobianDet_def, hid_eq, ← jacobianDet_def, jacobianDet_id hE]
  exact hcomp_prod.symm.trans hcomp_one

/-- Inverse-function formula for the Jacobian determinant: if `hInv` is a left inverse to `h` on
`E` mapping `D` into `E`, then `jacobianDet hInv D (h p) = (jacobianDet h E p)⁻¹` whenever
`jacobianDet h E p ≠ 0`. -/
theorem jacobianDet_inv {h hInv : ℝ × ℝ → ℝ × ℝ} {D E : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hp : p ∈ E) (hmaps : MapsTo h E D)
    (hleft : LeftInvOn hInv h E)
    (hh : DifferentiableWithinAt ℝ h E p)
    (hhInv : DifferentiableWithinAt ℝ hInv D (h p))
    (hE : UniqueDiffWithinAt ℝ E p)
    (hjac : jacobianDet h E p ≠ 0) :
    jacobianDet hInv D (h p) = (jacobianDet h E p)⁻¹ :=
  (mul_eq_one_iff_eq_inv₀ hjac).mp (jacobianDet_inv_mul hp hmaps hleft hh hhInv hE)

/-- Composition law for `reparamAct`: `((q, h₁), h₂) = (q, h₁ ∘ h₂)` for orientation-preserving
planar maps. -/
theorem reparamAct_comp (q : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    {h₁ h₂ : ℝ × ℝ → ℝ × ℝ} {D₁ D₂ : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hh₂ : DifferentiableWithinAt ℝ h₂ D₂ p) (hh₁ : DifferentiableWithinAt ℝ h₁ D₁ (h₂ p))
    (hmaps : MapsTo h₂ D₂ D₁) (hD₂ : UniqueDiffWithinAt ℝ D₂ p)
    (hjac₁ : 0 ≤ jacobianDet h₁ D₁ (h₂ p)) :
    reparamAct (reparamAct q h₁ D₁) h₂ D₂ p = reparamAct q (h₁ ∘ h₂) D₂ p := by
  rw [reparamAct_def, reparamAct_def, reparamAct_def,
    jacobianDet_comp hh₂ hh₁ hmaps hD₂, Real.sqrt_mul hjac₁, mul_comm, smul_smul]
  rfl

/-- Identity law for `reparamAct`: `(q, id) = q` on a unique-derivative domain. -/
theorem reparamAct_id (q : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hD : UniqueDiffWithinAt ℝ D p) :
    reparamAct q id D p = q p := by
  rw [reparamAct_def, jacobianDet_id hD, Real.sqrt_one, one_smul, id_eq]

/-- **Inverse action law**: `((q, h), h⁻¹) = q` on `D` when `h : E → D` has strictly positive
Jacobian determinant on `E` and `C¹` two-sided inverse `hInv : D → E`. -/
theorem reparamAct_inv (q : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    {h hInv : ℝ × ℝ → ℝ × ℝ} {D E : Set (ℝ × ℝ)}
    (hmaps : MapsTo h E D) (hmapsInv : MapsTo hInv D E)
    (hleft : LeftInvOn hInv h E) (hright : RightInvOn hInv h D)
    (hh : DifferentiableOn ℝ h E) (hhInv : DifferentiableOn ℝ hInv D)
    (hE : UniqueDiffOn ℝ E) (hjac : ∀ p ∈ E, 0 < jacobianDet h E p) :
    ∀ x ∈ D, reparamAct (reparamAct q h E) hInv D x = q x := by
  intro x hx
  let p := hInv x
  have hp : p ∈ E := hmapsInv hx
  have hhp : h p = x := hright hx
  have hpos : 0 < jacobianDet h E p := hjac p hp
  have hinv_det : jacobianDet hInv D x = (jacobianDet h E p)⁻¹ := by
    rw [← hhp]
    exact jacobianDet_inv hp hmaps hleft (hh p hp) (hhInv (h p) (hmaps hp)) (hE p hp) hpos.ne'
  rw [reparamAct_def, reparamAct_def, hinv_det, hhp, smul_smul, Real.sqrt_inv,
    inv_mul_cancel₀ (Real.sqrt_pos.mpr hpos).ne', one_smul]

/-- The `L²` distance `‖q₁ - q₂‖_{2, D} = (∬_D ‖q₁(p) - q₂(p)‖² dp)^{1/2}` between two
`ℝ³`-valued functions on a planar domain `D`. -/
noncomputable def shapeL2Dist (D : Set (ℝ × ℝ))
    (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  Real.sqrt (∫ p in D, ‖q₁ p - q₂ p‖ ^ 2)

theorem shapeL2Dist_def (D : Set (ℝ × ℝ))
    (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    shapeL2Dist D q₁ q₂ = Real.sqrt (∫ p in D, ‖q₁ p - q₂ p‖ ^ 2) := by
  rfl

/-- `shapeL2Dist` is always nonnegative. -/
theorem shapeL2Dist_nonneg (D : Set (ℝ × ℝ))
    (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ shapeL2Dist D q₁ q₂ :=
  Real.sqrt_nonneg _

/-- Self-distance under `shapeL2Dist` is zero. -/
@[simp]
theorem shapeL2Dist_self (D : Set (ℝ × ℝ))
    (q : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    shapeL2Dist D q q = 0 := by
  simp [shapeL2Dist_def]

/-- `shapeL2Dist` is symmetric. -/
theorem shapeL2Dist_comm (D : Set (ℝ × ℝ))
    (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    shapeL2Dist D q₁ q₂ = shapeL2Dist D q₂ q₁ := by
  simp only [shapeL2Dist_def, norm_sub_rev]

/-- Connection between `shapeL2Dist` and Mathlib's `MeasureTheory.lpNorm` at exponent `2`. -/
theorem shapeL2Dist_eq_lpNorm_sub {D : Set (ℝ × ℝ)}
    {q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hq : AEStronglyMeasurable (q₁ - q₂) (volume.restrict D)) :
    shapeL2Dist D q₁ q₂ = lpNorm (q₁ - q₂) 2 (volume.restrict D) := by
  have h2 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have htop : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  rw [shapeL2Dist_def, lpNorm_eq_integral_norm_rpow_toReal h2 htop hq]
  have htoReal : (2 : ℝ≥0∞).toReal = 2 := by norm_num
  rw [htoReal, Real.sqrt_eq_rpow]
  congr 1
  · refine integral_congr_ae (Filter.Eventually.of_forall fun p ↦ ?_)
    change ‖q₁ p - q₂ p‖ ^ 2 = ‖(q₁ - q₂) p‖ ^ (2 : ℝ)
    rw [Pi.sub_apply, Real.rpow_two]
  · norm_num

/-- Minkowski triangle inequality for `shapeL2Dist` on `L²(D)`. -/
theorem shapeL2Dist_triangle {D : Set (ℝ × ℝ)}
    {q₁ q₂ q₃ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hq₁ : MemLp q₁ 2 (volume.restrict D))
    (hq₂ : MemLp q₂ 2 (volume.restrict D))
    (hq₃ : MemLp q₃ 2 (volume.restrict D)) :
    shapeL2Dist D q₁ q₃ ≤ shapeL2Dist D q₁ q₂ + shapeL2Dist D q₂ q₃ := by
  have h13 := hq₁.sub hq₃
  have h12 := hq₁.sub hq₂
  have h23 := hq₂.sub hq₃
  rw [shapeL2Dist_eq_lpNorm_sub h13.aestronglyMeasurable,
    shapeL2Dist_eq_lpNorm_sub h12.aestronglyMeasurable,
    shapeL2Dist_eq_lpNorm_sub h23.aestronglyMeasurable]
  have heq : q₁ - q₃ = (q₁ - q₂) + (q₂ - q₃) := by ext p; simp
  rw [heq]
  exact lpNorm_add_le h12 (by norm_num)

/-- Squared `L²` invariance under reparametrization:
`∬_E ‖(q₁, h) - (q₂, h)‖² = ∬_D ‖q₁ - q₂‖²` whenever `h : E → D` is a differentiable bijection
with nonnegative Jacobian determinant on `E`. -/
theorem integral_norm_sq_reparamAct_sub (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    {h : ℝ × ℝ → ℝ × ℝ} {D E : Set (ℝ × ℝ)}
    (hEm : MeasurableSet E) (hh : DifferentiableOn ℝ h E)
    (hbij : BijOn h E D) (hjac : ∀ p ∈ E, 0 ≤ jacobianDet h E p) :
    ∫ p in E, ‖reparamAct q₁ h E p - reparamAct q₂ h E p‖ ^ 2 =
      ∫ q in D, ‖q₁ q - q₂ q‖ ^ 2 := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hfderiv : ∀ p ∈ E, HasFDerivWithinAt h (fderivWithin ℝ h E p) E p :=
    fun p hp ↦ (hh p hp).hasFDerivWithinAt
  have hcongr : EqOn (fun p ↦ ‖reparamAct q₁ h E p - reparamAct q₂ h E p‖ ^ 2)
      (fun p ↦ |(fderivWithin ℝ h E p).det| • ‖q₁ (h p) - q₂ (h p)‖ ^ 2) E := by
    intro p hp
    change ‖reparamAct q₁ h E p - reparamAct q₂ h E p‖ ^ 2 =
      |(fderivWithin ℝ h E p).det| • ‖q₁ (h p) - q₂ (h p)‖ ^ 2
    rw [reparamAct_def, reparamAct_def, ← smul_sub, norm_smul,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt (hjac p hp),
      ← jacobianDet_def, abs_of_nonneg (hjac p hp), smul_eq_mul]
  calc
    ∫ p in E, ‖reparamAct q₁ h E p - reparamAct q₂ h E p‖ ^ 2
        = ∫ p in E, |(fderivWithin ℝ h E p).det| • ‖q₁ (h p) - q₂ (h p)‖ ^ 2 :=
        setIntegral_congr_fun hEm hcongr
    _ = ∫ q in h '' E, ‖q₁ q - q₂ q‖ ^ 2 :=
        (integral_image_eq_integral_abs_det_fderiv_smul volume hEm hfderiv hbij.injOn
          (fun q ↦ ‖q₁ q - q₂ q‖ ^ 2)).symm
    _ = ∫ q in D, ‖q₁ q - q₂ q‖ ^ 2 := by
        rw [hbij.image_eq]

/-- **`L²` isometry of reparametrization on shape functions**:
`‖(q₁, h) - (q₂, h)‖_{2, E} = ‖q₁ - q₂‖_{2, D}`. -/
theorem shapeL2Dist_reparamAct (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    {h : ℝ × ℝ → ℝ × ℝ} {D E : Set (ℝ × ℝ)}
    (hEm : MeasurableSet E) (hh : DifferentiableOn ℝ h E)
    (hbij : BijOn h E D) (hjac : ∀ p ∈ E, 0 ≤ jacobianDet h E p) :
    shapeL2Dist E (reparamAct q₁ h E) (reparamAct q₂ h E) = shapeL2Dist D q₁ q₂ := by
  rw [shapeL2Dist_def, shapeL2Dist_def, integral_norm_sq_reparamAct_sub q₁ q₂ hEm hh hbij hjac]

/-- **`L²` isometry for reparametrized surface shape functions**: if `c₁, c₂` parametrize
surfaces on `D` and `h : E → D` is an orientation-preserving differentiable bijection, then the
shape functions of `c₁ ∘ h` and `c₂ ∘ h` on `E` have the same `L²` distance as those of `c₁` and
`c₂` on `D`. -/
theorem shapeL2Dist_surfaceShapeFunction_comp
    {c₁ c₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {h : ℝ × ℝ → ℝ × ℝ} {D E : Set (ℝ × ℝ)}
    (hEm : MeasurableSet E) (hE : UniqueDiffOn ℝ E)
    (hh : DifferentiableOn ℝ h E)
    (hc₁ : DifferentiableOn ℝ c₁ D) (hc₂ : DifferentiableOn ℝ c₂ D)
    (hbij : BijOn h E D) (hjac : ∀ p ∈ E, 0 ≤ jacobianDet h E p) :
    shapeL2Dist E (surfaceShapeFunction (c₁ ∘ h) E) (surfaceShapeFunction (c₂ ∘ h) E) =
      shapeL2Dist D (surfaceShapeFunction c₁ D) (surfaceShapeFunction c₂ D) := by
  have hq₁ := surfaceShapeFunction_comp_on hh hc₁ hbij.mapsTo hE hjac
  have hq₂ := surfaceShapeFunction_comp_on hh hc₂ hbij.mapsTo hE hjac
  have hcongr : EqOn
      (fun p ↦ ‖surfaceShapeFunction (c₁ ∘ h) E p - surfaceShapeFunction (c₂ ∘ h) E p‖ ^ 2)
      (fun p ↦ ‖reparamAct (surfaceShapeFunction c₁ D) h E p -
        reparamAct (surfaceShapeFunction c₂ D) h E p‖ ^ 2) E := by
    intro p hp
    change ‖surfaceShapeFunction (c₁ ∘ h) E p - surfaceShapeFunction (c₂ ∘ h) E p‖ ^ 2 = _
    rw [hq₁ hp, hq₂ hp]
  rw [shapeL2Dist_def, setIntegral_congr_fun hEm hcongr, ← shapeL2Dist_def,
    shapeL2Dist_reparamAct _ _ hEm hh hbij hjac]

/-- Reparametrizing preserves `MemLp · 2` on the restricted Lebesgue measure. -/
theorem memLp_two_reparamAct {q : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {h : ℝ × ℝ → ℝ × ℝ} {D E : Set (ℝ × ℝ)}
    (hEm : MeasurableSet E) (hh : DifferentiableOn ℝ h E)
    (hbij : BijOn h E D) (hjac : ∀ p ∈ E, 0 ≤ jacobianDet h E p)
    (hq : MemLp q 2 (volume.restrict D)) :
    MemLp (reparamAct q h E) 2 (volume.restrict E) := by
  let _ : Measure.IsAddHaarMeasure (volume : Measure (ℝ × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have hfderiv : ∀ p ∈ E, HasFDerivWithinAt h (fderivWithin ℝ h E p) E p :=
    fun p hp ↦ (hh p hp).hasFDerivWithinAt
  have hq_int : IntegrableOn (fun x ↦ ‖q x‖ ^ 2) (h '' E) volume := by
    rw [hbij.image_eq]
    exact (memLp_two_iff_integrable_sq_norm hq.aestronglyMeasurable).mp hq
  have hintE := (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hEm hfderiv
    hbij.injOn (fun x ↦ ‖q x‖ ^ 2)).mp hq_int
  have hcongr : EqOn (fun p ↦ |(fderivWithin ℝ h E p).det| • ‖q (h p)‖ ^ 2)
      (fun p ↦ ‖reparamAct q h E p‖ ^ 2) E := by
    intro p hp
    change |(fderivWithin ℝ h E p).det| • ‖q (h p)‖ ^ 2 = ‖reparamAct q h E p‖ ^ 2
    rw [reparamAct_def, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
      Real.sq_sqrt (hjac p hp), ← jacobianDet_def, abs_of_nonneg (hjac p hp), smul_eq_mul]
  have hint_norm : Integrable (fun p ↦ ‖reparamAct q h E p‖ ^ 2) (volume.restrict E) :=
    hintE.congr_fun hcongr hEm
  have hmap := restrict_map_withDensity_abs_det_fderiv_eq_addHaar volume hEm hfderiv hbij.injOn
  have hemb := measurableEmbedding_of_fderivWithin hEm hfderiv hbij.injOn
  have hq_pull : AEStronglyMeasurable (q ∘ E.domRestrict h)
      (Measure.comap Subtype.val
        (volume.withDensity fun x ↦ ENNReal.ofReal |(fderivWithin ℝ h E x).det|)) := by
    refine hemb.aestronglyMeasurable_map_iff.mp ?_
    rw [hmap, hbij.image_eq]
    exact hq.aestronglyMeasurable
  have hq_wd : AEStronglyMeasurable (fun p ↦ q (h p))
      ((volume.restrict E).withDensity fun x ↦ ENNReal.ofReal |(fderivWithin ℝ h E x).det|) := by
    rw [← restrict_withDensity hEm, ← map_comap_subtype_coe hEm]
    exact (MeasurableEmbedding.subtype_coe hEm).aestronglyMeasurable_map_iff.mpr hq_pull
  have hnn : AEMeasurable (fun x ↦ Real.toNNReal |(fderivWithin ℝ h E x).det|)
      (volume.restrict E) :=
    aemeasurable_toNNReal_abs_det_fderivWithin volume hEm hfderiv
  let ρ : ℝ × ℝ → ℝ≥0 := hnn.mk _
  have hρ_meas : Measurable ρ := hnn.measurable_mk
  have hρ_ae : (fun x ↦ Real.toNNReal |(fderivWithin ℝ h E x).det|) =ᵐ[volume.restrict E] ρ :=
    hnn.ae_eq_mk
  have hwd_eq :
      ((volume.restrict E).withDensity fun x ↦ ENNReal.ofReal |(fderivWithin ℝ h E x).det|) =
        (volume.restrict E).withDensity (fun x ↦ (ρ x : ℝ≥0∞)) := by
    refine withDensity_congr_ae ?_
    filter_upwards [hρ_ae] with x hx
    rw [← hx, ENNReal.ofReal]
  rw [hwd_eq] at hq_wd
  have hsmul_meas : AEStronglyMeasurable (fun x ↦ (ρ x : ℝ) • q (h x)) (volume.restrict E) :=
    (aestronglyMeasurable_withDensity_iff hρ_meas).mp hq_wd
  have hinv_meas : Measurable (fun x ↦ (Real.sqrt (ρ x : ℝ))⁻¹) :=
    (Real.continuous_sqrt.measurable.comp hρ_meas.coe_nnreal_real).inv
  have hrep_meas : AEStronglyMeasurable (reparamAct q h E) (volume.restrict E) := by
    refine (hinv_meas.aestronglyMeasurable.smul hsmul_meas).congr ?_
    filter_upwards [hρ_ae, ae_restrict_mem hEm] with x hx hxE
    change (Real.sqrt (ρ x : ℝ))⁻¹ • ((ρ x : ℝ) • q (h x)) =
      Real.sqrt (jacobianDet h E x) • q (h x)
    have hρx : (ρ x : ℝ) = jacobianDet h E x := by
      have h1 : (Real.toNNReal |(fderivWithin ℝ h E x).det| : ℝ) = (ρ x : ℝ) :=
        congrArg NNReal.toReal hx
      rw [← h1, Real.coe_toNNReal _ (abs_nonneg _), ← jacobianDet_def,
        abs_of_nonneg (hjac x hxE)]
    rw [hρx, smul_smul]
    by_cases hj : jacobianDet h E x = 0
    · simp [hj]
    · have hpos : 0 < jacobianDet h E x := (hjac x hxE).lt_of_ne' hj
      have hsq : Real.sqrt (jacobianDet h E x) * Real.sqrt (jacobianDet h E x) =
          jacobianDet h E x := Real.mul_self_sqrt hpos.le
      have hne : Real.sqrt (jacobianDet h E x) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      congr 1
      calc
        (Real.sqrt (jacobianDet h E x))⁻¹ * jacobianDet h E x
            = (Real.sqrt (jacobianDet h E x))⁻¹ *
                (Real.sqrt (jacobianDet h E x) * Real.sqrt (jacobianDet h E x)) := by
              rw [hsq]
        _ = Real.sqrt (jacobianDet h E x) := inv_mul_cancel_left₀ hne _
  exact (memLp_two_iff_integrable_sq_norm hrep_meas).mpr hint_norm

/-! ### Section 4: `SO(3)` rotation action, Cross-Product Lemma, and Commutativity -/

/-- Action of a rotation matrix `R ∈ SO(3)` on `EuclideanSpace ℝ (Fin 3)` via
`Matrix.toEuclideanLin`. -/
noncomputable def rotateVec (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanLin (R : Matrix (Fin 3) (Fin 3) ℝ) x

theorem rotateVec_def (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    rotateVec R x = Matrix.toEuclideanLin (R : Matrix (Fin 3) (Fin 3) ℝ) x := by
  rfl

@[simp]
theorem ofLp_rotateVec (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    WithLp.ofLp (rotateVec R x) = (R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ WithLp.ofLp x := by
  simp [rotateVec_def, Matrix.toLpLin_apply]

@[simp]
theorem rotateVec_zero (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    rotateVec R 0 = 0 :=
  map_zero _

@[simp]
theorem rotateVec_add (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    rotateVec R (x + y) = rotateVec R x + rotateVec R y :=
  map_add _ x y

@[simp]
theorem rotateVec_sub (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    rotateVec R (x - y) = rotateVec R x - rotateVec R y :=
  map_sub _ x y

@[simp]
theorem rotateVec_neg (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    rotateVec R (-x) = -rotateVec R x :=
  map_neg _ x

@[simp]
theorem rotateVec_smul (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    rotateVec R (a • x) = a • rotateVec R x :=
  map_smul _ a x

@[simp]
theorem rotateVec_one (x : EuclideanSpace ℝ (Fin 3)) :
    rotateVec 1 x = x := by
  ext i
  simp

@[simp]
theorem rotateVec_mul (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    rotateVec (R₁ * R₂) x = rotateVec R₁ (rotateVec R₂ x) := by
  ext i
  simp [Matrix.mulVec_mulVec]

@[simp]
theorem rotateVec_inv_apply (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    rotateVec R⁻¹ (rotateVec R x) = x := by
  rw [← rotateVec_mul, inv_mul_cancel, rotateVec_one]

@[simp]
theorem rotateVec_apply_inv (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    rotateVec R (rotateVec R⁻¹ x) = x := by
  rw [← rotateVec_mul, mul_inv_cancel, rotateVec_one]

/-- Rotations in `SO(3)` preserve the Euclidean inner product on `EuclideanSpace ℝ (Fin 3)`. -/
@[simp]
theorem inner_rotateVec (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (rotateVec R x) (rotateVec R y) = inner ℝ x y := by
  have horth : (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (R : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    have hmem := (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1
    rwa [Matrix.mem_orthogonalGroup_iff'] at hmem
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, ofLp_rotateVec]
  change dotProduct ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ WithLp.ofLp y)
    ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ WithLp.ofLp x) =
    dotProduct (WithLp.ofLp y) (WithLp.ofLp x)
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, horth, Matrix.vecMul_one]

/-- Rotations in `SO(3)` preserve the Euclidean `L²` norm on `EuclideanSpace ℝ (Fin 3)`. -/
@[simp]
theorem norm_rotateVec (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    ‖rotateVec R x‖ = ‖x‖ := by
  rw [norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner, inner_rotateVec]

/-- Bundled continuous linear map for `rotateVec R`. -/
noncomputable def rotateCLM (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (Matrix.toEuclideanLin (R : Matrix (Fin 3) (Fin 3) ℝ)).toContinuousLinearMap

@[simp]
theorem rotateCLM_apply (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    rotateCLM R x = rotateVec R x := by
  rfl

/-- **Rotations preserve the Euclidean cross product**: for `R ∈ SO(3)` and `x, y ∈ ℝ³`,
`R (x × y) = (R x) × (R y)`. -/
theorem rotateVec_euclidCross (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (x y : EuclideanSpace ℝ (Fin 3)) :
    rotateVec R (euclidCross x y) = euclidCross (rotateVec R x) (rotateVec R y) := by
  ext i
  simp only [ofLp_rotateVec, ofLp_euclidCross]
  exact congr_fun (Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup R.2
    (WithLp.ofLp x) (WithLp.ofLp y)).symm i

/-- **`L²` rotational isometry**: rotating two functions by `R ∈ SO(3)` preserves `shapeL2Dist`. -/
@[simp]
theorem shapeL2Dist_rotateVec (D : Set (ℝ × ℝ)) (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    shapeL2Dist D (fun p ↦ rotateVec R (q₁ p)) (fun p ↦ rotateVec R (q₂ p)) =
      shapeL2Dist D q₁ q₂ := by
  simp only [shapeL2Dist_def, ← rotateVec_sub, norm_rotateVec]

/-- Rotating preserves `MemLp · 2`. -/
theorem memLp_two_rotateVec {D : Set (ℝ × ℝ)} (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {q : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hq : MemLp q 2 (volume.restrict D)) :
    MemLp (fun p ↦ rotateVec R (q p)) 2 (volume.restrict D) :=
  (rotateCLM R).comp_memLp' hq

/-- Normal vector of a rotated surface `p ↦ R (c p)` equals `R (normalVec c D p)`. -/
theorem normalVec_rotate (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hc : DifferentiableWithinAt ℝ c D p) (hD : UniqueDiffWithinAt ℝ D p) :
    normalVec (fun x ↦ rotateVec R (c x)) D p = rotateVec R (normalVec c D p) := by
  have hcomp : (fun x ↦ rotateVec R (c x)) = (rotateCLM R) ∘ c := rfl
  have hfderiv : fderivWithin ℝ ((rotateCLM R) ∘ c) D p =
      (rotateCLM R).comp (fderivWithin ℝ c D p) := by
    rw [fderiv_comp_fderivWithin p (rotateCLM R).differentiableAt hc hD,
      (rotateCLM R).fderiv]
  rw [normalVec_def, partialU_def, partialV_def, hcomp, hfderiv]
  simp only [ContinuousLinearMap.comp_apply, rotateCLM_apply, ← rotateVec_euclidCross,
    ← partialU_def, ← partialV_def, ← normalVec_def]

/-- **Shape function of a rotated surface**: the shape function of `p ↦ R (c p)` on `D` at `p`
is `R (surfaceShapeFunction c D p)`. -/
theorem surfaceShapeFunction_rotate (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {c : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {D : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    (hc : DifferentiableWithinAt ℝ c D p) (hD : UniqueDiffWithinAt ℝ D p) :
    surfaceShapeFunction (fun x ↦ rotateVec R (c x)) D p =
      rotateVec R (surfaceShapeFunction c D p) := by
  rw [surfaceShapeFunction_def, normalVec_rotate R hc hD, norm_rotateVec, ← rotateVec_smul,
    ← surfaceShapeFunction_def]

/-- **Commutativity of `SO(3)` rotations and reparametrizations on shape functions**:
`(R q, h) = R (q, h)`. -/
theorem reparamAct_rotateVec (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (q : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (h : ℝ × ℝ → ℝ × ℝ)
    (E : Set (ℝ × ℝ)) (p : ℝ × ℝ) :
    reparamAct (fun x ↦ rotateVec R (q x)) h E p = rotateVec R (reparamAct q h E p) := by
  rw [reparamAct_def, reparamAct_def, rotateVec_smul]

/-! ### Orientation-preserving `C¹` diffeomorphisms `Σ₀(D)` and Elastic Shape Distance -/

/-- The group `Σ₀(D)` of orientation-preserving `C¹` homeomorphisms (diffeomorphisms) from a
planar domain `D` onto itself: `h` is `C¹` on `D`, maps `D` bijectively onto `D`, has strictly
positive Jacobian determinant on `D`, and admits a two-sided `C¹` inverse on `D`. -/
def IsOrientationPreservingC1Homeo (D : Set (ℝ × ℝ)) (h : ℝ × ℝ → ℝ × ℝ) : Prop :=
  ContDiffOn ℝ 1 h D ∧ BijOn h D D ∧ (∀ p ∈ D, 0 < jacobianDet h D p) ∧
    ∃ hInv : ℝ × ℝ → ℝ × ℝ, LeftInvOn hInv h D ∧ RightInvOn hInv h D ∧ ContDiffOn ℝ 1 hInv D

theorem isOrientationPreservingC1Homeo_iff (D : Set (ℝ × ℝ)) (h : ℝ × ℝ → ℝ × ℝ) :
    IsOrientationPreservingC1Homeo D h ↔
      ContDiffOn ℝ 1 h D ∧ BijOn h D D ∧ (∀ p ∈ D, 0 < jacobianDet h D p) ∧
        ∃ hInv : ℝ × ℝ → ℝ × ℝ, LeftInvOn hInv h D ∧ RightInvOn hInv h D ∧
          ContDiffOn ℝ 1 hInv D :=
  Iff.rfl

/-- Every orientation-preserving `C¹` homeomorphism on `D` is differentiable on `D`. -/
theorem IsOrientationPreservingC1Homeo.differentiableOn {D : Set (ℝ × ℝ)} {h : ℝ × ℝ → ℝ × ℝ}
    (hh : IsOrientationPreservingC1Homeo D h) :
    DifferentiableOn ℝ h D :=
  hh.1.differentiableOn_one

/-- The identity map belongs to `Σ₀(D)` for any unique-derivative domain `D`. -/
theorem isOrientationPreservingC1Homeo_id {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D) :
    IsOrientationPreservingC1Homeo D id := by
  refine ⟨contDiffOn_id, bijOn_id D, fun p hp ↦ ?_, id, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    contDiffOn_id⟩
  rw [jacobianDet_id (hD p hp)]
  exact zero_lt_one

/-- `Σ₀(D)` is closed under composition on unique-derivative domains. -/
theorem IsOrientationPreservingC1Homeo.comp {D : Set (ℝ × ℝ)} {h₁ h₂ : ℝ × ℝ → ℝ × ℝ}
    (hh₁ : IsOrientationPreservingC1Homeo D h₁) (hh₂ : IsOrientationPreservingC1Homeo D h₂)
    (hD : UniqueDiffOn ℝ D) :
    IsOrientationPreservingC1Homeo D (h₁ ∘ h₂) := by
  obtain ⟨hc₁, hbij₁, hjac₁, hInv₁, hL₁, hR₁, hcInv₁⟩ := hh₁
  obtain ⟨hc₂, hbij₂, hjac₂, hInv₂, hL₂, hR₂, hcInv₂⟩ := hh₂
  have hdiff₁ := hc₁.differentiableOn_one
  have hdiff₂ := hc₂.differentiableOn_one
  have hmapsInv₁ : MapsTo hInv₁ D D := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hbij₁.surjOn hy
    rw [hL₁ hx]
    exact hx
  refine ⟨hc₁.comp hc₂ hbij₂.mapsTo, hbij₁.comp hbij₂, fun p hp ↦ ?_, hInv₂ ∘ hInv₁,
    hL₂.comp hL₁ hbij₂.mapsTo, hR₂.comp hR₁ hmapsInv₁, hcInv₂.comp hcInv₁ hmapsInv₁⟩
  rw [jacobianDet_comp (hdiff₂ p hp) (hdiff₁ (h₂ p) (hbij₂.mapsTo hp)) hbij₂.mapsTo (hD p hp)]
  exact mul_pos (hjac₁ (h₂ p) (hbij₂.mapsTo hp)) (hjac₂ p hp)

/-- Every `h ∈ Σ₀(D)` has an inverse `hInv ∈ Σ₀(D)` on a unique-derivative domain `D`. -/
theorem IsOrientationPreservingC1Homeo.exists_inv {D : Set (ℝ × ℝ)} {h : ℝ × ℝ → ℝ × ℝ}
    (hh : IsOrientationPreservingC1Homeo D h) (hD : UniqueDiffOn ℝ D) :
    ∃ hInv : ℝ × ℝ → ℝ × ℝ, LeftInvOn hInv h D ∧ RightInvOn hInv h D ∧
      IsOrientationPreservingC1Homeo D hInv := by
  obtain ⟨hc, hbij, hjac, hInv, hL, hR, hcInv⟩ := hh
  have hdiff := hc.differentiableOn_one
  have hdiffInv := hcInv.differentiableOn_one
  have hmapsInv : MapsTo hInv D D := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy
    rw [hL hx]
    exact hx
  have hbijInv : BijOn hInv D D := by
    refine ⟨hmapsInv, ?_, ?_⟩
    · intro y₁ hy₁ y₂ hy₂ heq
      rw [← hR hy₁, ← hR hy₂, heq]
    · intro x hx
      exact ⟨h x, hbij.mapsTo hx, hL hx⟩
  refine ⟨hInv, hL, hR, hcInv, hbijInv, ?_, h, hR, hL, hc⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy
  rw [jacobianDet_inv hx hbij.mapsTo hL (hdiff x hx) (hdiffInv (h x) (hbij.mapsTo hx))
    (hD x hx) (hjac x hx).ne']
  exact inv_pos.mpr (hjac x hx)

/-- Elastic shape distance without rotations:
`inf_{h ∈ Σ₀(D)} ‖q₁ - (q₂, h)‖_{2, D}`. -/
noncomputable def elasticShapeDistNoRot (D : Set (ℝ × ℝ))
    (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sInf {d : ℝ | ∃ h : ℝ × ℝ → ℝ × ℝ, IsOrientationPreservingC1Homeo D h ∧
    d = shapeL2Dist D q₁ (reparamAct q₂ h D)}

theorem elasticShapeDistNoRot_def (D : Set (ℝ × ℝ))
    (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    elasticShapeDistNoRot D q₁ q₂ =
      sInf {d : ℝ | ∃ h : ℝ × ℝ → ℝ × ℝ, IsOrientationPreservingC1Homeo D h ∧
        d = shapeL2Dist D q₁ (reparamAct q₂ h D)} := by
  rfl

/-- Full elastic shape distance over rotations `R ∈ SO(3)` and reparametrizations `h ∈ Σ₀(D)`:
`dist(S₁, S₂) = inf_{R ∈ SO(3), h ∈ Σ₀(D)} ‖q₁ - R (q₂, h)‖_{2, D}`. -/
noncomputable def elasticShapeDist (D : Set (ℝ × ℝ))
    (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  sInf {d : ℝ | ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
    ∃ h : ℝ × ℝ → ℝ × ℝ, IsOrientationPreservingC1Homeo D h ∧
      d = shapeL2Dist D q₁ (fun p ↦ rotateVec R (reparamAct q₂ h D p))}

theorem elasticShapeDist_def (D : Set (ℝ × ℝ))
    (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    elasticShapeDist D q₁ q₂ =
      sInf {d : ℝ | ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        ∃ h : ℝ × ℝ → ℝ × ℝ, IsOrientationPreservingC1Homeo D h ∧
          d = shapeL2Dist D q₁ (fun p ↦ rotateVec R (reparamAct q₂ h D p))} := by
  rfl

private theorem bddBelow_elasticShapeDistNoRot_set (D : Set (ℝ × ℝ))
    (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    BddBelow {d : ℝ | ∃ h : ℝ × ℝ → ℝ × ℝ, IsOrientationPreservingC1Homeo D h ∧
      d = shapeL2Dist D q₁ (reparamAct q₂ h D)} := by
  refine ⟨0, ?_⟩
  rintro d ⟨h, -, rfl⟩
  exact shapeL2Dist_nonneg _ _ _

private theorem bddBelow_elasticShapeDist_set (D : Set (ℝ × ℝ))
    (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    BddBelow {d : ℝ | ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
      ∃ h : ℝ × ℝ → ℝ × ℝ, IsOrientationPreservingC1Homeo D h ∧
        d = shapeL2Dist D q₁ (fun p ↦ rotateVec R (reparamAct q₂ h D p))} := by
  refine ⟨0, ?_⟩
  rintro d ⟨R, h, -, rfl⟩
  exact shapeL2Dist_nonneg _ _ _

/-- Upper bound on `elasticShapeDistNoRot` for any candidate `h ∈ Σ₀(D)`. -/
theorem elasticShapeDistNoRot_le {D : Set (ℝ × ℝ)}
    (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) {h : ℝ × ℝ → ℝ × ℝ}
    (hh : IsOrientationPreservingC1Homeo D h) :
    elasticShapeDistNoRot D q₁ q₂ ≤ shapeL2Dist D q₁ (reparamAct q₂ h D) :=
  csInf_le (bddBelow_elasticShapeDistNoRot_set D q₁ q₂) ⟨h, hh, rfl⟩

/-- Upper bound on `elasticShapeDist` for any candidate `R ∈ SO(3)` and `h ∈ Σ₀(D)`. -/
theorem elasticShapeDist_le {D : Set (ℝ × ℝ)}
    (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) {h : ℝ × ℝ → ℝ × ℝ}
    (hh : IsOrientationPreservingC1Homeo D h) :
    elasticShapeDist D q₁ q₂ ≤
      shapeL2Dist D q₁ (fun p ↦ rotateVec R (reparamAct q₂ h D p)) :=
  csInf_le (bddBelow_elasticShapeDist_set D q₁ q₂) ⟨R, h, hh, rfl⟩

/-- `elasticShapeDistNoRot` is nonnegative. -/
theorem elasticShapeDistNoRot_nonneg {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ elasticShapeDistNoRot D q₁ q₂ := by
  refine le_csInf ⟨_, ⟨id, isOrientationPreservingC1Homeo_id hD, rfl⟩⟩ ?_
  rintro d ⟨h, -, rfl⟩
  exact shapeL2Dist_nonneg _ _ _

/-- `elasticShapeDist` is nonnegative. -/
theorem elasticShapeDist_nonneg {D : Set (ℝ × ℝ)} (hD : UniqueDiffOn ℝ D)
    (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ elasticShapeDist D q₁ q₂ := by
  refine le_csInf ⟨_, ⟨1, id, isOrientationPreservingC1Homeo_id hD, rfl⟩⟩ ?_
  rintro d ⟨R, h, -, rfl⟩
  exact shapeL2Dist_nonneg _ _ _

/-- Self-distance under `elasticShapeDistNoRot` is `0`. -/
@[simp]
theorem elasticShapeDistNoRot_self {D : Set (ℝ × ℝ)} (hDm : MeasurableSet D)
    (hD : UniqueDiffOn ℝ D) (q : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    elasticShapeDistNoRot D q q = 0 := by
  refine le_antisymm ?_ (elasticShapeDistNoRot_nonneg hD q q)
  have hle := elasticShapeDistNoRot_le q q (isOrientationPreservingC1Homeo_id hD)
  have heq : shapeL2Dist D q (reparamAct q id D) = 0 := by
    rw [shapeL2Dist_def]
    have hzero : EqOn (fun p ↦ ‖q p - reparamAct q id D p‖ ^ 2) (fun _ ↦ 0) D := by
      intro p hp
      change ‖q p - reparamAct q id D p‖ ^ 2 = 0
      rw [reparamAct_id q (hD p hp), sub_self, norm_zero, sq, mul_zero]
    rw [setIntegral_congr_fun hDm hzero, integral_zero, Real.sqrt_zero]
  linarith

/-- Self-distance under `elasticShapeDist` is `0`. -/
@[simp]
theorem elasticShapeDist_self {D : Set (ℝ × ℝ)} (hDm : MeasurableSet D)
    (hD : UniqueDiffOn ℝ D) (q : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    elasticShapeDist D q q = 0 := by
  refine le_antisymm ?_ (elasticShapeDist_nonneg hD q q)
  have hle := elasticShapeDist_le q q 1 (isOrientationPreservingC1Homeo_id hD)
  have heq : shapeL2Dist D q (fun p ↦ rotateVec 1 (reparamAct q id D p)) = 0 := by
    rw [shapeL2Dist_def]
    have hzero : EqOn (fun p ↦ ‖q p - rotateVec 1 (reparamAct q id D p)‖ ^ 2) (fun _ ↦ 0) D := by
      intro p hp
      change ‖q p - rotateVec 1 (reparamAct q id D p)‖ ^ 2 = 0
      rw [rotateVec_one, reparamAct_id q (hD p hp), sub_self, norm_zero, sq, mul_zero]
    rw [setIntegral_congr_fun hDm hzero, integral_zero, Real.sqrt_zero]
  linarith

/-- Symmetry of `elasticShapeDistNoRot`. -/
theorem elasticShapeDistNoRot_comm {D : Set (ℝ × ℝ)} (hDm : MeasurableSet D)
    (hD : UniqueDiffOn ℝ D) (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    elasticShapeDistNoRot D q₁ q₂ = elasticShapeDistNoRot D q₂ q₁ := by
  have aux : ∀ a b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      elasticShapeDistNoRot D b a ≤ elasticShapeDistNoRot D a b := by
    intro a b
    refine le_csInf ⟨_, ⟨id, isOrientationPreservingC1Homeo_id hD, rfl⟩⟩ ?_
    rintro d ⟨h, hh, rfl⟩
    obtain ⟨hInv, hL, hR, hhInv⟩ := hh.exists_inv hD
    have hdiffInv := hhInv.differentiableOn
    have hdiff := hh.differentiableOn
    have hcongr : EqOn
        (fun p ↦ ‖reparamAct a hInv D p - reparamAct (reparamAct b h D) hInv D p‖ ^ 2)
        (fun p ↦ ‖b p - reparamAct a hInv D p‖ ^ 2) D := by
      intro p hp
      change ‖reparamAct a hInv D p - reparamAct (reparamAct b h D) hInv D p‖ ^ 2 =
        ‖b p - reparamAct a hInv D p‖ ^ 2
      rw [reparamAct_inv b hh.2.1.mapsTo hhInv.2.1.mapsTo hL hR hdiff hdiffInv hD hh.2.2.1 p hp,
        norm_sub_rev]
    have hdist_eq : shapeL2Dist D a (reparamAct b h D) =
        shapeL2Dist D b (reparamAct a hInv D) := by
      rw [← shapeL2Dist_reparamAct a (reparamAct b h D) hDm hdiffInv hhInv.2.1
        (fun p hp ↦ (hhInv.2.2.1 p hp).le), shapeL2Dist_def,
        setIntegral_congr_fun hDm hcongr, ← shapeL2Dist_def]
    rw [hdist_eq]
    exact elasticShapeDistNoRot_le b a hhInv
  exact le_antisymm (aux q₂ q₁) (aux q₁ q₂)

/-- Dual rotation identity: rotating the second reparametrized shape function by `R` has the same
`L²` distance to `q₁` as rotating `q₁` by `R⁻¹`. -/
theorem shapeL2Dist_rotateVec_right_eq_left (D : Set (ℝ × ℝ))
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (h : ℝ × ℝ → ℝ × ℝ) :
    shapeL2Dist D q₁ (fun p ↦ rotateVec R (reparamAct q₂ h D p)) =
      shapeL2Dist D (fun p ↦ rotateVec R⁻¹ (q₁ p)) (reparamAct q₂ h D) := by
  rw [← shapeL2Dist_rotateVec D R⁻¹ q₁ (fun p ↦ rotateVec R (reparamAct q₂ h D p))]
  simp only [rotateVec_inv_apply]

/-- Left-rotation reformulation of `elasticShapeDist`: minimizing `‖q₁ - R (q₂, h)‖_{2, D}` over
`R ∈ SO(3)` and `h ∈ Σ₀(D)` is equivalent to minimizing `‖R q₁ - (q₂, h)‖_{2, D}` (rotating the
first surface while reparametrizing the second). -/
theorem elasticShapeDist_eq_sInf_rotate_left (D : Set (ℝ × ℝ))
    (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    elasticShapeDist D q₁ q₂ =
      sInf {d : ℝ | ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        ∃ h : ℝ × ℝ → ℝ × ℝ, IsOrientationPreservingC1Homeo D h ∧
          d = shapeL2Dist D (fun p ↦ rotateVec R (q₁ p)) (reparamAct q₂ h D)} := by
  rw [elasticShapeDist_def]
  congr 1
  ext d
  constructor
  · rintro ⟨R, h, hh, rfl⟩
    exact ⟨R⁻¹, h, hh, shapeL2Dist_rotateVec_right_eq_left D R q₁ q₂ h⟩
  · rintro ⟨R, h, hh, rfl⟩
    refine ⟨R⁻¹, h, hh, ?_⟩
    rw [shapeL2Dist_rotateVec_right_eq_left, inv_inv]

/-- Symmetry of `elasticShapeDist`. -/
theorem elasticShapeDist_comm {D : Set (ℝ × ℝ)} (hDm : MeasurableSet D)
    (hD : UniqueDiffOn ℝ D) (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    elasticShapeDist D q₁ q₂ = elasticShapeDist D q₂ q₁ := by
  have aux : ∀ a b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      elasticShapeDist D b a ≤ elasticShapeDist D a b := by
    intro a b
    refine le_csInf ⟨_, ⟨1, id, isOrientationPreservingC1Homeo_id hD, rfl⟩⟩ ?_
    rintro d ⟨R, h, hh, rfl⟩
    obtain ⟨hInv, hL, hR, hhInv⟩ := hh.exists_inv hD
    have hdiffInv := hhInv.differentiableOn
    have hdiff := hh.differentiableOn
    have hstep1 : shapeL2Dist D a (fun p ↦ rotateVec R (reparamAct b h D p)) =
        shapeL2Dist D (fun p ↦ rotateVec R⁻¹ (a p)) (reparamAct b h D) :=
      shapeL2Dist_rotateVec_right_eq_left D R a b h
    have hstep2 : shapeL2Dist D (fun p ↦ rotateVec R⁻¹ (a p)) (reparamAct b h D) =
        shapeL2Dist D (reparamAct (fun p ↦ rotateVec R⁻¹ (a p)) hInv D)
          (reparamAct (reparamAct b h D) hInv D) :=
      (shapeL2Dist_reparamAct _ _ hDm hdiffInv hhInv.2.1
        (fun p hp ↦ (hhInv.2.2.1 p hp).le)).symm
    have hcongr : EqOn
        (fun p ↦ ‖reparamAct (fun x ↦ rotateVec R⁻¹ (a x)) hInv D p -
          reparamAct (reparamAct b h D) hInv D p‖ ^ 2)
        (fun p ↦ ‖b p - rotateVec R⁻¹ (reparamAct a hInv D p)‖ ^ 2) D := by
      intro p hp
      change ‖reparamAct (fun x ↦ rotateVec R⁻¹ (a x)) hInv D p -
        reparamAct (reparamAct b h D) hInv D p‖ ^ 2 =
        ‖b p - rotateVec R⁻¹ (reparamAct a hInv D p)‖ ^ 2
      rw [reparamAct_rotateVec,
        reparamAct_inv b hh.2.1.mapsTo hhInv.2.1.mapsTo hL hR hdiff hdiffInv hD hh.2.2.1 p hp,
        norm_sub_rev]
    rw [hstep1, hstep2, shapeL2Dist_def, setIntegral_congr_fun hDm hcongr, ← shapeL2Dist_def]
    exact elasticShapeDist_le b a R⁻¹ hhInv
  exact le_antisymm (aux q₂ q₁) (aux q₁ q₂)

/-- Triangle inequality for `elasticShapeDist` on `L²(D)`. -/
theorem elasticShapeDist_triangle {D : Set (ℝ × ℝ)} (hDm : MeasurableSet D)
    (hD : UniqueDiffOn ℝ D) {q₁ q₂ q₃ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hq₁ : MemLp q₁ 2 (volume.restrict D))
    (hq₂ : MemLp q₂ 2 (volume.restrict D))
    (hq₃ : MemLp q₃ 2 (volume.restrict D)) :
    elasticShapeDist D q₁ q₃ ≤ elasticShapeDist D q₁ q₂ + elasticShapeDist D q₂ q₃ := by
  have hmain : ∀ R₁ h₁, IsOrientationPreservingC1Homeo D h₁ →
      ∀ R₂ h₂, IsOrientationPreservingC1Homeo D h₂ →
        elasticShapeDist D q₁ q₃ ≤
          shapeL2Dist D q₁ (fun p ↦ rotateVec R₁ (reparamAct q₂ h₁ D p)) +
            shapeL2Dist D q₂ (fun p ↦ rotateVec R₂ (reparamAct q₃ h₂ D p)) := by
    intro R₁ h₁ hh₁ R₂ h₂ hh₂
    have hdiff₁ := hh₁.differentiableOn
    have hdiff₂ := hh₂.differentiableOn
    have hh₁₂ : IsOrientationPreservingC1Homeo D (h₂ ∘ h₁) := hh₂.comp hh₁ hD
    have hle := elasticShapeDist_le q₁ q₃ (R₁ * R₂) hh₁₂
    have hcongr : EqOn
        (fun p ↦ ‖q₁ p - rotateVec (R₁ * R₂) (reparamAct q₃ (h₂ ∘ h₁) D p)‖ ^ 2)
        (fun p ↦ ‖q₁ p - rotateVec R₁ (reparamAct (fun x ↦ rotateVec R₂ (reparamAct q₃ h₂ D x))
          h₁ D p)‖ ^ 2) D := by
      intro p hp
      change ‖q₁ p - rotateVec (R₁ * R₂) (reparamAct q₃ (h₂ ∘ h₁) D p)‖ ^ 2 =
        ‖q₁ p - rotateVec R₁ (reparamAct (fun x ↦ rotateVec R₂ (reparamAct q₃ h₂ D x))
          h₁ D p)‖ ^ 2
      rw [rotateVec_mul, reparamAct_rotateVec,
        reparamAct_comp q₃ (hdiff₁ p hp) (hdiff₂ (h₁ p) (hh₁.2.1.mapsTo hp))
          hh₁.2.1.mapsTo (hD p hp) (hh₂.2.2.1 _ (hh₁.2.1.mapsTo hp)).le]
    have hdist_eq :
        shapeL2Dist D q₁ (fun p ↦ rotateVec (R₁ * R₂) (reparamAct q₃ (h₂ ∘ h₁) D p)) =
          shapeL2Dist D q₁
            (fun p ↦ rotateVec R₁
              (reparamAct (fun x ↦ rotateVec R₂ (reparamAct q₃ h₂ D x)) h₁ D p)) := by
      rw [shapeL2Dist_def, setIntegral_congr_fun hDm hcongr, ← shapeL2Dist_def]
    have hmem_mid : MemLp (fun p ↦ rotateVec R₁ (reparamAct q₂ h₁ D p)) 2 (volume.restrict D) :=
      memLp_two_rotateVec R₁
        (memLp_two_reparamAct hDm hdiff₁ hh₁.2.1 (fun p hp ↦ (hh₁.2.2.1 p hp).le) hq₂)
    have hmem_rhs : MemLp
        (fun p ↦ rotateVec R₁
          (reparamAct (fun x ↦ rotateVec R₂ (reparamAct q₃ h₂ D x)) h₁ D p)) 2
        (volume.restrict D) :=
      memLp_two_rotateVec R₁
        (memLp_two_reparamAct hDm hdiff₁ hh₁.2.1 (fun p hp ↦ (hh₁.2.2.1 p hp).le)
          (memLp_two_rotateVec R₂
            (memLp_two_reparamAct hDm hdiff₂ hh₂.2.1 (fun p hp ↦ (hh₂.2.2.1 p hp).le) hq₃)))
    have htri := shapeL2Dist_triangle hq₁ hmem_mid hmem_rhs
    have hisom :
        shapeL2Dist D (fun p ↦ rotateVec R₁ (reparamAct q₂ h₁ D p))
          (fun p ↦ rotateVec R₁
            (reparamAct (fun x ↦ rotateVec R₂ (reparamAct q₃ h₂ D x)) h₁ D p)) =
          shapeL2Dist D q₂ (fun p ↦ rotateVec R₂ (reparamAct q₃ h₂ D p)) := by
      rw [shapeL2Dist_rotateVec,
        shapeL2Dist_reparamAct _ _ hDm hdiff₁ hh₁.2.1 (fun p hp ↦ (hh₁.2.2.1 p hp).le)]
    linarith [hle, hdist_eq, htri, hisom]
  have hstep1 : ∀ R₁ h₁, IsOrientationPreservingC1Homeo D h₁ →
      elasticShapeDist D q₁ q₃ -
        shapeL2Dist D q₁ (fun p ↦ rotateVec R₁ (reparamAct q₂ h₁ D p)) ≤
          elasticShapeDist D q₂ q₃ := by
    intro R₁ h₁ hh₁
    refine le_csInf ⟨_, ⟨1, id, isOrientationPreservingC1Homeo_id hD, rfl⟩⟩ ?_
    rintro d₂₃ ⟨R₂, h₂, hh₂, rfl⟩
    linarith [hmain R₁ h₁ hh₁ R₂ h₂ hh₂]
  have hstep2 : elasticShapeDist D q₁ q₃ - elasticShapeDist D q₂ q₃ ≤
      elasticShapeDist D q₁ q₂ := by
    refine le_csInf ⟨_, ⟨1, id, isOrientationPreservingC1Homeo_id hD, rfl⟩⟩ ?_
    rintro d₁₂ ⟨R₁, h₁, hh₁, rfl⟩
    linarith [hstep1 R₁ h₁ hh₁]
  linarith

/-- Rotating the second shape function leaves `elasticShapeDist` invariant. -/
theorem elasticShapeDist_rotateVec_right (D : Set (ℝ × ℝ))
    (R₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    elasticShapeDist D q₁ (fun p ↦ rotateVec R₀ (q₂ p)) = elasticShapeDist D q₁ q₂ := by
  rw [elasticShapeDist_def, elasticShapeDist_def]
  congr 1
  ext d
  constructor
  · rintro ⟨R, h, hh, rfl⟩
    refine ⟨R * R₀, h, hh, ?_⟩
    simp only [reparamAct_rotateVec, rotateVec_mul]
  · rintro ⟨R, h, hh, rfl⟩
    refine ⟨R * R₀⁻¹, h, hh, ?_⟩
    simp only [reparamAct_rotateVec, rotateVec_mul, rotateVec_inv_apply]

/-- Rotating the first shape function leaves `elasticShapeDist` invariant. -/
theorem elasticShapeDist_rotateVec_left (D : Set (ℝ × ℝ))
    (R₀ : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    elasticShapeDist D (fun p ↦ rotateVec R₀ (q₁ p)) q₂ = elasticShapeDist D q₁ q₂ := by
  rw [elasticShapeDist_eq_sInf_rotate_left, elasticShapeDist_eq_sInf_rotate_left]
  congr 1
  ext d
  constructor
  · rintro ⟨R, h, hh, rfl⟩
    refine ⟨R * R₀, h, hh, ?_⟩
    simp only [rotateVec_mul]
  · rintro ⟨R, h, hh, rfl⟩
    refine ⟨R * R₀⁻¹, h, hh, ?_⟩
    simp only [rotateVec_mul, rotateVec_inv_apply]

/-- Reparametrizing the second shape function by `h₀ ∈ Σ₀(D)` leaves `elasticShapeDist`
invariant. -/
theorem elasticShapeDist_reparamAct_right {D : Set (ℝ × ℝ)} (hDm : MeasurableSet D)
    (hD : UniqueDiffOn ℝ D) (q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    {h₀ : ℝ × ℝ → ℝ × ℝ} (hh₀ : IsOrientationPreservingC1Homeo D h₀) :
    elasticShapeDist D q₁ (reparamAct q₂ h₀ D) = elasticShapeDist D q₁ q₂ := by
  obtain ⟨hInv, hL, hR, hhInv⟩ := hh₀.exists_inv hD
  have hdiff₀ := hh₀.differentiableOn
  have hdiffInv := hhInv.differentiableOn
  have aux : ∀ (b : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) {g : ℝ × ℝ → ℝ × ℝ},
      IsOrientationPreservingC1Homeo D g →
        elasticShapeDist D q₁ b ≤ elasticShapeDist D q₁ (reparamAct b g D) := by
    intro b g hg
    have hdiff_g := hg.differentiableOn
    refine le_csInf ⟨_, ⟨1, id, isOrientationPreservingC1Homeo_id hD, rfl⟩⟩ ?_
    rintro d ⟨R, h, hh, rfl⟩
    have hdiff_h := hh.differentiableOn
    have hcongr : EqOn
        (fun p ↦ ‖q₁ p - rotateVec R (reparamAct (reparamAct b g D) h D p)‖ ^ 2)
        (fun p ↦ ‖q₁ p - rotateVec R (reparamAct b (g ∘ h) D p)‖ ^ 2) D := by
      intro p hp
      change ‖q₁ p - rotateVec R (reparamAct (reparamAct b g D) h D p)‖ ^ 2 = _
      rw [reparamAct_comp b (hdiff_h p hp) (hdiff_g (h p) (hh.2.1.mapsTo hp))
        hh.2.1.mapsTo (hD p hp) (hg.2.2.1 _ (hh.2.1.mapsTo hp)).le]
    rw [shapeL2Dist_def, setIntegral_congr_fun hDm hcongr, ← shapeL2Dist_def]
    exact elasticShapeDist_le q₁ b R (hg.comp hh hD)
  refine le_antisymm ?_ (aux q₂ hh₀)
  have h1 := aux (reparamAct q₂ h₀ D) hhInv
  have heq : elasticShapeDist D q₁ (reparamAct (reparamAct q₂ h₀ D) hInv D) =
      elasticShapeDist D q₁ q₂ := by
    rw [elasticShapeDist_def, elasticShapeDist_def]
    congr 1
    ext d
    refine exists_congr fun R ↦ exists_congr fun h ↦ and_congr_right fun hh ↦ ?_
    have hcongr : EqOn
        (fun p ↦ ‖q₁ p - rotateVec R
          (reparamAct (reparamAct (reparamAct q₂ h₀ D) hInv D) h D p)‖ ^ 2)
        (fun p ↦ ‖q₁ p - rotateVec R (reparamAct q₂ h D p)‖ ^ 2) D := by
      intro p hp
      change ‖q₁ p - rotateVec R
        (reparamAct (reparamAct (reparamAct q₂ h₀ D) hInv D) h D p)‖ ^ 2 = _
      rw [reparamAct_def (reparamAct (reparamAct q₂ h₀ D) hInv D),
        reparamAct_inv q₂ hh₀.2.1.mapsTo hhInv.2.1.mapsTo hL hR hdiff₀ hdiffInv hD hh₀.2.2.1
          (h p) (hh.2.1.mapsTo hp), ← reparamAct_def]
    rw [shapeL2Dist_def, setIntegral_congr_fun hDm hcongr, ← shapeL2Dist_def]
  linarith

/-! ### Fubini iterated integral on `unitSquare` -/

/-- **Fubini's theorem on the unit square**: for any `f : ℝ × ℝ → ℝ` integrable on
`unitSquare = [0, 1] × [0, 1]`,
`∬_{[0, 1] × [0, 1]} f(r, t) dr dt = ∫_0^1 (∫_0^1 f(r, t) dr) dt`. -/
theorem setIntegral_unitSquare_eq_intervalIntegral {f : ℝ × ℝ → ℝ}
    (hf : IntegrableOn f unitSquare) :
    ∫ p in unitSquare, f p = ∫ t in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1, f (r, t) := by
  have hprod : (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod (volume : Measure ℝ) :=
    Measure.volume_eq_prod ℝ ℝ
  rw [unitSquare_def, hprod] at hf ⊢
  rw [← setIntegral_prod_swap, setIntegral_prod (fun z : ℝ × ℝ ↦ f z.swap) hf.swap]
  simp only [Prod.swap_prod_mk, intervalIntegral.integral_of_le zero_le_one,
    integral_Icc_eq_integral_Ioc]

/-- Iterated-integral representation of `shapeL2Dist` on `unitSquare` for a candidate
rotation `R` and reparametrization `h`. -/
theorem shapeL2Dist_unitSquare_eq_sqrt_iterated_intervalIntegral
    {q₁ q₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (h : ℝ × ℝ → ℝ × ℝ)
    (hint : IntegrableOn
      (fun p ↦ ‖q₁ p - rotateVec R (reparamAct q₂ h unitSquare p)‖ ^ 2) unitSquare) :
    shapeL2Dist unitSquare q₁ (fun p ↦ rotateVec R (reparamAct q₂ h unitSquare p)) =
      Real.sqrt (∫ t in (0 : ℝ)..1, ∫ r in (0 : ℝ)..1,
        ‖q₁ (r, t) - rotateVec R (reparamAct q₂ h unitSquare (r, t))‖ ^ 2) := by
  rw [shapeL2Dist_def, setIntegral_unitSquare_eq_intervalIntegral hint]

/-! ### Non-vacuity witnesses on `unitSquare` -/

/-- Non-flat smooth surface `c(u, v) = (u, v, u²)` in `ℝ³`. -/
noncomputable def quadraticSurfaceWitness (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![p.1, p.2, p.1 ^ 2]

/-- `quadraticSurfaceWitness` is `C¹` and regular on `unitSquare`. -/
theorem isRegularParam_quadraticSurfaceWitness :
    ContDiffOn ℝ 1 quadraticSurfaceWitness unitSquare ∧
      IsRegularParam quadraticSurfaceWitness unitSquare := by
  let f : ℝ × ℝ → Fin 3 → ℝ := fun p i ↦
    match i with
    | 0 => p.1
    | 1 => p.2
    | 2 => p.1 ^ 2
  have hfeq : quadraticSurfaceWitness = WithLp.toLp 2 ∘ f := by
    ext p i
    fin_cases i <;> rfl
  have hf_contDiff : ContDiff ℝ 1 f := by
    rw [contDiff_pi]
    intro i
    fin_cases i
    · exact contDiff_fst
    · exact contDiff_snd
    · exact contDiff_fst.pow 2
  have hc_contDiff : ContDiff ℝ 1 quadraticSurfaceWitness := by
    rw [hfeq]
    exact (PiLp.contDiff_toLp (𝕜 := ℝ) (p := 2) (n := 1)).comp hf_contDiff
  refine ⟨hc_contDiff.contDiffOn, (isRegularParam_iff _ _).mpr ?_⟩
  intro p hp
  have hf_deriv : HasFDerivAt f
      (ContinuousLinearMap.pi fun i : Fin 3 ↦
        match i with
        | 0 => ContinuousLinearMap.fst ℝ ℝ ℝ
        | 1 => ContinuousLinearMap.snd ℝ ℝ ℝ
        | 2 => (p.1 + p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
    rw [hasFDerivAt_pi]
    intro i
    fin_cases i
    · exact hasFDerivAt_fst
    · exact hasFDerivAt_snd
    · simpa [two_smul] using (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2
  have hc_deriv : HasFDerivAt quadraticSurfaceWitness
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 ↦ ℝ)).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi fun i : Fin 3 ↦
          match i with
          | 0 => ContinuousLinearMap.fst ℝ ℝ ℝ
          | 1 => ContinuousLinearMap.snd ℝ ℝ ℝ
          | 2 => (p.1 + p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
    rw [hfeq]
    exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 (f p)).comp p hf_deriv
  have hfderivW : fderivWithin ℝ quadraticSurfaceWitness unitSquare p =
      fderiv ℝ quadraticSurfaceWitness p :=
    fderivWithin_eq_fderiv (uniqueDiffOn_unitSquare p hp) hc_deriv.differentiableAt
  intro hzero
  have h2 : WithLp.ofLp (normalVec quadraticSurfaceWitness unitSquare p) 2 = 0 := by
    rw [hzero]
    rfl
  have hcalc : WithLp.ofLp (normalVec quadraticSurfaceWitness unitSquare p) 2 = 1 := by
    rw [normalVec_def, partialU_def, partialV_def, hfderivW, hc_deriv.fderiv]
    simp [ofLp_euclidCross, cross_apply]
  linarith

/-- Non-identity orientation-preserving `C¹` diffeomorphism
`h(r, t) = ((r + r²) / 2, t)` of `unitSquare`. -/
noncomputable def quadraticReparamWitness (p : ℝ × ℝ) : ℝ × ℝ :=
  ((p.1 + p.1 ^ 2) / 2, p.2)

/-- Definitional expansion of `quadraticReparamWitness`. -/
theorem quadraticReparamWitness_def (p : ℝ × ℝ) :
    quadraticReparamWitness p = ((p.1 + p.1 ^ 2) / 2, p.2) := by rfl

/-- Inverse of `quadraticReparamWitness` on `unitSquare`:
`hInv(u, v) = ((-1 + √(1 + 8u)) / 2, v)`. -/
noncomputable def quadraticReparamWitnessInv (q : ℝ × ℝ) : ℝ × ℝ :=
  ((-1 + Real.sqrt (1 + 8 * q.1)) / 2, q.2)

/-- `quadraticReparamWitness` is a non-identity element of `Σ₀(unitSquare)`. -/
theorem isOrientationPreservingC1Homeo_quadraticReparamWitness :
    IsOrientationPreservingC1Homeo unitSquare quadraticReparamWitness ∧
      quadraticReparamWitness ≠ id := by
  have hne : quadraticReparamWitness ≠ id := by
    intro heq
    have hval := congrArg (fun g ↦ (g ((1 : ℝ) / 2, 0)).1) heq
    simp only [quadraticReparamWitness, id_eq] at hval
    norm_num at hval
  refine ⟨⟨?_, ?_, ?_, quadraticReparamWitnessInv, ?_, ?_, ?_⟩, hne⟩
  · have hcd : ContDiff ℝ 1 quadraticReparamWitness := by
      refine ContDiff.prodMk ?_ contDiff_snd
      exact ((contDiff_fst.add (contDiff_fst.pow 2)).div_const 2)
    exact hcd.contDiffOn
  · refine ⟨?_, ?_, ?_⟩
    · rintro ⟨r, t⟩ hrt
      obtain ⟨⟨hr0, hr1⟩, ht⟩ := mem_unitSquare.mp hrt
      refine mem_unitSquare.mpr ⟨⟨by dsimp [quadraticReparamWitness]; positivity, ?_⟩, ht⟩
      dsimp [quadraticReparamWitness]
      nlinarith
    · rintro ⟨r₁, t₁⟩ hp₁ ⟨r₂, t₂⟩ hp₂ heq
      obtain ⟨⟨hr₁, _⟩, _⟩ := mem_unitSquare.mp hp₁
      obtain ⟨⟨hr₂, _⟩, _⟩ := mem_unitSquare.mp hp₂
      simp only [quadraticReparamWitness, Prod.mk.injEq] at heq
      obtain ⟨h1, rfl⟩ := heq
      have hdiff : (r₁ - r₂) * (1 + r₁ + r₂) = 0 := by nlinarith
      rcases mul_eq_zero.mp hdiff with hsub | hpos
      · ext <;> linarith
      · linarith
    · rintro ⟨u, v⟩ huv
      obtain ⟨⟨hu0, hu1⟩, hv⟩ := mem_unitSquare.mp huv
      let r := (-1 + Real.sqrt (1 + 8 * u)) / 2
      have h18 : 1 ≤ 1 + 8 * u := by linarith
      have h18_upper : 1 + 8 * u ≤ 9 := by linarith
      have hsqrt_lo : 1 ≤ Real.sqrt (1 + 8 * u) := by
        simpa using Real.sqrt_le_sqrt h18
      have hsqrt_hi : Real.sqrt (1 + 8 * u) ≤ 3 := by
        have h9 : Real.sqrt (9 : ℝ) = 3 := by
          rw [show (9 : ℝ) = 3 ^ 2 by norm_num]
          exact Real.sqrt_sq (by norm_num)
        linarith [Real.sqrt_le_sqrt h18_upper, h9]
      have hsq : Real.sqrt (1 + 8 * u) ^ 2 = 1 + 8 * u := Real.sq_sqrt (by linarith)
      refine ⟨(r, v), mem_unitSquare.mpr
        ⟨⟨by dsimp [r]; linarith, by dsimp [r]; linarith⟩, hv⟩, ?_⟩
      ext
      · dsimp [quadraticReparamWitness, r]
        nlinarith
      · rfl
  · intro p hp
    have hd1 : HasFDerivAt (fun q : ℝ × ℝ ↦ (2 : ℝ)⁻¹ * (q.1 + q.1 ^ 2))
        ((2 : ℝ)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ +
          (p.1 + p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
      have hpow : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 ^ 2)
          ((p.1 + p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) p := by
        simpa [two_smul] using
          (hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).pow 2
      exact ((hasFDerivAt_fst (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := p)).add hpow).const_smul
        ((2 : ℝ)⁻¹)
    have hd1' : HasFDerivAt (fun q : ℝ × ℝ ↦ (q.1 + q.1 ^ 2) / 2)
        ((2 : ℝ)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ +
          (p.1 + p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)) p := by
      refine hd1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun q ↦ ?_)
      dsimp
      ring
    have hd : HasFDerivAt quadraticReparamWitness
        (((2 : ℝ)⁻¹ • (ContinuousLinearMap.fst ℝ ℝ ℝ +
          (p.1 + p.1) • ContinuousLinearMap.fst ℝ ℝ ℝ)).prod
            (ContinuousLinearMap.snd ℝ ℝ ℝ)) p :=
      hd1'.prodMk hasFDerivAt_snd
    have hfw : fderivWithin ℝ quadraticReparamWitness unitSquare p =
        fderiv ℝ quadraticReparamWitness p :=
      fderivWithin_eq_fderiv (uniqueDiffOn_unitSquare p hp) hd.differentiableAt
    rw [jacobianDet_eq_partials, hfw, hd.fderiv]
    simp only [ContinuousLinearMap.prod_apply, smul_apply, add_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul]
    have hp0 : 0 ≤ p.1 := (mem_unitSquare.mp hp).1.1
    linarith
  · rintro ⟨r, t⟩ hrt
    have hr0 : 0 ≤ r := (mem_unitSquare.mp hrt).1.1
    simp only [quadraticReparamWitness, quadraticReparamWitnessInv]
    have hinside : 1 + 8 * ((r + r ^ 2) / 2) = (1 + 2 * r) ^ 2 := by ring
    have hsqrt : Real.sqrt ((1 + 2 * r) ^ 2) = 1 + 2 * r :=
      Real.sqrt_sq (by linarith)
    ext
    · simp only [hinside, hsqrt]
      ring
    · rfl
  · rintro ⟨u, v⟩ huv
    have hu0 : 0 ≤ u := (mem_unitSquare.mp huv).1.1
    simp only [quadraticReparamWitness, quadraticReparamWitnessInv]
    have hsq : Real.sqrt (1 + 8 * u) ^ 2 = 1 + 8 * u := Real.sq_sqrt (by linarith)
    ext
    · simp only
      nlinarith
    · rfl
  · have hlin : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ 1 + 8 * q.1) unitSquare :=
      contDiffOn_const.add (contDiffOn_const.mul contDiffOn_fst)
    have hne0 : ∀ q ∈ unitSquare, (1 : ℝ) + 8 * q.1 ≠ 0 := by
      intro q hq
      have hq0 : 0 ≤ q.1 := (mem_unitSquare.mp hq).1.1
      linarith
    have hsqrt_cd : ContDiffOn ℝ 1 (fun q : ℝ × ℝ ↦ Real.sqrt (1 + 8 * q.1)) unitSquare :=
      hlin.sqrt hne0
    exact ((contDiffOn_const.add hsqrt_cd).div_const 2).prodMk contDiffOn_snd

end Papers.arxiv_2409_16462
