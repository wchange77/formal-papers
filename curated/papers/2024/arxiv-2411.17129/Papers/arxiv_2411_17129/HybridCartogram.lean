module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert C. Sargent, "Minimum-distortion
   continuous cartograms by numerically optimized meshes", arXiv:2411.17129 (v1),
   https://arxiv.org/abs/2411.17129v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_17129.Distortion
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Curve.GeodesicCurvature
public import TauCeti.Geometry.Manifold.Riemannian.Sphere.Geodesic
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.WithLp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import TauCeti.Geometry.Manifold.Instances.Sphere
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongCurve.Immersion

/-!
# Hybrid Cartograms, Graticule Jacobian, and Geodesic Basis Rotation

Formalizes Section 5 and Section 6 continuation parameters of Robert C. Sargent,
*Minimum-Distortion Continuous Cartograms by Numerically Optimized Meshes*
(`arXiv:2411.17129v1`).

## Main declarations

- `Papers.arxiv_2411_17129.spherePoint`, `eastBasis`, `northBasis`, and
  `cross_east_north_eq_spherePoint`: geographic longitude–latitude parametrization
  $(\lambda, \phi) \mapsto (\cos\phi\cos\lambda, \cos\phi\sin\lambda, \sin\phi)$ and its
  positively oriented orthonormal tangent frame $(\mathcal{B}_1, \mathcal{B}_2)$.
- `Papers.arxiv_2411_17129.graticuleJacobian`,
  `graticuleJacobian_det_eq_one_of_areaPreserving`, and `pole_basis_invariance_iff`:
  $2 \times 2$ graticule Jacobian $\mathrm{J}_\omega(\mathbf{p})$ of a map projection $\omega$,
  unit determinant under area preservation, and rotational invariance characterization across the
  pole singularity.
- `Papers.arxiv_2411_17129.sphericalCapArea`, `latitudeCircleLength`,
  `latitudeGeodesicCurvature`, `latitudeGeodesicCurvature_eq_tan`, `latitudeCurve`,
  `latitudeNormalField`, and `tauCeti_geodesicCurvature_latitudeCurve`: Gauss–Bonnet and
  intrinsic Levi-Civita derivations $\theta'(0) = \tan\phi_0$ of the geodesic curvature of a
  latitude circle on $S^2$.
- `Papers.arxiv_2411_17129.basisRotationMatrix`, `hasDerivAt_basisRotationMatrix`,
  `hasDerivAt_hybridEast`, `hasDerivAt_hybridNorth`, and `hasDerivAt_hybridTransformMatrix`:
  exact derivatives of $H(\mathbf{n}) R(u, v)$ and $\widetilde{K} = H(\mathbf{n}) R(u, v) K$.
- `Papers.arxiv_2411_17129.hybridInterruptionPenalty`, `hybridInterruptionPenalty_nonneg`, and
  `hasFDerivAt_hybridInterruptionPenalty`: North Pole and Bering Strait antimeridian penalty
  terms and their exact Fréchet derivative.
- `Papers.arxiv_2411_17129.stageErrorWeight`, `stageDistWeight`, `stageGradTol`,
  `liquidEarthTriangleCount`, and `octahedronSubdivTriangleCount`: multi-stage continuation
  schedule and octahedral mesh counts.

## Source correspondence

- `ms.tex`, Section 2 (`\label{overview}`, line 160),
  Section 5 (`\label{hybrid}`, lines 445–549), and Section 6 (`\label{performance}`, line 559).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2411_17129

open Bundle Matrix
open scoped ContDiff Manifold

/-- Geographic parametrization $(\cos\phi\cos\lambda, \cos\phi\sin\lambda, \sin\phi)$ of the
unit sphere $S^2 \subset \mathbb{R}^3$ by longitude $\lambda$ and latitude $\phi$. -/
noncomputable def spherePoint (lam phi : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.cos phi * Real.cos lam, Real.cos phi * Real.sin lam, Real.sin phi]

/-- Every point `spherePoint lam phi` has unit Euclidean norm. -/
theorem norm_spherePoint (lam phi : ℝ) : ‖spherePoint lam phi‖ = 1 := by
  have hsq : ‖spherePoint lam phi‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [spherePoint, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
    have h1 := Real.cos_sq_add_sin_sq lam
    have h2 := Real.cos_sq_add_sin_sq phi
    linear_combination Real.cos phi ^ 2 * h1 + h2
  nlinarith [norm_nonneg (spherePoint lam phi)]

/-- Unit eastward graticule basis vector $\mathcal{B}_1(\lambda) = (-\sin\lambda, \cos\lambda,
0)$. -/
noncomputable def eastBasis (lam : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-Real.sin lam, Real.cos lam, 0]

/-- Unit northward graticule basis vector $\mathcal{B}_2(\lambda, \phi) =
(-\sin\phi\cos\lambda, -\sin\phi\sin\lambda, \cos\phi)$. -/
noncomputable def northBasis (lam phi : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[-Real.sin phi * Real.cos lam, -Real.sin phi * Real.sin lam, Real.cos phi]

/-- `eastBasis lam` has unit norm. -/
theorem norm_eastBasis (lam : ℝ) : ‖eastBasis lam‖ = 1 := by
  have hsq : ‖eastBasis lam‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [eastBasis, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs]
    change (-Real.sin lam) ^ 2 + Real.cos lam ^ 2 + 0 ^ 2 = 1
    linarith [Real.cos_sq_add_sin_sq lam]
  nlinarith [norm_nonneg (eastBasis lam)]

/-- `northBasis lam phi` has unit norm. -/
theorem norm_northBasis (lam phi : ℝ) : ‖northBasis lam phi‖ = 1 := by
  have hsq : ‖northBasis lam phi‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [northBasis, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Real.norm_eq_abs, sq_abs]
    have h1 := Real.cos_sq_add_sin_sq lam
    have h2 := Real.cos_sq_add_sin_sq phi
    linear_combination Real.sin phi ^ 2 * h1 + h2
  nlinarith [norm_nonneg (northBasis lam phi)]

/-- `eastBasis` and `northBasis` are orthogonal. -/
theorem inner_east_north (lam phi : ℝ) :
    inner ℝ (eastBasis lam) (northBasis lam phi) = 0 := by
  simp only [PiLp.inner_apply, eastBasis, northBasis, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  change -Real.sin phi * Real.cos lam * -Real.sin lam +
    -Real.sin phi * Real.sin lam * Real.cos lam + Real.cos phi * 0 = 0
  ring

/-- `eastBasis` is tangent to $S^2$ at `spherePoint lam phi`. -/
theorem inner_east_spherePoint (lam phi : ℝ) :
    inner ℝ (eastBasis lam) (spherePoint lam phi) = 0 := by
  simp only [PiLp.inner_apply, eastBasis, spherePoint, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  change Real.cos phi * Real.cos lam * -Real.sin lam +
    Real.cos phi * Real.sin lam * Real.cos lam + Real.sin phi * 0 = 0
  ring

/-- `northBasis` is tangent to $S^2$ at `spherePoint lam phi`. -/
theorem inner_north_spherePoint (lam phi : ℝ) :
    inner ℝ (northBasis lam phi) (spherePoint lam phi) = 0 := by
  simp only [PiLp.inner_apply, northBasis, spherePoint, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
  change Real.cos phi * Real.cos lam * (-Real.sin phi * Real.cos lam) +
    Real.cos phi * Real.sin lam * (-Real.sin phi * Real.sin lam) + Real.sin phi * Real.cos phi = 0
  have hcs := Real.cos_sq_add_sin_sq lam
  linear_combination -Real.cos phi * Real.sin phi * hcs

/-- Right-handedness of the graticule frame: the 3D cross product
$\mathcal{B}_1(\lambda) \times \mathcal{B}_2(\lambda, \phi)$ equals the outward unit normal
`spherePoint lam phi`. -/
theorem cross_east_north_eq_spherePoint (lam phi : ℝ) :
    (eastBasis lam : Fin 3 → ℝ) ⨯₃ (northBasis lam phi : Fin 3 → ℝ) =
      (spherePoint lam phi : Fin 3 → ℝ) := by
  have hcs := Real.cos_sq_add_sin_sq lam
  ext i
  fin_cases i
  · simp [cross_apply, eastBasis, northBasis, spherePoint]; ring
  · simp [cross_apply, eastBasis, northBasis, spherePoint]; ring
  · simp only [cross_apply, eastBasis, northBasis, spherePoint, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
    change (-Real.sin lam) * (-Real.sin phi * Real.sin lam) -
      Real.cos lam * (-Real.sin phi * Real.cos lam) = Real.sin phi
    linear_combination Real.sin phi * hcs

/-- $2 \times 2$ graticule Jacobian matrix
$\mathrm{J}_\omega(\mathbf{p}) = \begin{bmatrix} \frac{1}{\cos\phi} \partial_\lambda x &
\partial_\phi x \\ \frac{1}{\cos\phi} \partial_\lambda y & \partial_\phi y \end{bmatrix}$
from partial derivatives `(dx_dlam, dx_dphi, dy_dlam, dy_dphi)` at latitude $\phi$. -/
noncomputable def graticuleJacobian (phi dx_dlam dx_dphi dy_dlam dy_dphi : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![(Real.cos phi)⁻¹ * dx_dlam, dx_dphi;
     (Real.cos phi)⁻¹ * dy_dlam, dy_dphi]

/-- When a projection $\omega$ is area-preserving on $S^2$ ($\partial_\lambda x \, \partial_\phi y -
\partial_\phi x \, \partial_\lambda y = \cos\phi$) and $\cos\phi \ne 0$, its graticule Jacobian
has determinant $1$. -/
theorem graticuleJacobian_det_eq_one_of_areaPreserving {phi dx_dlam dx_dphi dy_dlam dy_dphi : ℝ}
    (hcos : Real.cos phi ≠ 0)
    (harea : dx_dlam * dy_dphi - dx_dphi * dy_dlam = Real.cos phi) :
    (graticuleJacobian phi dx_dlam dx_dphi dy_dlam dy_dphi).det = 1 := by
  rw [graticuleJacobian, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  calc
    (Real.cos phi)⁻¹ * dx_dlam * dy_dphi - dx_dphi * ((Real.cos phi)⁻¹ * dy_dlam)
      = (Real.cos phi)⁻¹ * (dx_dlam * dy_dphi - dx_dphi * dy_dlam) := by ring
    _ = (Real.cos phi)⁻¹ * Real.cos phi := by rw [harea]
    _ = 1 := inv_mul_cancel₀ hcos

/-- Area $2\pi(1 - \sin\phi_0)$ of the spherical cap north of latitude $\phi_0$ on $S^2$. -/
noncomputable def sphericalCapArea (phi₀ : ℝ) : ℝ :=
  2 * Real.pi * (1 - Real.sin phi₀)

/-- Circumference $2\pi\cos\phi_0$ of the latitude circle at latitude $\phi_0$ on $S^2$. -/
noncomputable def latitudeCircleLength (phi₀ : ℝ) : ℝ :=
  2 * Real.pi * Real.cos phi₀

/-- Geodesic curvature $k_g(\phi_0) = \frac{2\pi - 1 \cdot \mathrm{area}(\mathrm{cap})}
{\mathrm{length}(\mathrm{circle})}$ of a latitude circle on $S^2$ via Gauss–Bonnet. -/
noncomputable def latitudeGeodesicCurvature (phi₀ : ℝ) : ℝ :=
  (2 * Real.pi - 1 * sphericalCapArea phi₀) / latitudeCircleLength phi₀

/-- Gauss–Bonnet evaluation: the geodesic curvature of the latitude circle at $\phi_0$ equals
$\tan\phi_0$ whenever $\cos\phi_0 \ne 0$ (ensuring the latitude circle is nondegenerate of
positive circumference $2\pi\cos\phi_0 \ne 0$). -/
theorem latitudeGeodesicCurvature_eq_tan {phi₀ : ℝ} (hcos : Real.cos phi₀ ≠ 0) :
    latitudeGeodesicCurvature phi₀ = Real.tan phi₀ := by
  have hlen : latitudeCircleLength phi₀ ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hcos
  rw [latitudeGeodesicCurvature, div_eq_iff hlen, Real.tan_eq_sin_div_cos, sphericalCapArea,
    latitudeCircleLength]
  calc
    2 * Real.pi - 1 * (2 * Real.pi * (1 - Real.sin phi₀))
      = 2 * Real.pi * Real.sin phi₀ * 1 := by ring
    _ = 2 * Real.pi * Real.sin phi₀ * (Real.cos phi₀ / Real.cos phi₀) := by rw [div_self hcos]
    _ = Real.sin phi₀ / Real.cos phi₀ * (2 * Real.pi * Real.cos phi₀) := by ring

/-- Direct differential verification of the graticule rotation rate: moving eastward at unit
speed along latitude $\phi_0$ ($\lambda(u) = \lambda_0 + u / \cos\phi_0$) rotates
$\mathcal{B}_1$ toward $\mathcal{B}_2$ at rate $\tan\phi_0$ (inducing clockwise rotation rate
$\theta'(0) = \tan\phi_0$ from the perspective of the moving graticule basis when $\phi_0 > 0$). -/
theorem hasDerivAt_eastBasis_north_comp (lam₀ phi₀ : ℝ) :
    HasDerivAt (fun u : ℝ ↦ inner ℝ (eastBasis (lam₀ + u / Real.cos phi₀)) (northBasis lam₀ phi₀))
      (Real.tan phi₀) 0 := by
  have hinner : ∀ u : ℝ,
      inner ℝ (eastBasis (lam₀ + u / Real.cos phi₀)) (northBasis lam₀ phi₀) =
        Real.sin (u / Real.cos phi₀) * Real.sin phi₀ := by
    intro u
    simp only [PiLp.inner_apply, eastBasis, northBasis, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, RCLike.inner_apply, conj_trivial]
    change -Real.sin phi₀ * Real.cos lam₀ * -Real.sin (lam₀ + u / Real.cos phi₀) +
      -Real.sin phi₀ * Real.sin lam₀ * Real.cos (lam₀ + u / Real.cos phi₀) +
      Real.cos phi₀ * 0 = Real.sin (u / Real.cos phi₀) * Real.sin phi₀
    rw [Real.sin_add, Real.cos_add]
    have hcs := Real.cos_sq_add_sin_sq lam₀
    linear_combination Real.sin phi₀ * Real.sin (u / Real.cos phi₀) * hcs
  have hfn : (fun u : ℝ ↦
      inner ℝ (eastBasis (lam₀ + u / Real.cos phi₀)) (northBasis lam₀ phi₀)) =
      fun u : ℝ ↦ Real.sin (u * (Real.cos phi₀)⁻¹) * Real.sin phi₀ := by
    ext u
    rw [hinner, div_eq_mul_inv]
  rw [hfn]
  have hlin : HasDerivAt (fun u : ℝ ↦ u * (Real.cos phi₀)⁻¹) ((Real.cos phi₀)⁻¹) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).mul_const (Real.cos phi₀)⁻¹
  have hsin_d : HasDerivAt (fun u : ℝ ↦ Real.sin (u * (Real.cos phi₀)⁻¹))
      ((Real.cos phi₀)⁻¹) 0 := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sin ((0 : ℝ) * (Real.cos phi₀)⁻¹)).comp (0 : ℝ) hlin
  have hprod : HasDerivAt (fun u : ℝ ↦ Real.sin (u * (Real.cos phi₀)⁻¹) * Real.sin phi₀)
      ((Real.cos phi₀)⁻¹ * Real.sin phi₀) 0 :=
    hsin_d.mul_const (Real.sin phi₀)
  refine hprod.congr_deriv ?_
  rw [Real.tan_eq_sin_div_cos, div_eq_mul_inv]
  ring

section LatitudeGeodesicCurvature

local instance instFactFinrankEuclideanThree :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  TauCeti.finrank_euclideanSpace_fin_succ_fact 2

/-- Unit-speed eastward latitude curve $u \mapsto \mathrm{spherePoint}(\lambda_0 + u / \cos\phi_0,
\phi_0)$ on the round unit sphere $S^2 \subset \mathbb{R}^3$. -/
@[expose] noncomputable def latitudeCurve (lam₀ phi₀ u : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨spherePoint (lam₀ + u / Real.cos phi₀) phi₀, by simp [norm_spherePoint]⟩

@[simp]
lemma coe_latitudeCurve (lam₀ phi₀ u : ℝ) :
    (latitudeCurve lam₀ phi₀ u : EuclideanSpace ℝ (Fin 3)) =
      spherePoint (lam₀ + u / Real.cos phi₀) phi₀ := rfl

/-- Unit northward normal tangent vector field along `latitudeCurve lam₀ phi₀`, defined via the
isometric tangent-space identification `TauCeti.sphereTangentEquiv`. -/
noncomputable def latitudeNormalField (lam₀ phi₀ u : ℝ) :
    TangentSpace (𝓡 2) (latitudeCurve lam₀ phi₀ u) :=
  (TauCeti.sphereTangentEquiv (n := 2) (latitudeCurve lam₀ phi₀ u)).symm
    ⟨northBasis (lam₀ + u / Real.cos phi₀) phi₀,
      Submodule.mem_orthogonal_singleton_iff_inner_right.mpr
        (by rw [real_inner_comm]; exact inner_north_spherePoint _ _)⟩

private lemma mvfderiv_coe_latitudeNormalField (lam₀ phi₀ u : ℝ) :
    mvfderiv (𝓡 2) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
        (latitudeCurve lam₀ phi₀ u) (latitudeNormalField lam₀ phi₀ u) =
      northBasis (lam₀ + u / Real.cos phi₀) phi₀ := by
  rw [mvfderiv_apply_eq_mfderiv_apply, ← TauCeti.coe_sphereTangentEquiv_apply (n := 2),
    latitudeNormalField, LinearIsometryEquiv.apply_symm_apply]

private theorem contMDiff_latitudeCurve (lam₀ phi₀ : ℝ) :
    ContMDiff 𝓘(ℝ) (𝓡 2) ω (latitudeCurve lam₀ phi₀) := by
  have hlin : ContDiff ℝ ω (fun u : ℝ ↦ lam₀ + u / Real.cos phi₀) :=
    contDiff_const.add (contDiff_id.div_const _)
  have hsp : ContDiff ℝ ω (fun u : ℝ ↦ spherePoint (lam₀ + u / Real.cos phi₀) phi₀) := by
    refine contDiff_piLp' 2 fun i ↦ ?_
    fin_cases i
    · simpa [spherePoint] using contDiff_const.mul (Real.contDiff_cos.comp hlin)
    · simpa [spherePoint] using contDiff_const.mul (Real.contDiff_sin.comp hlin)
    · simpa [spherePoint] using contDiff_const
  exact hsp.contMDiff.codRestrict_sphere _

private theorem hasDerivAt_coe_latitudeCurve {lam₀ phi₀ : ℝ} (hcos : Real.cos phi₀ ≠ 0)
    (u : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (latitudeCurve lam₀ phi₀ r : EuclideanSpace ℝ (Fin 3)))
      (eastBasis (lam₀ + u / Real.cos phi₀)) u := by
  have hlin : HasDerivAt (fun r : ℝ ↦ lam₀ + r / Real.cos phi₀) ((Real.cos phi₀)⁻¹) u := by
    have h1 : HasDerivAt (fun r : ℝ ↦ r * (Real.cos phi₀)⁻¹) ((Real.cos phi₀)⁻¹) u := by
      simpa using (hasDerivAt_id u).mul_const (Real.cos phi₀)⁻¹
    have h2 : (fun r : ℝ ↦ lam₀ + r / Real.cos phi₀) =
        fun r ↦ lam₀ + r * (Real.cos phi₀)⁻¹ := by
      ext r
      rw [div_eq_mul_inv]
    rw [h2]
    simpa using h1.const_add lam₀
  have hraw : HasDerivAt (fun r : ℝ ↦ fun i : Fin 3 ↦ spherePoint (lam₀ + r / Real.cos phi₀) phi₀ i)
      (fun i : Fin 3 ↦ eastBasis (lam₀ + u / Real.cos phi₀) i) u := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simp only [spherePoint, eastBasis, Fin.zero_eta, Matrix.cons_val_zero]
      have hd := ((Real.hasDerivAt_cos (lam₀ + u / Real.cos phi₀)).comp u hlin).const_mul
        (Real.cos phi₀)
      refine hd.congr_deriv ?_
      calc
        Real.cos phi₀ * (-Real.sin (lam₀ + u / Real.cos phi₀) * (Real.cos phi₀)⁻¹)
          = -Real.sin (lam₀ + u / Real.cos phi₀) * (Real.cos phi₀ * (Real.cos phi₀)⁻¹) := by ring
        _ = -Real.sin (lam₀ + u / Real.cos phi₀) := by rw [mul_inv_cancel₀ hcos, mul_one]
    · simp only [spherePoint, eastBasis, Fin.mk_one, Matrix.cons_val_one]
      have hd := ((Real.hasDerivAt_sin (lam₀ + u / Real.cos phi₀)).comp u hlin).const_mul
        (Real.cos phi₀)
      refine hd.congr_deriv ?_
      calc
        Real.cos phi₀ * (Real.cos (lam₀ + u / Real.cos phi₀) * (Real.cos phi₀)⁻¹)
          = Real.cos (lam₀ + u / Real.cos phi₀) * (Real.cos phi₀ * (Real.cos phi₀)⁻¹) := by ring
        _ = Real.cos (lam₀ + u / Real.cos phi₀) := by rw [mul_inv_cancel₀ hcos, mul_one]
    · simp only [spherePoint, eastBasis, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons]
      exact hasDerivAt_const u (Real.sin phi₀)
  exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt u hraw

private theorem mvfderiv_coe_curveVelocity_latitudeCurve {lam₀ phi₀ : ℝ}
    (hcos : Real.cos phi₀ ≠ 0) (u : ℝ) :
    mvfderiv (𝓡 2) ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3))
        (latitudeCurve lam₀ phi₀ u)
        (TauCeti.Manifold.curveVelocity (𝓡 2) (latitudeCurve lam₀ phi₀) u) =
      eastBasis (lam₀ + u / Real.cos phi₀) := by
  have hγ := (contMDiff_latitudeCurve lam₀ phi₀).mdifferentiable (by simp) u
  exact (TauCeti.Manifold.hasDerivAt_comp_curve
    ((contMDiff_coe_sphere (n := 2) (m := 1)).mdifferentiableAt (by simp))
    (TauCeti.Manifold.hasMFDerivAt_curveVelocity hγ)).unique
    (hasDerivAt_coe_latitudeCurve hcos u)

/-- Intrinsic Riemannian verification on $S^2$: the Levi-Civita signed geodesic curvature
`TauCeti.Manifold.geodesicCurvature` of the latitude circle `latitudeCurve lam₀ phi₀` relative to
its northward unit normal `latitudeNormalField lam₀ phi₀` equals $\tan\phi_0$ whenever
$\cos\phi_0 \ne 0$. -/
theorem tauCeti_geodesicCurvature_latitudeCurve {lam₀ phi₀ : ℝ} (hcos : Real.cos phi₀ ≠ 0) :
    TauCeti.Manifold.geodesicCurvature (I := 𝓡 2)
        (latitudeCurve lam₀ phi₀) (latitudeNormalField lam₀ phi₀) 0 =
      Real.tan phi₀ := by
  set γ := latitudeCurve lam₀ phi₀
  have hγ : ContMDiff 𝓘(ℝ) (𝓡 2) 2 γ := (contMDiff_latitudeCurve lam₀ phi₀).of_le (by simp)
  have hspeed : ‖TauCeti.Manifold.curveVelocity (𝓡 2) γ 0‖ = 1 := by
    rw [TauCeti.norm_tangentSpace_sphere (n := 2), mvfderiv_coe_curveVelocity_latitudeCurve hcos 0]
    exact norm_eastBasis _
  rw [TauCeti.Manifold.geodesicCurvature_eq_inner_of_norm_curveVelocity_eq_one _ hspeed,
    CovariantDerivative.acceleration_def]
  have hlift : ContMDiff 𝓘(ℝ) (𝓡 2).tangent 1 (TauCeti.Manifold.curveVelocityLift (𝓡 2) γ) := by
    simpa only [contMDiffOn_univ, TauCeti.Manifold.curveVelocityLiftWithin_univ] using
      hγ.contMDiffOn.contMDiffOn_curveVelocityLiftWithin (m := 1) (by norm_num)
        uniqueMDiffOn_univ
  have hlift_eq : TauCeti.Manifold.curveVelocityLift (𝓡 2) γ =
      fun r ↦ Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin 2)) (γ r)
        (TauCeti.Manifold.curveVelocity (𝓡 2) γ r) :=
    funext fun r ↦ TauCeti.Manifold.curveVelocityLift_apply _ _
  rw [hlift_eq] at hlift
  have hcoord := TauCeti.Manifold.differentiableAt_sectionCoord γ
    (TauCeti.Manifold.curveVelocity (𝓡 2) γ)
    (hlift.mdifferentiableAt (by simp) (x := (0 : ℝ)))
    (FiberBundle.mem_baseSet_trivializationAt _ _ (γ 0))
  have hvel : (fun r ↦ mvfderiv (𝓡 2)
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) (γ r)
      (TauCeti.Manifold.curveVelocity (𝓡 2) γ r)) =
      fun r ↦ eastBasis (lam₀ + r / Real.cos phi₀) :=
    funext fun r ↦ mvfderiv_coe_curveVelocity_latitudeCurve hcos r
  have hlin : HasDerivAt (fun r : ℝ ↦ lam₀ + r / Real.cos phi₀) ((Real.cos phi₀)⁻¹) 0 := by
    have h1 : HasDerivAt (fun r : ℝ ↦ r * (Real.cos phi₀)⁻¹) ((Real.cos phi₀)⁻¹) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (Real.cos phi₀)⁻¹
    have h2 : (fun r : ℝ ↦ lam₀ + r / Real.cos phi₀) =
        fun r ↦ lam₀ + r * (Real.cos phi₀)⁻¹ := by
      ext r
      rw [div_eq_mul_inv]
    rw [h2]
    simpa using h1.const_add lam₀
  have ha : HasDerivAt (fun r ↦ mvfderiv (𝓡 2)
      ((↑) : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3)) (γ r)
      (TauCeti.Manifold.curveVelocity (𝓡 2) γ r))
      (!₂[-(Real.cos lam₀ * (Real.cos phi₀)⁻¹), -(Real.sin lam₀ * (Real.cos phi₀)⁻¹), 0] :
        EuclideanSpace ℝ (Fin 3)) 0 := by
    rw [hvel]
    have hraw : HasDerivAt (fun r : ℝ ↦ fun i : Fin 3 ↦ eastBasis (lam₀ + r / Real.cos phi₀) i)
        (![-(Real.cos lam₀ * (Real.cos phi₀)⁻¹), -(Real.sin lam₀ * (Real.cos phi₀)⁻¹), 0]) 0 := by
      have hsin0 : HasDerivAt (fun r : ℝ ↦ Real.sin (lam₀ + r / Real.cos phi₀))
          (Real.cos lam₀ * (Real.cos phi₀)⁻¹) 0 := by
        simpa [Function.comp_def, zero_div, add_zero] using
          (Real.hasDerivAt_sin (lam₀ + (0 : ℝ) / Real.cos phi₀)).comp (0 : ℝ) hlin
      have hnsin0 : HasDerivAt (fun r : ℝ ↦ -Real.sin (lam₀ + r / Real.cos phi₀))
          (-(Real.cos lam₀ * (Real.cos phi₀)⁻¹)) 0 := hsin0.neg
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa [eastBasis] using hnsin0
      · simpa [eastBasis, Function.comp_def, zero_div, add_zero, neg_mul] using
          (Real.hasDerivAt_cos (lam₀ + (0 : ℝ) / Real.cos phi₀)).comp (0 : ℝ) hlin
      · simpa [eastBasis] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    exact (PiLp.hasFDerivAt_toLp (𝕜 := ℝ) 2 _).comp_hasDerivAt 0 hraw
  rw [(CovariantDerivative.isLeviCivitaConnection_leviCivitaConnection
      (I := 𝓡 2)).inner_alongCurve_eq_inner
    (contMDiff_coe_sphere (n := 2)).contMDiffAt (TauCeti.inner_tangentSpace_sphere (n := 2))
    (hγ.mdifferentiableAt (by simp)) hcoord ha,
    mvfderiv_coe_latitudeNormalField]
  simp only [PiLp.inner_apply, northBasis, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
    RCLike.inner_apply, conj_trivial, Real.tan_eq_sin_div_cos, div_eq_mul_inv, zero_mul, add_zero]
  have hcs := Real.cos_sq_add_sin_sq lam₀
  linear_combination Real.sin phi₀ * (Real.cos phi₀)⁻¹ * hcs

end LatitudeGeodesicCurvature

/-- Clockwise basis rotation matrix $R(\theta) = \begin{bmatrix} \cos\theta & \sin\theta \\
-\sin\theta & \cos\theta \end{bmatrix}$ induced by moving eastward along a latitude circle. -/
noncomputable def basisRotationMatrix (theta : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos theta, Real.sin theta; -Real.sin theta, Real.cos theta]

/-- Skew-symmetric generator $\begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$ of planar
clockwise rotations. -/
def skewGenerator : Matrix (Fin 2) (Fin 2) ℝ :=
  !![0, 1; -1, 0]

@[simp]
lemma basisRotationMatrix_zero : basisRotationMatrix 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [basisRotationMatrix]

/-- Coordinate-free smoothness condition at the poles (`ms.tex:460` fn. 1): a $2 \times 2$ matrix
$M$ is invariant under conjugation $R(\theta) M R(\theta)^\top = M$ by all planar basis rotations
$R(\theta)$ if and only if $M_{00} = M_{11}$ and $M_{01} = -M_{10}$ (i.e., $M$ is a conformal
similarity; in particular $M = I$ satisfies this, making $H$ independent of the singular graticule
frame at the poles). -/
theorem pole_basis_invariance_iff (M : Matrix (Fin 2) (Fin 2) ℝ) :
    (∀ theta : ℝ,
        basisRotationMatrix theta * M * (basisRotationMatrix theta)ᵀ = M) ↔
      M 0 0 = M 1 1 ∧ M 0 1 = -M 1 0 := by
  constructor
  · intro h
    have hpi2 := h (Real.pi / 2)
    have h00 := congr_fun (congr_fun hpi2 0) 0
    have h01 := congr_fun (congr_fun hpi2 0) 1
    simp only [basisRotationMatrix, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Real.cos_pi_div_two,
      Real.sin_pi_div_two] at h00 h01
    refine ⟨by linarith, by linarith⟩
  · rintro ⟨hdiag, hoff⟩ theta
    have hcs := Real.cos_sq_add_sin_sq theta
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [basisRotationMatrix, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
        Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, hdiag, hoff]
    · linear_combination M 1 1 * hcs
    · linear_combination -M 1 0 * hcs
    · linear_combination M 1 0 * hcs
    · linear_combination M 1 1 * hcs

private theorem hasDerivAt_matrix_iff {m n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} {A' : Matrix (Fin m) (Fin n) ℝ} {x : ℝ} :
    HasDerivAt A A' x ↔ ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) x := by
  let _ : NormedAddCommGroup (Matrix (Fin m) (Fin n) ℝ) := Matrix.normedAddCommGroup
  let _ : NormedSpace ℝ (Matrix (Fin m) (Fin n) ℝ) := Matrix.normedSpace
  refine ⟨fun hA i j ↦ ?_, fun h_entry ↦ ?_⟩
  · let e : Matrix (Fin m) (Fin n) ℝ →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun M ↦ M i j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        1
        fun M ↦ by
          change ‖M i j‖ ≤ 1 * ‖M‖
          simpa only [one_mul] using Matrix.norm_apply_le_norm M
    exact e.hasFDerivAt.comp_hasDerivAt x hA
  · let ofL : (Fin m → Fin n → ℝ) →L[ℝ] Matrix (Fin m) (Fin n) ℝ :=
      LinearMap.mkContinuous
        { toFun := Matrix.of
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
        1
        fun f ↦ by
          change ‖Matrix.of f‖ ≤ 1 * ‖f‖
          rw [Matrix.norm_def, one_mul]
          exact le_rfl
    have hpi : HasDerivAt (fun t i j ↦ A t i j) (fun i j ↦ A' i j) x :=
      hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ h_entry i j
    exact ofL.hasFDerivAt.comp_hasDerivAt x hpi

private theorem hasDerivAt_matrix_scomp {m n : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin n) ℝ} {A' : Matrix (Fin m) (Fin n) ℝ} {g : ℝ → ℝ} {g' x : ℝ}
    (hA : HasDerivAt A A' (g x)) (hg : HasDerivAt g g' x) :
    HasDerivAt (fun t ↦ A (g t)) (g' • A') x := by
  rw [hasDerivAt_matrix_iff] at hA ⊢
  intro i j
  simpa [Function.comp_def, smul_eq_mul, mul_comm] using (hA i j).comp x hg

private theorem hasDerivAt_matrix_mul {l m n : ℕ}
    {A : ℝ → Matrix (Fin l) (Fin m) ℝ} {B : ℝ → Matrix (Fin m) (Fin n) ℝ}
    {A' : Matrix (Fin l) (Fin m) ℝ} {B' : Matrix (Fin m) (Fin n) ℝ} {x : ℝ}
    (hA : HasDerivAt A A' x) (hB : HasDerivAt B B' x) :
    HasDerivAt (fun t ↦ A t * B t) (A' * B x + A x * B') x := by
  rw [hasDerivAt_matrix_iff] at hA hB ⊢
  intro i k
  simp only [Matrix.add_apply, Matrix.mul_apply]
  rw [← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun j _ ↦ (hA i j).mul (hB j k)

/-- Derivative of $u \mapsto R(\theta(u))$ at $u = 0$ when $\theta(0) = 0$ and
$\theta'(0) = \tan\phi_0$, matching Eq. (20) of `arXiv:2411.17129v1`. -/
theorem hasDerivAt_basisRotationMatrix {theta : ℝ → ℝ} {phi₀ : ℝ}
    (htheta0 : theta 0 = 0) (htheta' : HasDerivAt theta (Real.tan phi₀) 0) :
    HasDerivAt (fun u : ℝ ↦ basisRotationMatrix (theta u))
      (Real.tan phi₀ • skewGenerator) 0 := by
  have hcos_d : HasDerivAt (fun u ↦ Real.cos (theta u)) 0 0 := by
    simpa [Function.comp_def, htheta0] using (Real.hasDerivAt_cos (theta 0)).comp 0 htheta'
  have hsin_d : HasDerivAt (fun u ↦ Real.sin (theta u)) (Real.tan phi₀) 0 := by
    simpa [Function.comp_def, htheta0] using (Real.hasDerivAt_sin (theta 0)).comp 0 htheta'
  have hnsin_d : HasDerivAt (fun u ↦ -Real.sin (theta u)) (-Real.tan phi₀) 0 := hsin_d.neg
  rw [hasDerivAt_matrix_iff]
  intro i j
  fin_cases i <;> fin_cases j
  · simpa [basisRotationMatrix, skewGenerator] using hcos_d
  · simpa [basisRotationMatrix, skewGenerator] using hsin_d
  · simpa [basisRotationMatrix, skewGenerator] using hnsin_d
  · simpa [basisRotationMatrix, skewGenerator] using hcos_d

/-- Eastward partial derivative of $H(\mathbf{n}) R(u, v)$ at $\mathbf{n} = \mathbf{n}_0$,
matching Eq. (19) and Eq. (21) of `arXiv:2411.17129v1`:
$\frac{\partial}{\partial u}[H(\mathbf{n}) R(u, v)]\big|_{\mathbf{n}=\mathbf{n}_0} =
\frac{1}{\cos\phi_0} \frac{\partial H}{\partial \lambda}(\lambda_0, \phi_0) +
\tan(\phi_0) H(\lambda_0, \phi_0) \begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$. -/
theorem hasDerivAt_hybridEast {H : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {dH_dlam : Matrix (Fin 2) (Fin 2) ℝ} {theta : ℝ → ℝ} {lam₀ phi₀ : ℝ}
    (hH : HasDerivAt (fun lam : ℝ ↦ H lam phi₀) dH_dlam lam₀)
    (htheta0 : theta 0 = 0)
    (htheta' : HasDerivAt theta (Real.tan phi₀) 0) :
    HasDerivAt (fun u : ℝ ↦ H (lam₀ + u / Real.cos phi₀) phi₀ * basisRotationMatrix (theta u))
      ((Real.cos phi₀)⁻¹ • dH_dlam + Real.tan phi₀ • (H lam₀ phi₀ * skewGenerator)) 0 := by
  have hlin : HasDerivAt (fun u : ℝ ↦ lam₀ + u / Real.cos phi₀) ((Real.cos phi₀)⁻¹) 0 := by
    have h1 : HasDerivAt (fun u : ℝ ↦ u * (Real.cos phi₀)⁻¹) ((Real.cos phi₀)⁻¹) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).mul_const (Real.cos phi₀)⁻¹
    have h2 : (fun u : ℝ ↦ lam₀ + u / Real.cos phi₀) =
        fun u ↦ lam₀ + u * (Real.cos phi₀)⁻¹ := by
      ext u; rw [div_eq_mul_inv]
    rw [h2]
    simpa using h1.const_add lam₀
  have hH0 : HasDerivAt (fun lam : ℝ ↦ H lam phi₀) dH_dlam (lam₀ + 0 / Real.cos phi₀) := by
    simpa [zero_div, add_zero] using hH
  have hH_u := hasDerivAt_matrix_scomp (A := fun lam ↦ H lam phi₀)
    (g := fun u : ℝ ↦ lam₀ + u / Real.cos phi₀) hH0 hlin
  have hR_u := hasDerivAt_basisRotationMatrix htheta0 htheta'
  have hprod := hasDerivAt_matrix_mul hH_u hR_u
  have heq : (Real.cos phi₀)⁻¹ • dH_dlam * basisRotationMatrix (theta 0) +
      H (lam₀ + 0 / Real.cos phi₀) phi₀ * (Real.tan phi₀ • skewGenerator) =
      (Real.cos phi₀)⁻¹ • dH_dlam + Real.tan phi₀ • (H lam₀ phi₀ * skewGenerator) := by
    simp [zero_div, add_zero, htheta0, basisRotationMatrix_zero, mul_one]
  rwa [heq] at hprod

/-- Northward partial derivative of $H(\mathbf{n}) R(u, v)$ at $\mathbf{n} = \mathbf{n}_0$
equals $\frac{\partial H}{\partial \phi}(\lambda_0, \phi_0)$. -/
theorem hasDerivAt_hybridNorth {H : ℝ → ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {dH_dphi : Matrix (Fin 2) (Fin 2) ℝ} {lam₀ phi₀ : ℝ}
    (hH : HasDerivAt (fun phi : ℝ ↦ H lam₀ phi) dH_dphi phi₀) :
    HasDerivAt (fun v : ℝ ↦ H lam₀ (phi₀ + v) * basisRotationMatrix 0) dH_dphi 0 := by
  have hlin : HasDerivAt (fun v : ℝ ↦ phi₀ + v) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add phi₀
  have hH0 : HasDerivAt (fun phi : ℝ ↦ H lam₀ phi) dH_dphi (phi₀ + 0) := by
    simpa using hH
  have hcomp := hasDerivAt_matrix_scomp (A := fun phi ↦ H lam₀ phi)
    (g := fun v : ℝ ↦ phi₀ + v) hH0 hlin
  simpa [basisRotationMatrix_zero, mul_one, one_smul] using hcomp

/-- Product rule for the hybrid Jacobian matrix $\widetilde{K}(t) = HR(t) \cdot K(t)$ at $t = 0$,
matching Eq. (18) of `arXiv:2411.17129v1`. -/
theorem hasDerivAt_hybridTransformMatrix {HR K : ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {HR' K' : Matrix (Fin 2) (Fin 2) ℝ}
    (hHR : HasDerivAt HR HR' 0) (hK : HasDerivAt K K' 0) :
    HasDerivAt (fun t : ℝ ↦ HR t * K t) (HR' * K 0 + HR 0 * K') 0 :=
  hasDerivAt_matrix_mul hHR hK

/-- Polar and antimeridian interruption penalty
$w^{\mathrm{pole}} \big((\mathbf{p}^{\mathrm{north}}_x)^2 + (\mathbf{p}^{\mathrm{north}}_y)^2\big)
+ \sum_{\mathbf{v} \in M} w^{\mathrm{antimer}}_{\mathbf{v}} \mathbf{v}_y^2$ keeping the North Pole
fixed and the interruption aligned along $y = 0$ through the Bering Strait. -/
def hybridInterruptionPenalty {ιV : Type*} (M : Finset ιV) (pNorth : ιV)
    (wPole : ℝ) (wAntimer : ιV → ℝ) (V : ιV → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  wPole * (V pNorth 0 ^ 2 + V pNorth 1 ^ 2) + ∑ v ∈ M, wAntimer v * V v 1 ^ 2

/-- The hybrid interruption penalty is nonnegative whenever the weights $w^{\mathrm{pole}}$ and
$w^{\mathrm{antimer}}_{\mathbf{v}}$ are nonnegative. -/
theorem hybridInterruptionPenalty_nonneg {ιV : Type*} (M : Finset ιV) (pNorth : ιV)
    {wPole : ℝ} (hwPole : 0 ≤ wPole) {wAntimer : ιV → ℝ}
    (hwAnt : ∀ v ∈ M, 0 ≤ wAntimer v) (V : ιV → EuclideanSpace ℝ (Fin 3)) :
    0 ≤ hybridInterruptionPenalty M pNorth wPole wAntimer V := by
  rw [hybridInterruptionPenalty]
  refine add_nonneg (mul_nonneg hwPole (add_nonneg (sq_nonneg _) (sq_nonneg _))) ?_
  exact Finset.sum_nonneg fun v hv ↦ mul_nonneg (hwAnt v hv) (sq_nonneg _)

/-- Exact Fréchet derivative of `hybridInterruptionPenalty` with respect to the vertex array
`V : ιV → EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def hybridInterruptionPenaltyFDeriv {ιV : Type*}
    (M : Finset ιV) (pNorth : ιV) (wPole : ℝ) (wAntimer : ιV → ℝ)
    (V : ιV → EuclideanSpace ℝ (Fin 3)) :
    (ιV → EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ :=
  (2 * wPole * V pNorth 0) •
      ((EuclideanSpace.proj (0 : Fin 3)).comp (ContinuousLinearMap.proj pNorth)) +
    (2 * wPole * V pNorth 1) •
      ((EuclideanSpace.proj (1 : Fin 3)).comp (ContinuousLinearMap.proj pNorth)) +
    ∑ v ∈ M, (2 * wAntimer v * V v 1) •
      ((EuclideanSpace.proj (1 : Fin 3)).comp (ContinuousLinearMap.proj v))

@[simp]
lemma hybridInterruptionPenaltyFDeriv_apply {ιV : Type*}
    (M : Finset ιV) (pNorth : ιV) (wPole : ℝ) (wAntimer : ιV → ℝ)
    (V dV : ιV → EuclideanSpace ℝ (Fin 3)) :
    hybridInterruptionPenaltyFDeriv M pNorth wPole wAntimer V dV =
      2 * wPole * V pNorth 0 * dV pNorth 0 +
        2 * wPole * V pNorth 1 * dV pNorth 1 +
        ∑ v ∈ M, 2 * wAntimer v * V v 1 * dV v 1 := by
  simp [hybridInterruptionPenaltyFDeriv, mul_assoc]

/-- Exact Fréchet derivative of the polar and Bering Strait antimeridian penalty
`hybridInterruptionPenalty` (`ms.tex:540–547`). -/
theorem hasFDerivAt_hybridInterruptionPenalty {n : ℕ}
    (M : Finset (Fin n)) (pNorth : Fin n) (wPole : ℝ) (wAntimer : Fin n → ℝ)
    (V : Fin n → EuclideanSpace ℝ (Fin 3)) :
    HasFDerivAt (hybridInterruptionPenalty M pNorth wPole wAntimer)
      (hybridInterruptionPenaltyFDeriv M pNorth wPole wAntimer V) V := by
  let coordCLM : Fin n → Fin 3 → (Fin n → EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ := fun v k ↦
    (EuclideanSpace.proj (𝕜 := ℝ) k).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ EuclideanSpace ℝ (Fin 3)) v)
  have hsq : ∀ (v : Fin n) (k : Fin 3),
      HasFDerivAt (fun W : Fin n → EuclideanSpace ℝ (Fin 3) ↦ W v k ^ 2)
        ((2 * V v k) • coordCLM v k) V := by
    intro v k
    have hpow := (hasDerivAt_pow 2 (coordCLM v k V)).comp_hasFDerivAt V (coordCLM v k).hasFDerivAt
    refine hpow.congr_fderiv ?_
    ext dV
    simp only [coordCLM, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, PiLp.proj_apply, smul_eq_mul, Nat.add_one_sub_one,
      pow_one, Nat.cast_ofNat]
  have hpole := ((hsq pNorth 0).add (hsq pNorth 1)).const_mul wPole
  have hant : HasFDerivAt
      (fun W : Fin n → EuclideanSpace ℝ (Fin 3) ↦ ∑ v ∈ M, wAntimer v * W v 1 ^ 2)
      (∑ v ∈ M, wAntimer v • ((2 * V v 1) • coordCLM v 1)) V :=
    HasFDerivAt.fun_sum fun v _ ↦ (hsq v 1).const_mul (wAntimer v)
  have htot : HasFDerivAt (hybridInterruptionPenalty M pNorth wPole wAntimer)
      ((wPole • ((2 * V pNorth 0) • coordCLM pNorth 0 + (2 * V pNorth 1) • coordCLM pNorth 1)) +
        ∑ v ∈ M, wAntimer v • ((2 * V v 1) • coordCLM v 1)) V :=
    (hpole.add hant).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine htot.congr_fderiv ?_
  ext dV
  simp only [coordCLM, add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, PiLp.proj_apply, hybridInterruptionPenaltyFDeriv_apply,
    smul_eq_mul]
  exact congr_arg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun v _ ↦ by ring)

/-- Hybrid projected Jacobian matrix $\widetilde{K}_T = H(\mathbf{n}_T) K_T$ anticipating the
target projection Jacobian $H(\mathbf{n}_T)$ at the triangle midpoint (`ms.tex:465–468`). -/
def hybridTransformMatrix (H_n K : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  H_n * K

/-- Real-valued hybrid total distortion (`ms.tex:465–468`, `542–545`): shape distortion is
evaluated on $\widetilde{K}_T = H(\mathbf{n}_T) K_T$ while scale distortion uses $K_T$, plus the
North Pole and antimeridian interruption penalties. -/
noncomputable def hybridDistortionReal {ιV ιT : Type*} [Fintype ιT]
    (m₀ wShp wScl s : ιT → ℝ) (H_n K : ιT → Matrix (Fin 2) (Fin 2) ℝ)
    (M : Finset ιV) (pNorth : ιV) (wPole : ℝ) (wAntimer : ιV → ℝ)
    (V : ιV → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (∑ t : ιT, m₀ t *
      (wShp t * shapeDistortionReal (hybridTransformMatrix (H_n t) (K t)) +
       wScl t * scaleDistortionReal (s t) (K t))) +
    hybridInterruptionPenalty M pNorth wPole wAntimer V

/-- Extended-real hybrid total distortion $\mathcal{D}(\mathcal{V}) \in [0, \infty]$ taking the
value $\infty$ whenever either $\det \widetilde{K}_T \le 0$ or $\det K_T \le 0$ for any triangle
$T \in \mathcal{T}$ (`ms.tex:465–468`, `542–545`). -/
noncomputable def hybridDistortion {ιV ιT : Type*} [Fintype ιT]
    (m₀ wShp wScl s : ιT → ℝ) (H_n K : ιT → Matrix (Fin 2) (Fin 2) ℝ)
    (M : Finset ιV) (pNorth : ιV) (wPole : ℝ) (wAntimer : ιV → ℝ)
    (V : ιV → EuclideanSpace ℝ (Fin 3)) : ENNReal :=
  (∑ t : ιT, ENNReal.ofReal (m₀ t) *
      (ENNReal.ofReal (wShp t) * shapeDistortion (hybridTransformMatrix (H_n t) (K t)) +
       ENNReal.ofReal (wScl t) * scaleDistortion (s t) (K t))) +
    ENNReal.ofReal (hybridInterruptionPenalty M pNorth wPole wAntimer V)

/-- Multi-stage continuation error weight $W^{\mathrm{err}}_k = 1$ at stage $k \in \mathbb{N}$
(`ms.tex:559`, indexing stage $1$ as $k = 0$). -/
def stageErrorWeight (_k : ℕ) : ℝ := 1

/-- Multi-stage continuation distortion weight $W^{\mathrm{dist}}_k = 10^{-(k+1)}$ at stage
$k \in \mathbb{N}$ (`ms.tex:559`, starting at $W^{\mathrm{dist}}_0 = 0.1$ and multiplying by
$0.1$ at each stage). -/
noncomputable def stageDistWeight (k : ℕ) : ℝ := (1 / 10 : ℝ) ^ (k + 1)

/-- Multi-stage continuation gradient stopping threshold $\gamma_k = 10^{-(k+2)}$ at stage
$k \in \mathbb{N}$ (`ms.tex:559`, starting at $\gamma_0 = 0.01$ and multiplying by $0.1$ at each
stage). -/
noncomputable def stageGradTol (k : ℕ) : ℝ := (1 / 10 : ℝ) ^ (k + 2)

/-- Every stage distortion weight $W^{\mathrm{dist}}_k$ is strictly positive. -/
theorem stageDistWeight_pos (k : ℕ) : 0 < stageDistWeight k := by
  rw [stageDistWeight]; positivity

/-- Every stage gradient threshold $\gamma_k$ is strictly positive. -/
theorem stageGradTol_pos (k : ℕ) : 0 < stageGradTol k := by
  rw [stageGradTol]; positivity

/-- Going from stage $k$ to stage $k + 1$ multiplies $W^{\mathrm{dist}}_k$ by $1 / 10$. -/
theorem stageDistWeight_succ (k : ℕ) :
    stageDistWeight (k + 1) = (1 / 10 : ℝ) * stageDistWeight k := by
  simp only [stageDistWeight, pow_succ']

/-- Going from stage $k$ to stage $k + 1$ multiplies $\gamma_k$ by $1 / 10$. -/
theorem stageGradTol_succ (k : ℕ) :
    stageGradTol (k + 1) = (1 / 10 : ℝ) * stageGradTol k := by
  simp only [stageGradTol, pow_succ']

/-- Initial octahedral mesh triangle count $8 \cdot 48^2 = 18432$ used in the Liquid Earth
projection optimization (`ms.tex:549`). -/
def liquidEarthTriangleCount : ℕ := 8 * 48 ^ 2

@[simp]
theorem liquidEarthTriangleCount_eq : liquidEarthTriangleCount = 18432 := by decide

/-- Base subdivided regular octahedron triangle count $8 \cdot 1024 = 8192$ (`ms.tex:160`). -/
def octahedronSubdivTriangleCount : ℕ := 8 * 1024

@[simp]
theorem octahedronSubdivTriangleCount_eq : octahedronSubdivTriangleCount = 8192 := by decide

end Papers.arxiv_2411_17129
