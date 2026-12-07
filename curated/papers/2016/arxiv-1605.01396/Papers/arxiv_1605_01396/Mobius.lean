module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saul Schleimer, Henry Segerman, "Squares
   that Look Round: Transforming Spherical Images", arXiv:1605.01396 (v1),
   https://arxiv.org/abs/1605.01396. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.CoronaCauchyBeltrami.RiemannUniformization
public import PaperLib.Dynamics.Complex.ClassK
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Geometry.Manifold.MFDeriv.Defs
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.Topology.Compactification.OnePoint.ProjectiveLine
public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
public import TauCeti.RepresentationTheory.SU2.Adjoint
public import TauCeti.Topology.Compactification.OnePoint.Antipode
public import TauCeti.Topology.Compactification.OnePoint.MultipleTransitivity
public import TauCeti.Topology.Compactification.OnePoint.ProjectiveLine

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Equirectangular Coordinates, Stereographic Projection, and Möbius Transformations

This module formalizes the spherical projection and Möbius transformation foundations from the
introduction and Möbius transformations section of Schleimer and Segerman, *Squares that Look Round:
Transforming Spherical Images* (`arXiv:1605.01396v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_1605_01396.equirectangularVec`,
  `Papers.arxiv_1605_01396.equirectangularToSphere`,
  `Papers.arxiv_1605_01396.equirectangular_not_conformal`: equirectangular parameterization of
  $S^2 \subset \mathbb{R}^3$ by longitude and latitude, and failure of conformality away from the
  equator.
- `Papers.arxiv_1605_01396.stereographicToRiemannSphere`,
  `Papers.arxiv_1605_01396.riemannSphereToSphere`,
  `Papers.arxiv_1605_01396.stereographicHomeomorph`: stereographic projection
  $\rho : S^2 \simeqₜ \widehat{\mathbb{C}}$ from the north pole $(0, 0, 1)$ and its explicit
  rational inverse.
- `Papers.arxiv_1605_01396.mobiusMatrix`, `Papers.arxiv_1605_01396.mobiusHomeomorph`,
  `Papers.arxiv_1605_01396.mobius_equivProjectivization`,
  `Papers.arxiv_1605_01396.mobiusMatrix_mul`, `Papers.arxiv_1605_01396.mobiusMatrix_inv`,
  `Papers.arxiv_1605_01396.mdifferentiable_mobius`,
  `Papers.arxiv_1605_01396.mfderiv_mobius_coe_apply`: fractional linear transformations on
  $\widehat{\mathbb{C}}$, bridge to $\mathbb{P}^1(\mathbb{C})$, matrix composition/inversion
  laws, holomorphicity, and nonvanishing complex derivative $(ad - bc)/(cz + d)^2$.
- `Papers.arxiv_1605_01396.ellipticMobius`, `Papers.arxiv_1605_01396.hyperbolicMobius`,
  `Papers.arxiv_1605_01396.parabolicMobius`, `Papers.arxiv_1605_01396.loxodromicMobius`,
  `Papers.arxiv_1605_01396.exists_mobius_conj_elliptic_fixing`,
  `Papers.arxiv_1605_01396.exists_mobius_conj_hyperbolic_fixing`: standard normal forms and
  conjugacy fixing any two distinct points of $\widehat{\mathbb{C}}$.
- `Papers.arxiv_1605_01396.loxodromic_two_i_not_psl_conj`,
  `Papers.arxiv_1605_01396.loxodromic_two_i_not_gl_scalar_conj`,
  `Papers.arxiv_1605_01396.psl2c_conjugacy_classification`: counterexample showing $z \mapsto 2iz$
  is not conjugate to any elliptic, hyperbolic, or parabolic normal form, and the complete
  conjugacy classification in $\mathrm{PSL}(2, \mathbb{C})$.
- `Papers.arxiv_1605_01396.mobiusSphereAction`,
  `Papers.arxiv_1605_01396.mobiusSphereAction_isometry_iff_mem_range_toPSL`,
  `Papers.arxiv_1605_01396.mobiusSphereAction_isometry_iff_exists_so3`,
  `Papers.arxiv_1605_01396.mobiusSphereAction_isometry_iff_geodesic_dist`,
  `Papers.arxiv_1605_01396.mobiusSphereAction_isometry_iff_su2_conj_elliptic`: characterization of
  spherical-distance-preserving Möbius transformations as rotations in $\mathrm{PSU}(2) \cong
  \mathrm{SO}(3)$ (elliptic transformations fixing a pair of antipodal points).

## Source correspondence

- Section *"Introduction"* of `spherical_image_effects.tex` (`arXiv:1605.01396v1`): equirectangular
  coordinates $(\mathrm{lon}, \mathrm{lat})$ on $S^2$ and distortion of angles and distances.
- Section *"Möbius transformations"* of `spherical_image_effects.tex` (`arXiv:1605.01396v1`):
  stereographic projection $\rho(u, v, w) = (u + iv)/(1 - w)$, Möbius transformations
  $M(z) = (az + b)/(cz + d)$ and $\mathbb{CP}^1$, elliptic/hyperbolic/parabolic normal forms,
  two-point fixed conjugacy, spherical-distance isometries, conformality, and conjugacy
  classification.

## Formalization notes

- In Section *"Möbius transformations"* (lines 247–250 of `spherical_image_effects.tex`,
  `arXiv:1605.01396v1`), the authors state that every Möbius transformation is conjugate to an
  elliptic rotation $z \mapsto e^{i\theta} z$, a hyperbolic scaling $z \mapsto \lambda z$
  ($\lambda \in \mathbb{R}$), or a parabolic translation $z \mapsto z + w$. Over $\mathbb{C}$,
  general loxodromic transformations $z \mapsto \lambda e^{i\theta} z$ with $\lambda > 0$,
  $\lambda \ne 1$, and $\theta \notin \pi\mathbb{Z}$ (such as $z \mapsto 2iz$) have non-real
  trace-squared-to-determinant ratio $\mathrm{tr}^2 / \det = 2 + \frac{3}{2}i$ and are not
  conjugate in $\mathrm{PSL}(2, \mathbb{C})$ or $\mathrm{PGL}(2, \mathbb{C})$ to any of those three
  subfamilies.
-/

public section

open Complex Filter Function Matrix Metric OnePoint Polynomial Set Topology
open scoped ContDiff LinearAlgebra.Projectivization Manifold MatrixGroups RealInnerProductSpace

namespace Papers.arxiv_1605_01396

/-! ### 1. Equirectangular Projection on the Unit Sphere -/

/-- The unit vector $(\cos \mathrm{lat} \cos \mathrm{lon}, \cos \mathrm{lat} \sin \mathrm{lon},
\sin \mathrm{lat}) \in \mathbb{R}^3$ corresponding to spherical coordinates
$(\mathrm{lon}, \mathrm{lat})$. -/
noncomputable def equirectangularVec (lon lat : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.cos lat * Real.cos lon, Real.cos lat * Real.sin lon, Real.sin lat]

@[simp, grind =]
lemma equirectangularVec_apply_zero (lon lat : ℝ) :
    equirectangularVec lon lat 0 = Real.cos lat * Real.cos lon := by
  rw [equirectangularVec]; rfl

@[simp, grind =]
lemma equirectangularVec_apply_one (lon lat : ℝ) :
    equirectangularVec lon lat 1 = Real.cos lat * Real.sin lon := by
  rw [equirectangularVec]; rfl

@[simp, grind =]
lemma equirectangularVec_apply_two (lon lat : ℝ) :
    equirectangularVec lon lat 2 = Real.sin lat := by
  rw [equirectangularVec]; rfl

/-- Every equirectangular coordinate vector lies on the unit sphere in $\mathbb{R}^3$. -/
theorem norm_equirectangularVec (lon lat : ℝ) : ‖equirectangularVec lon lat‖ = 1 := by
  have hsq : ‖equirectangularVec lon lat‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs, equirectangularVec_apply_zero,
      equirectangularVec_apply_one, equirectangularVec_apply_two]
    calc
      (Real.cos lat * Real.cos lon) ^ 2 + (Real.cos lat * Real.sin lon) ^ 2 + Real.sin lat ^ 2
        = Real.cos lat ^ 2 * (Real.cos lon ^ 2 + Real.sin lon ^ 2) + Real.sin lat ^ 2 := by ring
      _ = Real.cos lat ^ 2 * 1 + Real.sin lat ^ 2 := by rw [Real.cos_sq_add_sin_sq]
      _ = 1 := by rw [mul_one, Real.cos_sq_add_sin_sq]
  nlinarith [norm_nonneg (equirectangularVec lon lat)]

/-- The equirectangular parameterization mapping longitude and latitude
$(\mathrm{lon}, \mathrm{lat})$ to the unit sphere $S^2 \subset \mathbb{R}^3$. -/
noncomputable def equirectangularToSphere (lon lat : ℝ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨equirectangularVec lon lat, mem_sphere_zero_iff_norm.mpr (norm_equirectangularVec lon lat)⟩

@[simp, grind =]
lemma coe_equirectangularToSphere (lon lat : ℝ) :
    (equirectangularToSphere lon lat : EuclideanSpace ℝ (Fin 3)) = equirectangularVec lon lat := by
  rw [equirectangularToSphere]

/-- Periodicity of `equirectangularToSphere` by $2\pi$ in longitude. -/
theorem equirectangularToSphere_add_two_pi (lon lat : ℝ) :
    equirectangularToSphere (lon + 2 * Real.pi) lat = equirectangularToSphere lon lat := by
  ext i; fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Continuity of the equirectangular map $(\mathrm{lon}, \mathrm{lat}) \mapsto S^2$. -/
theorem continuous_equirectangularToSphere :
    Continuous (Function.uncurry equirectangularToSphere) := by
  refine Continuous.subtype_mk ?_ _
  refine (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv.continuous.comp ?_
  rw [continuous_pi_iff]; intro i; fin_cases i <;> fun_prop

/-- Non-conformality of the equirectangular parameterization: at latitude $\pi / 3$, the
orthogonal longitude and latitude tangent vectors have distinct Euclidean norms ($1/2 \ne 1$). -/
theorem equirectangular_not_conformal :
    ∃ (lon lat : ℝ) (vLon vLat : EuclideanSpace ℝ (Fin 3)),
      HasDerivAt (fun x ↦ equirectangularVec x lat) vLon lon ∧
      HasDerivAt (fun y ↦ equirectangularVec lon y) vLat lat ∧
      ⟪vLon, vLat⟫ = 0 ∧ ‖vLon‖ ≠ ‖vLat‖ := by
  let L : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
  refine ⟨0, Real.pi / 3,
    WithLp.toLp 2 ![0, Real.cos (Real.pi / 3), 0],
    WithLp.toLp 2 ![-Real.sin (Real.pi / 3), 0, Real.cos (Real.pi / 3)], ?_, ?_, ?_, ?_⟩
  · have hf : HasFDerivAt
        (fun x : ℝ ↦ (![Real.cos (Real.pi / 3) * Real.cos x,
          Real.cos (Real.pi / 3) * Real.sin x, Real.sin (Real.pi / 3)] : Fin 3 → ℝ))
        (ContinuousLinearMap.pi fun i ↦
          ContinuousLinearMap.toSpanSingleton ℝ ((![0, Real.cos (Real.pi / 3), 0] : Fin 3 → ℝ) i))
        0 := by
      refine hasFDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i
      · simpa using ((Real.hasDerivAt_cos (0 : ℝ)).const_mul (Real.cos (Real.pi / 3))).hasFDerivAt
      · simpa using ((Real.hasDerivAt_sin (0 : ℝ)).const_mul (Real.cos (Real.pi / 3))).hasFDerivAt
      · simpa using (hasDerivAt_const (0 : ℝ) (Real.sin (Real.pi / 3))).hasFDerivAt
    have hpi : HasDerivAt
        (fun x : ℝ ↦ (![Real.cos (Real.pi / 3) * Real.cos x,
          Real.cos (Real.pi / 3) * Real.sin x, Real.sin (Real.pi / 3)] : Fin 3 → ℝ))
        (![0, Real.cos (Real.pi / 3), 0] : Fin 3 → ℝ) 0 := by
      simpa using hf.hasDerivAt
    exact L.hasFDerivAt.comp_hasDerivAt 0 hpi
  · have hf : HasFDerivAt
        (fun y : ℝ ↦ (![Real.cos y * Real.cos 0,
          Real.cos y * Real.sin 0, Real.sin y] : Fin 3 → ℝ))
        (ContinuousLinearMap.pi fun i ↦
          ContinuousLinearMap.toSpanSingleton ℝ
            ((![-Real.sin (Real.pi / 3), 0, Real.cos (Real.pi / 3)] : Fin 3 → ℝ) i))
        (Real.pi / 3) := by
      refine hasFDerivAt_pi.mpr fun i ↦ ?_
      fin_cases i
      · simpa using ((Real.hasDerivAt_cos (Real.pi / 3)).mul_const (Real.cos 0)).hasFDerivAt
      · simpa using (hasDerivAt_const (Real.pi / 3) (0 : ℝ)).hasFDerivAt
      · simpa using (Real.hasDerivAt_sin (Real.pi / 3)).hasFDerivAt
    have hpi : HasDerivAt
        (fun y : ℝ ↦ (![Real.cos y * Real.cos 0,
          Real.cos y * Real.sin 0, Real.sin y] : Fin 3 → ℝ))
        (![-Real.sin (Real.pi / 3), 0, Real.cos (Real.pi / 3)] : Fin 3 → ℝ) (Real.pi / 3) := by
      simpa using hf.hasDerivAt
    exact L.hasFDerivAt.comp_hasDerivAt (Real.pi / 3) hpi
  · simp [EuclideanSpace.inner_eq_star_dotProduct]
  · have hlon : ‖(WithLp.toLp 2 ![0, Real.cos (Real.pi / 3), 0] : EuclideanSpace ℝ (Fin 3))‖ =
        1 / 2 := by
      have hsq : ‖(WithLp.toLp 2 ![0, Real.cos (Real.pi / 3), 0] :
          EuclideanSpace ℝ (Fin 3))‖ ^ 2 = (1 / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_three, Real.cos_pi_div_three]
      nlinarith [norm_nonneg
        (WithLp.toLp 2 ![0, Real.cos (Real.pi / 3), 0] : EuclideanSpace ℝ (Fin 3))]
    have hlat : ‖(WithLp.toLp 2 ![-Real.sin (Real.pi / 3), 0, Real.cos (Real.pi / 3)] :
        EuclideanSpace ℝ (Fin 3))‖ = 1 := by
      have h3 : (Real.sqrt 3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
      have hsq : ‖(WithLp.toLp 2 ![-Real.sin (Real.pi / 3), 0, Real.cos (Real.pi / 3)] :
          EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp only [Fin.sum_univ_three, Real.cos_pi_div_three, Real.sin_pi_div_three,
          Real.norm_eq_abs, sq_abs]
        dsimp; linear_combination (1 / 4 : ℝ) * h3
      nlinarith [norm_nonneg
        (WithLp.toLp 2 ![-Real.sin (Real.pi / 3), 0, Real.cos (Real.pi / 3)] :
          EuclideanSpace ℝ (Fin 3))]
    rw [hlon, hlat]; norm_num

/-! ### 2. Stereographic Projection $S^2 \simeqₜ \widehat{\mathbb{C}}$ -/

/-- The north pole $(0, 0, 1) \in S^2 \subset \mathbb{R}^3$. -/
noncomputable def northPole : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  equirectangularToSphere 0 (Real.pi / 2)

@[simp, grind =]
lemma coe_northPole :
    (northPole : EuclideanSpace ℝ (Fin 3)) = WithLp.toLp 2 ![0, 0, 1] := by
  ext i; fin_cases i <;> simp [northPole]

/-- A point $(u, v, w) \in S^2$ equals the north pole $(0, 0, 1)$ if and only if $w = 1$. -/
theorem sphere_eq_northPole_iff (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    p = northPole ↔ (p : EuclideanSpace ℝ (Fin 3)) 2 = 1 := by
  refine ⟨fun hp ↦ by simp [hp], fun hw ↦ ?_⟩
  have hnorm : ‖(p : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [mem_sphere_zero_iff_norm.mp p.2, one_pow]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hnorm
  simp only [Real.norm_eq_abs, sq_abs, hw, one_pow] at hnorm
  have hu : (p : EuclideanSpace ℝ (Fin 3)) 0 = 0 := by
    nlinarith [sq_nonneg ((p : EuclideanSpace ℝ (Fin 3)) 0),
      sq_nonneg ((p : EuclideanSpace ℝ (Fin 3)) 1)]
  have hv : (p : EuclideanSpace ℝ (Fin 3)) 1 = 0 := by
    nlinarith [sq_nonneg ((p : EuclideanSpace ℝ (Fin 3)) 0),
      sq_nonneg ((p : EuclideanSpace ℝ (Fin 3)) 1)]
  ext i; fin_cases i <;> simp [hu, hv, hw]

/-- Stereographic projection $\rho : S^2 \to \widehat{\mathbb{C}}$ from the north pole $(0, 0, 1)$,
defined by $\rho(u, v, w) = (u + iv)/(1 - w)$ for $w \ne 1$ and $\rho(0, 0, 1) = \infty$. -/
noncomputable def stereographicToRiemannSphere
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) : OnePoint ℂ :=
  let u := (p : EuclideanSpace ℝ (Fin 3)) 0
  let v := (p : EuclideanSpace ℝ (Fin 3)) 1
  let w := (p : EuclideanSpace ℝ (Fin 3)) 2
  if w = 1 then (∞ : OnePoint ℂ)
  else ((((u : ℂ) + Complex.I * (v : ℂ)) / ((1 - w : ℝ) : ℂ) : ℂ) : OnePoint ℂ)

@[simp, grind =]
lemma stereographicToRiemannSphere_northPole :
    stereographicToRiemannSphere northPole = (∞ : OnePoint ℂ) := by
  simp [stereographicToRiemannSphere]

/-- Evaluation of `stereographicToRiemannSphere` away from the north pole. -/
lemma stereographicToRiemannSphere_of_ne_northPole
    {p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hp : p ≠ northPole) :
    stereographicToRiemannSphere p =
      ((((((p : EuclideanSpace ℝ (Fin 3)) 0 : ℂ) +
        Complex.I * ((p : EuclideanSpace ℝ (Fin 3)) 1 : ℂ)) /
        ((1 - (p : EuclideanSpace ℝ (Fin 3)) 2 : ℝ) : ℂ) : ℂ) : OnePoint ℂ)) := by
  have hw : (p : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1 :=
    fun h ↦ hp ((sphere_eq_northPole_iff p).mpr h)
  simp [stereographicToRiemannSphere, hw]

private noncomputable def riemannSphereToVec (q : OnePoint ℂ) : EuclideanSpace ℝ (Fin 3) :=
  OnePoint.rec (WithLp.toLp 2 ![0, 0, 1])
    (fun z : ℂ ↦ WithLp.toLp 2 ![2 * z.re / (‖z‖ ^ 2 + 1),
      2 * z.im / (‖z‖ ^ 2 + 1), (‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1)]) q

private lemma norm_riemannSphereToVec (q : OnePoint ℂ) : ‖riemannSphereToVec q‖ = 1 := by
  induction q using OnePoint.rec with
  | infty =>
    have hsq : ‖riemannSphereToVec (∞ : OnePoint ℂ)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      change (0 : ℝ) ^ 2 + 0 ^ 2 + 1 ^ 2 = 1; norm_num
    nlinarith [norm_nonneg (riemannSphereToVec (∞ : OnePoint ℂ))]
  | coe z =>
    have hden : ‖z‖ ^ 2 + 1 ≠ 0 := by positivity
    have hnormsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
      rw [← Complex.normSq_add_mul_I z.re z.im, Complex.re_add_im, Complex.normSq_eq_norm_sq]
    have hsq : ‖riemannSphereToVec z‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
      change (2 * z.re / (‖z‖ ^ 2 + 1)) ^ 2 + (2 * z.im / (‖z‖ ^ 2 + 1)) ^ 2 +
        ((‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1)) ^ 2 = 1
      field_simp; linear_combination 4 * hnormsq
    nlinarith [norm_nonneg (riemannSphereToVec z)]

/-- Inverse stereographic projection $\rho^{-1} : \widehat{\mathbb{C}} \to S^2$, sending
$z \in \mathbb{C}$ to $(2\mathrm{Re}\,z, 2\mathrm{Im}\,z, \|z\|^2 - 1) / (\|z\|^2 + 1)$
and $\infty$ to $(0, 0, 1)$. -/
noncomputable def riemannSphereToSphere (q : OnePoint ℂ) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨riemannSphereToVec q, mem_sphere_zero_iff_norm.mpr (norm_riemannSphereToVec q)⟩

@[simp, grind =]
lemma riemannSphereToSphere_infty : riemannSphereToSphere (∞ : OnePoint ℂ) = northPole := by
  ext i; fin_cases i
  · change (0 : ℝ) = (northPole : EuclideanSpace ℝ (Fin 3)) 0; simp
  · change (0 : ℝ) = (northPole : EuclideanSpace ℝ (Fin 3)) 1; simp
  · change (1 : ℝ) = (northPole : EuclideanSpace ℝ (Fin 3)) 2; simp

@[simp, grind =]
lemma coe_riemannSphereToSphere_coe (z : ℂ) :
    (riemannSphereToSphere z : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ![2 * z.re / (‖z‖ ^ 2 + 1),
        2 * z.im / (‖z‖ ^ 2 + 1), (‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1)] := by
  rw [riemannSphereToSphere]; rfl

/-- Left-inverse identity $\rho^{-1}(\rho(p)) = p$ on $S^2$. -/
theorem riemannSphereToSphere_stereographicToRiemannSphere
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    riemannSphereToSphere (stereographicToRiemannSphere p) = p := by
  by_cases hp : p = northPole
  · subst hp; simp
  · rw [stereographicToRiemannSphere_of_ne_northPole hp]
    set u := (p : EuclideanSpace ℝ (Fin 3)) 0
    set v := (p : EuclideanSpace ℝ (Fin 3)) 1
    set w := (p : EuclideanSpace ℝ (Fin 3)) 2
    have hw : w ≠ 1 := fun h ↦ hp ((sphere_eq_northPole_iff p).mpr h)
    have h1w : (1 - w : ℝ) ≠ 0 := sub_ne_zero.mpr hw.symm
    have hsphere : u ^ 2 + v ^ 2 + w ^ 2 = 1 := by
      have hnorm : ‖(p : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
        rw [mem_sphere_zero_iff_norm.mp p.2, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hnorm
      simpa [Real.norm_eq_abs, sq_abs, u, v, w] using hnorm
    set z : ℂ := ((u : ℂ) + Complex.I * (v : ℂ)) / ((1 - w : ℝ) : ℂ)
    have hzre : z.re = u / (1 - w) := by
      dsimp [z]; rw [Complex.div_ofReal_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hzim : z.im = v / (1 - w) := by
      dsimp [z]; rw [Complex.div_ofReal_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    have hznorm : ‖z‖ ^ 2 = (u ^ 2 + v ^ 2) / (1 - w) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hzre, hzim]; field_simp
    have hden : ‖z‖ ^ 2 + 1 ≠ 0 := by positivity
    ext i; fin_cases i
    · change 2 * z.re / (‖z‖ ^ 2 + 1) = u
      rw [hzre, hznorm]; field_simp; linear_combination -u * hsphere
    · change 2 * z.im / (‖z‖ ^ 2 + 1) = v
      rw [hzim, hznorm]; field_simp; linear_combination -v * hsphere
    · change (‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1) = w
      rw [hznorm]; field_simp; linear_combination (1 - w) * hsphere

/-- Right-inverse identity $\rho(\rho^{-1}(q)) = q$ on $\widehat{\mathbb{C}}$. -/
theorem stereographicToRiemannSphere_riemannSphereToSphere (q : OnePoint ℂ) :
    stereographicToRiemannSphere (riemannSphereToSphere q) = q := by
  induction q using OnePoint.rec with
  | infty => simp
  | coe z =>
    have hden : ‖z‖ ^ 2 + 1 ≠ 0 := by positivity
    have hw : (riemannSphereToSphere z : EuclideanSpace ℝ (Fin 3)) 2 ≠ 1 := by
      change (‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1) ≠ 1
      rw [ne_eq, div_eq_one_iff_eq hden]; linarith
    have hp : riemannSphereToSphere z ≠ northPole :=
      fun h ↦ hw ((sphere_eq_northPole_iff _).mp h)
    rw [stereographicToRiemannSphere_of_ne_northPole hp, OnePoint.coe_eq_coe]
    simp only [coe_riemannSphereToSphere_coe]; push_cast
    have hdenC : ((‖z‖ : ℂ) ^ 2 + 1) ≠ 0 := by exact_mod_cast hden
    have hreim : (z.re : ℂ) + Complex.I * (z.im : ℂ) = z := by
      rw [mul_comm]; exact Complex.re_add_im z
    field_simp; linear_combination 2 * hreim

private lemma tendsto_norm_coclosedCompact_atTop :
    Tendsto (fun z : ℂ ↦ ‖z‖) (coclosedCompact ℂ) atTop := by
  rw [coclosedCompact_eq_cocompact, hasBasis_cocompact.tendsto_left_iff]
  intro s hs; rw [mem_atTop_sets] at hs; obtain ⟨R, hR⟩ := hs
  refine ⟨Metric.closedBall (0 : ℂ) (max R 0), isCompact_closedBall _ _, fun z hz ↦ ?_⟩
  rw [Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le] at hz
  exact hR _ ((le_max_left R 0).trans hz.le)

private lemma tendsto_coord_div_normSq_add_one (f : ℂ → ℝ) (hf : ∀ z, |f z| ≤ ‖z‖) :
    Tendsto (fun z : ℂ ↦ 2 * f z / (‖z‖ ^ 2 + 1)) (coclosedCompact ℂ) (𝓝 0) := by
  have hpow2 : Tendsto (fun r : ℝ ↦ r ^ 2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (g := fun z : ℂ ↦ 2 * ‖z‖ / (‖z‖ ^ 2 + 1))
    (fun _ ↦ norm_nonneg _) (fun z ↦ ?_) ?_
  · have hpos : (0 : ℝ) < ‖z‖ ^ 2 + 1 := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos hpos]
    gcongr; exact hf z
  · have hdiv : Tendsto (fun r : ℝ ↦ (2 / r) / (1 + 1 / r ^ 2)) atTop (𝓝 0) := by
      convert ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_id).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hpow2)) (by norm_num) using 1
      · rfl
      · norm_num
    refine Tendsto.comp (g := fun r : ℝ ↦ 2 * r / (r ^ 2 + 1))
      (hdiv.congr' ?_) tendsto_norm_coclosedCompact_atTop
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    have hr0 : r ≠ 0 := hr.ne'; have hr2 : r ^ 2 + 1 ≠ 0 := by positivity
    field_simp

private lemma continuous_riemannSphereToSphere : Continuous riemannSphereToSphere := by
  let L := (WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toContinuousLinearEquiv
  rw [OnePoint.continuous_iff]
  refine ⟨?_, ?_⟩
  · rw [tendsto_subtype_rng]
    have hpow2 : Tendsto (fun r : ℝ ↦ r ^ 2) atTop atTop :=
      tendsto_pow_atTop (by norm_num : 2 ≠ 0)
    have h2' : Tendsto (fun r : ℝ ↦ (1 - 1 / r ^ 2) / (1 + 1 / r ^ 2)) atTop (𝓝 1) := by
      convert ((tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hpow2)).div
        ((tendsto_const_nhds (x := (1 : ℝ))).add
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hpow2)) (by norm_num) using 1
      norm_num
    have h2 : Tendsto (fun z : ℂ ↦ (‖z‖ ^ 2 - 1) / (‖z‖ ^ 2 + 1)) (coclosedCompact ℂ) (𝓝 1) := by
      refine Tendsto.comp (g := fun r : ℝ ↦ (r ^ 2 - 1) / (r ^ 2 + 1))
        (h2'.congr' ?_) tendsto_norm_coclosedCompact_atTop
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
      have hr0 : r ≠ 0 := hr.ne'; have hr2 : r ^ 2 + 1 ≠ 0 := by positivity
      field_simp
    have hpi : Tendsto (fun z : ℂ ↦ (riemannSphereToVec z : Fin 3 → ℝ))
        (coclosedCompact ℂ) (𝓝 (riemannSphereToVec (∞ : OnePoint ℂ) : Fin 3 → ℝ)) := by
      rw [tendsto_pi_nhds]; intro i; fin_cases i
      · exact tendsto_coord_div_normSq_add_one Complex.re Complex.abs_re_le_norm
      · exact tendsto_coord_div_normSq_add_one Complex.im Complex.abs_im_le_norm
      · exact h2
    exact (L.continuous.tendsto _).comp hpi
  · refine Continuous.subtype_mk (L.continuous.comp (continuous_pi_iff.mpr fun i ↦ ?_)) _
    fin_cases i <;> exact Continuous.div (by fun_prop) (by fun_prop) (fun z ↦ by positivity)

/-- Homeomorphism $S^2 \simeqₜ \widehat{\mathbb{C}}$ given by stereographic projection from the
north pole $(0, 0, 1)$ and its explicit inverse. -/
noncomputable def stereographicHomeomorph :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ≃ₜ OnePoint ℂ :=
  (Continuous.homeoOfEquivCompactToT2
    (f := ⟨riemannSphereToSphere, stereographicToRiemannSphere,
      stereographicToRiemannSphere_riemannSphereToSphere,
      riemannSphereToSphere_stereographicToRiemannSphere⟩)
    continuous_riemannSphereToSphere).symm

@[simp, grind =]
lemma stereographicHomeomorph_apply (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    stereographicHomeomorph p = stereographicToRiemannSphere p := by
  rw [stereographicHomeomorph]; rfl

@[simp, grind =]
lemma stereographicHomeomorph_symm_apply (q : OnePoint ℂ) :
    stereographicHomeomorph.symm q = riemannSphereToSphere q := by
  rw [stereographicHomeomorph]; rfl

/-! ### 3. Möbius Transformations, Projective Action, Composition, and Conformality -/

/-- The invertible $2 \times 2$ complex matrix $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ in
$\mathrm{GL}(2, \mathbb{C})$ associated with $ad - bc \ne 0$. -/
noncomputable def mobiusMatrix (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) : GL (Fin 2) ℂ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero (Matrix.of ![![a, b], ![c, d]]) (by
    rw [Matrix.det_fin_two]; exact hdet)

@[simp, grind =]
lemma mobiusMatrix_zero_zero (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) :
    (mobiusMatrix a b c d hdet : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = a := by
  rw [mobiusMatrix]; rfl

@[simp, grind =]
lemma mobiusMatrix_zero_one (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) :
    (mobiusMatrix a b c d hdet : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = b := by
  rw [mobiusMatrix]; rfl

@[simp, grind =]
lemma mobiusMatrix_one_zero (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) :
    (mobiusMatrix a b c d hdet : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = c := by
  rw [mobiusMatrix]; rfl

@[simp, grind =]
lemma mobiusMatrix_one_one (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) :
    (mobiusMatrix a b c d hdet : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = d := by
  rw [mobiusMatrix]; rfl

@[simp, grind =]
lemma det_mobiusMatrix (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) :
    (mobiusMatrix a b c d hdet : Matrix (Fin 2) (Fin 2) ℂ).det = a * d - b * c := by
  rw [Matrix.det_fin_two]; rfl

/-- The Möbius homeomorphism $M(z) = (az + b)/(cz + d)$ on $\widehat{\mathbb{C}}$ for
$ad - bc \ne 0$. -/
noncomputable def mobiusHomeomorph (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) :
    OnePoint ℂ ≃ₜ OnePoint ℂ :=
  Complex.mobiusHomeomorph hdet

lemma mobiusHomeomorph_def (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) :
    mobiusHomeomorph a b c d hdet = Complex.mobiusHomeomorph hdet := by
  rw [mobiusHomeomorph]

@[simp, grind =]
lemma mobiusHomeomorph_apply (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) (p : OnePoint ℂ) :
    mobiusHomeomorph a b c d hdet p = Complex.mobiusMap a b c d p := by
  rw [mobiusHomeomorph]; rfl

lemma mobiusHomeomorph_coe_of_ne {a b c d z : ℂ} (hdet : a * d - b * c ≠ 0)
    (hz : c * z + d ≠ 0) :
    mobiusHomeomorph a b c d hdet z = (((a * z + b) / (c * z + d) : ℂ) : OnePoint ℂ) := by
  simp [hz]

lemma mobiusHomeomorph_coe_of_eq_zero {a b c d z : ℂ} (hdet : a * d - b * c ≠ 0)
    (hz : c * z + d = 0) :
    mobiusHomeomorph a b c d hdet z = (∞ : OnePoint ℂ) := by
  simp [hz]

/-- Evaluation of `mobiusHomeomorph` at $\infty$. -/
lemma mobiusHomeomorph_infty (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) :
    mobiusHomeomorph a b c d hdet (∞ : OnePoint ℂ) =
      if c = 0 then (∞ : OnePoint ℂ) else ((a / c : ℂ) : OnePoint ℂ) := by
  simp

/-- Agreement of `mobiusHomeomorph` with the $\mathrm{GL}(2, \mathbb{C})$ action on
`OnePoint ℂ`. -/
theorem mobiusHomeomorph_eq_gl_smul (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) (p : OnePoint ℂ) :
    mobiusHomeomorph a b c d hdet p = mobiusMatrix a b c d hdet • p := by
  induction p using OnePoint.rec with
  | infty => rw [mobiusHomeomorph_infty, OnePoint.smul_infty_eq_ite]; simp
  | coe z => rw [mobiusHomeomorph_apply, Complex.mobiusMap_coe, OnePoint.smul_some_eq_ite]; simp

/-- Equivariance of `mobiusHomeomorph` with the projective linear action of `mobiusMatrix` on
$\mathbb{CP}^1 = \mathbb{P}\mathbb{C}(\mathbb{C}^2)$ via `OnePoint.equivProjectivization ℂ`. -/
theorem mobius_equivProjectivization (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) (p : OnePoint ℂ) :
    OnePoint.equivProjectivization ℂ (mobiusHomeomorph a b c d hdet p) =
      mobiusMatrix a b c d hdet • OnePoint.equivProjectivization ℂ p := by
  rw [mobiusHomeomorph_eq_gl_smul, OnePoint.equivProjectivization_smul]

/-- Matrix multiplication law for `mobiusMatrix`. -/
theorem mobiusMatrix_mul {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ}
    (h₁ : a₁ * d₁ - b₁ * c₁ ≠ 0) (h₂ : a₂ * d₂ - b₂ * c₂ ≠ 0)
    (h₁₂ : (a₁ * a₂ + b₁ * c₂) * (c₁ * b₂ + d₁ * d₂) -
      (a₁ * b₂ + b₁ * d₂) * (c₁ * a₂ + d₁ * c₂) ≠ 0) :
    mobiusMatrix a₁ b₁ c₁ d₁ h₁ * mobiusMatrix a₂ b₂ c₂ d₂ h₂ =
      mobiusMatrix (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) h₁₂ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Composition law for `mobiusHomeomorph`. -/
theorem mobiusHomeomorph_comp {a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ}
    (h₁ : a₁ * d₁ - b₁ * c₁ ≠ 0) (h₂ : a₂ * d₂ - b₂ * c₂ ≠ 0)
    (h₁₂ : (a₁ * a₂ + b₁ * c₂) * (c₁ * b₂ + d₁ * d₂) -
      (a₁ * b₂ + b₁ * d₂) * (c₁ * a₂ + d₁ * c₂) ≠ 0) (p : OnePoint ℂ) :
    mobiusHomeomorph a₁ b₁ c₁ d₁ h₁ (mobiusHomeomorph a₂ b₂ c₂ d₂ h₂ p) =
      mobiusHomeomorph (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) h₁₂ p := by
  rw [mobiusHomeomorph_eq_gl_smul, mobiusHomeomorph_eq_gl_smul, ← mul_smul,
    mobiusMatrix_mul h₁ h₂ h₁₂, ← mobiusHomeomorph_eq_gl_smul]

/-- Matrix inverse law for `mobiusMatrix` in $\mathrm{GL}(2, \mathbb{C})$. -/
theorem mobiusMatrix_inv {a b c d : ℂ} (hdet : a * d - b * c ≠ 0)
    (hdet' : (d / (a * d - b * c)) * (a / (a * d - b * c)) -
      (-b / (a * d - b * c)) * (-c / (a * d - b * c)) ≠ 0) :
    (mobiusMatrix a b c d hdet)⁻¹ =
      mobiusMatrix (d / (a * d - b * c)) (-b / (a * d - b * c))
        (-c / (a * d - b * c)) (a / (a * d - b * c)) hdet' := by
  have hdet1 : -(c * b) + a * d ≠ 0 := by intro h; apply hdet; linear_combination h
  have hdet2 : a * d - c * b ≠ 0 := by intro h; apply hdet; linear_combination h
  have hdet3 : d * a - c * b ≠ 0 := by intro h; apply hdet; linear_combination h
  rw [inv_eq_iff_mul_eq_one]; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring

/-- Inverse homeomorphism law for `mobiusHomeomorph` via the adjugate matrix. -/
theorem mobiusHomeomorph_symm_eq {a b c d : ℂ} (hdet : a * d - b * c ≠ 0) :
    (mobiusHomeomorph a b c d hdet).symm =
      mobiusHomeomorph d (-b) (-c) a (by convert hdet using 1; ring) := by
  ext p; simp [mobiusHomeomorph]

/-- Holomorphicity ($\mathbb{C}$-differentiability) of every nondegenerate Möbius transformation
on `OnePoint ℂ`. -/
theorem mdifferentiable_mobius (a b c d : ℂ) (hdet : a * d - b * c ≠ 0) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (mobiusHomeomorph a b c d hdet) := by
  have heq : (mobiusHomeomorph a b c d hdet : OnePoint ℂ → OnePoint ℂ) =
      Complex.mobiusMap a b c d := by ext p; simp
  rw [heq]; exact (Complex.contMDiff_mobiusMap hdet 1).mdifferentiable one_ne_zero

/-- Explicit complex derivative $(ad - bc)/(cz + d)^2$ of a Möbius transformation at any finite
point $z \in \mathbb{C}$ with $cz + d \ne 0$. -/
theorem mfderiv_mobius_coe_apply {a b c d z : ℂ} (hdet : a * d - b * c ≠ 0)
    (hz : c * z + d ≠ 0) (v : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (mobiusHomeomorph a b c d hdet) z v : ℂ) =
      (a * d - b * c) / (c * z + d) ^ 2 * v := by
  have heq : (mobiusHomeomorph a b c d hdet : OnePoint ℂ → OnePoint ℂ) =
      fun p ↦ mobiusMatrix a b c d hdet • p :=
    funext (mobiusHomeomorph_eq_gl_smul a b c d hdet)
  rw [heq]
  have hz' : (mobiusMatrix a b c d hdet : Matrix (Fin 2) (Fin 2) ℂ) 1 0 * z +
      (mobiusMatrix a b c d hdet : Matrix (Fin 2) (Fin 2) ℂ) 1 1 ≠ 0 := hz
  simpa using OnePoint.mfderiv_smul_coe_apply (mobiusMatrix a b c d hdet) hz' v

/-- Non-vanishing of the complex derivative of a Möbius transformation away from its pole. -/
theorem mfderiv_mobius_coe_ne_zero {a b c d z : ℂ} (hdet : a * d - b * c ≠ 0)
    (hz : c * z + d ≠ 0) {v : ℂ} (hv : v ≠ 0) :
    (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (mobiusHomeomorph a b c d hdet) z v : ℂ) ≠ 0 := by
  intro h0
  exact mul_ne_zero (div_ne_zero hdet (pow_ne_zero 2 hz)) hv
    ((mfderiv_mobius_coe_apply hdet hz v).symm.trans h0)

/-! ### 4. Elliptic, Hyperbolic, Parabolic, and Loxodromic Normal Forms -/

/-- Elliptic normal form $\mathrm{diag}(e^{i\theta}, 1) \in \mathrm{GL}(2, \mathbb{C})$,
acting on $\mathbb{C}$ by rotation $z \mapsto e^{i\theta} z$. -/
noncomputable def ellipticMobius (θ : ℝ) : GL (Fin 2) ℂ :=
  mobiusMatrix (Complex.exp (Complex.I * θ)) 0 0 1 (by simp [Complex.exp_ne_zero])

@[simp, grind =]
lemma ellipticMobius_smul_coe (θ : ℝ) (z : ℂ) :
    ellipticMobius θ • (z : OnePoint ℂ) =
      ((Complex.exp (Complex.I * θ) * z : ℂ) : OnePoint ℂ) := by
  simp [ellipticMobius, OnePoint.smul_some_eq_ite]

@[simp, grind =]
lemma ellipticMobius_smul_infty (θ : ℝ) :
    ellipticMobius θ • (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := by
  simp [ellipticMobius, OnePoint.smul_infty_eq_ite]

/-- Hyperbolic normal form $\mathrm{diag}(\lambda, 1) \in \mathrm{GL}(2, \mathbb{C})$ for
$\lambda \in \mathbb{R} \setminus \{0\}$, acting on $\mathbb{C}$ by $z \mapsto \lambda z$. -/
noncomputable def hyperbolicMobius (lam : ℝ) (hlam : lam ≠ 0) : GL (Fin 2) ℂ :=
  mobiusMatrix (lam : ℂ) 0 0 1 (by simp [hlam])

@[simp, grind =]
lemma hyperbolicMobius_smul_coe (lam : ℝ) (hlam : lam ≠ 0) (z : ℂ) :
    hyperbolicMobius lam hlam • (z : OnePoint ℂ) = (((lam : ℂ) * z : ℂ) : OnePoint ℂ) := by
  simp [hyperbolicMobius, OnePoint.smul_some_eq_ite]

@[simp, grind =]
lemma hyperbolicMobius_smul_infty (lam : ℝ) (hlam : lam ≠ 0) :
    hyperbolicMobius lam hlam • (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := by
  simp [hyperbolicMobius, OnePoint.smul_infty_eq_ite]

/-- Hyperbolic scaling behavior: scaling by $\lambda \in \mathbb{R} \setminus \{0\}$ multiplies
distances at $0$ by $|\lambda|$ and distances at $\infty$ (via $z \mapsto z^{-1}$) by
$|\lambda|^{-1}$. -/
theorem hyperbolicMobius_scaling (lam : ℝ) (z : ℂ) :
    ‖(lam : ℂ) * z‖ = |lam| * ‖z‖ ∧ ‖((lam : ℂ) * z)⁻¹‖ = |lam|⁻¹ * ‖z⁻¹‖ := by
  refine ⟨?_, ?_⟩
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  · rw [norm_inv, norm_inv, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_inv]

/-- Parabolic normal form $\begin{pmatrix} 1 & w \\ 0 & 1 \end{pmatrix} \in
\mathrm{GL}(2, \mathbb{C})$, acting on $\mathbb{C}$ by translation $z \mapsto z + w$. -/
noncomputable def parabolicMobius (w : ℂ) : GL (Fin 2) ℂ :=
  mobiusMatrix 1 w 0 1 (by norm_num)

@[simp, grind =]
lemma parabolicMobius_smul_coe (w z : ℂ) :
    parabolicMobius w • (z : OnePoint ℂ) = ((z + w : ℂ) : OnePoint ℂ) := by
  simp [parabolicMobius, OnePoint.smul_some_eq_ite]

@[simp, grind =]
lemma parabolicMobius_smul_infty (w : ℂ) :
    parabolicMobius w • (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := by
  simp [parabolicMobius, OnePoint.smul_infty_eq_ite]

/-- Loxodromic normal form $\mathrm{diag}(\lambda e^{i\theta}, 1) \in \mathrm{GL}(2, \mathbb{C})$
for $\lambda > 0$ and $\theta \in \mathbb{R}$. -/
noncomputable def loxodromicMobius (lam : ℝ) (hlam : 0 < lam) (θ : ℝ) : GL (Fin 2) ℂ :=
  mobiusMatrix ((lam : ℂ) * Complex.exp (Complex.I * θ)) 0 0 1
    (by simp [hlam.ne', Complex.exp_ne_zero])

@[simp, grind =]
lemma loxodromicMobius_smul_coe (lam : ℝ) (hlam : 0 < lam) (θ : ℝ) (z : ℂ) :
    loxodromicMobius lam hlam θ • (z : OnePoint ℂ) =
      (((lam : ℂ) * Complex.exp (Complex.I * θ) * z : ℂ) : OnePoint ℂ) := by
  simp [loxodromicMobius, OnePoint.smul_some_eq_ite]

@[simp, grind =]
lemma loxodromicMobius_smul_infty (lam : ℝ) (hlam : 0 < lam) (θ : ℝ) :
    loxodromicMobius lam hlam θ • (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := by
  simp [loxodromicMobius, OnePoint.smul_infty_eq_ite]

/-- For any two distinct points $p \ne q$ of $\widehat{\mathbb{C}}$ and any rotation angle $\theta$,
there exists $g \in \mathrm{GL}(2, \mathbb{C})$ conjugate to `ellipticMobius θ` fixing $p$ and
$q$. -/
theorem exists_mobius_conj_elliptic_fixing {p q : OnePoint ℂ} (hpq : p ≠ q) (θ : ℝ) :
    ∃ g h : GL (Fin 2) ℂ,
      g = h * ellipticMobius θ * h⁻¹ ∧ g • p = p ∧ g • q = q := by
  obtain ⟨h, _, hp, hq⟩ := OnePoint.exists_smul_zero_infty_eq hpq
  refine ⟨h * ellipticMobius θ * h⁻¹, h, rfl, ?_, ?_⟩
  · rw [← hp, mul_smul, mul_smul, inv_smul_smul, ellipticMobius_smul_coe, mul_zero]
  · rw [← hq, mul_smul, mul_smul, inv_smul_smul, ellipticMobius_smul_infty]

/-- For any two distinct points $p \ne q$ of $\widehat{\mathbb{C}}$ and any nonzero scaling factor
$\lambda \ne 0$, there exists $g \in \mathrm{GL}(2, \mathbb{C})$ conjugate to
`hyperbolicMobius lam hlam` fixing $p$ and $q$. -/
theorem exists_mobius_conj_hyperbolic_fixing {p q : OnePoint ℂ} (hpq : p ≠ q)
    (lam : ℝ) (hlam : lam ≠ 0) :
    ∃ g h : GL (Fin 2) ℂ,
      g = h * hyperbolicMobius lam hlam * h⁻¹ ∧ g • p = p ∧ g • q = q := by
  obtain ⟨h, _, hp, hq⟩ := OnePoint.exists_smul_zero_infty_eq hpq
  refine ⟨h * hyperbolicMobius lam hlam * h⁻¹, h, rfl, ?_, ?_⟩
  · rw [← hp, mul_smul, mul_smul, inv_smul_smul, hyperbolicMobius_smul_coe, mul_zero]
  · rw [← hq, mul_smul, mul_smul, inv_smul_smul, hyperbolicMobius_smul_infty]

/-! ### 5. Conjugacy Invariant $\mathrm{tr}^2 / \det$, Counterexample, and Classification -/

/-- The projective conjugacy invariant $\mathrm{tr}(A)^2 / \det(A)$ for
$A \in \mathrm{GL}(2, \mathbb{C})$. -/
noncomputable def traceSqDivDet (A : GL (Fin 2) ℂ) : ℂ :=
  (A : Matrix (Fin 2) (Fin 2) ℂ).trace ^ 2 / (A : Matrix (Fin 2) (Fin 2) ℂ).det

private lemma traceSqDivDet_conj (g A : GL (Fin 2) ℂ) :
    traceSqDivDet (g * A * g⁻¹) = traceSqDivDet A := by
  simp only [traceSqDivDet, Units.val_mul]
  have htr : ((g : Matrix (Fin 2) (Fin 2) ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ) *
      ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)).trace =
      (A : Matrix (Fin 2) (Fin 2) ℂ).trace := by
    rw [Matrix.trace_mul_cycle, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  have hdet : ((g : Matrix (Fin 2) (Fin 2) ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ) *
      ((g⁻¹ : GL (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ)).det =
      (A : Matrix (Fin 2) (Fin 2) ℂ).det := by
    rw [Matrix.det_mul, Matrix.det_mul, mul_assoc ((g : Matrix (Fin 2) (Fin 2) ℂ).det),
      mul_comm ((A : Matrix (Fin 2) (Fin 2) ℂ).det), ← mul_assoc, ← Matrix.det_mul,
      ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.det_one, one_mul]
  rw [htr, hdet]

private lemma traceSqDivDet_scalar_mul (u : ℂˣ) (A : GL (Fin 2) ℂ) :
    traceSqDivDet (Matrix.GeneralLinearGroup.scalar (Fin 2) u * A) = traceSqDivDet A := by
  have hu : (u : ℂ) ≠ 0 := u.ne_zero
  simp only [traceSqDivDet, Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar,
    Matrix.scalar_apply]
  have htr : ((Matrix.diagonal fun _ : Fin 2 ↦ (u : ℂ)) *
      (A : Matrix (Fin 2) (Fin 2) ℂ)).trace = (u : ℂ) * (A : Matrix (Fin 2) (Fin 2) ℂ).trace := by
    simp only [Matrix.trace_fin_two, Matrix.diagonal_mul]; ring
  have hdet : ((Matrix.diagonal fun _ : Fin 2 ↦ (u : ℂ)) *
      (A : Matrix (Fin 2) (Fin 2) ℂ)).det = (u : ℂ) ^ 2 * (A : Matrix (Fin 2) (Fin 2) ℂ).det := by
    rw [Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two]; ring
  rw [htr, hdet]; field_simp

private lemma traceSqDivDet_mul_scalar (A : GL (Fin 2) ℂ) (u : ℂˣ) :
    traceSqDivDet (A * Matrix.GeneralLinearGroup.scalar (Fin 2) u) = traceSqDivDet A := by
  have hcomm : A * Matrix.GeneralLinearGroup.scalar (Fin 2) u =
      Matrix.GeneralLinearGroup.scalar (Fin 2) u * A := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.scalar_apply, mul_comm]
  rw [hcomm, traceSqDivDet_scalar_mul]

private lemma traceSqDivDet_elliptic_im (θ : ℝ) :
    (traceSqDivDet (ellipticMobius θ)).im = 0 := by
  have hexp : Complex.exp (Complex.I * θ) ≠ 0 := Complex.exp_ne_zero _
  have h1 : Complex.exp (Complex.I * θ) = Complex.cos θ + Complex.sin θ * Complex.I := by
    rw [mul_comm]; exact Complex.exp_mul_I θ
  have h2 : Complex.exp (-(Complex.I * θ)) = Complex.cos θ - Complex.sin θ * Complex.I := by
    have h := Complex.exp_mul_I (-θ)
    simpa [neg_mul, mul_comm, Real.cos_neg, Real.sin_neg, sub_eq_add_neg] using h
  have hsum : Complex.exp (Complex.I * θ) + Complex.exp (-(Complex.I * θ)) =
      2 * (Real.cos θ : ℂ) := by rw [h1, h2, Complex.ofReal_cos]; ring
  have hexp_inv : Complex.exp (-(Complex.I * θ)) * Complex.exp (Complex.I * θ) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  have hval : traceSqDivDet (ellipticMobius θ) = ((2 * Real.cos θ + 2 : ℝ) : ℂ) := by
    simp only [traceSqDivDet, ellipticMobius, Matrix.trace_fin_two, mobiusMatrix_zero_zero,
      mobiusMatrix_one_one, det_mobiusMatrix, mul_one, mul_zero, sub_zero]
    rw [div_eq_iff hexp]
    calc
      (Complex.exp (Complex.I * θ) + 1) ^ 2
        = Complex.exp (Complex.I * θ) ^ 2 + 2 * Complex.exp (Complex.I * θ) +
            Complex.exp (-(Complex.I * θ)) * Complex.exp (Complex.I * θ) := by
          rw [hexp_inv]; ring
      _ = (Complex.exp (Complex.I * θ) + Complex.exp (-(Complex.I * θ)) + 2) *
            Complex.exp (Complex.I * θ) := by ring
      _ = ((2 * Real.cos θ + 2 : ℝ) : ℂ) * Complex.exp (Complex.I * θ) := by
          rw [hsum]; push_cast; ring
  rw [hval, Complex.ofReal_im]

private lemma traceSqDivDet_hyperbolic_im (lam : ℝ) (hlam : lam ≠ 0) :
    (traceSqDivDet (hyperbolicMobius lam hlam)).im = 0 := by
  have hval : traceSqDivDet (hyperbolicMobius lam hlam) = (((lam + 1) ^ 2 / lam : ℝ) : ℂ) := by
    simp [traceSqDivDet, hyperbolicMobius, Matrix.trace_fin_two]
  rw [hval, Complex.ofReal_im]

private lemma traceSqDivDet_parabolic_im (w : ℂ) :
    (traceSqDivDet (parabolicMobius w)).im = 0 := by
  have hval : traceSqDivDet (parabolicMobius w) = (4 : ℂ) := by
    simp only [traceSqDivDet, parabolicMobius, Matrix.trace_fin_two, mobiusMatrix_zero_zero,
      mobiusMatrix_one_one, det_mobiusMatrix, mul_one, mul_zero, sub_zero, div_one]; norm_num
  rw [hval]; simp

private lemma traceSqDivDet_loxodromic_two_i :
    traceSqDivDet (loxodromicMobius 2 (by norm_num) (Real.pi / 2)) =
      2 + (3 / 2 : ℂ) * Complex.I := by
  have hexp : Complex.exp (Complex.I * ↑(Real.pi / 2)) = Complex.I := by
    have h : Complex.I * ↑(Real.pi / 2) = ↑Real.pi / 2 * Complex.I := by push_cast; ring
    rw [h, Complex.exp_pi_div_two_mul_I]
  simp only [traceSqDivDet, loxodromicMobius, Matrix.trace_fin_two, mobiusMatrix_zero_zero,
    mobiusMatrix_one_one, det_mobiusMatrix, hexp, mul_one, mul_zero, sub_zero]
  push_cast
  have h2I : (2 : ℂ) * Complex.I ≠ 0 := by simp [Complex.I_ne_zero]
  rw [div_eq_iff h2I]
  calc
    (2 * Complex.I + 1) ^ 2 = 4 * Complex.I ^ 2 + 4 * Complex.I + 1 := by ring
    _ = 4 * (-1) + 4 * Complex.I + 1 := by rw [Complex.I_sq]
    _ = 4 * Complex.I + 3 * Complex.I ^ 2 := by rw [Complex.I_sq]; ring
    _ = (2 + (3 / 2 : ℂ) * Complex.I) * (2 * Complex.I) := by ring

/-- **Loxodromic counterexample (GL modulo scalars / PGL):** The loxodromic Möbius transformation
$z \mapsto 2iz$, represented by `loxodromicMobius 2 (by norm_num) (Real.pi / 2)`, has
$\mathrm{tr}^2 / \det = 2 + \frac{3}{2}i \notin \mathbb{R}$, so it is not conjugate in
$\mathrm{GL}(2, \mathbb{C})$ (even up to nonzero scalar multiples, i.e., in
$\mathrm{PGL}(2, \mathbb{C})$) to any `ellipticMobius θ`, `hyperbolicMobius lam hlam`, or
`parabolicMobius w`. -/
theorem loxodromic_two_i_not_gl_scalar_conj :
    let L := loxodromicMobius 2 (by norm_num) (Real.pi / 2)
    (∀ (g : GL (Fin 2) ℂ) (u : ℂˣ) (θ : ℝ),
      g * L * g⁻¹ ≠ Matrix.GeneralLinearGroup.scalar (Fin 2) u * ellipticMobius θ) ∧
    (∀ (g : GL (Fin 2) ℂ) (u : ℂˣ) (lam : ℝ) (hlam : lam ≠ 0),
      g * L * g⁻¹ ≠ Matrix.GeneralLinearGroup.scalar (Fin 2) u * hyperbolicMobius lam hlam) ∧
    (∀ (g : GL (Fin 2) ℂ) (u : ℂˣ) (w : ℂ),
      g * L * g⁻¹ ≠ Matrix.GeneralLinearGroup.scalar (Fin 2) u * parabolicMobius w) := by
  intro L
  have hL : (traceSqDivDet L).im ≠ 0 := by rw [traceSqDivDet_loxodromic_two_i]; norm_num
  refine ⟨fun g u θ h ↦ hL ?_, fun g u lam hlam h ↦ hL ?_, fun g u w h ↦ hL ?_⟩
  · have htr := congrArg traceSqDivDet h
    rw [traceSqDivDet_conj, traceSqDivDet_scalar_mul] at htr
    rw [htr]; exact traceSqDivDet_elliptic_im θ
  · have htr := congrArg traceSqDivDet h
    rw [traceSqDivDet_conj, traceSqDivDet_scalar_mul] at htr
    rw [htr]; exact traceSqDivDet_hyperbolic_im lam hlam
  · have htr := congrArg traceSqDivDet h
    rw [traceSqDivDet_conj, traceSqDivDet_scalar_mul] at htr
    rw [htr]; exact traceSqDivDet_parabolic_im w

/-- Parabolic element $\begin{pmatrix} 1 & w \\ 0 & 1 \end{pmatrix} \in \mathrm{SL}(2, \mathbb{C})$
in the special linear group. -/
noncomputable def parabolicSL (w : ℂ) : SL(2, ℂ) :=
  ⟨Matrix.of ![![1, w], ![0, 1]], by rw [Matrix.det_fin_two]; simp⟩

/-- Diagonal element $\mathrm{diag}(\alpha, \alpha^{-1}) \in \mathrm{SL}(2, \mathbb{C})$
for $\alpha \in \mathbb{C}^\times$. -/
noncomputable def diagSL (α : ℂ) (hα : α ≠ 0) : SL(2, ℂ) :=
  ⟨Matrix.of ![![α, 0], ![0, α⁻¹]], by rw [Matrix.det_fin_two]; simp [mul_inv_cancel₀ hα]⟩

private lemma parabolicSL_toGL (w : ℂ) :
    (parabolicSL w : GL (Fin 2) ℂ) = parabolicMobius w := by
  ext i j; fin_cases i <;> fin_cases j
  · change (1 : ℂ) = 1; rfl
  · change w = w; rfl
  · change (0 : ℂ) = 0; rfl
  · change (1 : ℂ) = 1; rfl

private lemma diagSL_toGL (α : ℂ) (hα : α ≠ 0) :
    (diagSL α hα : GL (Fin 2) ℂ) =
      mobiusMatrix α 0 0 α⁻¹ (by simp [mul_inv_cancel₀ hα]) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma diagSL_mul_scalar (α : ℂ) (hα : α ≠ 0) :
    (diagSL α hα : GL (Fin 2) ℂ) *
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 α hα) =
      mobiusMatrix (α ^ 2) 0 0 1 (by simp [hα]) := by
  rw [diagSL_toGL]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Units.val_mul, Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply,
      mobiusMatrix, Matrix.mul_apply, Fin.sum_univ_two, inv_mul_cancel₀ hα]; ring

private lemma traceSqDivDet_psl_conj_toPGL (g : PSL(2, ℂ)) (A : SL(2, ℂ)) {M : GL (Fin 2) ℂ}
    (h : Matrix.ProjectiveSpecialLinearGroup.toPGL (g * (A : PSL(2, ℂ)) * g⁻¹) =
      Matrix.ProjGenLinGroup.mk M) :
    traceSqDivDet (A : GL (Fin 2) ℂ) = traceSqDivDet M := by
  induction g using QuotientGroup.induction_on with | H G =>
  rw [← QuotientGroup.mk_inv, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, Matrix.ProjGenLinGroup.mk_eq_mk_iff] at h
  obtain ⟨u, hu⟩ := h
  have htr := congrArg traceSqDivDet hu
  have hG : ((G * A * G⁻¹ : SL(2, ℂ)) : GL (Fin 2) ℂ) =
      (G : GL (Fin 2) ℂ) * (A : GL (Fin 2) ℂ) * (G : GL (Fin 2) ℂ)⁻¹ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [traceSqDivDet_mul_scalar, hG, traceSqDivDet_conj] at htr
  exact htr

/-- **Loxodromic counterexample in $\mathrm{PSL}(2, \mathbb{C})$:** There exists an element
$\gamma_L \in \mathrm{PSL}(2, \mathbb{C})$ representing $z \mapsto 2iz$ in
$\mathrm{PGL}(2, \mathbb{C})$, and no $\mathrm{PSL}(2, \mathbb{C})$-conjugate of $\gamma_L$
represents any `ellipticMobius θ`, `hyperbolicMobius lam hlam`, or `(parabolicSL w : PSL(2, ℂ))`. -/
theorem loxodromic_two_i_not_psl_conj :
    ∃ γL : PSL(2, ℂ),
      Matrix.ProjectiveSpecialLinearGroup.toPGL γL =
        Matrix.ProjGenLinGroup.mk (loxodromicMobius 2 (by norm_num) (Real.pi / 2)) ∧
      (∀ (g : PSL(2, ℂ)) (θ : ℝ),
        Matrix.ProjectiveSpecialLinearGroup.toPGL (g * γL * g⁻¹) ≠
          Matrix.ProjGenLinGroup.mk (ellipticMobius θ)) ∧
      (∀ (g : PSL(2, ℂ)) (lam : ℝ) (hlam : lam ≠ 0),
        Matrix.ProjectiveSpecialLinearGroup.toPGL (g * γL * g⁻¹) ≠
          Matrix.ProjGenLinGroup.mk (hyperbolicMobius lam hlam)) ∧
      (∀ (g : PSL(2, ℂ)) (w : ℂ),
        g * γL * g⁻¹ ≠ (parabolicSL w : PSL(2, ℂ))) := by
  let L := loxodromicMobius 2 (by norm_num) (Real.pi / 2)
  let α : ℂ := Real.sqrt 2 * Complex.exp (Complex.I * (Real.pi / 4))
  have hα : α ≠ 0 :=
    mul_ne_zero (by exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne')
      (Complex.exp_ne_zero _)
  have hα2 : α ^ 2 = 2 * Complex.I := by
    have hsq2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hexp : Complex.exp (Complex.I * ↑(Real.pi / 4)) ^ 2 = Complex.I := by
      rw [← Complex.exp_nat_mul]
      have harg : (2 : ℕ) * (Complex.I * ↑(Real.pi / 4)) = ↑Real.pi / 2 * Complex.I := by
        push_cast; ring
      rw [harg, Complex.exp_pi_div_two_mul_I]
    calc α ^ 2 = ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 * Complex.exp (Complex.I * ↑(Real.pi / 4)) ^ 2 := by
          dsimp [α]; push_cast; exact mul_pow (M := ℂ) _ _ 2
      _ = 2 * Complex.I := by rw [hsq2, hexp]
  have hLift : (diagSL α hα : GL (Fin 2) ℂ) *
      Matrix.GeneralLinearGroup.scalar (Fin 2) (Units.mk0 α hα) = L := by
    have hexp : Complex.exp (Complex.I * ↑(Real.pi / 2)) = Complex.I := by
      have h : Complex.I * ↑(Real.pi / 2) = ↑Real.pi / 2 * Complex.I := by push_cast; ring
      rw [h, Complex.exp_pi_div_two_mul_I]
    rw [diagSL_mul_scalar]
    ext i j; fin_cases i <;> fin_cases j
    · change α ^ 2 = (2 : ℂ) * Complex.exp (Complex.I * ↑(Real.pi / 2)); rw [hα2, hexp]
    · change (0 : ℂ) = 0; rfl
    · change (0 : ℂ) = 0; rfl
    · change (1 : ℂ) = 1; rfl
  have hL : (traceSqDivDet (diagSL α hα : GL (Fin 2) ℂ)).im ≠ 0 := by
    rw [← traceSqDivDet_mul_scalar _ (Units.mk0 α hα), hLift, traceSqDivDet_loxodromic_two_i]
    norm_num
  refine ⟨(diagSL α hα : PSL(2, ℂ)), ?_, ?_, ?_, ?_⟩
  · rw [Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, Matrix.ProjGenLinGroup.mk_eq_mk_iff]
    exact ⟨Units.mk0 α hα, hLift⟩
  · exact fun g θ h ↦ hL ((congrArg Complex.im (traceSqDivDet_psl_conj_toPGL g _ h)).trans
      (traceSqDivDet_elliptic_im θ))
  · exact fun g lam hlam h ↦ hL ((congrArg Complex.im (traceSqDivDet_psl_conj_toPGL g _ h)).trans
      (traceSqDivDet_hyperbolic_im lam hlam))
  · intro g w h
    have hpgl : Matrix.ProjectiveSpecialLinearGroup.toPGL
        (g * (diagSL α hα : PSL(2, ℂ)) * g⁻¹) =
        Matrix.ProjGenLinGroup.mk (parabolicSL w : GL (Fin 2) ℂ) :=
      (congrArg Matrix.ProjectiveSpecialLinearGroup.toPGL h).trans
        (Matrix.ProjectiveSpecialLinearGroup.toPGL_mk _)
    have htr := traceSqDivDet_psl_conj_toPGL g _ hpgl
    rw [parabolicSL_toGL] at htr
    exact hL ((congrArg Complex.im htr).trans (traceSqDivDet_parabolic_im w))

private lemma exists_fixed_point_psl (g : PSL(2, ℂ)) :
    ∃ p : OnePoint ℂ, g • p = p := by
  by_cases hinf : g • (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ)
  · exact ⟨(∞ : OnePoint ℂ), hinf⟩
  · induction g using QuotientGroup.induction_on with | H A =>
    have hc : A 1 0 ≠ 0 := fun hc ↦
      hinf ((Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff A).mpr hc)
    let P : ℂ[X] := C (A 1 0) * X ^ 2 + C (A 1 1 - A 0 0) * X - C (A 0 1)
    have hdeg : P.degree ≠ 0 := by
      have hlead : P.coeff 2 = A 1 0 := by simp [P, coeff_X_pow]
      have hdeg2 : P.degree = 2 := by
        refine le_antisymm ?_ (le_degree_of_ne_zero (by rw [hlead]; exact hc))
        refine (degree_sub_le _ _).trans (max_le ?_ ?_)
        · refine (degree_add_le _ _).trans (max_le (degree_C_mul_X_pow_le 2 (A 1 0)) ?_)
          exact (degree_C_mul_X_le (A 1 1 - A 0 0)).trans (by norm_num)
        · exact degree_C_le.trans (by norm_num)
      rw [hdeg2]; norm_num
    obtain ⟨z₀, hz₀⟩ := IsAlgClosed.exists_root P hdeg
    have hroot : A 1 0 * z₀ ^ 2 + (A 1 1 - A 0 0) * z₀ - A 0 1 = 0 := by simpa [P] using hz₀
    have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := A.fin_two_mul_sub_mul_eq_one
    have hden : A 1 0 * z₀ + A 1 1 ≠ 0 := by
      intro hden
      have hzval : z₀ = -A 1 1 / A 1 0 := by rw [eq_div_iff hc]; linear_combination hden
      have hbad : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 0 := by
        have h1 : A 1 0 * (A 1 0 * z₀ ^ 2 + (A 1 1 - A 0 0) * z₀ - A 0 1) = 0 := by
          rw [hroot, mul_zero]
        rw [hzval] at h1; field_simp at h1; linear_combination h1
      rw [hdet] at hbad; norm_num at hbad
    refine ⟨(z₀ : OnePoint ℂ), ?_⟩
    rw [OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
    simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, hden, ↓reduceIte, OnePoint.coe_eq_coe]
    rw [div_eq_iff hden]; linear_combination -hroot

/-- **Sharp conjugacy classification in $\mathrm{PSL}(2, \mathbb{C})$:** Every element
$g \in \mathrm{PSL}(2, \mathbb{C})$ is conjugate in $\mathrm{PSL}(2, \mathbb{C})$ either to a
parabolic translation `(parabolicSL w : PSL(2, ℂ))` for some $w \in \mathbb{C}$, or to a
diagonal loxodromic element `(diagSL α hα : PSL(2, ℂ))` for some $\alpha \in \mathbb{C}^\times$
(represented modulo nonzero scalar multiples in $\mathrm{GL}(2, \mathbb{C})$ by
`loxodromicMobius lam hlam θ` with $\lambda = \|\alpha\|^2 > 0$ and $\theta \in \mathbb{R}$). -/
theorem psl2c_conjugacy_classification (g : PSL(2, ℂ)) :
    (∃ (σ : PSL(2, ℂ)) (w : ℂ), g = σ * (parabolicSL w : PSL(2, ℂ)) * σ⁻¹) ∨
    (∃ (σ : PSL(2, ℂ)) (α : ℂ) (hα : α ≠ 0),
      g = σ * (diagSL α hα : PSL(2, ℂ)) * σ⁻¹ ∧
      ∃ (lam : ℝ) (hlam : 0 < lam) (θ : ℝ),
        Matrix.ProjectiveSpecialLinearGroup.toPGL (diagSL α hα : PSL(2, ℂ)) =
          Matrix.ProjGenLinGroup.mk (loxodromicMobius lam hlam θ)) := by
  obtain ⟨p₀, hp₀⟩ := exists_fixed_point_psl g
  obtain ⟨σ₁, hσ₁⟩ := MulAction.exists_smul_eq (PSL(2, ℂ)) (∞ : OnePoint ℂ) p₀
  let g₁ : PSL(2, ℂ) := σ₁⁻¹ * g * σ₁
  have hg₁_inf : g₁ • (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := by
    simp only [g₁, mul_smul, hσ₁, hp₀]; rw [← hσ₁, inv_smul_smul]
  obtain ⟨B, hBg₁⟩ := QuotientGroup.mk_surjective g₁
  have hB10 : B 1 0 = 0 :=
    (Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff B).mp (hBg₁.symm ▸ hg₁_inf)
  have hBdet : B 0 0 * B 1 1 = 1 := by simpa [hB10] using B.fin_two_mul_sub_mul_eq_one
  by_cases hdiag : B 0 0 = B 1 1
  · left
    have hupper := Matrix.ProjectiveSpecialLinearGroup.mk_eq_upperRightHom B hB10 hdiag
    have hpar_eq : Matrix.ProjectiveSpecialLinearGroup.upperRightHom (B 0 0 * B 0 1) =
        (parabolicSL (B 0 0 * B 0 1) : PSL(2, ℂ)) := by
      rw [Matrix.ProjectiveSpecialLinearGroup.upperRightHom_apply]; congr 1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [parabolicSL, Matrix.SpecialLinearGroup.transvection_coe]
    refine ⟨σ₁, B 0 0 * B 0 1, ?_⟩
    have hg₁_eq : g₁ = (parabolicSL (B 0 0 * B 0 1) : PSL(2, ℂ)) :=
      hBg₁.symm.trans (hupper.trans hpar_eq)
    calc g = σ₁ * g₁ * σ₁⁻¹ := by simp [g₁, mul_assoc]
      _ = σ₁ * (parabolicSL (B 0 0 * B 0 1) : PSL(2, ℂ)) * σ₁⁻¹ := by rw [hg₁_eq]
  · right
    have hB11 : B 1 1 ≠ 0 := right_ne_zero_of_mul_eq_one hBdet
    let z₁ : ℂ := B 0 1 / (B 1 1 - B 0 0)
    have hdiff : B 1 1 - B 0 0 ≠ 0 := sub_ne_zero.mpr (Ne.symm hdiag)
    have hg₁_z₁ : g₁ • (z₁ : OnePoint ℂ) = (z₁ : OnePoint ℂ) := by
      rw [← hBg₁, OnePoint.pslMk_smul, OnePoint.smul_some_eq_ite]
      simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, hB10, zero_mul, zero_add, hB11,
        ↓reduceIte, OnePoint.coe_eq_coe]
      dsimp [z₁]; field_simp; ring
    obtain ⟨σ₂, hσ₂0, _, hσ₂inf⟩ := (OnePoint.existsUnique_psl_smul_zero_one_infty_eq
      (z := (∞ : OnePoint ℂ)) (by simp) (OnePoint.coe_ne_infty z₁)
      (OnePoint.coe_ne_infty (z₁ + 1))).exists
    let g₂ : PSL(2, ℂ) := σ₂⁻¹ * g₁ * σ₂
    have hg₂0 : g₂ • ((0 : ℂ) : OnePoint ℂ) = ((0 : ℂ) : OnePoint ℂ) := by
      simp only [g₂, mul_smul, hσ₂0, hg₁_z₁]; rw [← hσ₂0, inv_smul_smul]
    have hg₂inf : g₂ • (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := by
      simp only [g₂, mul_smul, hσ₂inf, hg₁_inf]; rw [← hσ₂inf, inv_smul_smul]; exact hσ₂inf.symm
    obtain ⟨D, hDg₂⟩ := QuotientGroup.mk_surjective g₂
    have hD10 : D 1 0 = 0 :=
      (Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff D).mp (hDg₂.symm ▸ hg₂inf)
    have hD01 : D 0 1 = 0 := by
      simpa using ((Matrix.ProjectiveSpecialLinearGroup.mk_smul_zero_eq_coe_iff (A := D)
        (e := 0)).mp (hDg₂.symm ▸ hg₂0)).2
    have hDdet : D 0 0 * D 1 1 = 1 := by
      simpa [hD10, hD01] using D.fin_two_mul_sub_mul_eq_one
    have hD00 : D 0 0 ≠ 0 := left_ne_zero_of_mul_eq_one hDdet
    have hD11 : D 1 1 = (D 0 0)⁻¹ := eq_inv_of_mul_eq_one_right hDdet
    have hDeq : D = diagSL (D 0 0) hD00 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [diagSL, hD10, hD01, hD11]
    let α : ℂ := D 0 0; let lam : ℝ := ‖α ^ 2‖; let θ : ℝ := Complex.arg (α ^ 2)
    have hlam : 0 < lam := norm_pos_iff.mpr (pow_ne_zero 2 hD00)
    have hpolar : (lam : ℂ) * Complex.exp (Complex.I * θ) = α ^ 2 := by
      have hp := Complex.norm_mul_exp_arg_mul_I (α ^ 2)
      dsimp [lam, θ]; rwa [mul_comm Complex.I]
    refine ⟨σ₁ * σ₂, α, hD00, ?_, lam, hlam, θ, ?_⟩
    · have hg₂_eq : g₂ = (diagSL α hD00 : PSL(2, ℂ)) := by rw [← hDg₂, hDeq]
      calc g = σ₁ * (σ₂ * g₂ * σ₂⁻¹) * σ₁⁻¹ := by simp [g₂, g₁, mul_assoc]
        _ = (σ₁ * σ₂) * (diagSL α hD00 : PSL(2, ℂ)) * (σ₁ * σ₂)⁻¹ := by
          rw [hg₂_eq, _root_.mul_inv_rev]; group
    · rw [Matrix.ProjectiveSpecialLinearGroup.toPGL_mk, Matrix.ProjGenLinGroup.mk_eq_mk_iff]
      refine ⟨Units.mk0 α hD00, ?_⟩
      rw [diagSL_mul_scalar]
      ext i j; fin_cases i <;> fin_cases j <;> simp [loxodromicMobius, mobiusMatrix, hpolar]

/-! ### 6. Spherical Isometries and Rotations -/

/-- The action of a Möbius transformation $g \in \mathrm{PSL}(2, \mathbb{C})$ on the unit sphere
$S^2 \subset \mathbb{R}^3$ conjugated by stereographic projection `stereographicHomeomorph`. -/
noncomputable def mobiusSphereAction (g : PSL(2, ℂ))
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  stereographicHomeomorph.symm (g • stereographicHomeomorph p)

private def yReflection : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, -1, 1]

private lemma yReflection_mul_self : yReflection * yReflection = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [yReflection, Matrix.mul_apply, Fin.sum_univ_three]

private lemma yReflection_transpose : yReflectionᵀ = yReflection := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [yReflection]

private noncomputable def pauliSphereVec (x : OnePoint ℂ) : Fin 3 → ℝ :=
  yReflection *ᵥ (riemannSphereToSphere x : EuclideanSpace ℝ (Fin 3)).ofLp

private noncomputable def rankOneProj (w : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (((‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 : ℝ) : ℂ)⁻¹) •
    Matrix.of ![![w 0 * starRingEnd ℂ (w 0), w 0 * starRingEnd ℂ (w 1)],
      ![w 1 * starRingEnd ℂ (w 0), w 1 * starRingEnd ℂ (w 1)]]

private noncomputable def sphereLiftVec (x : OnePoint ℂ) : Fin 2 → ℂ :=
  x.elim ![1, 0] (fun z ↦ ![z, 1])

private lemma pauli_pauliSphereVec_eq_proj (x : OnePoint ℂ) :
    TauCeti.pauli (pauliSphereVec x) = (2 : ℂ) • rankOneProj (sphereLiftVec x) - 1 := by
  induction x using OnePoint.rec with
  | infty =>
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [TauCeti.pauli_apply, pauliSphereVec, yReflection, Matrix.mulVec_diagonal,
        rankOneProj, sphereLiftVec]
    norm_num
  | coe z =>
    have hden : ((‖z‖ : ℂ) ^ 2 + 1) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < ‖z‖ ^ 2 + 1).ne'
    have hden' : (1 + (‖z‖ : ℂ) ^ 2) ≠ 0 := by rw [add_comm]; exact hden
    have hre_im : (z.re : ℂ) + (z.im : ℂ) * Complex.I = z := Complex.re_add_im z
    have hconj : (z.re : ℂ) - (z.im : ℂ) * Complex.I = starRingEnd ℂ z := by
      apply Complex.ext <;> simp
    have hzz : z * starRingEnd ℂ z = (‖z‖ : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [TauCeti.pauli_apply, pauliSphereVec, yReflection, Matrix.mulVec_diagonal,
        rankOneProj, sphereLiftVec, hzz] <;>
      field_simp [hden, hden'] <;>
      first | exact hre_im | exact hconj | ring

private lemma pauliSphereVec_toPSL_smul (U : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (x : OnePoint ℂ) :
    pauliSphereVec (Matrix.specialUnitaryGroup.toPSL U • x) =
      (TauCeti.SU2.toSO3 U : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ pauliSphereVec x := by
  refine TauCeti.pauli_injective ?_
  rw [TauCeti.SU2.coe_toSO3, TauCeti.pauli_pauliRotation_mulVec]
  change TauCeti.pauli (pauliSphereVec (Matrix.specialUnitaryGroup.toPSL U • x)) =
    (U : Matrix (Fin 2) (Fin 2) ℂ) * TauCeti.pauli (pauliSphereVec x) *
      star (U : Matrix (Fin 2) (Fin 2) ℂ)
  have hproj_scale : ∀ (c : ℂ) (_ : c ≠ 0) (w : Fin 2 → ℂ),
      rankOneProj (c • w) = rankOneProj w := fun c hc w ↦ by
    have hc2 : ((‖c‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 (norm_ne_zero_iff.mpr hc)
    have hcc : c * starRingEnd ℂ c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hnorm : ((‖c * w 0‖ ^ 2 + ‖c * w 1‖ ^ 2 : ℝ) : ℂ) =
        ((‖c‖ ^ 2 : ℝ) : ℂ) * ((‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 : ℝ) : ℂ) := by
      simp only [norm_mul, mul_pow]; push_cast; ring
    ext i j; fin_cases i <;> fin_cases j <;>
      simp only [rankOneProj, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_fin_one, map_mul, hnorm, mul_inv] <;>
    calc (((‖c‖ ^ 2 : ℝ) : ℂ)⁻¹ * ((‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 : ℝ) : ℂ)⁻¹) *
          (c * w _ * (starRingEnd ℂ c * starRingEnd ℂ (w _)))
        = (((‖c‖ ^ 2 : ℝ) : ℂ)⁻¹ * (c * starRingEnd ℂ c)) *
          (((‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 : ℝ) : ℂ)⁻¹ * (w _ * starRingEnd ℂ (w _))) := by ring
      _ = ((‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 : ℝ) : ℂ)⁻¹ * (w _ * starRingEnd ℂ (w _)) := by
          rw [hcc, inv_mul_cancel₀ hc2, one_mul]
      _ = _ := rfl
  have hU_unit := Matrix.mem_unitaryGroup_iff.mp U.2.1
  have hU_unit' := Matrix.mem_unitaryGroup_iff'.mp U.2.1
  have hU_norm : ∀ w : Fin 2 → ℂ,
      ‖((U : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w) 0‖ ^ 2 +
        ‖((U : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w) 1‖ ^ 2 = ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := fun w ↦ by
    have hdot : star ((U : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w) ⬝ᵥ
        ((U : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w) = star w ⬝ᵥ w := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
        ← Matrix.star_eq_conjTranspose, hU_unit', Matrix.vecMul_one]
    simpa only [dotProduct, Fin.sum_univ_two, Pi.star_apply, RCLike.star_def, Complex.add_re,
      Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re] using congrArg Complex.re hdot
  have hU_proj : ∀ w : Fin 2 → ℂ,
      (U : Matrix (Fin 2) (Fin 2) ℂ) * rankOneProj w * star (U : Matrix (Fin 2) (Fin 2) ℂ) =
        rankOneProj ((U : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w) := fun w ↦ by
    ext i j
    simp only [rankOneProj, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      hU_norm]
    congr 1
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      RCLike.star_def, map_add, map_mul]
    fin_cases i <;> fin_cases j <;> simp <;> ring
  set w : Fin 2 → ℂ := sphereLiftVec x
  set w' : Fin 2 → ℂ := (U : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ w
  have hw'_ne : w' 0 ≠ 0 ∨ w' 1 ≠ 0 := by
    have hsum : ‖w' 0‖ ^ 2 + ‖w' 1‖ ^ 2 = ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := hU_norm w
    have hpos : 0 < ‖w 0‖ ^ 2 + ‖w 1‖ ^ 2 := by
      induction x using OnePoint.rec with
      | infty => simp [w, sphereLiftVec]
      | coe z => change 0 < ‖z‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2; rw [norm_one]; positivity
    by_contra hboth; push Not at hboth; rw [hboth.1, hboth.2] at hsum; simp at hsum; linarith
  have hproj_smul : rankOneProj w' =
      rankOneProj (sphereLiftVec (Matrix.specialUnitaryGroup.toPSL U • x)) := by
    have hact : Matrix.specialUnitaryGroup.toPSL U • x =
        if w' 1 = 0 then (∞ : OnePoint ℂ) else ((w' 0 / w' 1 : ℂ) : OnePoint ℂ) := by
      rw [Matrix.specialUnitaryGroup.toPSL_apply, OnePoint.pslMk_smul]
      induction x using OnePoint.rec with
      | infty => rw [OnePoint.smul_infty_eq_ite]; simp [w', w, sphereLiftVec]
      | coe z => rw [OnePoint.smul_some_eq_ite]; simp [w', w, sphereLiftVec]
    rw [hact]; split_ifs with h1
    · have hw'_eq : w' = w' 0 • ![1, 0] := by ext i; fin_cases i <;> simp [h1]
      conv_lhs => rw [hw'_eq]
      rw [hproj_scale (w' 0) (hw'_ne.resolve_right (not_not.mpr h1))]; rfl
    · have hw'_eq : w' = w' 1 • ![w' 0 / w' 1, 1] := by
        ext i; fin_cases i <;> simp [mul_div_cancel₀ _ h1]
      conv_lhs => rw [hw'_eq]
      rw [hproj_scale (w' 1) h1]; rfl
  rw [pauli_pauliSphereVec_eq_proj, pauli_pauliSphereVec_eq_proj, ← hproj_smul,
    Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU_unit, Matrix.mul_smul, Matrix.smul_mul,
    hU_proj w]

private lemma riemannSphereToSphere_antipode (x : OnePoint ℂ) :
    (riemannSphereToSphere (OnePoint.antipode x) : EuclideanSpace ℝ (Fin 3)) =
      -(riemannSphereToSphere x : EuclideanSpace ℝ (Fin 3)) := by
  induction x using OnePoint.rec with
  | infty => ext i; fin_cases i <;> simp [OnePoint.antipode_infty]
  | coe z =>
    rcases eq_or_ne z 0 with rfl | hz
    · ext i; fin_cases i <;> simp [OnePoint.antipode_zero]
    · have hnz : ‖z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hz)
      have hden1 : ‖z‖ ^ 2 + 1 ≠ 0 := by positivity
      have hden2 : (‖z‖ ^ 2)⁻¹ + 1 ≠ 0 := by positivity
      have hre : (-(starRingEnd ℂ z)⁻¹ : ℂ).re = -z.re / ‖z‖ ^ 2 := by
        rw [Complex.neg_re, Complex.inv_re, Complex.conj_re, Complex.normSq_conj,
          Complex.normSq_eq_norm_sq, neg_div]
      have him : (-(starRingEnd ℂ z)⁻¹ : ℂ).im = -z.im / ‖z‖ ^ 2 := by
        rw [Complex.neg_im, Complex.inv_im, Complex.conj_im, Complex.normSq_conj,
          Complex.normSq_eq_norm_sq, neg_neg, neg_div]
      rw [OnePoint.antipode_coe hz]; ext i; fin_cases i <;>
        simp [hre, him] <;> field_simp [hnz, hden1, hden2] <;> ring

private lemma dist_sphere_eq_two_iff (p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    dist p q = 2 ↔ (q : EuclideanSpace ℝ (Fin 3)) = -(p : EuclideanSpace ℝ (Fin 3)) := by
  have hp : ‖(p : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
  have hq : ‖(q : EuclideanSpace ℝ (Fin 3))‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  have hd : dist p q = ‖(p : EuclideanSpace ℝ (Fin 3)) - (q : EuclideanSpace ℝ (Fin 3))‖ :=
    (Subtype.dist_eq p q).trans (dist_eq_norm _ _)
  have hsub : ‖(p : EuclideanSpace ℝ (Fin 3)) - (q : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
      2 - 2 * ⟪(p : EuclideanSpace ℝ (Fin 3)), (q : EuclideanSpace ℝ (Fin 3))⟫ := by
    rw [norm_sub_sq_real, hp, hq]; ring
  have hadd : ‖(p : EuclideanSpace ℝ (Fin 3)) + (q : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
      2 + 2 * ⟪(p : EuclideanSpace ℝ (Fin 3)), (q : EuclideanSpace ℝ (Fin 3))⟫ := by
    rw [norm_add_sq_real, hp, hq]; ring
  exact ⟨fun h2 ↦ eq_neg_of_add_eq_zero_right (norm_eq_zero.mp (sq_eq_zero_iff.mp (by
      have : ‖(p : EuclideanSpace ℝ (Fin 3)) - (q : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 4 := by
        rw [← hd, h2]; norm_num
      linarith))),
    fun hneg ↦ by
      rw [hd, hneg, sub_neg_eq_add, ← two_smul ℝ, norm_smul, Real.norm_ofNat, hp, mul_one]⟩

private lemma conj_yReflection_mem_so3 (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) :
    yReflection * (R : Matrix (Fin 3) (Fin 3) ℝ) * yReflection ∈
      Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  have hR_det : (R : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := R.2.2
  have hRtR : (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (R : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp R.2.1
  have hdetJ : yReflection.det = -1 := by
    rw [yReflection, Matrix.det_diagonal, Fin.prod_univ_three]; norm_num
  refine ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩
  · simp only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
      Matrix.transpose_mul, yReflection_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc yReflection yReflection, yReflection_mul_self, Matrix.one_mul,
      ← Matrix.mul_assoc (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ, hRtR, Matrix.one_mul,
      yReflection_mul_self]
  · change (yReflection * (R : Matrix (Fin 3) (Fin 3) ℝ) * yReflection).det = 1
    rw [Matrix.det_mul, Matrix.det_mul, hdetJ, hR_det]; norm_num

private lemma mobiusSphereAction_toPSL_eq (U : Matrix.specialUnitaryGroup (Fin 2) ℂ)
    (p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (mobiusSphereAction (Matrix.specialUnitaryGroup.toPSL U) p : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ((yReflection * (TauCeti.SU2.toSO3 U : Matrix (Fin 3) (Fin 3) ℝ) *
        yReflection) *ᵥ (p : EuclideanSpace ℝ (Fin 3)).ofLp) := by
  ext i
  change (riemannSphereToSphere (Matrix.specialUnitaryGroup.toPSL U •
    stereographicHomeomorph p) : EuclideanSpace ℝ (Fin 3)).ofLp i = _
  have hof : ∀ y : OnePoint ℂ, (riemannSphereToSphere y : EuclideanSpace ℝ (Fin 3)).ofLp =
      yReflection *ᵥ pauliSphereVec y := fun y ↦ by
    rw [pauliSphereVec, Matrix.mulVec_mulVec, yReflection_mul_self, Matrix.one_mulVec]
  rw [hof, pauliSphereVec_toPSL_smul, pauliSphereVec, stereographicHomeomorph_apply,
    riemannSphereToSphere_stereographicToRiemannSphere]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]

private lemma isometry_of_so3_action {f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 →
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    (hf : ∀ p, (f p : EuclideanSpace ℝ (Fin 3)) =
      WithLp.toLp 2 ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (p : EuclideanSpace ℝ (Fin 3)).ofLp)) :
    Isometry f := by
  have hRtR : (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (R : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp R.2.1
  have hdot : ∀ u v : Fin 3 → ℝ,
      ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ u) ⬝ᵥ ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) =
        u ⬝ᵥ v := fun u v ↦ by
    rw [← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hRtR,
      Matrix.vecMul_one]
  rw [isometry_iff_dist_eq]; intro p q
  rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm, hf p, hf q]
  have hsq : ∀ a b : EuclideanSpace ℝ (Fin 3),
      ‖a - b‖ ^ 2 = (a.ofLp - b.ofLp) ⬝ᵥ (a.ofLp - b.ofLp) := fun a b ↦ by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply, Real.norm_eq_abs, WithLp.ofLp_sub,
      sq_abs]; ring
  have hdist_sq : ‖WithLp.toLp 2 ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        (p : EuclideanSpace ℝ (Fin 3)).ofLp) -
      WithLp.toLp 2 ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
        (q : EuclideanSpace ℝ (Fin 3)).ofLp)‖ ^ 2 =
      ‖(p : EuclideanSpace ℝ (Fin 3)) - (q : EuclideanSpace ℝ (Fin 3))‖ ^ 2 := by
    rw [hsq, hsq]; simp only [← Matrix.mulVec_sub]; exact hdot _ _
  nlinarith [norm_nonneg (WithLp.toLp 2 ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
      (p : EuclideanSpace ℝ (Fin 3)).ofLp) -
    WithLp.toLp 2 ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ (q : EuclideanSpace ℝ (Fin 3)).ofLp)),
    norm_nonneg ((p : EuclideanSpace ℝ (Fin 3)) - (q : EuclideanSpace ℝ (Fin 3)))]

/-- **Spherical isometries among Möbius transformations are $\mathrm{PSU}(2)$:** a Möbius
transformation $g \in \mathrm{PSL}(2, \mathbb{C})$ preserves spherical distances on $S^2$ if and
only if $g$ lies in the image of $\mathrm{SU}(2)$ in $\mathrm{PSL}(2, \mathbb{C})$. Every
non-rotation Möbius transformation distorts spherical distances. -/
theorem mobiusSphereAction_isometry_iff_mem_range_toPSL (g : PSL(2, ℂ)) :
    Isometry (mobiusSphereAction g) ↔
      g ∈ (Matrix.specialUnitaryGroup.toPSL :
        Matrix.specialUnitaryGroup (Fin 2) ℂ →* PSL(2, ℂ)).range := by
  constructor
  · intro hiso
    rw [Matrix.ProjectiveSpecialLinearGroup.mem_range_toPSL_iff_forall_smul_antipode]
    intro x
    let p := riemannSphereToSphere x; let q := riemannSphereToSphere (OnePoint.antipode x)
    have hgpq : dist (mobiusSphereAction g p) (mobiusSphereAction g q) = 2 := by
      rw [hiso.dist_eq, (dist_sphere_eq_two_iff p q).mpr (riemannSphereToSphere_antipode x)]
    have hneg := (dist_sphere_eq_two_iff _ _).mp hgpq
    simp only [mobiusSphereAction, p, q, stereographicHomeomorph_apply,
      stereographicHomeomorph_symm_apply,
      stereographicToRiemannSphere_riemannSphereToSphere] at hneg
    rw [← riemannSphereToSphere_antipode] at hneg
    exact stereographicHomeomorph.symm.injective (Subtype.ext hneg)
  · rintro ⟨U, rfl⟩
    exact isometry_of_so3_action
      ⟨_, conj_yReflection_mem_so3 (TauCeti.SU2.toSO3 U)⟩ (mobiusSphereAction_toPSL_eq U)

/-- **Spherical isometries among Möbius transformations are rotations in $\mathrm{SO}(3)$:** a
Möbius transformation $g \in \mathrm{PSL}(2, \mathbb{C})$ preserves spherical distances on $S^2$ if
and only if it acts on $S^2 \subset \mathbb{R}^3$ by a rotation $R \in \mathrm{SO}(3)$. -/
theorem mobiusSphereAction_isometry_iff_exists_so3 (g : PSL(2, ℂ)) :
    Isometry (mobiusSphereAction g) ↔
      ∃ R : Matrix.specialOrthogonalGroup (Fin 3) ℝ,
        ∀ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
          (mobiusSphereAction g p : EuclideanSpace ℝ (Fin 3)) =
            WithLp.toLp 2 ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ
              (p : EuclideanSpace ℝ (Fin 3)).ofLp) :=
  ⟨fun hiso ↦ by
      obtain ⟨U, rfl⟩ := (mobiusSphereAction_isometry_iff_mem_range_toPSL g).mp hiso
      exact ⟨⟨_, conj_yReflection_mem_so3 (TauCeti.SU2.toSO3 U)⟩, mobiusSphereAction_toPSL_eq U⟩,
    fun ⟨R, hR⟩ ↦ isometry_of_so3_action R hR⟩

/-- **Geodesic distance equivalence:** a Möbius transformation $g \in \mathrm{PSL}(2, \mathbb{C})$
preserves Euclidean chordal distance on $S^2$ if and only if it preserves great-circle (geodesic)
spherical distance $\arccos \langle p, q \rangle$. -/
theorem mobiusSphereAction_isometry_iff_geodesic_dist (g : PSL(2, ℂ)) :
    Isometry (mobiusSphereAction g) ↔
      ∀ p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        Real.arccos ⟪(mobiusSphereAction g p : EuclideanSpace ℝ (Fin 3)),
            (mobiusSphereAction g q : EuclideanSpace ℝ (Fin 3))⟫ =
          Real.arccos ⟪(p : EuclideanSpace ℝ (Fin 3)), (q : EuclideanSpace ℝ (Fin 3))⟫ := by
  have hsq : ∀ a b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      dist a b ^ 2 = 2 - 2 * ⟪(a : EuclideanSpace ℝ (Fin 3)), (b : EuclideanSpace ℝ (Fin 3))⟫ :=
    fun a b ↦ by
      rw [Subtype.dist_eq, dist_eq_norm, norm_sub_sq_real, mem_sphere_zero_iff_norm.mp a.2,
        mem_sphere_zero_iff_norm.mp b.2]; ring
  have hinner : ∀ p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      dist (mobiusSphereAction g p) (mobiusSphereAction g q) = dist p q ↔
        ⟪(mobiusSphereAction g p : EuclideanSpace ℝ (Fin 3)),
          (mobiusSphereAction g q : EuclideanSpace ℝ (Fin 3))⟫ =
          ⟪(p : EuclideanSpace ℝ (Fin 3)), (q : EuclideanSpace ℝ (Fin 3))⟫ := fun p q ↦
    ⟨fun hd ↦ by
        have hd2 := congrArg (· ^ 2) hd
        linarith [hsq p q, hsq (mobiusSphereAction g p) (mobiusSphereAction g q)],
      fun hi ↦ by nlinarith [hsq p q, hsq (mobiusSphereAction g p) (mobiusSphereAction g q),
        dist_nonneg (x := mobiusSphereAction g p) (y := mobiusSphereAction g q),
        dist_nonneg (x := p) (y := q)]⟩
  have hmem : ∀ a b : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ⟪(a : EuclideanSpace ℝ (Fin 3)), (b : EuclideanSpace ℝ (Fin 3))⟫ ∈ Set.Icc (-1 : ℝ) 1 :=
    fun a b ↦ abs_le.mp <| by
      simpa [mem_sphere_zero_iff_norm.mp a.2, mem_sphere_zero_iff_norm.mp b.2] using
        abs_real_inner_le_norm (a : EuclideanSpace ℝ (Fin 3)) (b : EuclideanSpace ℝ (Fin 3))
  rw [isometry_iff_dist_eq]
  exact ⟨fun h p q ↦ by rw [(hinner p q).mp (h p q)],
    fun h p q ↦ (hinner p q).mpr (Real.arccos_injOn (hmem _ _) (hmem _ _) (h p q))⟩

private lemma exists_su2_toPSL_smul_infty (x : OnePoint ℂ) :
    ∃ u : Matrix.specialUnitaryGroup (Fin 2) ℂ,
      Matrix.specialUnitaryGroup.toPSL u • (∞ : OnePoint ℂ) = x := by
  induction x using OnePoint.rec with
  | infty => exact ⟨1, by simp⟩
  | coe z =>
    set r : ℝ := Real.sqrt (1 + ‖z‖ ^ 2)
    have hrC : (r : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (by positivity : 0 < 1 + ‖z‖ ^ 2)).ne'
    have hrc : (starRingEnd ℂ) (r : ℂ) = (r : ℂ) := Complex.conj_ofReal r
    have hzz : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hrC_sq : (r : ℂ) ^ 2 = 1 + ((‖z‖ ^ 2 : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt (by positivity : (0 : ℝ) ≤ 1 + ‖z‖ ^ 2)
    let A : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![z / (r : ℂ), -(1 / (r : ℂ))], ![1 / (r : ℂ), starRingEnd ℂ z / (r : ℂ)]]
    have hA_det : A.det = 1 := by
      rw [Matrix.det_fin_two]; dsimp [A]; field_simp [hrC]; linear_combination hzz - hrC_sq
    have hA_unit : A ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff']
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [A, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, hrc] <;>
        field_simp [hrC] <;> rw [hrC_sq, ← hzz] <;> ring
    refine ⟨⟨A, hA_unit, hA_det⟩, ?_⟩
    rw [Matrix.specialUnitaryGroup.toPSL_apply, OnePoint.pslMk_smul, OnePoint.smul_infty_eq_ite]
    simp only [Matrix.SpecialLinearGroup.coe_GL_coe_matrix, Matrix.specialUnitaryGroup.coe_toSL]
    change (if (1 / (r : ℂ)) = 0 then (∞ : OnePoint ℂ)
      else (((z / (r : ℂ)) / (1 / (r : ℂ)) : ℂ) : OnePoint ℂ)) = z
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (div_ne_zero one_ne_zero hrC)),
      div_div_div_cancel_right₀ hrC, div_one]

/-- **Rotations are $\mathrm{PSU}(2)$-conjugates of elliptic maps fixing antipodal points:**
a Möbius transformation $g \in \mathrm{PSL}(2, \mathbb{C})$ preserves spherical distances on $S^2$
if and only if it is $\mathrm{PSU}(2)$-conjugate to a rotation `diagSL (exp (I * (θ / 2)))`
(representing `ellipticMobius θ` in $\mathrm{PGL}(2, \mathbb{C})$), in which case it fixes a pair of
antipodal points $p, -p \in S^2$. -/
theorem mobiusSphereAction_isometry_iff_su2_conj_elliptic (g : PSL(2, ℂ)) :
    Isometry (mobiusSphereAction g) ↔
      ∃ (u : Matrix.specialUnitaryGroup (Fin 2) ℂ) (θ : ℝ),
        g = Matrix.specialUnitaryGroup.toPSL u *
          (diagSL (Complex.exp (Complex.I * (θ / 2))) (Complex.exp_ne_zero _) : PSL(2, ℂ)) *
          (Matrix.specialUnitaryGroup.toPSL u)⁻¹ := by
  rw [mobiusSphereAction_isometry_iff_mem_range_toPSL]
  constructor
  · rintro ⟨U, rfl⟩
    obtain ⟨x₀, hx₀⟩ := exists_fixed_point_psl (Matrix.specialUnitaryGroup.toPSL U)
    obtain ⟨u, hu⟩ := exists_su2_toPSL_smul_infty x₀
    let V : Matrix.specialUnitaryGroup (Fin 2) ℂ := u⁻¹ * U * u
    have hV_inf : Matrix.specialUnitaryGroup.toPSL V • (∞ : OnePoint ℂ) = (∞ : OnePoint ℂ) := by
      simp only [V, map_mul, map_inv, mul_smul, hu, hx₀]; rw [← hu, inv_smul_smul]
    have hV10 : (V : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := by
      simpa [Matrix.specialUnitaryGroup.coe_toSL] using
        (Matrix.ProjectiveSpecialLinearGroup.mk_smul_infty_eq_infty_iff
          (Matrix.specialUnitaryGroup.toSL V)).mp (by
            simpa [Matrix.specialUnitaryGroup.toPSL_apply] using hV_inf)
    have hVdet : (V : Matrix (Fin 2) (Fin 2) ℂ) 0 0 * (V : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = 1 := by
      have h : (V : Matrix (Fin 2) (Fin 2) ℂ).det = 1 := V.2.2
      rw [Matrix.det_fin_two, hV10, mul_zero, sub_zero] at h; exact h
    have hVVstar := Matrix.mem_unitaryGroup_iff.mp V.2.1
    have hV01 : (V : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 := by
      have h10 := congrFun (congrFun hVVstar 1) 0
      simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, hV10, zero_mul, zero_add,
        Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), RCLike.star_def, mul_eq_zero] at h10
      simpa using congrArg (starRingEnd ℂ) (h10.resolve_left (right_ne_zero_of_mul_eq_one hVdet))
    have hnorm : ‖(V : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ = 1 := by
      have h00 := congrFun (congrFun hVVstar 0) 0
      simp only [Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, hV01, zero_mul, add_zero,
        Matrix.one_apply_eq, RCLike.star_def] at h00
      have hre := congrArg Complex.re h00
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re] at hre
      have hsq : ‖(V : Matrix (Fin 2) (Fin 2) ℂ) 0 0‖ ^ 2 = 1 := by simpa using hre
      nlinarith [norm_nonneg ((V : Matrix (Fin 2) (Fin 2) ℂ) 0 0)]
    let θ : ℝ := 2 * Complex.arg ((V : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
    have hexp : Complex.exp (Complex.I * (θ / 2)) = (V : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
      have hp := Complex.norm_mul_exp_arg_mul_I ((V : Matrix (Fin 2) (Fin 2) ℂ) 0 0)
      rw [hnorm, Complex.ofReal_one, one_mul] at hp
      rw [show Complex.I * (θ / 2) = Complex.arg ((V : Matrix (Fin 2) (Fin 2) ℂ) 0 0) * Complex.I
        by dsimp [θ]; push_cast; ring, hp]
    have hVpsl : Matrix.specialUnitaryGroup.toPSL V =
        (diagSL (Complex.exp (Complex.I * (θ / 2))) (Complex.exp_ne_zero _) : PSL(2, ℂ)) := by
      rw [Matrix.specialUnitaryGroup.toPSL_apply]; congr 1
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [diagSL, hexp, hV01, hV10, eq_inv_of_mul_eq_one_right hVdet]
    refine ⟨u, θ, ?_⟩
    calc Matrix.specialUnitaryGroup.toPSL U
        = Matrix.specialUnitaryGroup.toPSL (u * V * u⁻¹) := by simp [V, mul_assoc]
      _ = Matrix.specialUnitaryGroup.toPSL u * Matrix.specialUnitaryGroup.toPSL V *
            (Matrix.specialUnitaryGroup.toPSL u)⁻¹ := by simp [map_mul, map_inv]
      _ = _ := by rw [hVpsl]
  · rintro ⟨u, θ, rfl⟩
    let α : ℂ := Complex.exp (Complex.I * (θ / 2))
    have hα : α ≠ 0 := Complex.exp_ne_zero _
    have hα_conj : starRingEnd ℂ α = α⁻¹ := by
      dsimp [α]; rw [← Complex.exp_conj, map_mul, Complex.conj_I, ← Complex.exp_neg]
      congr 1; simp [map_div₀, Complex.conj_ofReal, map_ofNat]
    let D : Matrix.specialUnitaryGroup (Fin 2) ℂ :=
      ⟨((diagSL α hα : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ),
        Matrix.mem_unitaryGroup_iff'.mpr (by
          ext i j; fin_cases i <;> fin_cases j <;>
            simp [diagSL, Matrix.mul_apply, Matrix.star_apply, Fin.sum_univ_two, RCLike.star_def,
              hα_conj, inv_mul_cancel₀ hα, mul_inv_cancel₀ hα]),
        (diagSL α hα).2⟩
    refine ⟨u * D * u⁻¹, ?_⟩
    have hD : Matrix.specialUnitaryGroup.toSL D = diagSL α hα := by
      ext i j; simp [Matrix.specialUnitaryGroup.coe_toSL, D]
    simp only [map_mul, map_inv]; rw [Matrix.specialUnitaryGroup.toPSL_apply D, hD]

/-- Every spherical-distance-preserving Möbius transformation fixes a pair of antipodal points
$p, -p \in S^2$. -/
theorem exists_antipodal_fixed_of_isometry_mobiusSphereAction {g : PSL(2, ℂ)}
    (hiso : Isometry (mobiusSphereAction g)) :
    ∃ p : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      mobiusSphereAction g p = p ∧
      mobiusSphereAction g ⟨-(p : EuclideanSpace ℝ (Fin 3)), by
        rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp p.2⟩ =
        ⟨-(p : EuclideanSpace ℝ (Fin 3)), by
          rw [mem_sphere_zero_iff_norm, norm_neg]; exact mem_sphere_zero_iff_norm.mp p.2⟩ := by
  obtain ⟨x, hx⟩ := exists_fixed_point_psl g
  have hant := (Matrix.ProjectiveSpecialLinearGroup.mem_range_toPSL_iff_forall_smul_antipode g).mp
    ((mobiusSphereAction_isometry_iff_mem_range_toPSL g).mp hiso) x
  refine ⟨riemannSphereToSphere x,
    by simp [mobiusSphereAction, stereographicToRiemannSphere_riemannSphereToSphere, hx], ?_⟩
  rw [show (⟨-(riemannSphereToSphere x : EuclideanSpace ℝ (Fin 3)), _⟩ :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) = riemannSphereToSphere (OnePoint.antipode x)
    from Subtype.ext (riemannSphereToSphere_antipode x).symm]
  simp [mobiusSphereAction, stereographicToRiemannSphere_riemannSphereToSphere, hant, hx]

end Papers.arxiv_1605_01396
