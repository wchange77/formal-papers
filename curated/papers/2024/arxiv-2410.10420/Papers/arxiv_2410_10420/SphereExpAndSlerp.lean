module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shingyu Leung, Wai Ming Chau, Young Kyu
   Lee, "SLERP-TVDRK (STVDRK) Methods for Ordinary Differential Equations on Spheres",
   arXiv:2410.10420, https://arxiv.org/abs/2410.10420, DOI:
   https://doi.org/10.1007/s10915-024-02702-2. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quaternion.SpatialRotation
public import PaperLib.Geometry.Sphere.GreatSubsphere
public import PaperLib.Geometry.Sphere.Triangle
public import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
public import TauCeti.Dynamics.Flow.OfLipschitz

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Spherical Projection, Exponential Map, Quaternions, and SLERP

Foundational geometric and differential-equation primitives on the unit sphere `Metric.sphere 0 1`
in a real inner product space `E` and in three-dimensional Euclidean space
`EuclideanSpace ℝ (Fin 3)`:

1. **Radial projection and velocity extension (`sphereProj`, `velExt`, `radialHomogExt`)**:
   the closest-point projection `x ↦ ‖x‖⁻¹ • x` onto the unit sphere, its strict closest-point
   minimizing property, radial and homogeneous tangent velocity extensions, and unit-sphere
   invariance of differentiable and `TauCeti.flowOfLipschitz` trajectories.
2. **Spherical exponential map (`sphereExp`)**: the closed-form geodesic exponential map
   `cos ‖v‖ • p + Real.sinc ‖v‖ • v`, `O(E)` equivariance, unit-sphere invariance, explicit
   agreement with `TauCeti.greatCircle`, and unique characterization via the constant-speed
   great-circle ODE `γ'' + ‖v‖^2 γ = 0`.
3. **Quaternion calculus (`quatLog`, `quatPow`, `quatSlerp`)**: Hamilton's inverse, exponential,
   principal logarithm, real power, and Shoemake's quaternion SLERP formula `q₁ * (q₁⁻¹ * q₂)^t`
   using `Quaternion.mkVec`, `Quaternion.vecPart`, and `NormedSpace.exp`.
4. **Spherical linear interpolation (`sphereSlerp`)**: trigonometric geodesic interpolation on the
   unit sphere, `O(E)` equivariance, equivalence with quaternion SLERP on pure imaginary unit
   vectors, agreement with `sphereExp p (t • s)` when `‖s‖ < π`, and explicit mis-interpolation
   witnesses for `π < ‖s‖ < 2π`.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2410_10420`:

* `sphereProj`, `dist_sphereProj_le`, `dist_sphereProj_eq_iff`: closest-point projection onto the
  unit sphere.
* `velExt`, `radialHomogExt`, `lipschitzWith_radialHomogExt`, `flowOfLipschitz_mem_sphere`:
  radial and Lipschitz homogeneous velocity extensions and flow invariance on the sphere.
* `sphereExp`, `norm_sphereExp`, `sphereExp_smul_eq_greatCircle`,
  `eq_sphereExp_smul_of_geodesicODE`: spherical exponential map and geodesic uniqueness.
* `exp_mkVec`, `quatLog`, `exp_quatLog`, `quatLog_exp_mkVec`, `quatPow`, `quatSlerp`:
  quaternion exponential, logarithm, power, and Shoemake SLERP identities.
* `sphereSlerp`, `norm_sphereSlerp`, `quatSlerp_ofVec_eq_ofVec_sphereSlerp`,
  `sphereSlerp_exp_eq`, `sphericalDist_sphereSlerp`, `sphereSlerp_exp_midpoint_ne_of_pi_lt`,
  `sphereSlerp_exp_three_pi_div_two_ne`: unit-sphere SLERP, equivalence with quaternion SLERP,
  geodesic agreement for `‖s‖ < π`, and mis-interpolation witness for `π < ‖s‖ < 2π`.

## Source correspondence

* `leuchalee24_NoFormat.tex`:
  - Section 1: radial projection,
    closest-point property, velocity extension, and sphere invariance of Lipschitz tangential flows.
  - Section 2.1: quaternion operations and Shoemake SLERP formula.
  - Section 3.1: spherical exponential map `exp_p(s)`.
  - Section 3.5 (`\label{Fig:StabilitySLERP}`(a)): SLERP geodesic consistency for `‖s‖ < π` and
    counterexample for `π < ‖s‖ < 2π`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_10420

open scoped Quaternion RealInnerProductSpace
open Metric

/-! ### 1. Radial projection and velocity extensions -/

section ProjectionAndFlows

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Radial (closest-point) projection onto the unit sphere `Metric.sphere (0 : E) 1`, returning
`‖x‖⁻¹ • x` (and `0` at the origin). -/
noncomputable def sphereProj (x : E) : E :=
  ‖x‖⁻¹ • x

/-- Definitional unfolding of `sphereProj`. -/
theorem sphereProj_def (x : E) : sphereProj x = ‖x‖⁻¹ • x := rfl

@[simp, grind =] theorem sphereProj_zero : sphereProj (0 : E) = 0 := by
  simp [sphereProj_def]

/-- For every nonzero vector `x`, `sphereProj x` has unit norm. -/
theorem norm_sphereProj {x : E} (hx : x ≠ 0) : ‖sphereProj x‖ = 1 := by
  rw [sphereProj_def, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hx)]

/-- For every nonzero vector `x`, `sphereProj x` lies on `Metric.sphere (0 : E) 1`. -/
theorem sphereProj_mem_sphere {x : E} (hx : x ≠ 0) : sphereProj x ∈ sphere (0 : E) 1 :=
  mem_sphere_zero_iff_norm.2 (norm_sphereProj hx)

/-- `sphereProj` fixes every unit vector. -/
theorem sphereProj_of_norm_eq_one {x : E} (hx : ‖x‖ = 1) : sphereProj x = x := by
  rw [sphereProj_def, hx, inv_one, one_smul]

@[simp, grind =] theorem sphereProj_smul_pos (x : E) {c : ℝ} (hc : 0 < c) :
    sphereProj (c • x) = sphereProj x := by
  rw [sphereProj_def, sphereProj_def, norm_smul, Real.norm_of_nonneg hc.le, smul_smul,
    show (c * ‖x‖)⁻¹ * c = ‖x‖⁻¹ by field_simp [hc.ne']]

@[simp, grind =] theorem sphereProj_idem (x : E) : sphereProj (sphereProj x) = sphereProj x := by
  by_cases hx : x = 0
  · subst hx; simp
  · exact sphereProj_of_norm_eq_one (norm_sphereProj hx)

/-- `sphereProj x` is linear-isometry equivariant. -/
theorem sphereProj_linearIsometryEquiv (T : E ≃ₗᵢ[ℝ] E) (x : E) :
    sphereProj (T x) = T (sphereProj x) := by
  rw [sphereProj_def, sphereProj_def, T.norm_map, map_smul]

/-- Closest-point property: among all unit vectors `y` (`‖y‖ = 1`), `sphereProj x` minimizes the
Euclidean distance `‖x - y‖` for every `x ≠ 0`. -/
theorem dist_sphereProj_le {x y : E} (hx : x ≠ 0) (hy : ‖y‖ = 1) :
    ‖x - sphereProj x‖ ≤ ‖x - y‖ := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hsq : ‖x - sphereProj x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have hsp : ⟪x, sphereProj x⟫ = ‖x‖ := by
      rw [sphereProj_def, real_inner_smul_right, real_inner_self_eq_norm_sq,
        inv_mul_eq_div, sq, mul_div_cancel_left₀ _ hnx.ne']
    have hle : ⟪x, y⟫ ≤ ‖x‖ := by
      have h := real_inner_le_norm x y
      rwa [hy, mul_one] at h
    rw [norm_sub_sq_real, norm_sub_sq_real, norm_sphereProj hx, hy, hsp]
    linarith
  nlinarith [norm_nonneg (x - sphereProj x), norm_nonneg (x - y)]

/-- Uniqueness of the closest point: a unit vector `y` achieves the minimum distance
`‖x - sphereProj x‖` to `x ≠ 0` if and only if `y = sphereProj x`. -/
theorem dist_sphereProj_eq_iff {x y : E} (hx : x ≠ 0) (hy : ‖y‖ = 1) :
    ‖x - sphereProj x‖ = ‖x - y‖ ↔ y = sphereProj x := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hsp : ⟪x, sphereProj x⟫ = ‖x‖ := by
    rw [sphereProj_def, real_inner_smul_right, real_inner_self_eq_norm_sq,
      inv_mul_eq_div, sq, mul_div_cancel_left₀ _ hnx.ne']
  have hsq : ‖x - sphereProj x‖ ^ 2 = ‖x - y‖ ^ 2 := by rw [heq]
  rw [norm_sub_sq_real, norm_sub_sq_real, norm_sphereProj hx, hy, hsp] at hsq
  have hxy : ⟪x, y⟫ = ‖x‖ := by linarith
  have hpy : ⟪sphereProj x, y⟫ = 1 := by
    rw [sphereProj_def, real_inner_smul_left, hxy, inv_mul_cancel₀ hnx.ne']
  have hdif : ‖y - sphereProj x‖ ^ 2 = 0 := by
    rw [norm_sub_sq_real, hy, norm_sphereProj hx]
    rw [real_inner_comm] at hpy
    rw [hpy]; ring
  have hn0 : ‖y - sphereProj x‖ = 0 := sq_eq_zero_iff.1 hdif
  exact sub_eq_zero.1 (norm_eq_zero.1 hn0)

/-- Radial velocity extension `velExt f x t = f (sphereProj x) t`. -/
noncomputable def velExt (f : E → ℝ → E) (x : E) (t : ℝ) : E :=
  f (sphereProj x) t

/-- Definitional unfolding of `velExt`. -/
theorem velExt_def (f : E → ℝ → E) (x : E) (t : ℝ) :
    velExt f x t = f (sphereProj x) t := rfl

@[simp, grind =] theorem velExt_apply (f : E → ℝ → E) (x : E) (t : ℝ) :
    velExt f x t = f (sphereProj x) t := rfl

/-- On the unit sphere, `velExt f` agrees with `f`. -/
theorem velExt_eq_of_norm_eq_one (f : E → ℝ → E) {x : E} (hx : ‖x‖ = 1) (t : ℝ) :
    velExt f x t = f x t := by
  rw [velExt_def, sphereProj_of_norm_eq_one hx]

/-- If `f` is tangential on the unit sphere, then `velExt f x t` is orthogonal to `x` everywhere. -/
theorem velExt_inner_self_eq_zero {f : E → ℝ → E}
    (hf : ∀ p : E, ‖p‖ = 1 → ∀ t : ℝ, ⟪f p t, p⟫ = 0) (x : E) (t : ℝ) :
    ⟪velExt f x t, x⟫ = 0 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
    have hxnorm : x = ‖x‖ • sphereProj x := by
      rw [sphereProj_def, smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
    conv_lhs => rw [hxnorm]
    rw [real_inner_smul_right, velExt_def, sphereProj_smul_pos _ hnx, sphereProj_idem,
      hf _ (norm_sphereProj hx) t, mul_zero]

/-- Radial `1`-homogeneous extension `radialHomogExt f x = ‖x‖ • f (sphereProj x)`, which vanishes
at `0`, agrees with `f` on the unit sphere, and preserves tangentiality and global Lipschitz
regularity. -/
noncomputable def radialHomogExt (f : E → E) (x : E) : E :=
  ‖x‖ • f (sphereProj x)

/-- Definitional unfolding of `radialHomogExt`. -/
theorem radialHomogExt_def (f : E → E) (x : E) :
    radialHomogExt f x = ‖x‖ • f (sphereProj x) := rfl

@[simp, grind =] theorem radialHomogExt_zero (f : E → E) : radialHomogExt f 0 = 0 := by
  simp [radialHomogExt_def]

/-- On the unit sphere, `radialHomogExt f` agrees with `f`. -/
theorem radialHomogExt_of_norm_eq_one (f : E → E) {x : E} (hx : ‖x‖ = 1) :
    radialHomogExt f x = f x := by
  rw [radialHomogExt_def, hx, one_smul, sphereProj_of_norm_eq_one hx]

/-- If `f` is tangential on the unit sphere, `radialHomogExt f x` is orthogonal to `x` for all
`x : E`. -/
theorem radialHomogExt_inner_self_eq_zero {f : E → E}
    (hf : ∀ p : E, ‖p‖ = 1 → ⟪f p, p⟫ = 0) (x : E) :
    ⟪radialHomogExt f x, x⟫ = 0 := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hxnorm : x = ‖x‖ • sphereProj x := by
      rw [sphereProj_def, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hx), one_smul]
    rw [radialHomogExt_def]
    conv_lhs => rhs; rw [hxnorm]
    rw [real_inner_smul_left, real_inner_smul_right, hf _ (norm_sphereProj hx), mul_zero,
      mul_zero]

private lemma norm_mul_sphereProj_sub_le {x y : E} (hx : x ≠ 0) (hy : y ≠ 0) (hyx : ‖y‖ ≤ ‖x‖) :
    ‖y‖ * ‖sphereProj x - sphereProj y‖ ≤ 2 * ‖x - y‖ := by
  have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hny : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hdecomp : ‖x‖ • (sphereProj x - sphereProj y) =
      (x - y) + (‖y‖ - ‖x‖) • sphereProj y := by
    simp only [sphereProj_def, smul_sub, smul_smul, mul_inv_cancel₀ hnx.ne', one_smul]
    rw [show x - (‖x‖ * ‖y‖⁻¹) • y = (x - y) + (1 - ‖x‖ * ‖y‖⁻¹) • y by module,
      show (1 : ℝ) - ‖x‖ * ‖y‖⁻¹ = (‖y‖ - ‖x‖) * ‖y‖⁻¹ by field_simp [hny.ne']]
  have hnorm : ‖x‖ * ‖sphereProj x - sphereProj y‖ ≤
      ‖x - y‖ + |‖y‖ - ‖x‖| * 1 := by
    have h1 := congrArg norm hdecomp
    rw [norm_smul, Real.norm_of_nonneg hnx.le] at h1
    rw [h1]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, norm_sphereProj hy]
  have htri : |‖y‖ - ‖x‖| ≤ ‖x - y‖ := by
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le x y
  have hmul : ‖x‖ * ‖sphereProj x - sphereProj y‖ ≤ 2 * ‖x - y‖ := by linarith
  have hle : ‖y‖ * ‖sphereProj x - sphereProj y‖ ≤ ‖x‖ * ‖sphereProj x - sphereProj y‖ :=
    mul_le_mul_of_nonneg_right hyx (norm_nonneg _)
  exact hle.trans hmul

/-- If `f` is bounded by `M` and `K`-Lipschitz on the unit sphere, then `radialHomogExt f` is
globally `(M + 2 * K)`-Lipschitz on `E`. -/
theorem lipschitzWith_radialHomogExt {f : E → E} {M K : NNReal}
    (hb : ∀ p : E, ‖p‖ = 1 → ‖f p‖ ≤ M)
    (hlip : ∀ p q : E, ‖p‖ = 1 → ‖q‖ = 1 → ‖f p - f q‖ ≤ K * ‖p - q‖) :
    LipschitzWith (M + 2 * K) (radialHomogExt f) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  suffices h : ‖radialHomogExt f x - radialHomogExt f y‖ ≤ ((M : ℝ) + 2 * K) * ‖x - y‖ by
    simpa [NNReal.coe_add, NNReal.coe_mul] using h
  wlog hyx : ‖y‖ ≤ ‖x‖ generalizing x y
  · rw [norm_sub_rev (radialHomogExt f x), norm_sub_rev x y]
    exact this y x (le_of_not_ge hyx)
  by_cases hx : x = 0
  · have hy0 : ‖y‖ ≤ 0 := by simpa [hx] using hyx
    have hy : y = 0 := norm_eq_zero.1 (le_antisymm hy0 (norm_nonneg y))
    simp [hx, hy]
  by_cases hy : y = 0
  · subst hy
    rw [radialHomogExt_zero, sub_zero, sub_zero, radialHomogExt_def, norm_smul, norm_norm]
    have hM := hb _ (norm_sphereProj hx)
    have hK : 0 ≤ 2 * (K : ℝ) * ‖x‖ := by positivity
    nlinarith [norm_nonneg x]
  have hsplit : radialHomogExt f x - radialHomogExt f y =
      (‖x‖ - ‖y‖) • f (sphereProj x) + ‖y‖ • (f (sphereProj x) - f (sphereProj y)) := by
    rw [radialHomogExt_def, radialHomogExt_def, sub_smul, smul_sub]
    abel
  have h1 : ‖(‖x‖ - ‖y‖) • f (sphereProj x)‖ ≤ (M : ℝ) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_comm (M : ℝ)]
    exact mul_le_mul (abs_norm_sub_norm_le x y) (hb _ (norm_sphereProj hx)) (norm_nonneg _)
      (norm_nonneg (x - y))
  have h2 : ‖‖y‖ • (f (sphereProj x) - f (sphereProj y))‖ ≤ 2 * (K : ℝ) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_of_nonneg (norm_nonneg y)]
    calc
      ‖y‖ * ‖f (sphereProj x) - f (sphereProj y)‖
          ≤ ‖y‖ * (K * ‖sphereProj x - sphereProj y‖) :=
        mul_le_mul_of_nonneg_left (hlip _ _ (norm_sphereProj hx) (norm_sphereProj hy))
          (norm_nonneg y)
      _ = K * (‖y‖ * ‖sphereProj x - sphereProj y‖) := by ring
      _ ≤ K * (2 * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_sphereProj_sub_le hx hy hyx) K.2
      _ = 2 * (K : ℝ) * ‖x - y‖ := by ring
  calc
    ‖radialHomogExt f x - radialHomogExt f y‖
        ≤ ‖(‖x‖ - ‖y‖) • f (sphereProj x)‖ + ‖‖y‖ • (f (sphereProj x) - f (sphereProj y))‖ :=
      hsplit ▸ norm_add_le _ _
    _ ≤ (M : ℝ) * ‖x - y‖ + 2 * (K : ℝ) * ‖x - y‖ := add_le_add h1 h2
    _ = ((M : ℝ) + 2 * K) * ‖x - y‖ := by ring

/-- Every differentiable curve `γ : ℝ → E` whose velocity is everywhere orthogonal to its position
has constant norm `‖γ t‖ = ‖γ 0‖`. -/
theorem norm_eq_norm_zero_of_hasDerivAt_inner_zero {γ v : ℝ → E}
    (hγ : ∀ t : ℝ, HasDerivAt γ (v t) t) (horth : ∀ t : ℝ, ⟪v t, γ t⟫ = 0) (t : ℝ) :
    ‖γ t‖ = ‖γ 0‖ := by
  have hder : ∀ s : ℝ, HasDerivAt (fun τ ↦ ‖γ τ‖ ^ 2) 0 s := fun s ↦ by
    have h1 := ((hγ s).inner ℝ (hγ s)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ (real_inner_self_eq_norm_sq (γ τ)).symm)
    have hval : ⟪γ s, v s⟫ + ⟪v s, γ s⟫ = 0 := by
      rw [horth s, add_zero, real_inner_comm, horth s]
    exact hval ▸ h1
  have hconst : ‖γ t‖ ^ 2 = ‖γ 0‖ ^ 2 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hder s).differentiableAt) (fun s ↦ (hder s).deriv) t 0
  nlinarith [norm_nonneg (γ t), norm_nonneg (γ 0)]

/-- If a curve `γ` on `[0, T]` starts on the unit sphere and solves the velocity
extension ODE `γ' = velExt (fun x _ ↦ f x) (γ t) t` with `f` tangential on the unit sphere, then
`γ` remains on the unit sphere on `[0, T]` and solves `γ'(t) = f (γ t)`. -/
theorem norm_eq_one_and_hasDerivAt_of_velExt {f : E → E} {γ : ℝ → E} {T : ℝ}
    (hγ0 : ‖γ 0‖ = 1)
    (hder : ∀ t ∈ Set.Icc 0 T, HasDerivAt γ (velExt (fun x _ ↦ f x) (γ t) t) t)
    (hf : ∀ p : E, ‖p‖ = 1 → ⟪f p, p⟫ = 0) :
    ∀ t ∈ Set.Icc 0 T, ‖γ t‖ = 1 ∧ HasDerivAt γ (f (γ t)) t := by
  have hsqder : ∀ t ∈ Set.Icc 0 T, HasDerivAt (fun τ ↦ ‖γ τ‖ ^ 2) 0 t := fun t ht ↦ by
    have h1 := ((hder t ht).inner ℝ (hder t ht)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ (real_inner_self_eq_norm_sq (γ τ)).symm)
    have horth : ⟪velExt (fun x _ ↦ f x) (γ t) t, γ t⟫ = 0 :=
      velExt_inner_self_eq_zero (fun p hp _ ↦ hf p hp) (γ t) t
    have hval : ⟪γ t, velExt (fun x _ ↦ f x) (γ t) t⟫ +
        ⟪velExt (fun x _ ↦ f x) (γ t) t, γ t⟫ = 0 := by
      rw [horth, add_zero, real_inner_comm, horth]
    exact hval ▸ h1
  intro t ht
  have hnorm : ‖γ t‖ = 1 := by
    by_cases ht0 : t = 0
    · rw [ht0, hγ0]
    · have htpos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hdiff : ∀ τ ∈ Set.Icc 0 t, DifferentiableAt ℝ (fun s ↦ ‖γ s‖ ^ 2) τ := fun τ hτ ↦
        (hsqder τ ⟨hτ.1, hτ.2.trans ht.2⟩).differentiableAt
      have hcont : ContinuousOn (fun s ↦ ‖γ s‖ ^ 2) (Set.Icc 0 t) :=
        fun τ hτ ↦ (hdiff τ hτ).continuousAt.continuousWithinAt
      obtain ⟨_c, _hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ ‖γ s‖ ^ 2)
        (fun _ ↦ (0 : ℝ)) htpos hcont
        (fun τ hτ ↦ hsqder τ ⟨hτ.1.le, hτ.2.le.trans ht.2⟩)
      rw [eq_comm, div_eq_zero_iff] at hslope
      have hsq1 : ‖γ t‖ ^ 2 = 1 := by
        rcases hslope with h | h
        · rw [hγ0] at h; linarith
        · linarith
      nlinarith [norm_nonneg (γ t)]
  refine ⟨hnorm, ?_⟩
  have hvel := hder t ht
  rwa [velExt_eq_of_norm_eq_one (fun x _ ↦ f x) hnorm t] at hvel

/-- Any `TauCeti.flowOfLipschitz` generated by a globally Lipschitz vector field `v` that is
everywhere orthogonal to position leaves the unit sphere `Metric.sphere (0 : E) 1` invariant for
all `t : ℝ`. -/
theorem flowOfLipschitz_mem_sphere [CompleteSpace E] {v : E → E} {K : NNReal}
    (hv : LipschitzWith K v) (horth : ∀ x : E, ⟪v x, x⟫ = 0)
    {p₀ : E} (hp₀ : p₀ ∈ sphere (0 : E) 1) (t : ℝ) :
    TauCeti.flowOfLipschitz v hv t p₀ ∈ sphere (0 : E) 1 := by
  rw [mem_sphere_zero_iff_norm] at hp₀ ⊢
  have hconst := norm_eq_norm_zero_of_hasDerivAt_inner_zero
    (TauCeti.hasDerivAt_flowOfLipschitz hv p₀) (fun s ↦ horth _) t
  simpa [hp₀] using hconst

/-- For any bounded Lipschitz tangential vector field `f : E → E` on `Metric.sphere (0 : E) 1`,
the flow `TauCeti.flowOfLipschitz` of `radialHomogExt f` keeps every initial point on the unit
sphere for all time and satisfies `γ'(t) = f (γ t)`. -/
theorem hasDerivAt_flowOfLipschitz_radialHomogExt [CompleteSpace E] {f : E → E} {M K : NNReal}
    (hb : ∀ p : E, ‖p‖ = 1 → ‖f p‖ ≤ M)
    (hlip : ∀ p q : E, ‖p‖ = 1 → ‖q‖ = 1 → ‖f p - f q‖ ≤ K * ‖p - q‖)
    (htan : ∀ p : E, ‖p‖ = 1 → ⟪f p, p⟫ = 0)
    {p₀ : E} (hp₀ : p₀ ∈ sphere (0 : E) 1) (t : ℝ) :
    TauCeti.flowOfLipschitz (radialHomogExt f) (lipschitzWith_radialHomogExt hb hlip) t p₀ ∈
        sphere (0 : E) 1 ∧
      HasDerivAt
        (fun s ↦ TauCeti.flowOfLipschitz (radialHomogExt f)
          (lipschitzWith_radialHomogExt hb hlip) s p₀)
        (f (TauCeti.flowOfLipschitz (radialHomogExt f)
          (lipschitzWith_radialHomogExt hb hlip) t p₀)) t := by
  have hv := lipschitzWith_radialHomogExt hb hlip
  have hmem := flowOfLipschitz_mem_sphere hv (radialHomogExt_inner_self_eq_zero htan) hp₀ t
  refine ⟨hmem, ?_⟩
  have hder := TauCeti.hasDerivAt_flowOfLipschitz hv p₀ t
  rwa [radialHomogExt_of_norm_eq_one f (mem_sphere_zero_iff_norm.1 hmem)] at hder

end ProjectionAndFlows

/-! ### 2. Spherical exponential map and geodesic characterization -/

section SphereExp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Spherical exponential map `exp_p(v) = cos ‖v‖ • p + Real.sinc ‖v‖ • v`. On the unit sphere for
`v ⊥ p`, this coincides with `cos ‖v‖ • p + sin ‖v‖ • (v / ‖v‖)` for `v ≠ 0` and with `p` for
`v = 0`. -/
noncomputable def sphereExp (p v : E) : E :=
  Real.cos ‖v‖ • p + Real.sinc ‖v‖ • v

/-- Definitional unfolding of `sphereExp`. -/
theorem sphereExp_def (p v : E) :
    sphereExp p v = Real.cos ‖v‖ • p + Real.sinc ‖v‖ • v := rfl

@[simp, grind =] theorem sphereExp_zero (p : E) : sphereExp p 0 = p := by
  simp [sphereExp_def]

/-- Explicit `(sin ‖v‖ / ‖v‖) • v` formula for `sphereExp p v` when `v ≠ 0`. -/
theorem sphereExp_of_ne_zero (p : E) {v : E} (hv : v ≠ 0) :
    sphereExp p v = Real.cos ‖v‖ • p + (Real.sin ‖v‖ / ‖v‖) • v := by
  rw [sphereExp_def, Real.sinc_of_ne_zero (norm_ne_zero_iff.2 hv)]

/-- Normalized unit-direction formula `cos ‖v‖ • p + sin ‖v‖ • (‖v‖⁻¹ • v)` for `sphereExp`
when `v ≠ 0`. -/
theorem sphereExp_of_ne_zero' (p : E) {v : E} (hv : v ≠ 0) :
    sphereExp p v = Real.cos ‖v‖ • p + Real.sin ‖v‖ • (‖v‖⁻¹ • v) := by
  rw [sphereExp_of_ne_zero p hv, smul_smul, div_eq_mul_inv]

/-- `sphereExp` commutes with every linear isometric self-equivalence of `E`. -/
theorem sphereExp_linearIsometryEquiv (T : E ≃ₗᵢ[ℝ] E) (p v : E) :
    sphereExp (T p) (T v) = T (sphereExp p v) := by
  rw [sphereExp_def, sphereExp_def, T.norm_map, map_add, map_smul, map_smul]

/-- For `‖p‖ = 1` and tangent vector `⟪p, v⟫ = 0`, `sphereExp p v` has unit norm. -/
theorem norm_sphereExp {p v : E} (hp : ‖p‖ = 1) (hpv : ⟪p, v⟫ = 0) :
    ‖sphereExp p v‖ = 1 := by
  have hvp : ⟪v, p⟫ = 0 := by rwa [real_inner_comm]
  have hsq : ‖sphereExp p v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, sphereExp_def, inner_add_left, inner_add_right,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_smul_left, real_inner_smul_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      hp, hpv, hvp]
    by_cases hv : v = 0
    · simp [hv]
    · have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
      rw [Real.sinc_of_ne_zero hnv]
      have hterm : Real.sinc ‖v‖ = Real.sin ‖v‖ / ‖v‖ := Real.sinc_of_ne_zero hnv
      have hsim : (Real.sin ‖v‖ / ‖v‖) * ((Real.sin ‖v‖ / ‖v‖) * ‖v‖ ^ 2) = Real.sin ‖v‖ ^ 2 := by
        field_simp [hnv]
      linarith [hsim, Real.cos_sq_add_sin_sq ‖v‖]
  nlinarith [norm_nonneg (sphereExp p v)]

/-- For `p ∈ Metric.sphere (0 : E) 1` and `⟪p, v⟫ = 0`, `sphereExp p v` lies on
`Metric.sphere (0 : E) 1`. -/
theorem sphereExp_mem_sphere {p v : E} (hp : p ∈ sphere (0 : E) 1) (hpv : ⟪p, v⟫ = 0) :
    sphereExp p v ∈ sphere (0 : E) 1 :=
  mem_sphere_zero_iff_norm.2 (norm_sphereExp (mem_sphere_zero_iff_norm.1 hp) hpv)

/-- Radial inner product with the base point along `sphereExp`: for `‖p‖ = 1` and `⟪p, v⟫ = 0`,
`⟪sphereExp p v, p⟫ = Real.cos ‖v‖`. -/
theorem inner_sphereExp_self {p v : E} (hp : ‖p‖ = 1) (hpv : ⟪p, v⟫ = 0) :
    ⟪sphereExp p v, p⟫ = Real.cos ‖v‖ := by
  have hvp : ⟪v, p⟫ = 0 := by rwa [real_inner_comm]
  rw [sphereExp_def, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq, hp, hvp]
  ring

private lemma sinc_abs (x : ℝ) : Real.sinc |x| = Real.sinc x := by
  rcases abs_choice x with h | h <;> simp [h]

/-- Along a ray `t • v` in the tangent space `⟪p, v⟫ = 0` (`v ≠ 0`), `t ↦ sphereExp p (t • v)`
parametrizes `TauCeti.greatCircle` at speed `‖v‖`. -/
theorem sphereExp_smul_eq_greatCircle {p : sphere (0 : E) 1} {v : E} (hv : v ≠ 0)
    (hpv : ⟪(p : E), v⟫ = 0) (t : ℝ) :
    sphereExp (p : E) (t • v) =
      (TauCeti.greatCircle p ⟨‖v‖⁻¹ • v, sphereProj_mem_sphere hv⟩
        (by rw [real_inner_smul_right, hpv, mul_zero]) (t * ‖v‖) : E) := by
  have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
  have hnorm : ‖t • v‖ = |t * ‖v‖| := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg v)]
  rw [sphereExp_def, TauCeti.coe_greatCircle_apply, hnorm, Real.cos_abs]
  rcases eq_or_ne t 0 with rfl | ht
  · simp
  · rw [sinc_abs, Real.sinc_of_ne_zero (mul_ne_zero ht hnv), smul_smul, smul_smul]
    congr 2
    field_simp [hnv]

/-- Explicit trigonometric curve formula `sphereExp p (t • v) = cos (t ‖v‖) • p + ...` for all
`t : ℝ`, handling both `v = 0` and `v ≠ 0`. -/
theorem sphereExp_smul_eq (p v : E) (t : ℝ) :
    sphereExp p (t • v) =
      Real.cos (t * ‖v‖) • p + (t * Real.sinc (t * ‖v‖)) • v := by
  have hnorm : ‖t • v‖ = |t * ‖v‖| := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (norm_nonneg v)]
  rw [sphereExp_def, hnorm, Real.cos_abs, sinc_abs, smul_smul, mul_comm (Real.sinc _)]

/-- First derivative along the spherical geodesic `t ↦ sphereExp p (t • v)` at every `t : ℝ`. -/
theorem hasDerivAt_sphereExp_smul (p v : E) (t : ℝ) :
    HasDerivAt (fun s ↦ sphereExp p (s • v))
      ((-Real.sin (t * ‖v‖) * ‖v‖) • p + Real.cos (t * ‖v‖) • v) t := by
  have heq : (fun s : ℝ ↦ sphereExp p (s • v)) = fun s ↦
      Real.cos (s * ‖v‖) • p + (s * Real.sinc (s * ‖v‖)) • v :=
    funext (sphereExp_smul_eq p v)
  rw [heq]
  by_cases hv : v = 0
  · subst hv
    simpa using (hasDerivAt_const t (p : E)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ by simp)
  · have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have hcoeff : ∀ s : ℝ, s * Real.sinc (s * ‖v‖) = Real.sin (s * ‖v‖) / ‖v‖ := fun s ↦ by
      by_cases hs : s = 0
      · simp [hs]
      · rw [Real.sinc_of_ne_zero (mul_ne_zero hs hnv)]
        field_simp [hnv]
    simp_rw [hcoeff]
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ‖v‖) ‖v‖ t := by
      simpa using (hasDerivAt_id t).mul_const ‖v‖
    have h1 : HasDerivAt (fun s : ℝ ↦ Real.cos (s * ‖v‖))
        (-Real.sin (t * ‖v‖) * ‖v‖) t := hlin.cos
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.sin (s * ‖v‖) / ‖v‖) (Real.cos (t * ‖v‖)) t := by
      have hs := hlin.sin.div_const ‖v‖
      rwa [mul_div_cancel_right₀ _ hnv] at hs
    exact (h1.smul_const p).add (h2.smul_const v)

/-- Initial velocity of the spherical geodesic `t ↦ sphereExp p (t • v)` at `t = 0` equals `v`. -/
theorem hasDerivAt_sphereExp_smul_zero (p v : E) :
    HasDerivAt (fun s : ℝ ↦ sphereExp p (s • v)) v (0 : ℝ) := by
  simpa using hasDerivAt_sphereExp_smul p v (0 : ℝ)

/-- Second derivative along `t ↦ sphereExp p (t • v)`, verifying the great-circle ODE
`γ''(t) + ‖v‖^2 γ(t) = 0`. -/
theorem hasDerivAt_sphereExp_smul_deriv (p v : E) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (-Real.sin (s * ‖v‖) * ‖v‖) • p + Real.cos (s * ‖v‖) • v)
      (-(‖v‖ ^ 2) • sphereExp p (t • v)) t := by
  by_cases hv : v = 0
  · subst hv
    simpa using hasDerivAt_const t (0 : E)
  · have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.2 hv
    have hlin : HasDerivAt (fun s : ℝ ↦ s * ‖v‖) ‖v‖ t := by
      simpa using (hasDerivAt_id t).mul_const ‖v‖
    have h1 : HasDerivAt (fun s : ℝ ↦ -Real.sin (s * ‖v‖) * ‖v‖)
        (-(‖v‖ ^ 2) * Real.cos (t * ‖v‖)) t := by
      have hs := hlin.sin.neg.mul_const ‖v‖
      convert hs using 1; ring
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.cos (s * ‖v‖))
        (-(‖v‖ ^ 2) * (t * Real.sinc (t * ‖v‖))) t := by
      have hc := hlin.cos
      convert hc using 1
      by_cases ht : t = 0
      · simp [ht]
      · rw [Real.sinc_of_ne_zero (mul_ne_zero ht hnv)]
        field_simp [hnv]
    have hadd := (h1.smul_const p).add (h2.smul_const v)
    convert hadd using 1
    rw [sphereExp_smul_eq, smul_add, smul_smul, smul_smul]

/-- Uniqueness of constant-speed great-circle geodesics: every twice-differentiable curve
`γ : ℝ → E` satisfying `γ 0 = p`, `γ' 0 = v`, and `γ''(t) + ‖v‖^2 γ(t) = 0` coincides with
`t ↦ sphereExp p (t • v)` everywhere, hence `γ 1 = sphereExp p v`. -/
theorem eq_sphereExp_smul_of_geodesicODE {p v : E} {γ γ' : ℝ → E}
    (hγ0 : γ 0 = p) (hγ'0 : γ' 0 = v)
    (h1 : ∀ t : ℝ, HasDerivAt γ (γ' t) t)
    (h2 : ∀ t : ℝ, HasDerivAt γ' (-(‖v‖ ^ 2) • γ t) t) (t : ℝ) :
    γ t = sphereExp p (t • v) := by
  let δ : ℝ → E := fun s ↦ γ s - sphereExp p (s • v)
  let δ' : ℝ → E := fun s ↦ γ' s -
    ((-Real.sin (s * ‖v‖) * ‖v‖) • p + Real.cos (s * ‖v‖) • v)
  have hd1 : ∀ s : ℝ, HasDerivAt δ (δ' s) s :=
    fun s ↦ (h1 s).sub (hasDerivAt_sphereExp_smul p v s)
  have hd2 : ∀ s : ℝ, HasDerivAt δ' (-(‖v‖ ^ 2) • δ s) s := fun s ↦ by
    have hsub := (h2 s).sub (hasDerivAt_sphereExp_smul_deriv p v s)
    convert hsub using 1
    simp only [δ, smul_sub]
  let energy : ℝ → ℝ := fun s ↦ ‖v‖ ^ 2 * ‖δ s‖ ^ 2 + ‖δ' s‖ ^ 2
  have he_der : ∀ s : ℝ, HasDerivAt energy 0 s := fun s ↦ by
    have hδsq : HasDerivAt (fun τ ↦ ‖δ τ‖ ^ 2) (2 * ⟪δ s, δ' s⟫) s := by
      have h := ((hd1 s).inner ℝ (hd1 s)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ ↦ (real_inner_self_eq_norm_sq (δ τ)).symm)
      convert h using 1
      rw [real_inner_comm (δ s) (δ' s)]; ring
    have hδ'sq : HasDerivAt (fun τ ↦ ‖δ' τ‖ ^ 2) (-(2 * ‖v‖ ^ 2 * ⟪δ s, δ' s⟫)) s := by
      have h := ((hd2 s).inner ℝ (hd2 s)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun τ ↦ (real_inner_self_eq_norm_sq (δ' τ)).symm)
      convert h using 1
      rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm (δ s) (δ' s)]
      ring
    have htot := (hδsq.const_mul (‖v‖ ^ 2)).add hδ'sq
    convert htot using 1; ring
  have he0 : energy 0 = 0 := by
    have hd0 : δ 0 = 0 := by simp [δ, hγ0]
    have hd'0 : δ' 0 = 0 := by simp [δ', hγ'0]
    simp [energy, hd0, hd'0]
  have het : energy t = 0 := by
    have hc := is_const_of_deriv_eq_zero (fun s ↦ (he_der s).differentiableAt)
      (fun s ↦ (he_der s).deriv) t 0
    linarith [he0]
  by_cases hv : v = 0
  · have hd'const : ∀ s : ℝ, HasDerivAt δ' 0 s := fun s ↦ by
      simpa [hv] using hd2 s
    have hd'0 : ∀ s : ℝ, δ' s = 0 := fun s ↦ by
      have hc := is_const_of_deriv_eq_zero (fun τ ↦ (hd'const τ).differentiableAt)
        (fun τ ↦ (hd'const τ).deriv) s 0
      simpa [δ', hv, hγ'0] using hc
    have hdconst : ∀ s : ℝ, HasDerivAt δ 0 s := fun s ↦ by
      simpa [hd'0 s] using hd1 s
    have hd0 : δ t = 0 := by
      have hc := is_const_of_deriv_eq_zero (fun τ ↦ (hdconst τ).differentiableAt)
        (fun τ ↦ (hdconst τ).deriv) t 0
      simpa [δ, hγ0] using hc
    exact sub_eq_zero.1 hd0
  · have hnv2 : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 hv)
    have hδ0 : ‖δ t‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖δ t‖, sq_nonneg ‖δ' t‖]
    exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hδ0))

end SphereExp

/-! ### 3. Section 2.1: Quaternions and Shoemake SLERP -/

section QuaternionCalculus

private lemma norm_sq_vecPart (q : ℍ[ℝ]) :
    Quaternion.normSq q = q.re ^ 2 + ‖q.vecPart‖ ^ 2 := by
  have h := Quaternion.normSq_mkVec q.re q.vecPart
  rwa [Quaternion.mkVec_re_vecPart] at h

private lemma norm_ofVec (v : EuclideanSpace ℝ (Fin 3)) :
    ‖Quaternion.ofVec v‖ = ‖v‖ := by
  have h1 : ‖Quaternion.ofVec v‖ ^ 2 = Quaternion.normSq (Quaternion.ofVec v) := by
    rw [Quaternion.normSq_eq_norm_mul_self, sq]
  rw [Quaternion.normSq_ofVec] at h1
  nlinarith [norm_nonneg (Quaternion.ofVec v), norm_nonneg v]

private lemma im_mkVec (a : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    (Quaternion.mkVec a u).im = Quaternion.ofVec u := by
  ext <;> simp [Quaternion.mkVec_def, Quaternion.ofVec_def]

/-- Scalar–vector formula for the quaternion inverse (matching Section 2.1):
`(mkVec a u)⁻¹ = (a^2 + ‖u‖^2)⁻¹ • mkVec a (-u)`. -/
theorem quatInv_eq_mkVec (a : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    (Quaternion.mkVec a u)⁻¹ = (a ^ 2 + ‖u‖ ^ 2)⁻¹ • Quaternion.mkVec a (-u) := by
  rw [Quaternion.inv_def, Quaternion.normSq_mkVec, Quaternion.star_mkVec]

/-- Scalar–vector formula for the inverse of a unit quaternion. -/
theorem quatInv_unit_eq_mkVec {a : ℝ} {u : EuclideanSpace ℝ (Fin 3)}
    (hu : Quaternion.normSq (Quaternion.mkVec a u) = 1) :
    (Quaternion.mkVec a u)⁻¹ = Quaternion.mkVec a (-u) := by
  rw [Quaternion.inv_def, hu, inv_one, one_smul, Quaternion.star_mkVec]

/-- Exponential map of a scalar–vector quaternion:
`exp (mkVec a u) = Real.exp a • mkVec (Real.cos ‖u‖) (Real.sinc ‖u‖ • u)`. -/
theorem exp_mkVec (a : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    NormedSpace.exp (Quaternion.mkVec a u) =
      Real.exp a • Quaternion.mkVec (Real.cos ‖u‖) (Real.sinc ‖u‖ • u) := by
  rw [Quaternion.exp_eq]
  simp only [Quaternion.re_mkVec, im_mkVec, norm_ofVec, ← Real.exp_eq_exp_ℝ]
  congr 1
  by_cases hu : u = 0
  · subst hu
    ext <;> simp [Quaternion.mkVec_def]
  · rw [Real.sinc_of_ne_zero (norm_ne_zero_iff.2 hu)]
    ext <;> simp [Quaternion.mkVec_def, Quaternion.ofVec_def]

/-- Explicit nonzero-vector exponential map formula from Section 2.1:
`exp (mkVec a u) = exp a • mkVec (cos ‖u‖) ((sin ‖u‖ / ‖u‖) • u)` for `u ≠ 0`. -/
theorem exp_mkVec_of_ne_zero (a : ℝ) {u : EuclideanSpace ℝ (Fin 3)} (hu : u ≠ 0) :
    NormedSpace.exp (Quaternion.mkVec a u) =
      Real.exp a • Quaternion.mkVec (Real.cos ‖u‖) ((Real.sin ‖u‖ / ‖u‖) • u) := by
  rw [exp_mkVec, Real.sinc_of_ne_zero (norm_ne_zero_iff.2 hu)]

/-- Principal quaternion logarithm:
`ln q = (ln √(normSq q), (arccos(q.re / √(normSq q)) / ‖q.vecPart‖) • q.vecPart)`.
Well-behaved on `ℍ[ℝ] \ (-∞, 0]`. -/
noncomputable def quatLog (q : ℍ[ℝ]) : ℍ[ℝ] :=
  let r := Real.sqrt (Quaternion.normSq q)
  let θ := Real.arccos (q.re / r)
  Quaternion.mkVec (Real.log r) ((θ / ‖q.vecPart‖) • q.vecPart)

/-- Definitional unfolding of `quatLog`. -/
theorem quatLog_def (q : ℍ[ℝ]) :
    quatLog q =
      Quaternion.mkVec (Real.log (Real.sqrt (Quaternion.normSq q)))
        ((Real.arccos (q.re / Real.sqrt (Quaternion.normSq q)) / ‖q.vecPart‖) • q.vecPart) := rfl

@[simp, grind =] theorem quatLog_one : quatLog 1 = 0 := by
  simp [quatLog_def]

/-- Component formula for `quatLog` on `mkVec a u` (matching Section 2.1). -/
theorem quatLog_mkVec (a : ℝ) (u : EuclideanSpace ℝ (Fin 3)) :
    quatLog (Quaternion.mkVec a u) =
      Quaternion.mkVec (Real.log (Real.sqrt (a ^ 2 + ‖u‖ ^ 2)))
        ((Real.arccos (a / Real.sqrt (a ^ 2 + ‖u‖ ^ 2)) / ‖u‖) • u) := by
  rw [quatLog_def, Quaternion.normSq_mkVec, Quaternion.re_mkVec, Quaternion.vecPart_mkVec]

private lemma re_div_sqrt_mem_Icc (q : ℍ[ℝ]) :
    q.re / Real.sqrt (Quaternion.normSq q) ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Set.mem_Icc]
  have hns : q.re ^ 2 ≤ Quaternion.normSq q := by
    rw [norm_sq_vecPart]; linarith [sq_nonneg ‖q.vecPart‖]
  have hrt : |q.re| ≤ Real.sqrt (Quaternion.normSq q) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hns
  rcases eq_or_lt_of_le (Real.sqrt_nonneg (Quaternion.normSq q)) with hr0 | hrpos
  · rw [← hr0, div_zero]; norm_num
  · rw [le_div_iff₀ hrpos, div_le_iff₀ hrpos]
    constructor <;> linarith [(abs_le.1 hrt).1, (abs_le.1 hrt).2]

/-- Principal branch inversion: `exp (quatLog q) = q` for every quaternion `q` outside the negative
real half-line `(-∞, 0]`. -/
theorem exp_quatLog {q : ℍ[ℝ]} (hq : q.vecPart ≠ 0 ∨ 0 < q.re) :
    NormedSpace.exp (quatLog q) = q := by
  set r := Real.sqrt (Quaternion.normSq q)
  set θ := Real.arccos (q.re / r)
  have hns_pos : 0 < Quaternion.normSq q := by
    rw [norm_sq_vecPart]
    rcases hq with hv | hre
    · linarith [sq_nonneg q.re, sq_pos_of_pos (norm_pos_iff.2 hv)]
    · linarith [sq_pos_of_pos hre, sq_nonneg ‖q.vecPart‖]
  have hr_pos : 0 < r := Real.sqrt_pos.2 hns_pos
  have hIcc := re_div_sqrt_mem_Icc q
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi _
  rw [quatLog_def, exp_mkVec, Real.exp_log hr_pos]
  by_cases hv : q.vecPart = 0
  · have hre : 0 < q.re := hq.resolve_left (not_not.2 hv)
    have hr_eq : r = q.re := by
      have hsq : Quaternion.normSq q = q.re ^ 2 := by rw [norm_sq_vecPart, hv]; simp
      rw [show r = Real.sqrt (Quaternion.normSq q) from rfl, hsq, Real.sqrt_sq hre.le]
    have hθzero : θ = 0 := by simp [θ, hr_eq, div_self hre.ne']
    rw [hv, smul_zero, norm_zero, Real.cos_zero, Real.sinc_zero, smul_zero, Quaternion.mkVec_smul,
      mul_one, smul_zero, hr_eq]
    calc
      Quaternion.mkVec q.re 0 = Quaternion.mkVec q.re q.vecPart := by rw [hv]
      _ = q := Quaternion.mkVec_re_vecPart q
  · have hnv_pos : 0 < ‖q.vecPart‖ := norm_pos_iff.2 hv
    have hcos_eq : Real.cos θ = q.re / r := Real.cos_arccos hIcc.1 hIcc.2
    have hsin_sq : Real.sin θ ^ 2 = (‖q.vecPart‖ / r) ^ 2 := by
      have hns : q.re ^ 2 + ‖q.vecPart‖ ^ 2 = r ^ 2 :=
        (norm_sq_vecPart q).symm.trans (Real.sq_sqrt hns_pos.le).symm
      rw [Real.sin_sq, hcos_eq]
      field_simp [hr_pos.ne']
      linarith
    have hsin_eq : Real.sin θ = ‖q.vecPart‖ / r := by
      nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi, div_nonneg hnv_pos.le hr_pos.le]
    have hθ_pos : 0 < θ := by
      by_contra hle
      have h0 : θ = 0 := le_antisymm (not_lt.1 hle) hθ0
      rw [h0, Real.sin_zero] at hsin_eq
      exact hnv_pos.ne' ((div_eq_zero_iff.1 hsin_eq.symm).resolve_right hr_pos.ne')
    have hnorm_vec : ‖(θ / ‖q.vecPart‖) • q.vecPart‖ = θ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hθ0 hnv_pos.le),
        div_mul_cancel₀ _ hnv_pos.ne']
    rw [hnorm_vec, Real.sinc_of_ne_zero hθ_pos.ne', hcos_eq, smul_smul,
      show (Real.sin θ / θ) * (θ / ‖q.vecPart‖) = r⁻¹ by
        rw [hsin_eq]; field_simp [hr_pos.ne', hnv_pos.ne', hθ_pos.ne'],
      Quaternion.mkVec_smul, mul_div_cancel₀ _ hr_pos.ne', smul_smul, mul_inv_cancel₀ hr_pos.ne',
      one_smul, Quaternion.mkVec_re_vecPart]

/-- On scalar–vector quaternions with `‖u‖ < π`, `quatLog (exp (mkVec a u)) = mkVec a u`. -/
theorem quatLog_exp_mkVec (a : ℝ) {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ < Real.pi) :
    quatLog (NormedSpace.exp (Quaternion.mkVec a u)) = Quaternion.mkVec a u := by
  have hea : 0 < Real.exp a := Real.exp_pos a
  rw [exp_mkVec, Quaternion.mkVec_smul, quatLog_mkVec]
  have hsq1 : (Real.exp a * Real.cos ‖u‖) ^ 2 + ‖Real.exp a • (Real.sinc ‖u‖ • u)‖ ^ 2 =
      Real.exp a ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg hea.le, norm_smul, Real.norm_eq_abs, mul_pow, mul_pow,
      mul_pow, sq_abs]
    by_cases hu0 : u = 0
    · simp [hu0]
    · have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu0
      rw [Real.sinc_of_ne_zero hnu, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 hnu)]
      have hcs := Real.cos_sq_add_sin_sq ‖u‖
      nlinarith
  have hrt : Real.sqrt ((Real.exp a * Real.cos ‖u‖) ^ 2 +
      ‖Real.exp a • (Real.sinc ‖u‖ • u)‖ ^ 2) = Real.exp a := by
    rw [hsq1, Real.sqrt_sq hea.le]
  rw [hrt, Real.log_exp, mul_div_cancel_left₀ _ hea.ne',
    Real.arccos_cos (norm_nonneg u) hu.le]
  by_cases hu0 : u = 0
  · simp [hu0]
  · have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.2 hu0
    have hsinc_pos : 0 < Real.sinc ‖u‖ :=
      Real.sinc_pos (by rwa [abs_of_nonneg (norm_nonneg u)])
    rw [norm_smul, Real.norm_of_nonneg hea.le, norm_smul,
      Real.norm_of_nonneg hsinc_pos.le, smul_smul, smul_smul,
      show (‖u‖ / (Real.exp a * (Real.sinc ‖u‖ * ‖u‖))) * Real.exp a * Real.sinc ‖u‖ = 1 by
        field_simp [hea.ne', hsinc_pos.ne', hnu], one_smul]

/-- Quaternion power map `q^t = exp (t • quatLog q)` (Section 2.1). -/
noncomputable def quatPow (q : ℍ[ℝ]) (t : ℝ) : ℍ[ℝ] :=
  NormedSpace.exp (t • quatLog q)

/-- Definitional unfolding of `quatPow`. -/
theorem quatPow_def (q : ℍ[ℝ]) (t : ℝ) :
    quatPow q t = NormedSpace.exp (t • quatLog q) := rfl

@[simp, grind =] theorem quatPow_zero (q : ℍ[ℝ]) : quatPow q 0 = 1 := by
  simp [quatPow_def]

/-- `q^1 = q` outside the cut locus `(-∞, 0]`. -/
theorem quatPow_one {q : ℍ[ℝ]} (hq : q.vecPart ≠ 0 ∨ 0 < q.re) : quatPow q 1 = q := by
  rw [quatPow_def, one_smul, exp_quatLog hq]

/-- Any real power of a unit quaternion remains a unit quaternion (`normSq = 1`). -/
theorem normSq_quatPow_of_normSq_eq_one {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) (t : ℝ) :
    Quaternion.normSq (quatPow q t) = 1 := by
  rw [quatPow_def, Quaternion.normSq_exp, Quaternion.re_smul, quatLog_def, hq, Real.sqrt_one,
    Real.log_one, Quaternion.re_mkVec, smul_zero, NormedSpace.exp_zero, one_pow]

/-- Explicit closed form for `quatPow` on unit quaternions `q` (`normSq q = 1`): when
`q.vecPart ≠ 0`, `q^t = mkVec (cos (t θ)) ((sin (t θ) / sin θ) • q.vecPart)` where
`θ = arccos q.re`. -/
theorem quatPow_unit_eq_mkVec {q : ℍ[ℝ]} (hq : Quaternion.normSq q = 1) (hv : q.vecPart ≠ 0)
    (t : ℝ) :
    quatPow q t =
      let θ := Real.arccos q.re
      Quaternion.mkVec (Real.cos (t * θ)) ((Real.sin (t * θ) / Real.sin θ) • q.vecPart) := by
  set θ := Real.arccos q.re
  have hnv_pos : 0 < ‖q.vecPart‖ := norm_pos_iff.2 hv
  have hre_sq : q.re ^ 2 + ‖q.vecPart‖ ^ 2 = 1 := by rw [← norm_sq_vecPart, hq]
  have hre_Icc : q.re ∈ Set.Icc (-1 : ℝ) 1 := by
    rw [Set.mem_Icc, ← abs_le, ← sq_le_one_iff_abs_le_one]; linarith [sq_nonneg ‖q.vecPart‖]
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg _
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi _
  have hsin_eq : Real.sin θ = ‖q.vecPart‖ := by
    have h1 : Real.sin θ ^ 2 = ‖q.vecPart‖ ^ 2 := by
      rw [Real.sin_sq, Real.cos_arccos hre_Icc.1 hre_Icc.2]; linarith
    nlinarith [Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθpi]
  have hθ_pos : 0 < θ := by
    by_contra hle
    have h0 : θ = 0 := le_antisymm (not_lt.1 hle) hθ0
    rw [h0, Real.sin_zero] at hsin_eq
    exact hnv_pos.ne' hsin_eq.symm
  have hnorm_v : ‖(t * (θ / ‖q.vecPart‖)) • q.vecPart‖ = |t| * θ := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_div, abs_of_nonneg hθ0, abs_norm,
      mul_assoc, div_mul_cancel₀ _ hnv_pos.ne']
  rw [quatPow_def, quatLog_def, hq, Real.sqrt_one, Real.log_one, div_one,
    Quaternion.mkVec_smul, mul_zero, smul_smul, exp_mkVec, Real.exp_zero, one_smul, hnorm_v]
  by_cases ht : t = 0
  · simp [ht]
  · dsimp only
    have htθ : |t| * θ = |t * θ| := by rw [abs_mul, abs_of_pos hθ_pos]
    rw [htθ, Real.cos_abs, sinc_abs, Real.sinc_of_ne_zero (mul_ne_zero ht hθ_pos.ne'),
      smul_smul, show Real.arccos q.re = θ from rfl, hsin_eq]
    congr 2
    field_simp [ht, hθ_pos.ne', hnv_pos.ne']

/-- Shoemake quaternion SLERP formula (Section 2.1): `SLERP(q₁, q₂, t) = q₁ * (q₁⁻¹ * q₂)^t`. -/
noncomputable def quatSlerp (q₁ q₂ : ℍ[ℝ]) (t : ℝ) : ℍ[ℝ] :=
  q₁ * quatPow (q₁⁻¹ * q₂) t

/-- Definitional unfolding of `quatSlerp`. -/
theorem quatSlerp_def (q₁ q₂ : ℍ[ℝ]) (t : ℝ) :
    quatSlerp q₁ q₂ t = q₁ * quatPow (q₁⁻¹ * q₂) t := rfl

@[simp, grind =] theorem quatSlerp_zero (q₁ q₂ : ℍ[ℝ]) : quatSlerp q₁ q₂ 0 = q₁ := by
  simp [quatSlerp_def]

/-- `quatSlerp q₁ q₂ 1 = q₂` when `q₁ ≠ 0` and `q₁⁻¹ * q₂` avoids the negative real half-line. -/
theorem quatSlerp_one {q₁ q₂ : ℍ[ℝ]} (hq₁ : q₁ ≠ 0)
    (hcut : (q₁⁻¹ * q₂).vecPart ≠ 0 ∨ 0 < (q₁⁻¹ * q₂).re) :
    quatSlerp q₁ q₂ 1 = q₂ := by
  rw [quatSlerp_def, quatPow_one hcut, ← mul_assoc, mul_inv_cancel₀ hq₁, one_mul]

/-- SLERP of two unit quaternions is a unit quaternion (`normSq = 1`). -/
theorem normSq_quatSlerp {q₁ q₂ : ℍ[ℝ]} (hq₁ : Quaternion.normSq q₁ = 1)
    (hq₂ : Quaternion.normSq q₂ = 1) (t : ℝ) :
    Quaternion.normSq (quatSlerp q₁ q₂ t) = 1 := by
  have hrel : Quaternion.normSq (q₁⁻¹ * q₂) = 1 := by
    rw [map_mul, Quaternion.normSq_inv, hq₁, hq₂, inv_one, one_mul]
  rw [quatSlerp_def, map_mul, hq₁, normSq_quatPow_of_normSq_eq_one hrel t, one_mul]

end QuaternionCalculus

/-! ### 4. Spherical linear interpolation (`sphereSlerp`) on `S^E` -/

section SphereSlerp

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Spherical linear interpolation on the unit sphere `Metric.sphere (0 : E) 1`, interpolating along
the shortest great-circle arc from `p` to `q` at parameter `t`. Returns `p` on degenerate collinear
pairs (`Real.sin θ = 0`, where `p = q` for non-antipodal unit vectors). -/
noncomputable def sphereSlerp (p q : E) (t : ℝ) : E :=
  let θ := InnerProductGeometry.angle p q
  if Real.sin θ = 0 then p
  else (Real.sin ((1 - t) * θ) / Real.sin θ) • p + (Real.sin (t * θ) / Real.sin θ) • q

/-- Definitional unfolding of `sphereSlerp`. -/
theorem sphereSlerp_def (p q : E) (t : ℝ) :
    sphereSlerp p q t =
      let θ := InnerProductGeometry.angle p q
      if Real.sin θ = 0 then p
      else (Real.sin ((1 - t) * θ) / Real.sin θ) • p + (Real.sin (t * θ) / Real.sin θ) • q :=
  rfl

/-- Explicit Shoemake formula when `Real.sin (angle p q) ≠ 0`. -/
theorem sphereSlerp_of_sin_ne_zero {p q : E}
    (hsin : Real.sin (InnerProductGeometry.angle p q) ≠ 0) (t : ℝ) :
    sphereSlerp p q t =
      (Real.sin ((1 - t) * InnerProductGeometry.angle p q) /
          Real.sin (InnerProductGeometry.angle p q)) • p +
        (Real.sin (t * InnerProductGeometry.angle p q) /
          Real.sin (InnerProductGeometry.angle p q)) • q := by
  simp [sphereSlerp_def, hsin]

@[simp, grind =] theorem sphereSlerp_self (p : E) (t : ℝ) : sphereSlerp p p t = p := by
  by_cases hp : p = 0
  · subst hp; simp [sphereSlerp_def]
  · simp [sphereSlerp_def, InnerProductGeometry.angle_self hp]

@[simp, grind =] theorem sphereSlerp_zero (p q : E) : sphereSlerp p q 0 = p := by
  rw [sphereSlerp_def]
  dsimp only
  split_ifs with h
  · rfl
  · simp [div_self h]

/-- Endpoint `t = 1` of `sphereSlerp` equals `q` for any non-antipodal unit vectors `p, q`
(`⟪p, q⟫ ≠ -1`). -/
theorem sphereSlerp_one {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : ⟪p, q⟫ ≠ -1) :
    sphereSlerp p q 1 = q := by
  set θ := InnerProductGeometry.angle p q
  have hcos : Real.cos θ = ⟪p, q⟫ := by simpa [θ, hp, hq] using InnerProductGeometry.cos_angle p q
  rw [sphereSlerp_def]
  dsimp only
  split_ifs with hsin
  · have hcos2 : Real.cos θ ^ 2 = 1 := by nlinarith [Real.cos_sq_add_sin_sq θ]
    rcases sq_eq_one_iff.1 hcos2 with h1 | hm1
    · have hinner1 : ⟪p, q⟫ = 1 := hcos.symm.trans h1
      have hdif : ‖p - q‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hp, hq, hinner1]; ring
      exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hdif))
    · exfalso; exact hpq (hcos.symm.trans hm1)
  · simp [div_self hsin]

/-- Every SLERP interpolant of unit vectors has unit norm. -/
theorem norm_sphereSlerp {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (t : ℝ) :
    ‖sphereSlerp p q t‖ = 1 := by
  set θ := InnerProductGeometry.angle p q
  rw [sphereSlerp_def]
  dsimp only
  split_ifs with hsin
  · exact hp
  · have hcos : Real.cos θ = ⟪p, q⟫ := by simpa [θ, hp, hq] using InnerProductGeometry.cos_angle p q
    have hqp : ⟪q, p⟫ = Real.cos θ := by rw [real_inner_comm, hcos]
    set α := Real.sin ((1 - t) * θ) / Real.sin θ
    set β := Real.sin (t * θ) / Real.sin θ
    have htrig : Real.sin ((1 - t) * θ) ^ 2 + Real.sin (t * θ) ^ 2 +
        2 * Real.sin ((1 - t) * θ) * Real.sin (t * θ) * Real.cos θ = Real.sin θ ^ 2 := by
      have hsub : (1 - t) * θ = θ - t * θ := by ring
      rw [hsub, Real.sin_sub]
      linear_combination (Real.sin θ ^ 2) * (Real.cos_sq_add_sin_sq (t * θ)) -
        (Real.sin (t * θ) ^ 2) * (Real.cos_sq_add_sin_sq θ)
    have hsq : ‖α • p + β • q‖ ^ 2 = 1 := by
      have hsinθ : Real.sin θ ≠ 0 := hsin
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hp, hq, hqp, ← hcos]
      dsimp only [α, β]
      field_simp [hsinθ]
      linarith [htrig]
    nlinarith [norm_nonneg (α • p + β • q)]

/-- SLERP keeps points on `Metric.sphere (0 : E) 1`. -/
theorem sphereSlerp_mem_sphere {p q : E} (hp : p ∈ sphere (0 : E) 1) (hq : q ∈ sphere (0 : E) 1)
    (t : ℝ) : sphereSlerp p q t ∈ sphere (0 : E) 1 :=
  mem_sphere_zero_iff_norm.2
    (norm_sphereSlerp (mem_sphere_zero_iff_norm.1 hp) (mem_sphere_zero_iff_norm.1 hq) t)

/-- Time-reversal symmetry: `sphereSlerp p q t = sphereSlerp q p (1 - t)` for non-antipodal unit
vectors (`⟪p, q⟫ ≠ -1`). -/
theorem sphereSlerp_symm {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : ⟪p, q⟫ ≠ -1) (t : ℝ) :
    sphereSlerp p q t = sphereSlerp q p (1 - t) := by
  set θ := InnerProductGeometry.angle p q
  have hcomm : InnerProductGeometry.angle q p = θ := InnerProductGeometry.angle_comm q p
  have hcos : Real.cos θ = ⟪p, q⟫ := by simpa [θ, hp, hq] using InnerProductGeometry.cos_angle p q
  rw [sphereSlerp_def, sphereSlerp_def, hcomm]
  dsimp only
  split_ifs with hsin
  · have hcos2 : Real.cos θ ^ 2 = 1 := by nlinarith [Real.cos_sq_add_sin_sq θ]
    rcases sq_eq_one_iff.1 hcos2 with h1 | hm1
    · have hinner1 : ⟪p, q⟫ = 1 := hcos.symm.trans h1
      have hdif : ‖p - q‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hp, hq, hinner1]; ring
      exact sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hdif))
    · exfalso; exact hpq (hcos.symm.trans hm1)
  · rw [add_comm, show 1 - (1 - t) = t by ring]

/-- `O(E)` equivariance of `sphereSlerp`: every linear isometric self-equivalence commutes with
spherical linear interpolation. -/
theorem sphereSlerp_linearIsometryEquiv (T : E ≃ₗᵢ[ℝ] E) (p q : E) (t : ℝ) :
    sphereSlerp (T p) (T q) t = T (sphereSlerp p q t) := by
  have hang : InnerProductGeometry.angle (T p) (T q) = InnerProductGeometry.angle p q :=
    T.toLinearIsometry.angle_map p q
  rw [sphereSlerp_def, sphereSlerp_def, hang]
  dsimp only
  split_ifs with hsin
  · rfl
  · simp [map_add, map_smul]

/-- Inner product of `sphereSlerp p q t` with `p` equals `cos (t θ)` when `⟪p, q⟫ ≠ -1`. -/
theorem inner_sphereSlerp_left {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : ⟪p, q⟫ ≠ -1)
    (t : ℝ) :
    ⟪sphereSlerp p q t, p⟫ = Real.cos (t * InnerProductGeometry.angle p q) := by
  set θ := InnerProductGeometry.angle p q
  have hcos : Real.cos θ = ⟪p, q⟫ := by simpa [θ, hp, hq] using InnerProductGeometry.cos_angle p q
  have hqp : ⟪q, p⟫ = Real.cos θ := by rw [real_inner_comm, hcos]
  rw [sphereSlerp_def]
  dsimp only
  split_ifs with hsin
  · have h0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg p q
    have hpi : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi p q
    have hcos2 : Real.cos θ ^ 2 = 1 := by nlinarith [Real.cos_sq_add_sin_sq θ]
    rcases sq_eq_one_iff.1 hcos2 with h1 | hm1
    · have hθ0 : θ = 0 := by rw [← Real.arccos_cos h0 hpi, h1, Real.arccos_one]
      simp [hθ0, hp]
    · exfalso; exact hpq (hcos.symm.trans hm1)
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      hp, one_pow, mul_one, hqp]
    have hsub : (1 - t) * θ = θ - t * θ := by ring
    have hsinθ : Real.sin θ ≠ 0 := hsin
    rw [hsub, Real.sin_sub]
    field_simp [hsinθ]
    ring

/-- Inner product of `sphereSlerp p q t` with `q` equals `cos ((1 - t) θ)` when `⟪p, q⟫ ≠ -1`. -/
theorem inner_sphereSlerp_right {p q : E} (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : ⟪p, q⟫ ≠ -1)
    (t : ℝ) :
    ⟪sphereSlerp p q t, q⟫ = Real.cos ((1 - t) * InnerProductGeometry.angle p q) := by
  rw [sphereSlerp_symm hp hq hpq t, inner_sphereSlerp_left hq hp (by rwa [real_inner_comm]) (1 - t),
    InnerProductGeometry.angle_comm]

/-- Equivalence between quaternion SLERP on pure imaginary unit vectors and spherical SLERP on
`Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1`: for non-antipodal unit vectors `p, q`,
`quatSlerp (ofVec p) (ofVec q) t = ofVec (sphereSlerp p q t)`. -/
theorem quatSlerp_ofVec_eq_ofVec_sphereSlerp {p q : EuclideanSpace ℝ (Fin 3)}
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (hpq : ⟪p, q⟫ ≠ -1) (t : ℝ) :
    quatSlerp (Quaternion.ofVec p) (Quaternion.ofVec q) t =
      Quaternion.ofVec (sphereSlerp p q t) := by
  have hp_sq : Quaternion.normSq (Quaternion.ofVec p) = 1 := by
    rw [Quaternion.normSq_ofVec, hp, one_pow]
  have hq_sq : Quaternion.normSq (Quaternion.ofVec q) = 1 := by
    rw [Quaternion.normSq_ofVec, hq, one_pow]
  have hinv_p : (Quaternion.ofVec p)⁻¹ = -Quaternion.ofVec p := by
    rw [Quaternion.inv_def, hp_sq, inv_one, one_smul, Quaternion.star_ofVec]
  have hrel : (Quaternion.ofVec p)⁻¹ * Quaternion.ofVec q =
      Quaternion.mkVec ⟪p, q⟫ (q.cross p) := by
    rw [hinv_p, neg_mul, Quaternion.ofVec_mul_ofVec]
    simp only [Quaternion.mkVec_def, EuclideanSpace.cross_def]
    ext <;> simp [cross_apply] <;> ring
  have hrel_sq : Quaternion.normSq (Quaternion.mkVec ⟪p, q⟫ (q.cross p)) = 1 := by
    rw [← hrel, map_mul, Quaternion.normSq_inv, hp_sq, hq_sq, inv_one, one_mul]
  set θ := InnerProductGeometry.angle p q
  have hcos : Real.cos θ = ⟪p, q⟫ := by simpa [θ, hp, hq] using InnerProductGeometry.cos_angle p q
  have h0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg p q
  have hpi : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi p q
  by_cases hsin : Real.sin θ = 0
  · have hcos2 : Real.cos θ ^ 2 = 1 := by nlinarith [Real.cos_sq_add_sin_sq θ]
    rcases sq_eq_one_iff.1 hcos2 with h1 | hm1
    · have hinner1 : ⟪p, q⟫ = 1 := hcos.symm.trans h1
      have hpq_eq : p = q := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 (by
        rw [norm_sub_sq_real, hp, hq, hinner1]; ring)))
      have hcross0 : q.cross p = 0 := by rw [hpq_eq, EuclideanSpace.cross_self]
      have hrel1 : (Quaternion.ofVec p)⁻¹ * Quaternion.ofVec q = 1 := by
        rw [hrel, hinner1, hcross0]; ext <;> simp [Quaternion.mkVec_def]
      rw [quatSlerp_def, hrel1, quatPow_def, quatLog_one, smul_zero, NormedSpace.exp_zero,
        mul_one, sphereSlerp_def]
      simp [θ, hsin]
    · exfalso; exact hpq (hcos.symm.trans hm1)
  · have hcross_ne : q.cross p ≠ 0 := by
      intro h0_c
      have hsq := EuclideanSpace.norm_sq_cross q p
      rw [h0_c, norm_zero, zero_pow two_ne_zero, hq, hp, real_inner_comm, ← hcos] at hsq
      have hsin2 : Real.sin θ ^ 2 = 0 := by linarith [Real.cos_sq_add_sin_sq θ]
      exact hsin (sq_eq_zero_iff.1 hsin2)
    have hvec_ne : (Quaternion.mkVec ⟪p, q⟫ (q.cross p)).vecPart ≠ 0 := by
      simpa [Quaternion.vecPart_mkVec] using hcross_ne
    have hpow := quatPow_unit_eq_mkVec hrel_sq hvec_ne t
    dsimp only at hpow
    rw [Quaternion.re_mkVec, Quaternion.vecPart_mkVec, ← hcos, Real.arccos_cos h0 hpi] at hpow
    rw [quatSlerp_def, hrel, ← hcos, hpow, Quaternion.ofVec_def, Quaternion.mkVec_mul_mkVec,
      sphereSlerp_of_sin_ne_zero hsin t]
    have hp_perp : ⟪p, (Real.sin (t * θ) / Real.sin θ) • (q.cross p)⟫ = 0 := by
      rw [real_inner_smul_right, EuclideanSpace.inner_cross_self, mul_zero]
    have hpcross : p.cross ((Real.sin (t * θ) / Real.sin θ) • (q.cross p)) =
        (Real.sin (t * θ) / Real.sin θ) • (q - Real.cos θ • p) := by
      rw [EuclideanSpace.cross_smul_right, EuclideanSpace.cross_cross_right,
        real_inner_self_eq_norm_sq, hp, one_pow, one_smul, ← hcos]
    rw [hp_perp, ← EuclideanSpace.cross_def, hpcross, zero_mul, zero_sub, neg_zero, zero_smul,
      zero_add, Quaternion.ofVec_def]
    congr 1
    change Real.cos (t * θ) • p + (Real.sin (t * θ) / Real.sin θ) • (q - Real.cos θ • p) =
      (Real.sin ((1 - t) * θ) / Real.sin θ) • p + (Real.sin (t * θ) / Real.sin θ) • q
    have hsinθ : Real.sin θ ≠ 0 := hsin
    have hsub : (1 - t) * θ = θ - t * θ := by ring
    rw [hsub, Real.sin_sub]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.sub_apply]
    field_simp [hsinθ]
    ring

/-- Geodesic consistency: when `‖p‖ = 1`, `⟪p, s⟫ = 0`, and `‖s‖ < π`, SLERP between `p` and
`sphereExp p s` traces the exact geodesic `sphereExp p (t • s)` for all `t : ℝ`. -/
theorem sphereSlerp_exp_eq {p s : E} (hp : ‖p‖ = 1) (hps : ⟪p, s⟫ = 0)
    (hs : ‖s‖ < Real.pi) (t : ℝ) :
    sphereSlerp p (sphereExp p s) t = sphereExp p (t • s) := by
  by_cases hs0 : s = 0
  · subst hs0; simp
  have hns : 0 < ‖s‖ := norm_pos_iff.2 hs0
  have hq : ‖sphereExp p s‖ = 1 := norm_sphereExp hp hps
  have hinner : ⟪p, sphereExp p s⟫ = Real.cos ‖s‖ := by
    rw [real_inner_comm, inner_sphereExp_self hp hps]
  have hθ : InnerProductGeometry.angle p (sphereExp p s) = ‖s‖ := by
    have hcos := InnerProductGeometry.cos_angle p (sphereExp p s)
    rw [hinner, hp, hq, mul_one, div_one] at hcos
    rw [← Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _)
        (InnerProductGeometry.angle_le_pi _ _), hcos, Real.arccos_cos hns.le hs.le]
  have hsin_pos : 0 < Real.sin ‖s‖ := Real.sin_pos_of_pos_of_lt_pi hns hs
  rw [sphereSlerp_of_sin_ne_zero (hθ ▸ hsin_pos.ne') t, hθ, sphereExp_of_ne_zero' p hs0,
    sphereExp_smul_eq p s t]
  have heq_sinc : t * Real.sinc (t * ‖s‖) = Real.sin (t * ‖s‖) / ‖s‖ := by
    by_cases ht : t = 0
    · simp [ht]
    · rw [Real.sinc_of_ne_zero (mul_ne_zero ht hns.ne')]
      field_simp [hns.ne']
  rw [heq_sinc, smul_add, smul_smul, smul_smul, ← add_assoc]
  congr 1
  · rw [← add_smul]
    congr 1
    have hsub : (1 - t) * ‖s‖ = ‖s‖ - t * ‖s‖ := by ring
    rw [hsub, Real.sin_sub]
    field_simp [hsin_pos.ne']
    ring
  · rw [smul_smul]
    congr 1
    field_simp [hsin_pos.ne', hns.ne']

/-- Along `t ∈ [0, 1]`, the intrinsic spherical distance `Metric.sphericalDist 1` along SLERP
scales linearly with `t` when `⟪p, q⟫ ≠ -1`. -/
theorem sphericalDist_sphereSlerp {p q : sphere (0 : E) 1}
    (hpq : ⟪(p : E), (q : E)⟫ ≠ -1) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    sphericalDist 1 p ⟨sphereSlerp (p : E) (q : E) t, sphereSlerp_mem_sphere p.2 q.2 t⟩ =
      t * sphericalDist 1 p q := by
  have hp : ‖(p : E)‖ = 1 := mem_sphere_zero_iff_norm.1 p.2
  have hq : ‖(q : E)‖ = 1 := mem_sphere_zero_iff_norm.1 q.2
  set θ := InnerProductGeometry.angle (p : E) (q : E)
  have h0 : 0 ≤ θ := InnerProductGeometry.angle_nonneg _ _
  have hpi : θ ≤ Real.pi := InnerProductGeometry.angle_le_pi _ _
  have hcos_s : Real.cos (InnerProductGeometry.angle (p : E) (sphereSlerp (p : E) (q : E) t)) =
      Real.cos (t * θ) := by
    rw [InnerProductGeometry.cos_angle, norm_eq_of_mem_sphere p, norm_sphereSlerp hp hq t, mul_one,
      div_one, real_inner_comm, inner_sphereSlerp_left hp hq hpq t]
  rw [sphericalDist_one, sphericalDist_one]
  change InnerProductGeometry.angle (p : E) (sphereSlerp (p : E) (q : E) t) = t * θ
  rw [← Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _)
      (InnerProductGeometry.angle_le_pi _ _), hcos_s,
    Real.arccos_cos (mul_nonneg ht.1 h0) (by nlinarith [ht.2, h0, hpi])]

/-- Step-size restriction necessity (Figure 1(a)): if `π < ‖s‖ < 2π` for a tangent vector
`⟪p, s⟫ = 0` at `‖p‖ = 1`, SLERP between `p` and `sphereExp p s` chooses the complementary short arc
and disagrees at `t = 1/2` with `sphereExp p ((1/2) • s)`. -/
theorem sphereSlerp_exp_midpoint_ne_of_pi_lt {p s : E} (hp : ‖p‖ = 1) (hps : ⟪p, s⟫ = 0)
    (hlo : Real.pi < ‖s‖) (hhi : ‖s‖ < 2 * Real.pi) :
    sphereSlerp p (sphereExp p s) (1 / 2) ≠ sphereExp p ((1 / 2 : ℝ) • s) := by
  have hq : ‖sphereExp p s‖ = 1 := norm_sphereExp hp hps
  have hinner : ⟪p, sphereExp p s⟫ = Real.cos ‖s‖ := by
    rw [real_inner_comm, inner_sphereExp_self hp hps]
  have hpq : ⟪p, sphereExp p s⟫ ≠ -1 := by
    rw [hinner]
    intro hcos
    have hcos_gt : Real.cos Real.pi < Real.cos ‖s‖ := by
      have hsym : Real.cos (2 * Real.pi - ‖s‖) = Real.cos ‖s‖ := Real.cos_two_pi_sub ‖s‖
      rw [← hsym]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (le_refl Real.pi) (by linarith)
    rw [Real.cos_pi] at hcos_gt
    linarith
  have hleft : 0 < ⟪sphereSlerp p (sphereExp p s) (1 / 2), p⟫ := by
    rw [inner_sphereSlerp_left hp hq hpq (1 / 2)]
    have hhalf_lt : (1 / 2 : ℝ) * InnerProductGeometry.angle p (sphereExp p s) < Real.pi / 2 := by
      have hcos_lt : -1 < Real.cos (InnerProductGeometry.angle p (sphereExp p s)) := by
        rw [InnerProductGeometry.cos_angle, hp, hq, mul_one, div_one]
        exact lt_of_le_of_ne
          (by simpa [hp, hq] using (abs_le.1 (abs_real_inner_le_norm p (sphereExp p s))).1)
          hpq.symm
      have hlt_pi : InnerProductGeometry.angle p (sphereExp p s) < Real.pi := by
        rw [← Real.arccos_cos (InnerProductGeometry.angle_nonneg _ _)
            (InnerProductGeometry.angle_le_pi _ _)]
        exact Real.arccos_lt_pi.2 hcos_lt
      linarith
    exact Real.cos_pos_of_mem_Ioo ⟨by
      linarith [mul_nonneg (show (0 : ℝ) ≤ 1 / 2 by norm_num)
        (InnerProductGeometry.angle_nonneg p (sphereExp p s))], hhalf_lt⟩
  have hright : ⟪sphereExp p ((1 / 2 : ℝ) • s), p⟫ < 0 := by
    have hperp : ⟪p, (1 / 2 : ℝ) • s⟫ = 0 := by rw [real_inner_smul_right, hps, mul_zero]
    rw [inner_sphereExp_self hp hperp, norm_smul, Real.norm_of_nonneg (by norm_num)]
    exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith [Real.pi_pos])
  intro heq
  rw [heq] at hleft
  linarith

/-- Concrete Figure 1(a) mis-interpolation witness on `S² ⊂ EuclideanSpace ℝ (Fin 3)` at
`p = (1, 0, 0)`, `s = (0, 3π/2, 0)`: `sphereSlerp p (sphereExp p s) (1/2)` disagrees with
`sphereExp p ((1/2) • s)`. -/
theorem sphereSlerp_exp_three_pi_div_two_ne :
    let p : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let s : EuclideanSpace ℝ (Fin 3) := (3 * Real.pi / 2) • WithLp.toLp 2 ![0, 1, 0]
    sphereSlerp p (sphereExp p s) (1 / 2) ≠ sphereExp p ((1 / 2 : ℝ) • s) := by
  intro p s
  have hnorm_sq (a b c : ℝ) : ‖(WithLp.toLp 2 ![a, b, c] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
      a ^ 2 + b ^ 2 + c ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply, Fin.sum_univ_three]
    simp
  have hp : ‖p‖ = 1 := by
    have hsq : ‖p‖ ^ 2 = 1 := by simpa [p] using hnorm_sq 1 0 0
    nlinarith [norm_nonneg p]
  have he1 : ‖(WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
    have hsq : ‖(WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
      simpa using hnorm_sq 0 1 0
    nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 1, 0] : EuclideanSpace ℝ (Fin 3))]
  have hps : ⟪p, s⟫ = 0 := by
    rw [real_inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three]
    simp [p]
  have hns : ‖s‖ = 3 * Real.pi / 2 := by
    rw [norm_smul, Real.norm_of_nonneg (by positivity), he1, mul_one]
  exact sphereSlerp_exp_midpoint_ne_of_pi_lt hp hps (by rw [hns]; linarith [Real.pi_pos])
    (by rw [hns]; linarith [Real.pi_pos])

end SphereSlerp

end Papers.arxiv_2410_10420
