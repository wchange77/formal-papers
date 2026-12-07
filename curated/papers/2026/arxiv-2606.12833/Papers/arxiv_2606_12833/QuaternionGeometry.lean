module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shingyu Leung, "A Quaternion--BCH Framework for the Local Accuracy of SIDER Interpolation",
arXiv:2606.12833 (2026-06-11), https://arxiv.org/abs/2606.12833. Original paper copyright (c) 2026
Shingyu Leung, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original author is implied. See README.md. -/

public import PaperLib.Analysis.Quaternion.AxialSphere
public import PaperLib.Geometry.Sphere.VoronoiComparison
public import Mathlib.Analysis.Normed.Algebra.QuaternionExponential
public import Mathlib.LinearAlgebra.CrossProduct
public import TauCeti.Analysis.Normed.Algebra.Logarithm.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import TauCeti.Analysis.Normed.Algebra.Logarithm.Naturality

/-!
# Quaternion Representation, SLERP, and the SIDER Construction

This module formalizes Section 2 of arXiv:2606.12833v1 (*A Quaternion--BCH Framework for the Local
Accuracy of SIDER Interpolation* by Shingyu Leung), establishing the quaternionic geometry of
$S^2 \subseteq \mathbb{H}_1$, the explicit unit-quaternion logarithm and its coincidence with the
Banach-algebra logarithm `NormedSpace.log` on the open unit ball around $1$, spherical linear
interpolation (SLERP), and the recursive SIDER-$k$ interpolation scheme.

## Main declarations

* `UnitQuaternion`, `UnitSphereTwo`: unit spheres in $\mathbb{H}$ and $\mathbb{R}^3$.
* `vecToPure`, `pureToVec`, `qComm`: isometric identification of $\mathbb{R}^3$ with pure
  imaginary quaternions and the commutator identity $[X, Y] = 2 X \times Y$.
* `sphereToQuat`, `sphereToUnitQuat`, `quatToSphere`: embedding of $S^2$ into the imaginary unit
  $2$-sphere `Quaternion.imaginaryUnitSphere` preserving spherical geodesic distance.
* `unitLog`, `unitLog_eq_log_of_norm_sub_one_lt_one`: explicit unit-quaternion logarithm, inverse
  identities with `NormedSpace.exp`, distance and conjugation properties, and agreement with
  `NormedSpace.log` on the open unit ball around $1$.
* `slerp`, `slerp_mem_imaginaryUnitSphere`, `slerp_two`, `reflect_slerp`, `slerp_half_reflect`:
  SLERP on unit quaternions, invariance of the imaginary unit sphere, and geodesic reflection
  identities.
* `sider2`, `sider`, `siderCurve`, `siderLogError`: SIDER-2, recursive SIDER-$k$, nodal
  interpolation identities, pure-quaternion closure, and left-trivialized logarithmic error.

## Source correspondence

Corresponds to Section 2 of `leu26_BCH_NoFormat.tex`
(arXiv:2606.12833v1):
* Pure imaginary quaternions, Lie bracket $[X, Y] = 2 X \times Y$, and $S^2 \hookrightarrow
  \mathbb{H}_1$: `vecToPure`, `pureToVec`, `qComm`, `qComm_vecToPure`, `sphereToQuat`,
  `quatToSphere`, `sphericalDist_sphereToUnitQuat`.
* Explicit unit-quaternion exponential/logarithm and local branch:
  `unitLog`, `unitLog_exp_of_re_eq_zero`, `exp_unitLog_of_norm_eq_one`, `norm_unitLog_eq_arccos`,
  `unitLog_eq_log_of_norm_sub_one_lt_one`, `re_log_eq_zero_of_norm_eq_one`.
* `\label{eq:q_slerp}`: `slerp`, `norm_slerp`, `slerp_zero`, `slerp_one`, `slerp_left_mul`,
  `slerp_mem_imaginaryUnitSphere`, `slerp_two`, `reflect_slerp`, `slerp_half_reflect`.
* `\label{eq:q_sider2}`: `sider2`, `norm_sider2`, `sider2_zero`, `sider2_one`, `sider2_two`,
  `sider2_mem_imaginaryUnitSphere`.
* `\label{eq:q_sider_rec}`: `sider`, `sider_two`, `sider_succ_of_ge_two`, `sider_left_mul`,
  `norm_sider`, `siderCurve`, `siderLogError`, `norm_siderLogError_eq_sphericalDist`.
-/

@[expose] public section

open scoped Quaternion RealInnerProductSpace Matrix Topology

namespace Papers.arxiv_2606_12833

/-! ### 1. Canonical Carriers and $\mathbb{R}^3$ Identification -/

/-- The Lie group $\mathbb{H}_1 = \{q \in \mathbb{H} \mid \|q\| = 1\}$ of unit quaternions. -/
abbrev UnitQuaternion : Type := Metric.sphere (0 : ℍ) 1

/-- The unit $2$-sphere $S^2 = \{p \in \mathbb{R}^3 \mid \|p\| = 1\}$. -/
abbrev UnitSphereTwo : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- The isometric $\mathbb{R}$-linear embedding $\mathbb{R}^3 \to \mathbb{H}$ sending
$u = (u_0, u_1, u_2)$ to the pure imaginary quaternion $\langle 0, u_0, u_1, u_2 \rangle$. -/
def vecToPure : EuclideanSpace ℝ (Fin 3) →ₗᵢ[ℝ] ℍ where
  toLinearMap :=
    { toFun := fun u ↦ ⟨0, u 0, u 1, u 2⟩
      map_add' := fun u v ↦ by ext <;> simp
      map_smul' := fun r u ↦ by ext <;> simp }
  norm_map' := fun u ↦ by
    rw [norm_eq_sqrt_real_inner, Quaternion.inner_self, Quaternion.normSq_def',
      norm_eq_sqrt_real_inner, PiLp.inner_apply, Fin.sum_univ_three]
    congr 1
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RCLike.inner_apply, conj_trivial]
    ring

/-- The real part of `vecToPure u` is zero. -/
@[simp, grind =]
theorem re_vecToPure (u : EuclideanSpace ℝ (Fin 3)) : (vecToPure u).re = 0 := rfl

/-- The $\mathbf{i}$-component of `vecToPure u` is `u 0`. -/
@[simp, grind =]
theorem imI_vecToPure (u : EuclideanSpace ℝ (Fin 3)) : (vecToPure u).imI = u 0 := rfl

/-- The $\mathbf{j}$-component of `vecToPure u` is `u 1`. -/
@[simp, grind =]
theorem imJ_vecToPure (u : EuclideanSpace ℝ (Fin 3)) : (vecToPure u).imJ = u 1 := rfl

/-- The $\mathbf{k}$-component of `vecToPure u` is `u 2`. -/
@[simp, grind =]
theorem imK_vecToPure (u : EuclideanSpace ℝ (Fin 3)) : (vecToPure u).imK = u 2 := rfl

/-- `vecToPure` preserves the Euclidean norm. -/
theorem norm_vecToPure (u : EuclideanSpace ℝ (Fin 3)) : ‖vecToPure u‖ = ‖u‖ :=
  vecToPure.norm_map u

/-- `vecToPure` preserves the real inner product. -/
theorem inner_vecToPure (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪vecToPure u, vecToPure v⟫ = ⟪u, v⟫ :=
  vecToPure.inner_map_map u v

/-- The $\mathbb{R}$-linear projection $\mathbb{H} \to \mathbb{R}^3$ extracting the vector
part $(q_{\mathbf{i}}, q_{\mathbf{j}}, q_{\mathbf{k}})$. -/
def pureToVec : ℍ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun q := !₂[q.imI, q.imJ, q.imK]
  map_add' p q := by
    ext i
    fin_cases i <;> simp
  map_smul' r q := by
    ext i
    fin_cases i <;> simp

/-- Component `0` of `pureToVec q` is `q.imI`. -/
@[simp, grind =]
theorem pureToVec_zero (q : ℍ) : pureToVec q 0 = q.imI := rfl

/-- Component `1` of `pureToVec q` is `q.imJ`. -/
@[simp, grind =]
theorem pureToVec_one (q : ℍ) : pureToVec q 1 = q.imJ := rfl

/-- Component `2` of `pureToVec q` is `q.imK`. -/
@[simp, grind =]
theorem pureToVec_two (q : ℍ) : pureToVec q 2 = q.imK := rfl

/-- `pureToVec` is a left inverse to `vecToPure`. -/
@[simp, grind =]
theorem pureToVec_vecToPure (u : EuclideanSpace ℝ (Fin 3)) : pureToVec (vecToPure u) = u := by
  ext i
  fin_cases i <;> rfl

/-- On pure imaginary quaternions, `vecToPure` is a left inverse to `pureToVec`. -/
theorem vecToPure_pureToVec_of_re_eq_zero {q : ℍ} (hq : q.re = 0) :
    vecToPure (pureToVec q) = q := by
  ext
  · exact hq.symm
  · rfl
  · rfl
  · rfl

/-- The norm of `pureToVec q` equals the norm of the imaginary part `q.im`. -/
@[simp]
theorem norm_pureToVec (q : ℍ) : ‖pureToVec q‖ = ‖q.im‖ := by
  have heq : pureToVec q = pureToVec q.im := by
    ext i
    fin_cases i <;> simp
  rw [heq, ← norm_vecToPure, vecToPure_pureToVec_of_re_eq_zero (by simp)]

/-- The quaternion commutator $[X, Y] = X Y - Y X$. -/
def qComm (X Y : ℍ) : ℍ := X * Y - Y * X

/-- Definitional unfolding of `qComm`. -/
theorem qComm_def (X Y : ℍ) : qComm X Y = X * Y - Y * X := rfl

/-- The real part of any quaternion commutator is zero. -/
@[simp, grind =]
theorem re_qComm_eq_zero (X Y : ℍ) : (qComm X Y).re = 0 := by
  simp only [qComm_def, Quaternion.re_sub, Quaternion.re_mul]
  ring

/-- Every quaternion commutes with itself: $[X, X] = 0$. -/
@[simp, grind =]
theorem qComm_self (X : ℍ) : qComm X X = 0 :=
  sub_self _

/-- Skew-symmetry of the quaternion commutator: $[X, Y] = -[Y, X]$. -/
theorem qComm_skew (X Y : ℍ) : qComm X Y = -qComm Y X :=
  (neg_sub _ _).symm

/-- On pure imaginary quaternions identified with $\mathbb{R}^3$, the commutator equals twice the
Euclidean cross product: $[\mathrm{vecToPure}(u), \mathrm{vecToPure}(v)] =
2\,\mathrm{vecToPure}(u \times v)$. -/
theorem qComm_vecToPure (u v : EuclideanSpace ℝ (Fin 3)) :
    qComm (vecToPure u) (vecToPure v) =
      (2 : ℝ) • vecToPure (WithLp.toLp 2 (u.ofLp ⨯₃ v.ofLp)) := by
  ext <;> simp [qComm_def, cross_apply] <;> ring

/-- Embed a point $p \in S^2$ into $\mathbb{H}$ as the pure unit quaternion $(0, p)$. -/
def sphereToQuat (p : UnitSphereTwo) : ℍ := vecToPure p.1

/-- Definitional unfolding of `sphereToQuat`. -/
theorem sphereToQuat_def (p : UnitSphereTwo) : sphereToQuat p = vecToPure p.1 := rfl

/-- The real part of `sphereToQuat p` is zero. -/
@[simp, grind =]
theorem re_sphereToQuat (p : UnitSphereTwo) : (sphereToQuat p).re = 0 := rfl

/-- Every embedded sphere point `sphereToQuat p` has unit norm. -/
@[simp, grind =]
theorem norm_sphereToQuat (p : UnitSphereTwo) : ‖sphereToQuat p‖ = 1 := by
  rw [sphereToQuat_def, norm_vecToPure]
  exact norm_eq_of_mem_sphere p

/-- Every embedded sphere point belongs to `Quaternion.imaginaryUnitSphere`. -/
theorem sphereToQuat_mem_imaginaryUnitSphere (p : UnitSphereTwo) :
    sphereToQuat p ∈ Quaternion.imaginaryUnitSphere :=
  ⟨re_sphereToQuat p, norm_sphereToQuat p⟩

/-- Embed $S^2$ into the unit-quaternion sphere `UnitQuaternion`. -/
def sphereToUnitQuat (p : UnitSphereTwo) : UnitQuaternion :=
  ⟨sphereToQuat p, by simp [norm_sphereToQuat]⟩

/-- The underlying quaternion of `sphereToUnitQuat p` is `sphereToQuat p`. -/
@[simp, grind =]
theorem coe_sphereToUnitQuat (p : UnitSphereTwo) : (sphereToUnitQuat p : ℍ) = sphereToQuat p :=
  rfl

/-- `sphereToUnitQuat` preserves the spherical geodesic distance. -/
theorem sphericalDist_sphereToUnitQuat (p₁ p₂ : UnitSphereTwo) :
    Metric.sphericalDist (sphereToUnitQuat p₁) (sphereToUnitQuat p₂) =
      Metric.sphericalDist p₁ p₂ := by
  rw [Metric.sphericalDist_def, Metric.sphericalDist_def, coe_sphereToUnitQuat,
    coe_sphereToUnitQuat, sphereToQuat_def, sphereToQuat_def, inner_vecToPure]

/-- Convert a pure unit quaternion $q \in \mathbb{S}$ to its corresponding point on $S^2$. -/
def quatToSphere (q : ℍ) (hq : q ∈ Quaternion.imaginaryUnitSphere) : UnitSphereTwo :=
  ⟨pureToVec q, by
    rw [Metric.mem_sphere, dist_zero_right, norm_pureToVec,
      Quaternion.im_eq_self_of_mem_imaginaryUnitSphere hq]
    exact hq.2⟩

/-- Round-trip identity: `quatToSphere` after `sphereToQuat` is the identity on $S^2$. -/
@[simp, grind =]
theorem quatToSphere_sphereToQuat (p : UnitSphereTwo) :
    quatToSphere (sphereToQuat p) (sphereToQuat_mem_imaginaryUnitSphere p) = p := by
  ext i
  exact congrFun (congrArg WithLp.ofLp (pureToVec_vecToPure p.1)) i

/-- Round-trip identity: `sphereToQuat` after `quatToSphere` is the identity on $\mathbb{S}$. -/
@[simp, grind =]
theorem sphereToQuat_quatToSphere {q : ℍ} (hq : q ∈ Quaternion.imaginaryUnitSphere) :
    sphereToQuat (quatToSphere q hq) = q :=
  vecToPure_pureToVec_of_re_eq_zero hq.1

/-! ### 2. Explicit Unit-Quaternion Logarithm and Bridge to `NormedSpace.log` -/

private lemma ne_zero_of_norm_eq_one {q : ℍ} (hq : ‖q‖ = 1) : q ≠ 0 := by
  intro h
  rw [h, norm_zero] at hq
  exact zero_ne_one hq

private lemma inv_mul_unit_ne_neg_one {q₁ q₂ : ℍ} (h₁ : ‖q₁‖ = 1) (h₂ : ‖q₂‖ = 1)
    (hne : q₂ ≠ -q₁) : ‖q₁⁻¹ * q₂‖ = 1 ∧ q₁⁻¹ * q₂ ≠ -1 := by
  have h10 : q₁ ≠ 0 := ne_zero_of_norm_eq_one h₁
  refine ⟨by rw [norm_mul, norm_inv, h₁, h₂, inv_one, mul_one], fun h ↦ hne ?_⟩
  calc q₂ = q₁ * (q₁⁻¹ * q₂) := by rw [mul_inv_cancel_left₀ h10]
    _ = q₁ * (-1) := by rw [h]
    _ = -q₁ := mul_neg_one _

private lemma exp_conj_quat {g : ℍ} (hg : g ≠ 0) (X : ℍ) :
    g * NormedSpace.exp X * g⁻¹ = NormedSpace.exp (g * X * g⁻¹) := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  let σ : ℍ ≃+* ℍ :=
    { toFun := fun x ↦ g * x * g⁻¹
      invFun := fun x ↦ g⁻¹ * x * g
      left_inv := fun x ↦ by
        simp [mul_assoc, inv_mul_cancel_left₀ hg, inv_mul_cancel₀ hg]
      right_inv := fun x ↦ by
        simp [mul_assoc, mul_inv_cancel_left₀ hg, mul_inv_cancel₀ hg]
      map_mul' := fun x y ↦ by
        simp [mul_assoc, inv_mul_cancel_left₀ hg]
      map_add' := fun x y ↦ by
        rw [mul_add, add_mul] }
  have hcont : Continuous σ := by
    change Continuous (fun x : ℍ ↦ g * x * g⁻¹)
    fun_prop
  exact NormedSpace.map_exp σ.toRingHom hcont X

private lemma norm_sq_eq_re_sq_add_norm_im_sq (q : ℍ) :
    ‖q‖ ^ 2 = q.re ^ 2 + ‖q.im‖ ^ 2 := by
  have h1 : ‖q‖ ^ 2 = Quaternion.normSq q := by rw [Quaternion.normSq_eq_norm_mul_self, sq]
  have h2 : ‖q.im‖ ^ 2 = Quaternion.normSq q.im := by rw [Quaternion.normSq_eq_norm_mul_self, sq]
  rw [h1, h2, Quaternion.normSq_def', Quaternion.normSq_def']
  simp only [Quaternion.re_im, Quaternion.imI_im, Quaternion.imJ_im, Quaternion.imK_im]
  ring

private lemma abs_re_le_one_of_norm_eq_one {q : ℍ} (hq : ‖q‖ = 1) :
    -1 ≤ q.re ∧ q.re ≤ 1 := by
  have h := norm_sq_eq_re_sq_add_norm_im_sq q
  rw [hq, one_pow] at h
  have hsq : q.re ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖q.im‖]
  exact abs_le.mp (by nlinarith [sq_abs q.re, abs_nonneg q.re])

private lemma norm_im_eq_sqrt_of_norm_eq_one {q : ℍ} (hq : ‖q‖ = 1) :
    ‖q.im‖ = Real.sqrt (1 - q.re ^ 2) := by
  have h := norm_sq_eq_re_sq_add_norm_im_sq q
  rw [hq, one_pow] at h
  have h1 : 1 - q.re ^ 2 = ‖q.im‖ ^ 2 := by linarith
  rw [h1, Real.sqrt_sq (norm_nonneg _)]

private lemma inv_eq_star_of_norm_eq_one {q : ℍ} (hq : ‖q‖ = 1) :
    q⁻¹ = star q := by
  rw [Quaternion.inv_def, Quaternion.normSq_eq_norm_mul_self, hq, mul_one, inv_one, one_smul]

private lemma re_inv_mul_eq_inner_of_norm_eq_one {p q : ℍ} (hp : ‖p‖ = 1) :
    (p⁻¹ * q).re = ⟪p, q⟫ := by
  rw [inv_eq_star_of_norm_eq_one hp, Quaternion.inner_def]
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  ring

private lemma eq_one_or_neg_one_of_norm_im_eq_zero {q : ℍ} (hq : ‖q‖ = 1) (him : ‖q.im‖ = 0) :
    q = 1 ∨ q = -1 := by
  have hqim : q.im = 0 := norm_eq_zero.mp him
  have hre : q = (q.re : ℍ) := by simpa [hqim] using (Quaternion.re_add_im q).symm
  have hsq : q.re ^ 2 = 1 := by
    have h := norm_sq_eq_re_sq_add_norm_im_sq q
    rw [hq, him] at h
    linarith
  rcases sq_eq_one_iff.mp hsq with h1 | hm1
  · left
    rw [hre, h1, Quaternion.coe_one]
  · right
    rw [hre, hm1, Quaternion.coe_neg, Quaternion.coe_one]

/-- The explicit principal logarithm on unit quaternions:
$\log q = \frac{\arccos(\mathrm{Re}\, q)}{\|\mathrm{Im}\, q\|} \mathrm{Im}\, q$ when
$\mathrm{Im}\, q \neq 0$, and $0$ otherwise. -/
noncomputable def unitLog (q : ℍ) : ℍ :=
  if ‖q.im‖ = 0 then 0 else (Real.arccos q.re / ‖q.im‖) • q.im

/-- Definitional unfolding of `unitLog`. -/
theorem unitLog_def (q : ℍ) :
    unitLog q = if ‖q.im‖ = 0 then 0 else (Real.arccos q.re / ‖q.im‖) • q.im := rfl

/-- The unit-quaternion logarithm is always purely imaginary. -/
@[simp, grind =]
theorem re_unitLog (q : ℍ) : (unitLog q).re = 0 := by
  rw [unitLog_def]
  split_ifs
  · simp
  · simp

/-- The unit-quaternion logarithm of $1$ is $0$. -/
@[simp, grind =]
theorem unitLog_one : unitLog 1 = 0 := by
  rw [unitLog_def]
  simp

/-- On pure imaginary quaternions with $\|X\| < \pi$, `unitLog` is a left inverse to
`NormedSpace.exp`. -/
theorem unitLog_exp_of_re_eq_zero {X : ℍ} (hX : X.re = 0) (hnorm : ‖X‖ < Real.pi) :
    unitLog (NormedSpace.exp X) = X := by
  rw [unitLog_def]
  have hexp : NormedSpace.exp X = ↑(Real.cos ‖X‖) + (Real.sin ‖X‖ / ‖X‖) • X :=
    Quaternion.exp_of_re_eq_zero X hX
  have hXim : X.im = X := by simpa [hX] using Quaternion.re_add_im X
  have hre : (NormedSpace.exp X).re = Real.cos ‖X‖ := by
    rw [hexp]
    simp [hX]
  have him : (NormedSpace.exp X).im = (Real.sin ‖X‖ / ‖X‖) • X := by
    rw [hexp]
    simp [hXim]
  by_cases h0 : ‖X‖ = 0
  · have hX0 : X = 0 := norm_eq_zero.mp h0
    subst hX0
    simp
  · have hpos : 0 < ‖X‖ := lt_of_le_of_ne (norm_nonneg X) (Ne.symm h0)
    have hsin_pos : 0 < Real.sin ‖X‖ := Real.sin_pos_of_pos_of_lt_pi hpos hnorm
    have hnorm_im : ‖(NormedSpace.exp X).im‖ = Real.sin ‖X‖ := by
      rw [him, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hsin_pos hpos),
        div_mul_cancel₀ _ h0]
    rw [ite_eq_right (by rw [hnorm_im]; exact ne_of_gt hsin_pos), hre, hnorm_im, him,
      Real.arccos_cos (norm_nonneg X) (le_of_lt hnorm), smul_smul]
    have hcoeff : ‖X‖ / Real.sin ‖X‖ * (Real.sin ‖X‖ / ‖X‖) = 1 := by
      field_simp [ne_of_gt hsin_pos, h0]
    rw [hcoeff, one_smul]

/-- For every non-antipodal unit quaternion $q \neq -1$, `NormedSpace.exp (unitLog q) = q`. -/
theorem exp_unitLog_of_norm_eq_one {q : ℍ} (hq : ‖q‖ = 1) (hne : q ≠ -1) :
    NormedSpace.exp (unitLog q) = q := by
  by_cases him : ‖q.im‖ = 0
  · rcases eq_one_or_neg_one_of_norm_im_eq_zero hq him with rfl | hneg
    · simp
    · exact absurd hneg hne
  · have him_pos : 0 < ‖q.im‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm him)
    have hre_bounds := abs_re_le_one_of_norm_eq_one hq
    have hlog : unitLog q = (Real.arccos q.re / ‖q.im‖) • q.im := by
      rw [unitLog_def, ite_eq_right him]
    have hnorm_log : ‖unitLog q‖ = Real.arccos q.re := by
      rw [hlog, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (div_nonneg (Real.arccos_nonneg _) (le_of_lt him_pos)),
        div_mul_cancel₀ _ him]
    have hsin : Real.sin (Real.arccos q.re) = ‖q.im‖ := by
      rw [Real.sin_arccos, norm_im_eq_sqrt_of_norm_eq_one hq]
    have hcos : Real.cos (Real.arccos q.re) = q.re :=
      Real.cos_arccos hre_bounds.1 hre_bounds.2
    have hre_lt_one : q.re < 1 := by
      by_contra hge
      push Not at hge
      have hre1 : q.re = 1 := le_antisymm hre_bounds.2 hge
      have him0 : ‖q.im‖ = 0 := by
        rw [norm_im_eq_sqrt_of_norm_eq_one hq, hre1]
        norm_num
      exact him him0
    have harccos_pos : 0 < Real.arccos q.re := Real.arccos_pos.mpr hre_lt_one
    rw [Quaternion.exp_of_re_eq_zero _ (re_unitLog q), hnorm_log, hcos, hsin, hlog, smul_smul]
    have hcoeff : ‖q.im‖ / Real.arccos q.re * (Real.arccos q.re / ‖q.im‖) = 1 := by
      field_simp [ne_of_gt harccos_pos, him]
    rw [hcoeff, one_smul, Quaternion.re_add_im]

/-- For every non-antipodal unit quaternion $q \neq -1$, $\| \mathrm{unitLog}(q) \| =
\arccos(\mathrm{Re}\, q)$. -/
theorem norm_unitLog_eq_arccos {q : ℍ} (hq : ‖q‖ = 1) (hne : q ≠ -1) :
    ‖unitLog q‖ = Real.arccos q.re := by
  by_cases him : ‖q.im‖ = 0
  · rcases eq_one_or_neg_one_of_norm_im_eq_zero hq him with rfl | hneg
    · simp
    · exact absurd hneg hne
  · have him_pos : 0 < ‖q.im‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm him)
    rw [unitLog_def, ite_eq_right him, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (Real.arccos_nonneg _) (le_of_lt him_pos)),
      div_mul_cancel₀ _ him]

/-- For non-antipodal unit quaternions $p, q$, $\|\mathrm{unitLog}(p^{-1} q)\|$ equals the
spherical geodesic distance between $p$ and $q$ on $\mathbb{H}_1$. -/
theorem norm_unitLog_inv_mul_eq_sphericalDist {p q : UnitQuaternion} (hne : (q : ℍ) ≠ -(p : ℍ)) :
    ‖unitLog ((p : ℍ)⁻¹ * (q : ℍ))‖ = Metric.sphericalDist p q := by
  have hp : ‖(p : ℍ)‖ = 1 := norm_eq_of_mem_sphere p
  have hq : ‖(q : ℍ)‖ = 1 := norm_eq_of_mem_sphere q
  obtain ⟨hpq, hne'⟩ := inv_mul_unit_ne_neg_one hp hq hne
  rw [norm_unitLog_eq_arccos hpq hne', re_inv_mul_eq_inner_of_norm_eq_one hp,
    Metric.sphericalDist_def]

/-- For non-antipodal points $p, q \in S^2$, $\|\mathrm{unitLog}(q(p)^{-1} q(q))\|$ equals the
spherical geodesic distance $d_{S^2}(p, q)$. -/
theorem norm_unitLog_sphere_eq_sphericalDist {p q : UnitSphereTwo}
    (hne : sphereToQuat q ≠ -sphereToQuat p) :
    ‖unitLog ((sphereToQuat p)⁻¹ * sphereToQuat q)‖ = Metric.sphericalDist p q := by
  rw [← sphericalDist_sphereToUnitQuat p q]
  exact norm_unitLog_inv_mul_eq_sphericalDist (p := sphereToUnitQuat p) (q := sphereToUnitQuat q)
    hne

/-- For any unit quaternion $q$, `unitLog (q⁻¹) = -unitLog q`. -/
theorem unitLog_inv {q : ℍ} (hq : ‖q‖ = 1) : unitLog q⁻¹ = -unitLog q := by
  rw [inv_eq_star_of_norm_eq_one hq, unitLog_def, unitLog_def]
  have hre : (star q).re = q.re := by simp
  have him : (star q).im = -q.im := by
    ext <;> simp
  rw [hre, him, norm_neg]
  split_ifs
  · simp
  · rw [smul_neg]

private lemma norm_unitLog_lt_pi {q : ℍ} (hq : ‖q‖ = 1) (hne : q ≠ -1) :
    ‖unitLog q‖ < Real.pi := by
  rw [norm_unitLog_eq_arccos hq hne, Real.arccos_lt_pi]
  have hre_bounds := abs_re_le_one_of_norm_eq_one hq
  refine lt_of_le_of_ne hre_bounds.1 ?_
  intro hneg1
  have him0 : ‖q.im‖ = 0 := by
    rw [norm_im_eq_sqrt_of_norm_eq_one hq, ← hneg1]
    norm_num
  rcases eq_one_or_neg_one_of_norm_im_eq_zero hq him0 with rfl | hneg
  · norm_num at hneg1
  · exact hne hneg

/-- Unit-quaternion conjugation commutes with `unitLog` on non-antipodal unit quaternions. -/
theorem unitLog_conj {g q : ℍ} (hg : ‖g‖ = 1) (hq : ‖q‖ = 1) (hne : q ≠ -1) :
    unitLog (g * q * g⁻¹) = g * unitLog q * g⁻¹ := by
  have hg0 : g ≠ 0 := ne_zero_of_norm_eq_one hg
  have hXre : (unitLog q).re = 0 := re_unitLog q
  have hconj_re : (g * unitLog q * g⁻¹).re = 0 := by
    have hcomm : (g * unitLog q * g⁻¹).re = (g⁻¹ * (g * unitLog q)).re := by
      simp only [Quaternion.re_mul]
      ring
    rw [hcomm, inv_mul_cancel_left₀ hg0, hXre]
  have hconj_norm : ‖g * unitLog q * g⁻¹‖ < Real.pi := by
    rw [norm_mul, norm_mul, norm_inv, hg, inv_one, one_mul, mul_one]
    exact norm_unitLog_lt_pi hq hne
  have hexp_conj : NormedSpace.exp (g * unitLog q * g⁻¹) = g * q * g⁻¹ := by
    rw [← exp_conj_quat hg0 (unitLog q), exp_unitLog_of_norm_eq_one hq hne]
  rw [← hexp_conj]
  exact unitLog_exp_of_re_eq_zero hconj_re hconj_norm

/-- Chord-length identity on $\mathbb{H}_1$: for pure imaginary $X \in \mathbb{H}$,
$\|\exp X - 1\| = 2 |\sin(\|X\| / 2)|$. -/
theorem norm_exp_sub_one_eq {X : ℍ} (hX : X.re = 0) :
    ‖NormedSpace.exp X - 1‖ = 2 * |Real.sin (‖X‖ / 2)| := by
  have hexp : NormedSpace.exp X = ↑(Real.cos ‖X‖) + (Real.sin ‖X‖ / ‖X‖) • X :=
    Quaternion.exp_of_re_eq_zero X hX
  have hXim : X.im = X := by simpa [hX] using Quaternion.re_add_im X
  have hre : (NormedSpace.exp X - 1).re = Real.cos ‖X‖ - 1 := by
    rw [hexp]; simp [hX]
  have him : (NormedSpace.exp X - 1).im = (Real.sin ‖X‖ / ‖X‖) • X := by
    rw [hexp]; simp [hXim]
  have him_sq : ‖(NormedSpace.exp X - 1).im‖ ^ 2 = Real.sin ‖X‖ ^ 2 := by
    rw [him, norm_smul, Real.norm_eq_abs]
    by_cases h0 : ‖X‖ = 0
    · simp [h0]
    · rw [mul_pow, sq_abs, div_pow, div_mul_cancel₀ _ (pow_ne_zero 2 h0)]
  have hsq : ‖NormedSpace.exp X - 1‖ ^ 2 = (2 * |Real.sin (‖X‖ / 2)|) ^ 2 := by
    rw [norm_sq_eq_re_sq_add_norm_im_sq, hre, him_sq, mul_pow, sq_abs]
    have hcos : Real.cos ‖X‖ = 1 - 2 * Real.sin (‖X‖ / 2) ^ 2 := by
      have := Real.cos_two_mul' (‖X‖ / 2)
      have hcs := Real.cos_sq_add_sin_sq (‖X‖ / 2)
      rw [show 2 * (‖X‖ / 2) = ‖X‖ by ring] at this
      linarith
    have hcs2 := Real.cos_sq_add_sin_sq ‖X‖
    nlinarith
  have hlhs : 0 ≤ ‖NormedSpace.exp X - 1‖ := norm_nonneg _
  have hrhs : 0 ≤ 2 * |Real.sin (‖X‖ / 2)| := by positivity
  nlinarith [sq_nonneg (‖NormedSpace.exp X - 1‖ - 2 * |Real.sin (‖X‖ / 2)|)]

/-- For pure imaginary $X \in \mathbb{H}$, $\|\exp X - 1\| \le \|X\|$. -/
theorem norm_exp_sub_one_le {X : ℍ} (hX : X.re = 0) :
    ‖NormedSpace.exp X - 1‖ ≤ ‖X‖ := by
  rw [norm_exp_sub_one_eq hX]
  have hsin : |Real.sin (‖X‖ / 2)| ≤ |‖X‖ / 2| := Real.abs_sin_le_abs
  rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ ‖X‖ / 2)] at hsin
  linarith

private lemma normedSpace_log_eq_complex_log_on_ball {z : ℂ} (hz : z ∈ Metric.ball (1 : ℂ) 1) :
    NormedSpace.log z = Complex.log z := by
  have hU_conn : IsPreconnected (Metric.ball (1 : ℂ) 1) :=
    (convex_ball (1 : ℂ) 1).isPreconnected
  have h1 : (1 : ℂ) ∈ Metric.ball (1 : ℂ) 1 := Metric.mem_ball_self zero_lt_one
  have hana_lhs : AnalyticOnNhd ℂ (NormedSpace.log : ℂ → ℂ) (Metric.ball (1 : ℂ) 1) := by
    intro w hw
    have hw' : w ∈ Metric.eball (1 : ℂ) 1 := by
      simpa [Metric.mem_eball, Metric.mem_ball, edist_dist, ENNReal.ofReal_lt_one] using hw
    exact (NormedSpace.log_hasFPowerSeriesOnBall ℂ ℂ).analyticAt_of_mem hw'
  have hslit : ∀ w ∈ Metric.ball (1 : ℂ) 1, w ∈ Complex.slitPlane := by
    intro w hw
    rw [Metric.mem_ball, dist_eq_norm] at hw
    left
    have hre : |w.re - 1| ≤ ‖w - 1‖ := by
      simpa [Complex.sub_re, Complex.one_re] using Complex.abs_re_le_norm (w - 1)
    have hlt : |w.re - 1| < 1 := lt_of_le_of_lt hre hw
    linarith [(abs_lt.mp hlt).1]
  have hana_rhs : AnalyticOnNhd ℂ Complex.log (Metric.ball (1 : ℂ) 1) :=
    fun w hw ↦ analyticAt_clog (hslit w hw)
  have hev : (NormedSpace.log : ℂ → ℂ) =ᶠ[𝓝 (1 : ℂ)] Complex.log := by
    have hps_lhs := (NormedSpace.log_hasFPowerSeriesOnBall ℂ ℂ).hasFPowerSeriesAt
    have hps_rhs := hasFPowerSeriesAt_clog_one
    have heq_series : NormedSpace.logSeries ℂ ℂ =
        FormalMultilinearSeries.ofScalars ℂ (fun n ↦ -(-1 : ℂ) ^ n / n) := by
      rw [NormedSpace.logSeries_eq_ofScalars]
      congr 1
      funext n
      rw [pow_succ]
      ring
    rw [heq_series] at hps_lhs
    have hsub := hps_lhs.sub hps_rhs
    rw [sub_self] at hsub
    filter_upwards [hsub.eventually_eq_zero] with w hw
    exact sub_eq_zero.mp hw
  exact hana_lhs.eqOn_of_preconnected_of_eventuallyEq hana_rhs hU_conn h1 hev hz

/-- **Critical bridge**: on the open unit ball around $1$, the explicit unit-quaternion logarithm
`unitLog` coincides with the Banach-algebra power-series logarithm `NormedSpace.log`. -/
theorem unitLog_eq_log_of_norm_sub_one_lt_one {q : ℍ} (hq : ‖q‖ = 1) (hball : ‖q - 1‖ < 1) :
    unitLog q = NormedSpace.log q := by
  by_cases hq1 : q = 1
  · subst hq1
    simp
  · have hne : q ≠ -1 := by
      intro hneg
      rw [hneg] at hball
      have h2 : ‖(-1 : ℍ) - 1‖ = 2 := by
        have heq : (-1 : ℍ) - 1 = ((-2 : ℝ) : ℍ) := by
          norm_cast
        rw [heq, Quaternion.norm_coe]
        norm_num
      linarith
    set X := unitLog q
    set θ := ‖X‖
    have hXre : X.re = 0 := re_unitLog q
    have hexpX : NormedSpace.exp X = q := exp_unitLog_of_norm_eq_one hq hne
    have hθ_ne : θ ≠ 0 := by
      intro h0
      have hX0 : X = 0 := norm_eq_zero.mp h0
      apply hq1
      rw [← hexpX, hX0, NormedSpace.exp_zero]
    have hθ_pos : 0 < θ := lt_of_le_of_ne (norm_nonneg X) (Ne.symm hθ_ne)
    have hθ_lt_pi : θ < Real.pi := norm_unitLog_lt_pi hq hne
    set I : ℍ := θ⁻¹ • X
    have hI : I ∈ Quaternion.imaginaryUnitSphere := by
      refine ⟨by simp [I, hXre], ?_⟩
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hθ_pos), inv_mul_cancel₀ hθ_ne]
    let φ : ℂ →⋆ₐ[ℝ] ℍ := Quaternion.sliceStarAlgHom hI
    have hφ_cont : Continuous φ := Quaternion.continuous_sliceEmbed I
    set z : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
    have hφ_iθ : φ ((θ : ℂ) * Complex.I) = X := by
      simp only [φ, Quaternion.sliceStarAlgHom_apply, Quaternion.sliceEmbed_def, Complex.mul_re,
        Complex.ofReal_re, Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one,
        sub_zero, Quaternion.coe_zero, zero_add, Complex.mul_im, add_zero, I, smul_smul,
        mul_inv_cancel₀ hθ_ne, one_smul]
    have hφ_z : φ z = q := by
      let +nondep : NormedAlgebra ℚ ℂ := .restrictScalars ℚ ℝ ℂ
      let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
      have hmap : φ (NormedSpace.exp ((θ : ℂ) * Complex.I)) =
          NormedSpace.exp (φ ((θ : ℂ) * Complex.I)) :=
        NormedSpace.map_exp φ.toRingHom hφ_cont ((θ : ℂ) * Complex.I)
      have hz_eq : z = NormedSpace.exp ((θ : ℂ) * Complex.I) := by
        simpa [z] using congrFun Complex.exp_eq_exp_ℂ ((θ : ℂ) * Complex.I)
      rw [hz_eq, hmap, hφ_iθ, hexpX]
    have hz_ball : z ∈ Metric.ball (1 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_eq_norm, ← Quaternion.norm_sliceEmbed hI (z - 1),
        Quaternion.sliceEmbed_sub, Quaternion.sliceEmbed_one]
      simpa [φ] using (show ‖φ z - 1‖ < 1 by rw [hφ_z]; exact hball)
    have hlog_z : NormedSpace.log z = (θ : ℂ) * Complex.I := by
      rw [normedSpace_log_eq_complex_log_on_ball hz_ball]
      have him_eq : ((θ : ℂ) * Complex.I).im = θ := by simp
      exact Complex.log_exp (by rw [him_eq]; linarith) (by rw [him_eq]; exact le_of_lt hθ_lt_pi)
    have hnat : φ (NormedSpace.log z) = NormedSpace.log (φ z) :=
      NormedSpace.map_log_of_mem_ball φ.toRingHom hφ_cont hz_ball
    rw [hlog_z, hφ_iθ, hφ_z] at hnat
    exact hnat

/-- On the open unit ball around $1$, the Banach-algebra logarithm of a unit quaternion is purely
imaginary. -/
theorem re_log_eq_zero_of_norm_eq_one {q : ℍ} (hq : ‖q‖ = 1) (hball : ‖q - 1‖ < 1) :
    (NormedSpace.log q).re = 0 := by
  rw [← unitLog_eq_log_of_norm_sub_one_lt_one hq hball]
  exact re_unitLog q

/-! ### 3. Spherical Linear Interpolation (SLERP) -/

/-- Spherical linear interpolation on unit quaternions:
$\mathrm{SLERP}(q_1, q_2, \lambda) = q_1 \exp(\lambda \, \mathrm{unitLog}(q_1^{-1} q_2))$. -/
noncomputable def slerp (q₁ q₂ : ℍ) (lam : ℝ) : ℍ :=
  q₁ * NormedSpace.exp (lam • unitLog (q₁⁻¹ * q₂))

/-- Definitional unfolding of `slerp`. -/
theorem slerp_def (q₁ q₂ : ℍ) (lam : ℝ) :
    slerp q₁ q₂ lam = q₁ * NormedSpace.exp (lam • unitLog (q₁⁻¹ * q₂)) := rfl

/-- SLERP preserves the norm of the first argument; in particular, it preserves unit norm. -/
@[simp]
theorem norm_slerp (q₁ q₂ : ℍ) (lam : ℝ) : ‖slerp q₁ q₂ lam‖ = ‖q₁‖ := by
  rw [slerp_def, norm_mul, Quaternion.norm_exp]
  simp

/-- SLERP at parameter `0` returns the first endpoint `q₁`. -/
@[simp, grind =]
theorem slerp_zero (q₁ q₂ : ℍ) : slerp q₁ q₂ 0 = q₁ := by
  simp [slerp_def]

/-- SLERP at parameter `1` returns the second endpoint `q₂` for non-antipodal unit quaternions. -/
theorem slerp_one {q₁ q₂ : ℍ} (h₁ : ‖q₁‖ = 1) (h₂ : ‖q₂‖ = 1) (hne : q₂ ≠ -q₁) :
    slerp q₁ q₂ 1 = q₂ := by
  have h10 : q₁ ≠ 0 := ne_zero_of_norm_eq_one h₁
  obtain ⟨h12, hne'⟩ := inv_mul_unit_ne_neg_one h₁ h₂ hne
  rw [slerp_def, one_smul, exp_unitLog_of_norm_eq_one h12 hne', mul_inv_cancel_left₀ h10]

/-- SLERP from a unit quaternion to itself is constant. -/
@[simp, grind =]
theorem slerp_self {q : ℍ} (hq : ‖q‖ = 1) (lam : ℝ) : slerp q q lam = q := by
  have hq0 : q ≠ 0 := ne_zero_of_norm_eq_one hq
  rw [slerp_def, inv_mul_cancel₀ hq0, unitLog_one, smul_zero, NormedSpace.exp_zero, mul_one]

/-- SLERP is left-equivariant under unit-quaternion multiplication. -/
theorem slerp_left_mul {g : ℍ} (hg : ‖g‖ = 1) (q₁ q₂ : ℍ) (lam : ℝ) :
    slerp (g * q₁) (g * q₂) lam = g * slerp q₁ q₂ lam := by
  have hg0 : g ≠ 0 := ne_zero_of_norm_eq_one hg
  rw [slerp_def, slerp_def, mul_inv_rev, mul_assoc, mul_assoc, inv_mul_cancel_left₀ hg0]

/-- For non-antipodal pure unit quaternions $q_1, q_2 \in \mathbb{S}$, SLERP stays purely
imaginary for all $\lambda \in \mathbb{R}$. -/
theorem re_slerp_eq_zero {q₁ q₂ : ℍ} (h₁ : q₁ ∈ Quaternion.imaginaryUnitSphere)
    (h₂ : q₂ ∈ Quaternion.imaginaryUnitSphere) (_hne : q₂ ≠ -q₁) (lam : ℝ) :
    (slerp q₁ q₂ lam).re = 0 := by
  have h10 : q₁ ≠ 0 := Quaternion.ne_zero_of_mem_imaginaryUnitSphere h₁
  set r := q₁⁻¹ * q₂
  have hXre : (lam • unitLog r).re = 0 := by simp
  rw [slerp_def, Quaternion.exp_of_re_eq_zero _ hXre, mul_add, Quaternion.re_add,
    ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul, Quaternion.re_smul, h₁.1, smul_zero,
    zero_add]
  have hre_q1X : (q₁ * unitLog r).re = 0 := by
    rw [unitLog_def]
    split_ifs
    · simp
    · rw [mul_smul_comm, Quaternion.re_smul]
      have hr_im : r.im = r - (r.re : ℍ) := (Quaternion.sub_re_self r).symm
      have hre_im : (q₁ * r.im).re = 0 := by
        rw [hr_im, mul_sub, Quaternion.re_sub, show q₁ * r = q₂ from mul_inv_cancel_left₀ h10 q₂,
          h₂.1, ← Quaternion.coe_commutes, Quaternion.coe_mul_eq_smul, Quaternion.re_smul, h₁.1,
          smul_zero, sub_zero]
      rw [hre_im, smul_zero]
  rw [mul_smul_comm, Quaternion.re_smul, mul_smul_comm, Quaternion.re_smul, hre_q1X, smul_zero,
    smul_zero]

/-- For non-antipodal pure unit quaternions $q_1, q_2 \in \mathbb{S}$, SLERP stays on the
imaginary unit $2$-sphere $\mathbb{S}$ for all $\lambda \in \mathbb{R}$. -/
theorem slerp_mem_imaginaryUnitSphere {q₁ q₂ : ℍ} (h₁ : q₁ ∈ Quaternion.imaginaryUnitSphere)
    (h₂ : q₂ ∈ Quaternion.imaginaryUnitSphere) (hne : q₂ ≠ -q₁) (lam : ℝ) :
    slerp q₁ q₂ lam ∈ Quaternion.imaginaryUnitSphere :=
  ⟨re_slerp_eq_zero h₁ h₂ hne lam, by rw [norm_slerp, h₁.2]⟩

/-- Geodesic reflection formula: for non-antipodal unit quaternions $q_1, q_2$,
$\mathrm{SLERP}(q_1, q_2, 2) = q_2 q_1^{-1} q_2$. -/
theorem slerp_two {q₁ q₂ : ℍ} (h₁ : ‖q₁‖ = 1) (h₂ : ‖q₂‖ = 1) (hne : q₂ ≠ -q₁) :
    slerp q₁ q₂ 2 = q₂ * q₁⁻¹ * q₂ := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  have h10 : q₁ ≠ 0 := ne_zero_of_norm_eq_one h₁
  obtain ⟨h12, hne'⟩ := inv_mul_unit_ne_neg_one h₁ h₂ hne
  set X := unitLog (q₁⁻¹ * q₂)
  have hexpX : NormedSpace.exp X = q₁⁻¹ * q₂ := exp_unitLog_of_norm_eq_one h12 hne'
  rw [slerp_def, show (2 : ℝ) • X = X + X by rw [two_smul],
    NormedSpace.exp_add_of_commute (Commute.refl X), hexpX, ← mul_assoc,
    mul_inv_cancel_left₀ h10, ← mul_assoc]

/-- Geodesic inversion/reflection equivariance of SLERP: reflecting both endpoints across a unit
quaternion $g$ reflects the entire SLERP geodesic across $g$. -/
theorem reflect_slerp {g q₁ q₂ : ℍ} (hg : ‖g‖ = 1) (h₁ : ‖q₁‖ = 1) (h₂ : ‖q₂‖ = 1)
    (hne : q₂ ≠ -q₁) (lam : ℝ) :
    g * (slerp q₁ q₂ lam)⁻¹ * g = slerp (g * q₁⁻¹ * g) (g * q₂⁻¹ * g) lam := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  have hg0 : g ≠ 0 := ne_zero_of_norm_eq_one hg
  have h10 : q₁ ≠ 0 := ne_zero_of_norm_eq_one h₁
  obtain ⟨h12, hne'⟩ := inv_mul_unit_ne_neg_one h₁ h₂ hne
  set X := unitLog (q₁⁻¹ * q₂)
  have harg : (g * q₁⁻¹ * g)⁻¹ * (g * q₂⁻¹ * g) = (g⁻¹ * q₁) * (q₂⁻¹ * g) := by
    simp only [mul_inv_rev, inv_inv, mul_assoc]
    rw [inv_mul_cancel_left₀ hg0]
  have harg2 : (g * q₁⁻¹ * g)⁻¹ * (g * q₂⁻¹ * g) = (g⁻¹ * q₁) * (q₁⁻¹ * q₂)⁻¹ * (g⁻¹ * q₁)⁻¹ := by
    rw [harg, mul_inv_rev, mul_inv_rev, inv_inv, inv_inv]
    simp only [mul_assoc, mul_inv_cancel_left₀ h10]
  have hne_inv : (q₁⁻¹ * q₂)⁻¹ ≠ -1 := by
    intro h
    apply hne'
    calc q₁⁻¹ * q₂ = ((q₁⁻¹ * q₂)⁻¹)⁻¹ := (inv_inv _).symm
      _ = (-1 : ℍ)⁻¹ := by rw [h]
      _ = -1 := by simp
  have hconj_norm : ‖g⁻¹ * q₁‖ = 1 := by rw [norm_mul, norm_inv, hg, h₁, inv_one, one_mul]
  have hconj_ne : g⁻¹ * q₁ ≠ 0 := ne_zero_of_norm_eq_one hconj_norm
  have hlog_arg : unitLog ((g * q₁⁻¹ * g)⁻¹ * (g * q₂⁻¹ * g)) =
      (g⁻¹ * q₁) * (-X) * (g⁻¹ * q₁)⁻¹ := by
    rw [harg2]
    have hinv_norm : ‖(q₁⁻¹ * q₂)⁻¹‖ = 1 := by rw [norm_inv, h12, inv_one]
    have hconj := unitLog_conj hconj_norm hinv_norm hne_inv
    rw [unitLog_inv h12] at hconj
    exact hconj
  have hexp_conj : NormedSpace.exp (lam • ((g⁻¹ * q₁) * (-X) * (g⁻¹ * q₁)⁻¹)) =
      (g⁻¹ * q₁) * NormedSpace.exp (-(lam • X)) * (g⁻¹ * q₁)⁻¹ := by
    rw [exp_conj_quat hconj_ne (-(lam • X))]
    congr 1
    simp [smul_neg]
  have hexp_inv : (NormedSpace.exp (lam • X))⁻¹ = NormedSpace.exp (-(lam • X)) := by
    apply inv_eq_of_mul_eq_one_right
    rw [← NormedSpace.exp_add_of_commute (Commute.neg_right (Commute.refl _)), add_neg_cancel,
      NormedSpace.exp_zero]
  rw [slerp_def, slerp_def, hlog_arg, hexp_conj, mul_inv_rev, hexp_inv, mul_inv_rev, inv_inv]
  simp only [mul_assoc]
  rw [mul_inv_cancel_left₀ hg0, inv_mul_cancel_left₀ h10]

/-- Midpoint of a geodesic reflection: if $\mathrm{Re}(a^{-1} g) > 0$, then
$\mathrm{SLERP}(a, g a^{-1} g, 1 / 2) = g$. -/
theorem slerp_half_reflect {g a : ℍ} (hg : ‖g‖ = 1) (ha : ‖a‖ = 1)
    (hre : 0 < (a⁻¹ * g).re) :
    slerp a (g * a⁻¹ * g) (1 / 2) = g := by
  let +nondep : NormedAlgebra ℚ ℍ := .restrictScalars ℚ ℝ ℍ
  have ha0 : a ≠ 0 := ne_zero_of_norm_eq_one ha
  have hag : ‖a⁻¹ * g‖ = 1 := by rw [norm_mul, norm_inv, ha, hg, inv_one, mul_one]
  have hne : a⁻¹ * g ≠ -1 := by
    intro h
    rw [h] at hre
    simp at hre
    linarith
  set X := unitLog (a⁻¹ * g)
  have hXre : X.re = 0 := re_unitLog _
  have hXnorm : ‖X‖ < Real.pi / 2 := by
    rw [show ‖X‖ = Real.arccos (a⁻¹ * g).re from norm_unitLog_eq_arccos hag hne,
      Real.arccos_lt_pi_div_two]
    exact hre
  have h2Xre : ((2 : ℝ) • X).re = 0 := by simp [hXre]
  have h2Xnorm : ‖(2 : ℝ) • X‖ < Real.pi := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hexpX : NormedSpace.exp X = a⁻¹ * g := exp_unitLog_of_norm_eq_one hag hne
  have hexp2X : NormedSpace.exp ((2 : ℝ) • X) = a⁻¹ * (g * a⁻¹ * g) := by
    rw [show (2 : ℝ) • X = X + X by rw [two_smul],
      NormedSpace.exp_add_of_commute (Commute.refl X), hexpX]
    simp [mul_assoc]
  rw [slerp_def, ← hexp2X, unitLog_exp_of_re_eq_zero h2Xre h2Xnorm, smul_smul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul, hexpX, mul_inv_cancel_left₀ ha0]

/-! ### 4. SIDER-2 and Recursive SIDER-$k$ Construction -/

/-- The quadratic SIDER-2 spherical interpolant on a 3-point stencil $(q_0, q_1, q_2)$ at shifted
parameter $\xi \in \mathbb{R}$. -/
noncomputable def sider2 (q₀ q₁ q₂ : ℍ) (ξ : ℝ) : ℍ :=
  slerp (slerp q₀ (slerp q₂ q₁ 2) (ξ / 2)) (slerp (slerp q₀ q₁ 2) q₂ (ξ / 2)) (ξ / 2)

/-- Definitional unfolding of `sider2`. -/
theorem sider2_def (q₀ q₁ q₂ : ℍ) (ξ : ℝ) :
    sider2 q₀ q₁ q₂ ξ =
      slerp (slerp q₀ (slerp q₂ q₁ 2) (ξ / 2)) (slerp (slerp q₀ q₁ 2) q₂ (ξ / 2)) (ξ / 2) := rfl

/-- The recursive SIDER-$k$ interpolant $P_i^{[k]}(\theta)$ on a bi-infinite stencil $Q : \mathbb{Z}
\to \mathbb{H}$. -/
noncomputable def sider : ℕ → (ℤ → ℍ) → ℤ → ℝ → ℍ
  | 0, Q, i, _ => Q i
  | 1, Q, i, θ => slerp (Q i) (Q (i + 1)) (θ - i)
  | 2, Q, i, θ => sider2 (Q i) (Q (i + 1)) (Q (i + 2)) (θ - i)
  | k + 3, Q, i, θ =>
      slerp (sider (k + 2) Q i θ) (sider (k + 2) Q (i + 1) θ) ((θ - i) / (k + 3))

/-- SIDER-0 returns the stencil node `Q i`. -/
@[simp, grind =]
theorem sider_zero (Q : ℤ → ℍ) (i : ℤ) (θ : ℝ) : sider 0 Q i θ = Q i := rfl

/-- SIDER-1 is SLERP between `Q i` and `Q (i + 1)` with weight `θ - i`. -/
@[simp, grind =]
theorem sider_one (Q : ℤ → ℍ) (i : ℤ) (θ : ℝ) :
    sider 1 Q i θ = slerp (Q i) (Q (i + 1)) (θ - i) := rfl

/-- SIDER-2 agrees with `sider2` on `(Q i, Q (i + 1), Q (i + 2))` at `θ - i`. -/
@[simp, grind =]
theorem sider_two (Q : ℤ → ℍ) (i : ℤ) (θ : ℝ) :
    sider 2 Q i θ = sider2 (Q i) (Q (i + 1)) (Q (i + 2)) (θ - i) := rfl

/-- Recursive SIDER identity for all $k \ge 2$:
$P_i^{[k+1]}(\theta) = \mathrm{SLERP}(P_i^{[k]}(\theta), P_{i+1}^{[k]}(\theta),
(\theta - i)/(k+1))$. -/
theorem sider_succ_of_ge_two {k : ℕ} (hk : 2 ≤ k) (Q : ℤ → ℍ) (i : ℤ) (θ : ℝ) :
    sider (k + 1) Q i θ = slerp (sider k Q i θ) (sider k Q (i + 1) θ) ((θ - i) / (k + 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simp only [sider, Nat.cast_add, Nat.cast_ofNat]
  ring_nf

/-- SIDER-2 is left-equivariant under unit-quaternion multiplication. -/
theorem sider2_left_mul {g : ℍ} (hg : ‖g‖ = 1) (q₀ q₁ q₂ : ℍ) (ξ : ℝ) :
    sider2 (g * q₀) (g * q₁) (g * q₂) ξ = g * sider2 q₀ q₁ q₂ ξ := by
  simp only [sider2_def, slerp_left_mul hg]

/-- SIDER-$k$ is left-equivariant under unit-quaternion multiplication. -/
theorem sider_left_mul {g : ℍ} (hg : ‖g‖ = 1) (k : ℕ) (Q : ℤ → ℍ) (i : ℤ) (θ : ℝ) :
    sider k (fun j ↦ g * Q j) i θ = g * sider k Q i θ := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    match k with
    | 0 => exact slerp_left_mul hg (Q i) (Q (i + 1)) (θ - i)
    | 1 => exact sider2_left_mul hg (Q i) (Q (i + 1)) (Q (i + 2)) (θ - i)
    | m + 2 =>
      have hk : 2 ≤ m + 2 := by omega
      rw [sider_succ_of_ge_two hk (fun j ↦ g * Q j) i θ, sider_succ_of_ge_two hk Q i θ,
        ih i, ih (i + 1), slerp_left_mul hg]

/-- SIDER-2 preserves the norm of `q₀`; in particular, it preserves unit norm. -/
@[simp]
theorem norm_sider2 (q₀ q₁ q₂ : ℍ) (ξ : ℝ) : ‖sider2 q₀ q₁ q₂ ξ‖ = ‖q₀‖ := by
  simp [sider2_def]

/-- SIDER-$k$ preserves the norm of the leading stencil point `Q i`. -/
@[simp]
theorem norm_sider (k : ℕ) (Q : ℤ → ℍ) (i : ℤ) (θ : ℝ) : ‖sider k Q i θ‖ = ‖Q i‖ := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    match k with
    | 0 => simp [sider]
    | 1 => simp [sider]
    | m + 2 =>
      rw [sider_succ_of_ge_two (by omega : 2 ≤ m + 2), norm_slerp, ih i]

/-- SIDER-2 interpolates the left endpoint `q₀` at `ξ = 0`. -/
@[simp, grind =]
theorem sider2_zero (q₀ q₁ q₂ : ℍ) : sider2 q₀ q₁ q₂ 0 = q₀ := by
  simp [sider2_def]

/-- SIDER-2 interpolates the right endpoint `q₂` at `ξ = 2`, provided the endpoints have unit norm
and the intermediate SLERP arguments are non-antipodal. -/
theorem sider2_two {q₀ q₁ q₂ : ℍ} (h₀ : ‖q₀‖ = 1) (h₂ : ‖q₂‖ = 1)
    (hne_b2 : q₂ ≠ -slerp q₀ q₁ 2)
    (hne_outer : q₂ ≠ -slerp q₀ (slerp q₂ q₁ 2) 1) :
    sider2 q₀ q₁ q₂ 2 = q₂ := by
  have hb_norm : ‖slerp q₀ q₁ 2‖ = 1 := by rw [norm_slerp, h₀]
  have ha_norm : ‖slerp q₀ (slerp q₂ q₁ 2) 1‖ = 1 := by rw [norm_slerp, h₀]
  rw [sider2_def, show (2 : ℝ) / 2 = 1 by norm_num, slerp_one hb_norm h₂ hne_b2,
    slerp_one ha_norm h₂ hne_outer]

/-- SIDER-2 interpolates the middle node `q₁` at `ξ = 1`, provided the endpoints are unit
quaternions, $q_1$ is non-antipodal to $q_0$ and $q_2$, the inner chord endpoints are
non-antipodal, and the midpoint lies in the open hemisphere centered at $q_1$. -/
theorem sider2_one {q₀ q₁ q₂ : ℍ} (h₀ : ‖q₀‖ = 1) (h₁ : ‖q₁‖ = 1) (h₂ : ‖q₂‖ = 1)
    (hne₀₁ : q₁ ≠ -q₀) (hne₂₁ : q₁ ≠ -q₂)
    (hne_a : slerp q₂ q₁ 2 ≠ -q₀)
    (hre : 0 < ((slerp q₀ (slerp q₂ q₁ 2) (1 / 2))⁻¹ * q₁).re) :
    sider2 q₀ q₁ q₂ 1 = q₁ := by
  have h10 : q₁ ≠ 0 := ne_zero_of_norm_eq_one h₁
  have hda : slerp q₂ q₁ 2 = q₁ * q₂⁻¹ * q₁ := slerp_two h₂ h₁ hne₂₁
  have hdb : slerp q₀ q₁ 2 = q₁ * q₀⁻¹ * q₁ := slerp_two h₀ h₁ hne₀₁
  have hda_norm : ‖slerp q₂ q₁ 2‖ = 1 := by rw [norm_slerp, h₂]
  have hrefl_da : q₁ * (slerp q₂ q₁ 2)⁻¹ * q₁ = q₂ := by
    rw [hda]
    simp only [mul_inv_rev, inv_inv, mul_assoc]
    rw [mul_inv_cancel_left₀ h10, inv_mul_cancel₀ h10, mul_one]
  have hsym : slerp (slerp q₀ q₁ 2) q₂ (1 / 2) =
      q₁ * (slerp q₀ (slerp q₂ q₁ 2) (1 / 2))⁻¹ * q₁ := by
    rw [reflect_slerp h₁ h₀ hda_norm hne_a (1 / 2), hdb, hrefl_da]
  rw [sider2_def, hsym]
  exact slerp_half_reflect h₁ (by rw [norm_slerp, h₀]) hre

private lemma norm_slerp_sub_le {q₁ q₂ : ℍ} (h₁ : ‖q₁‖ = 1) (h₂ : ‖q₂‖ = 1)
    (hdist : ‖q₂ - q₁‖ < 1) {lam : ℝ} :
    ‖slerp q₁ q₂ lam - q₁‖ ≤ |lam| * Real.arccos (q₁⁻¹ * q₂).re := by
  have hne_ant : q₂ ≠ -q₁ := by
    intro h
    rw [h, show -q₁ - q₁ = (-2 : ℝ) • q₁ by rw [neg_smul, two_smul]; abel, norm_smul, h₁,
      Real.norm_eq_abs] at hdist
    norm_num at hdist
  obtain ⟨h12, hne⟩ := inv_mul_unit_ne_neg_one h₁ h₂ hne_ant
  have hsub : slerp q₁ q₂ lam - q₁ = q₁ * (NormedSpace.exp (lam • unitLog (q₁⁻¹ * q₂)) - 1) := by
    rw [slerp_def, mul_sub, mul_one]
  rw [hsub, norm_mul, h₁, one_mul]
  calc ‖NormedSpace.exp (lam • unitLog (q₁⁻¹ * q₂)) - 1‖
      ≤ ‖lam • unitLog (q₁⁻¹ * q₂)‖ := norm_exp_sub_one_le (by simp)
    _ = |lam| * ‖unitLog (q₁⁻¹ * q₂)‖ := by rw [norm_smul, Real.norm_eq_abs]
    _ = |lam| * Real.arccos (q₁⁻¹ * q₂).re := by rw [norm_unitLog_eq_arccos h12 hne]

private lemma arccos_re_inv_mul_le_of_norm_sub_lt {q₁ q₂ : ℍ} (h₁ : ‖q₁‖ = 1) (h₂ : ‖q₂‖ = 1)
    (hdist : ‖q₂ - q₁‖ < 1) :
    Real.arccos (q₁⁻¹ * q₂).re ≤ (Real.pi / 2) * ‖q₂ - q₁‖ := by
  have h10 : q₁ ≠ 0 := ne_zero_of_norm_eq_one h₁
  have hne_ant : q₂ ≠ -q₁ := by
    intro h
    rw [h, show -q₁ - q₁ = (-2 : ℝ) • q₁ by rw [neg_smul, two_smul]; abel, norm_smul, h₁,
      Real.norm_eq_abs] at hdist
    norm_num at hdist
  obtain ⟨h12, hne⟩ := inv_mul_unit_ne_neg_one h₁ h₂ hne_ant
  set θ := Real.arccos (q₁⁻¹ * q₂).re
  have hθ_nonneg : 0 ≤ θ := Real.arccos_nonneg _
  have hθ_le_pi : θ ≤ Real.pi := Real.arccos_le_pi _
  have hchord : ‖q₂ - q₁‖ = 2 * Real.sin (θ / 2) := by
    have h1 : ‖q₂ - q₁‖ = ‖q₁⁻¹ * q₂ - 1‖ := by
      rw [show q₂ - q₁ = q₁ * (q₁⁻¹ * q₂ - 1) by
        rw [mul_sub, mul_inv_cancel_left₀ h10, mul_one], norm_mul, h₁, one_mul]
    rw [h1, ← exp_unitLog_of_norm_eq_one h12 hne, norm_exp_sub_one_eq (re_unitLog _),
      norm_unitLog_eq_arccos h12 hne,
      abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))]
  have hsin_lb : (2 / Real.pi) * (θ / 2) ≤ Real.sin (θ / 2) :=
    Real.mul_le_sin (by linarith) (by linarith)
  rw [hchord]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : θ ≤ Real.pi * Real.sin (θ / 2) := by
    have := mul_le_mul_of_nonneg_left hsin_lb (le_of_lt hpi)
    have hcancel : Real.pi * (2 / Real.pi * (θ / 2)) = θ := by field_simp [ne_of_gt hpi]
    linarith
  linarith

/-- Convenient ball version of `sider2_one`: if $q_0, q_1, q_2$ are unit quaternions with
$\|q_0 - q_1\| < 1/4$ and $\|q_2 - q_1\| < 1/4$, then `sider2 q₀ q₁ q₂ 1 = q₁`. -/
theorem sider2_one_of_norm_sub_lt {q₀ q₁ q₂ : ℍ} (h₀ : ‖q₀‖ = 1) (h₁ : ‖q₁‖ = 1) (h₂ : ‖q₂‖ = 1)
    (hd₀ : ‖q₀ - q₁‖ < 1 / 4) (hd₂ : ‖q₂ - q₁‖ < 1 / 4) :
    sider2 q₀ q₁ q₂ 1 = q₁ := by
  have hd01 : ‖q₁ - q₀‖ < 1 / 4 := by rwa [norm_sub_rev]
  have hd21 : ‖q₁ - q₂‖ < 1 / 4 := by rwa [norm_sub_rev]
  have hne_of_dist : ∀ {a b : ℍ}, ‖a‖ = 1 → ‖b‖ = 1 → ‖b - a‖ < 2 → b ≠ -a := by
    intro a b ha _ hlt h
    rw [h, show -a - a = (-2 : ℝ) • a by rw [neg_smul, two_smul]; abel, norm_smul, ha,
      Real.norm_eq_abs] at hlt
    norm_num at hlt
  have hne₀₁ : q₁ ≠ -q₀ := hne_of_dist h₀ h₁ (by linarith)
  have hne₂₁ : q₁ ≠ -q₂ := hne_of_dist h₂ h₁ (by linarith)
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hda_norm : ‖slerp q₂ q₁ 2‖ = 1 := by rw [norm_slerp, h₂]
  have hda_q1 : ‖slerp q₂ q₁ 2 - q₁‖ < 1 / 2 := by
    have h1 : slerp q₂ q₁ 2 = q₁ * q₂⁻¹ * q₁ := slerp_two h₂ h₁ hne₂₁
    have h2 : ‖slerp q₂ q₁ 2 - q₁‖ = ‖q₁ - q₂‖ := by
      have h20 : q₂ ≠ 0 := ne_zero_of_norm_eq_one h₂
      have heq : q₁ * q₂⁻¹ * q₁ - q₁ = q₁ * q₂⁻¹ * (q₁ - q₂) := by
        rw [mul_sub, mul_assoc q₁ q₂⁻¹ q₂, inv_mul_cancel₀ h20, mul_one]
      rw [h1, heq, norm_mul, norm_mul, norm_inv, h₁, h₂, inv_one, one_mul, one_mul]
    rw [h2]
    linarith
  have hda_q0 : ‖slerp q₂ q₁ 2 - q₀‖ < 3 / 4 := by
    calc ‖slerp q₂ q₁ 2 - q₀‖
        = ‖(slerp q₂ q₁ 2 - q₁) + (q₁ - q₀)‖ := by congr 1; abel
      _ ≤ ‖slerp q₂ q₁ 2 - q₁‖ + ‖q₁ - q₀‖ := norm_add_le _ _
      _ < 1 / 2 + 1 / 4 := by linarith
      _ = 3 / 4 := by norm_num
  have hne_a : slerp q₂ q₁ 2 ≠ -q₀ := hne_of_dist h₀ hda_norm (by linarith)
  set m := slerp q₀ (slerp q₂ q₁ 2) (1 / 2)
  have hm_norm : ‖m‖ = 1 := by rw [norm_slerp, h₀]
  have hm_q0 : ‖m - q₀‖ < 3 / 4 := by
    have h1 := norm_slerp_sub_le h₀ hda_norm (by linarith : ‖slerp q₂ q₁ 2 - q₀‖ < 1) (lam := 1 / 2)
    have h2 := arccos_re_inv_mul_le_of_norm_sub_lt h₀ hda_norm
      (by linarith : ‖slerp q₂ q₁ 2 - q₀‖ < 1)
    have h3 : |(1 / 2 : ℝ)| = 1 / 2 := by norm_num
    rw [h3] at h1
    nlinarith [Real.pi_pos]
  have hm_q1 : ‖m - q₁‖ < 1 := by
    calc ‖m - q₁‖ = ‖(m - q₀) + (q₀ - q₁)‖ := by congr 1; abel
      _ ≤ ‖m - q₀‖ + ‖q₀ - q₁‖ := norm_add_le _ _
      _ < 3 / 4 + 1 / 4 := by linarith
      _ = 1 := by norm_num
  have hre : 0 < (m⁻¹ * q₁).re := by
    rw [re_inv_mul_eq_inner_of_norm_eq_one hm_norm]
    have hsq : ‖m - q₁‖ ^ 2 = 2 - 2 * ⟪m, q₁⟫ := by
      rw [norm_sub_sq_real, hm_norm, h₁]
      ring
    have hlt1 : ‖m - q₁‖ ^ 2 < 1 := by nlinarith [norm_nonneg (m - q₁)]
    linarith
  exact sider2_one h₀ h₁ h₂ hne₀₁ hne₂₁ hne_a hre

/-- SIDER-2 preserves membership in the imaginary unit $2$-sphere $\mathbb{S}$ whenever the
intermediate SLERP operands are non-antipodal. -/
theorem sider2_mem_imaginaryUnitSphere {q₀ q₁ q₂ : ℍ}
    (h₀ : q₀ ∈ Quaternion.imaginaryUnitSphere)
    (h₁ : q₁ ∈ Quaternion.imaginaryUnitSphere)
    (h₂ : q₂ ∈ Quaternion.imaginaryUnitSphere)
    (hne₀₁ : q₁ ≠ -q₀) (hne₂₁ : q₁ ≠ -q₂)
    (hne_a : slerp q₂ q₁ 2 ≠ -q₀) (hne_b : q₂ ≠ -slerp q₀ q₁ 2)
    {ξ : ℝ}
    (hne_outer : slerp (slerp q₀ q₁ 2) q₂ (ξ / 2) ≠ -slerp q₀ (slerp q₂ q₁ 2) (ξ / 2)) :
    sider2 q₀ q₁ q₂ ξ ∈ Quaternion.imaginaryUnitSphere := by
  have hda : slerp q₂ q₁ 2 ∈ Quaternion.imaginaryUnitSphere :=
    slerp_mem_imaginaryUnitSphere h₂ h₁ hne₂₁ 2
  have hdb : slerp q₀ q₁ 2 ∈ Quaternion.imaginaryUnitSphere :=
    slerp_mem_imaginaryUnitSphere h₀ h₁ hne₀₁ 2
  have hleft : slerp q₀ (slerp q₂ q₁ 2) (ξ / 2) ∈ Quaternion.imaginaryUnitSphere :=
    slerp_mem_imaginaryUnitSphere h₀ hda hne_a (ξ / 2)
  have hright : slerp (slerp q₀ q₁ 2) q₂ (ξ / 2) ∈ Quaternion.imaginaryUnitSphere :=
    slerp_mem_imaginaryUnitSphere hdb h₂ hne_b (ξ / 2)
  exact slerp_mem_imaginaryUnitSphere hleft hright hne_outer (ξ / 2)

/-- The SIDER-$k$ reconstructed quaternion value $P_i^{[k]}(\theta; h)$ for a spherical curve
$\gamma : \mathbb{R} \to S^2$ sampled at $t_j = j h$. -/
noncomputable def siderCurve (γ : ℝ → UnitSphereTwo) (k : ℕ) (i : ℤ) (θ h : ℝ) : ℍ :=
  sider k (fun j ↦ sphereToQuat (γ (j * h))) i θ

/-- Definitional unfolding of `siderCurve`. -/
theorem siderCurve_def (γ : ℝ → UnitSphereTwo) (k : ℕ) (i : ℤ) (θ h : ℝ) :
    siderCurve γ k i θ h = sider k (fun j ↦ sphereToQuat (γ (j * h))) i θ := rfl

/-- Every SIDER-$k$ reconstructed value on a spherical curve has unit norm. -/
@[simp]
theorem norm_siderCurve (γ : ℝ → UnitSphereTwo) (k : ℕ) (i : ℤ) (θ h : ℝ) :
    ‖siderCurve γ k i θ h‖ = 1 := by
  rw [siderCurve_def, norm_sider, norm_sphereToQuat]

/-- Left-trivialized logarithmic error $E_i^{[k]}(\theta; h) =
\mathrm{unitLog}(q(\theta h)^{-1} P_i^{[k]}(\theta; h))$. -/
noncomputable def siderLogError (γ : ℝ → UnitSphereTwo) (k : ℕ) (i : ℤ) (θ h : ℝ) : ℍ :=
  unitLog ((sphereToQuat (γ (θ * h)))⁻¹ * siderCurve γ k i θ h)

/-- Definitional unfolding of `siderLogError`. -/
theorem siderLogError_def (γ : ℝ → UnitSphereTwo) (k : ℕ) (i : ℤ) (θ h : ℝ) :
    siderLogError γ k i θ h = unitLog ((sphereToQuat (γ (θ * h)))⁻¹ * siderCurve γ k i θ h) := rfl

/-- The norm of the left-trivialized logarithmic error equals the spherical geodesic distance
between the exact point $q(\theta h)$ and the SIDER-$k$ approximation $P_i^{[k]}(\theta; h)$
whenever they are not antipodal. -/
theorem norm_siderLogError_eq_sphericalDist (γ : ℝ → UnitSphereTwo) (k : ℕ) (i : ℤ) (θ h : ℝ)
    (hne : siderCurve γ k i θ h ≠ -sphereToQuat (γ (θ * h))) :
    ‖siderLogError γ k i θ h‖ =
      Metric.sphericalDist (sphereToUnitQuat (γ (θ * h)))
        ⟨siderCurve γ k i θ h, by simp [norm_siderCurve]⟩ := by
  rw [siderLogError_def]
  exact norm_unitLog_inv_mul_eq_sphericalDist (p := sphereToUnitQuat (γ (θ * h)))
    (q := ⟨siderCurve γ k i θ h, by simp [norm_siderCurve]⟩) hne

end Papers.arxiv_2606_12833
