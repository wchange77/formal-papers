module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ao Xiao, Fangfang Zhou, and Qiteng Guo, "Time-Efficient Active Bearing-Only Localization with
Reception and Coverage Guarantees", arXiv:2610.07893v1, https://arxiv.org/abs/2610.07893.
Original paper copyright (c) 2026 Ao Xiao, Fangfang Zhou, and Qiteng Guo, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by or
affiliation with the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Sensing Model and Planar Bearing-Wedge Geometry

Planar Euclidean geometry, four-quadrant bearing angles, local orthonormal sensor frames,
reception-constrained observation feedback, and bounded-error bearing wedges for
Ao Xiao, Fangfang Zhou, and Qiteng Guo, *Time-Efficient Active Bearing-Only Localization with
Reception and Coverage Guarantees* (`arXiv:2610.07893v1`).

## Main declarations

- **Planar coordinates and circular source domain**:
  - `BearingLocalization.pt2`, `BearingLocalization.norm_pt2_sq`, `BearingLocalization.eq_pt2`.
  - `BearingLocalization.sourceDomain`, `BearingLocalization.mem_sourceDomain_iff`,
    `BearingLocalization.isClosed_sourceDomain`, `BearingLocalization.convex_sourceDomain`,
    `BearingLocalization.isBounded_sourceDomain`.
- **Bearing angle `atan2` and local orthonormal frame**:
  - `BearingLocalization.atan2`, `BearingLocalization.atan2_mem_Ioc`,
    `BearingLocalization.cos_atan2`, `BearingLocalization.sin_atan2`,
    `BearingLocalization.sub_eq_norm_smul_unitDir_atan2`.
  - `BearingLocalization.unitDir`, `BearingLocalization.unitNormal`,
    `BearingLocalization.unitDir_add`, `BearingLocalization.unitNormal_eq_unitDir_add`.
  - `BearingLocalization.localCoordS`, `BearingLocalization.localCoordT`,
    `BearingLocalization.fromLocalCoords`, `BearingLocalization.sub_eq_localCoord`,
    `BearingLocalization.norm_sub_sq_eq_localCoord_sq`,
    `BearingLocalization.norm_fromLocalCoords_sub_sq`,
    `BearingLocalization.norm_fromLocalCoords_sub_fromLocalCoords_sq`.
- **Reception and bounded-error bearing feedback**:
  - `BearingLocalization.ObsFeedback`, `BearingLocalization.ObsFeedback.isUsable`,
    `BearingLocalization.observe`, `BearingLocalization.isUsable_observe_iff`.
  - `BearingLocalization.IsConsistentBearing`.
- **Bearing wedges and exact angular characterizations**:
  - `BearingLocalization.bearingWedge`, `BearingLocalization.isClosed_bearingWedge`,
    `BearingLocalization.convex_bearingWedge`.
  - `BearingLocalization.localCoordS_nonneg_of_abs_localCoordT_le`,
    `BearingLocalization.bearingWedge_eq_inter_halfPlanes`.
  - `BearingLocalization.exists_polar_eq_norm_of_mem_bearingWedge`,
    `BearingLocalization.mem_bearingWedge_iff_exists_polar`,
    `BearingLocalization.mem_bearingWedge_iff_isConsistentBearing`.
  - `BearingLocalization.localCoordS_gt_mul_cos_of_mem_bearingWedge`,
    `BearingLocalization.observe_normal_spec`.

## Source correspondence

- `main.tex` (`arXiv:2610.07893v1`), Section II-A (`lines 39–54`):
  - Source domain $\mathcal{D} = \mathbb{B}(0, a)$ (`line 40`): `BearingLocalization.sourceDomain`.
  - Reception regimes and close-range vs. normal feedback (`lines 41–45`, ):
    `BearingLocalization.ObsFeedback`, `BearingLocalization.ObsFeedback.isUsable`,
    `BearingLocalization.observe`, `BearingLocalization.isUsable_observe_iff`.
  - Bounded-error modulo-$2\pi$ bearing model (`lines 46–53`, ):
    `BearingLocalization.atan2`, `BearingLocalization.IsConsistentBearing`.
- Section II-B (`lines 55–66`):
  - Local orthonormal frame $e_i, n_i$ and coordinates $s_i(P), t_i(P)$ (`lines 56–61`):
    `BearingLocalization.unitDir`, `BearingLocalization.unitNormal`,
    `BearingLocalization.localCoordS`, `BearingLocalization.localCoordT`,
    `BearingLocalization.fromLocalCoords`.
  - Bearing wedge $W_i$ (`lines 62–65`, ), lateral half-plane reduction
    (`line 66`), polar-sector form (`line 125`), and modulo-$2\pi$ equivalence with
    : `BearingLocalization.bearingWedge`,
    `BearingLocalization.localCoordS_nonneg_of_abs_localCoordT_le`,
    `BearingLocalization.bearingWedge_eq_inter_halfPlanes`,
    `BearingLocalization.mem_bearingWedge_iff_exists_polar`,
    `BearingLocalization.mem_bearingWedge_iff_isConsistentBearing`.
- Section IV-C (`line 214`):
  - Close-range longitudinal lower bound $s_1(G) > r_{\mathrm{near}} \cos \alpha$:
    `BearingLocalization.localCoordS_gt_mul_cos_of_mem_bearingWedge`,
    `BearingLocalization.observe_normal_spec`.

## Formalization Notes

None.
-/

public section

open scoped RealInnerProductSpace

namespace BearingLocalization

/-! ### 1. Planar coordinates and circular source domain -/

/-- Construct a planar point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def pt2 (x y : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x, y]

/-- Unfolding equation for `pt2`. -/
theorem pt2_def (x y : ℝ) : pt2 x y = !₂[x, y] := by
  rfl

/-- First coordinate of `pt2 x y`. -/
@[simp, grind =]
theorem pt2_apply_zero (x y : ℝ) : pt2 x y 0 = x := by
  rfl

/-- Second coordinate of `pt2 x y`. -/
@[simp, grind =]
theorem pt2_apply_one (x y : ℝ) : pt2 x y 1 = y := by
  rfl

/-- Two planar points built via `pt2` are equal if and only if both coordinates agree. -/
@[simp, grind =]
theorem pt2_ext_iff {x₁ y₁ x₂ y₂ : ℝ} :
    pt2 x₁ y₁ = pt2 x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun P : EuclideanSpace ℝ (Fin 2) ↦ P 0) h,
      by simpa using congrArg (fun P : EuclideanSpace ℝ (Fin 2) ↦ P 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- Every point `P` in `EuclideanSpace ℝ (Fin 2)` equals `pt2 (P 0) (P 1)`. -/
theorem eq_pt2 (P : EuclideanSpace ℝ (Fin 2)) : P = pt2 (P 0) (P 1) := by
  ext i
  fin_cases i <;> rfl

/-- The origin `(0, 0)` built via `pt2` is `0`. -/
@[simp, grind =]
theorem pt2_zero_zero : pt2 0 0 = 0 := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise addition of planar points built via `pt2`. -/
theorem pt2_add (x₁ y₁ x₂ y₂ : ℝ) :
    pt2 x₁ y₁ + pt2 x₂ y₂ = pt2 (x₁ + x₂) (y₁ + y₂) := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise subtraction of planar points built via `pt2`. -/
theorem pt2_sub (x₁ y₁ x₂ y₂ : ℝ) :
    pt2 x₁ y₁ - pt2 x₂ y₂ = pt2 (x₁ - x₂) (y₁ - y₂) := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise negation of a planar point built via `pt2`. -/
theorem pt2_neg (x y : ℝ) : -pt2 x y = pt2 (-x) (-y) := by
  ext i
  fin_cases i <;> rfl

/-- Coordinatewise scalar multiplication of a planar point built via `pt2`. -/
theorem pt2_smul (c x y : ℝ) : c • pt2 x y = pt2 (c * x) (c * y) := by
  ext i
  fin_cases i <;> rfl

/-- Standard Euclidean inner product of two planar points built via `pt2`. -/
theorem inner_pt2 (x₁ y₁ x₂ y₂ : ℝ) :
    ⟪pt2 x₁ y₁, pt2 x₂ y₂⟫ = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp [mul_comm]

/-- Squared Euclidean norm of `pt2 x y`. -/
theorem norm_pt2_sq (x y : ℝ) : ‖pt2 x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rfl

/-- Euclidean norm of `pt2 x y` as a square root of sum of squares. -/
theorem norm_pt2 (x y : ℝ) : ‖pt2 x y‖ = √(x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_pt2_sq]

/-- Closed circular source domain `𝒟 = B(0, a)` of radius `a` centered at the origin in `ℝ²`. -/
noncomputable def sourceDomain (a : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  Metric.closedBall 0 a

/-- Unfolding equation for `sourceDomain`. -/
theorem sourceDomain_def (a : ℝ) : sourceDomain a = Metric.closedBall 0 a := by
  rfl

/-- A point `P` belongs to `sourceDomain a` if and only if `‖P‖ ≤ a`. -/
@[simp, grind =]
theorem mem_sourceDomain_iff {a : ℝ} {P : EuclideanSpace ℝ (Fin 2)} :
    P ∈ sourceDomain a ↔ ‖P‖ ≤ a := by
  rw [sourceDomain_def, mem_closedBall_zero_iff]

/-- The circular source domain `sourceDomain a` is closed in `ℝ²`. -/
theorem isClosed_sourceDomain (a : ℝ) : IsClosed (sourceDomain a) := by
  rw [sourceDomain_def]
  exact Metric.isClosed_closedBall

/-- The circular source domain `sourceDomain a` is convex in `ℝ²`. -/
theorem convex_sourceDomain (a : ℝ) : Convex ℝ (sourceDomain a) := by
  rw [sourceDomain_def]
  exact convex_closedBall 0 a

/-- The circular source domain `sourceDomain a` is metrically bounded in `ℝ²`. -/
theorem isBounded_sourceDomain (a : ℝ) : Bornology.IsBounded (sourceDomain a) := by
  rw [sourceDomain_def]
  exact Metric.isBounded_closedBall

/-! ### 2. Planar bearing angle `atan2` and local orthonormal frame -/

/-- Four-quadrant planar angle `atan2(y, x) ∈ (-π, π]`, defined as the principal argument of
`x + y i` (defaulting to `0` at `(0, 0)`). -/
noncomputable def atan2 (y x : ℝ) : ℝ :=
  Complex.arg ⟨x, y⟩

/-- Unfolding equation for `atan2`. -/
theorem atan2_def (y x : ℝ) : atan2 y x = Complex.arg ⟨x, y⟩ := by
  rfl

/-- `atan2 y x` lies in `(-π, π]`. -/
theorem atan2_mem_Ioc (y x : ℝ) : atan2 y x ∈ Set.Ioc (-Real.pi) Real.pi := by
  rw [atan2_def]
  exact Complex.arg_mem_Ioc ⟨x, y⟩

private lemma complex_mk_ne_zero_of_pair_ne {x y : ℝ} (h : (x, y) ≠ (0, 0)) :
    (⟨x, y⟩ : ℂ) ≠ 0 := by
  intro hz
  apply h
  rw [Complex.ext_iff] at hz
  exact Prod.ext hz.1 hz.2

private lemma norm_complex_mk_eq_sqrt (x y : ℝ) :
    ‖(⟨x, y⟩ : ℂ)‖ = √(x ^ 2 + y ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_mk]
  ring_nf

/-- Cosine of `atan2 y x` for any nonzero planar displacement `(x, y) ≠ (0, 0)`. -/
theorem cos_atan2 {x y : ℝ} (h : (x, y) ≠ (0, 0)) :
    Real.cos (atan2 y x) = x / √(x ^ 2 + y ^ 2) := by
  rw [atan2_def, Complex.cos_arg (complex_mk_ne_zero_of_pair_ne h), norm_complex_mk_eq_sqrt]

/-- Sine of `atan2 y x` for any nonzero planar displacement `(x, y) ≠ (0, 0)`. -/
theorem sin_atan2 {x y : ℝ} (h : (x, y) ≠ (0, 0)) :
    Real.sin (atan2 y x) = y / √(x ^ 2 + y ^ 2) := by
  have hz : (⟨x, y⟩ : ℂ) ≠ 0 := complex_mk_ne_zero_of_pair_ne h
  have hnorm : ‖(⟨x, y⟩ : ℂ)‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  rw [atan2_def, ← norm_complex_mk_eq_sqrt, eq_div_iff hnorm, mul_comm]
  exact Complex.norm_mul_sin_arg ⟨x, y⟩

/-- Unit direction vector `e(θ) = (cos θ, sin θ)` at bearing angle `θ` in `ℝ²`. -/
noncomputable def unitDir (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  pt2 (Real.cos θ) (Real.sin θ)

/-- Unit left-normal vector `n(θ) = (-sin θ, cos θ)` orthogonal to `unitDir θ` in `ℝ²`. -/
noncomputable def unitNormal (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  pt2 (-Real.sin θ) (Real.cos θ)

/-- Unfolding equation for `unitDir`. -/
theorem unitDir_def (θ : ℝ) : unitDir θ = pt2 (Real.cos θ) (Real.sin θ) := by
  rfl

/-- Unfolding equation for `unitNormal`. -/
theorem unitNormal_def (θ : ℝ) : unitNormal θ = pt2 (-Real.sin θ) (Real.cos θ) := by
  rfl

/-- First coordinate of `unitDir θ`. -/
@[simp, grind =]
theorem unitDir_apply_zero (θ : ℝ) : unitDir θ 0 = Real.cos θ := by
  rfl

/-- Second coordinate of `unitDir θ`. -/
@[simp, grind =]
theorem unitDir_apply_one (θ : ℝ) : unitDir θ 1 = Real.sin θ := by
  rfl

/-- First coordinate of `unitNormal θ`. -/
@[simp, grind =]
theorem unitNormal_apply_zero (θ : ℝ) : unitNormal θ 0 = -Real.sin θ := by
  rfl

/-- Second coordinate of `unitNormal θ`. -/
@[simp, grind =]
theorem unitNormal_apply_one (θ : ℝ) : unitNormal θ 1 = Real.cos θ := by
  rfl

/-- Unit Euclidean norm of `unitDir θ`. -/
@[simp, grind =]
theorem norm_unitDir (θ : ℝ) : ‖unitDir θ‖ = 1 := by
  rw [unitDir_def, norm_pt2, Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- Unit Euclidean norm of `unitNormal θ`. -/
@[simp, grind =]
theorem norm_unitNormal (θ : ℝ) : ‖unitNormal θ‖ = 1 := by
  rw [unitNormal_def, norm_pt2, neg_sq, add_comm, Real.cos_sq_add_sin_sq, Real.sqrt_one]

/-- Self-inner product `⟪unitDir θ, unitDir θ⟫ = 1`. -/
@[grind =]
theorem inner_unitDir_self (θ : ℝ) : ⟪unitDir θ, unitDir θ⟫ = 1 := by
  rw [unitDir_def, inner_pt2, ← sq, ← sq, Real.cos_sq_add_sin_sq]

/-- Self-inner product `⟪unitNormal θ, unitNormal θ⟫ = 1`. -/
@[grind =]
theorem inner_unitNormal_self (θ : ℝ) : ⟪unitNormal θ, unitNormal θ⟫ = 1 := by
  rw [unitNormal_def, inner_pt2, ← sq, ← sq, neg_sq, add_comm, Real.cos_sq_add_sin_sq]

/-- Orthogonality `⟪unitDir θ, unitNormal θ⟫ = 0`. -/
@[simp, grind =]
theorem inner_unitDir_unitNormal (θ : ℝ) : ⟪unitDir θ, unitNormal θ⟫ = 0 := by
  rw [unitDir_def, unitNormal_def, inner_pt2]
  ring

/-- Orthogonality `⟪unitNormal θ, unitDir θ⟫ = 0`. -/
@[simp, grind =]
theorem inner_unitNormal_unitDir (θ : ℝ) : ⟪unitNormal θ, unitDir θ⟫ = 0 := by
  rw [unitDir_def, unitNormal_def, inner_pt2]
  ring

/-- Angle-addition expansion of `unitDir (θ + ω)` in the local orthonormal basis
`{unitDir θ, unitNormal θ}`. -/
theorem unitDir_add (θ ω : ℝ) :
    unitDir (θ + ω) = Real.cos ω • unitDir θ + Real.sin ω • unitNormal θ := by
  rw [unitDir_def, unitDir_def, unitNormal_def, pt2_smul, pt2_smul, pt2_add,
    Real.cos_add, Real.sin_add, pt2_ext_iff]
  constructor <;> ring

/-- The left-normal vector `unitNormal θ` equals `unitDir (θ + π / 2)`. -/
theorem unitNormal_eq_unitDir_add (θ : ℝ) :
    unitNormal θ = unitDir (θ + Real.pi / 2) := by
  rw [unitNormal_def, unitDir_def, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]

/-- Polar decomposition of a nonzero displacement `P - A` along its exact bearing angle
`atan2 (P 1 - A 1) (P 0 - A 0)`. -/
theorem sub_eq_norm_smul_unitDir_atan2 {P A : EuclideanSpace ℝ (Fin 2)} (h : P ≠ A) :
    P - A = ‖P - A‖ • unitDir (atan2 (P 1 - A 1) (P 0 - A 0)) := by
  have hpair : (P 0 - A 0, P 1 - A 1) ≠ (0, 0) := by
    intro hp
    apply h
    rw [Prod.mk.injEq] at hp
    rw [eq_pt2 P, eq_pt2 A, pt2_ext_iff]
    exact ⟨sub_eq_zero.mp hp.1, sub_eq_zero.mp hp.2⟩
  have hnorm_eq : ‖P - A‖ = √((P 0 - A 0) ^ 2 + (P 1 - A 1) ^ 2) := by
    conv_lhs => rw [eq_pt2 (P - A)]
    simpa using norm_pt2 (P 0 - A 0) (P 1 - A 1)
  have hnorm_ne : √((P 0 - A 0) ^ 2 + (P 1 - A 1) ^ 2) ≠ 0 := by
    rw [← hnorm_eq]
    exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  rw [unitDir_def, pt2_smul, cos_atan2 hpair, sin_atan2 hpair, hnorm_eq,
    mul_div_cancel₀ _ hnorm_ne, mul_div_cancel₀ _ hnorm_ne]
  simpa using eq_pt2 (P - A)

/-- Longitudinal coordinate `s(P) = ⟪P - A, e(θ)⟫` relative to origin `A` and bearing `θ`. -/
noncomputable def localCoordS (A : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (P : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪P - A, unitDir θ⟫

/-- Lateral coordinate `t(P) = ⟪P - A, n(θ)⟫` relative to origin `A` and bearing `θ`. -/
noncomputable def localCoordT (A : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (P : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪P - A, unitNormal θ⟫

/-- Reconstruct a planar point `A + u • e(θ) + v • n(θ)` from local coordinates `(u, v)` at
`(A, θ)`. -/
noncomputable def fromLocalCoords (A : EuclideanSpace ℝ (Fin 2)) (θ u v : ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  A + u • unitDir θ + v • unitNormal θ

/-- Unfolding equation for `localCoordS`. -/
theorem localCoordS_def (A : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (P : EuclideanSpace ℝ (Fin 2)) :
    localCoordS A θ P = ⟪P - A, unitDir θ⟫ := by
  rfl

/-- Unfolding equation for `localCoordT`. -/
theorem localCoordT_def (A : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (P : EuclideanSpace ℝ (Fin 2)) :
    localCoordT A θ P = ⟪P - A, unitNormal θ⟫ := by
  rfl

/-- Unfolding equation for `fromLocalCoords`. -/
theorem fromLocalCoords_def (A : EuclideanSpace ℝ (Fin 2)) (θ u v : ℝ) :
    fromLocalCoords A θ u v = A + u • unitDir θ + v • unitNormal θ := by
  rfl

/-- Longitudinal coordinate at the frame origin `A` vanishes. -/
@[simp, grind =]
theorem localCoordS_self (A : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    localCoordS A θ A = 0 := by
  simp [localCoordS_def]

/-- Lateral coordinate at the frame origin `A` vanishes. -/
@[simp, grind =]
theorem localCoordT_self (A : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    localCoordT A θ A = 0 := by
  simp [localCoordT_def]

/-- Zero local coordinates reconstruct the frame origin `A`. -/
@[simp, grind =]
theorem fromLocalCoords_zero_zero (A : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    fromLocalCoords A θ 0 0 = A := by
  simp [fromLocalCoords_def]

/-- Longitudinal coordinate of `fromLocalCoords A θ u v` recovers `u`. -/
@[simp, grind =]
theorem localCoordS_fromLocalCoords (A : EuclideanSpace ℝ (Fin 2)) (θ u v : ℝ) :
    localCoordS A θ (fromLocalCoords A θ u v) = u := by
  rw [localCoordS_def, fromLocalCoords_def, add_assoc, add_sub_cancel_left,
    inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_unitDir_self, inner_unitNormal_unitDir]
  ring

/-- Lateral coordinate of `fromLocalCoords A θ u v` recovers `v`. -/
@[simp, grind =]
theorem localCoordT_fromLocalCoords (A : EuclideanSpace ℝ (Fin 2)) (θ u v : ℝ) :
    localCoordT A θ (fromLocalCoords A θ u v) = v := by
  rw [localCoordT_def, fromLocalCoords_def, add_assoc, add_sub_cancel_left,
    inner_add_left, real_inner_smul_left, real_inner_smul_left,
    inner_unitDir_unitNormal, inner_unitNormal_self]
  ring

/-- Expansion of `P - A` in the local orthonormal basis `{unitDir θ, unitNormal θ}`. -/
theorem sub_eq_localCoord (A : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (P : EuclideanSpace ℝ (Fin 2)) :
    P - A = localCoordS A θ P • unitDir θ + localCoordT A θ P • unitNormal θ := by
  have hs : localCoordS A θ P = (P 0 - A 0) * Real.cos θ + (P 1 - A 1) * Real.sin θ := by
    rw [localCoordS_def, eq_pt2 (P - A), unitDir_def, inner_pt2]
    rfl
  have ht : localCoordT A θ P = (P 0 - A 0) * (-Real.sin θ) + (P 1 - A 1) * Real.cos θ := by
    rw [localCoordT_def, eq_pt2 (P - A), unitNormal_def, inner_pt2]
    rfl
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  rw [hs, ht, unitDir_def, unitNormal_def, pt2_smul, pt2_smul, pt2_add]
  conv_lhs => rw [eq_pt2 (P - A)]
  simp only [PiLp.sub_apply, pt2_ext_iff]
  constructor
  · linear_combination (P 0 - A 0) * hcs.symm
  · linear_combination (P 1 - A 1) * hcs.symm

/-- Reconstructing a point from its own local coordinates `(localCoordS, localCoordT)`
yields `P`. -/
@[simp, grind =]
theorem fromLocalCoords_localCoord (A : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (P : EuclideanSpace ℝ (Fin 2)) :
    fromLocalCoords A θ (localCoordS A θ P) (localCoordT A θ P) = P := by
  rw [fromLocalCoords_def, add_assoc, ← sub_eq_localCoord, add_sub_cancel]

/-- Polar displacement `A + r • unitDir (θ + ω)` expressed via `fromLocalCoords` at `(A, θ)`. -/
theorem add_smul_unitDir_add_eq_fromLocalCoords (A : EuclideanSpace ℝ (Fin 2)) (θ r ω : ℝ) :
    A + r • unitDir (θ + ω) =
      fromLocalCoords A θ (r * Real.cos ω) (r * Real.sin ω) := by
  rw [unitDir_add, smul_add, smul_smul, smul_smul, ← add_assoc, fromLocalCoords_def]

/-- Longitudinal coordinate of a polar displacement `A + r • unitDir (θ + ω)`. -/
@[simp, grind =]
theorem localCoordS_add_smul_unitDir_add (A : EuclideanSpace ℝ (Fin 2)) (θ r ω : ℝ) :
    localCoordS A θ (A + r • unitDir (θ + ω)) = r * Real.cos ω := by
  rw [add_smul_unitDir_add_eq_fromLocalCoords, localCoordS_fromLocalCoords]

/-- Lateral coordinate of a polar displacement `A + r • unitDir (θ + ω)`. -/
@[simp, grind =]
theorem localCoordT_add_smul_unitDir_add (A : EuclideanSpace ℝ (Fin 2)) (θ r ω : ℝ) :
    localCoordT A θ (A + r • unitDir (θ + ω)) = r * Real.sin ω := by
  rw [add_smul_unitDir_add_eq_fromLocalCoords, localCoordT_fromLocalCoords]

/-- Squared norm of a linear combination `u • unitDir θ + v • unitNormal θ`. -/
theorem norm_smul_unitDir_add_smul_unitNormal_sq (θ u v : ℝ) :
    ‖u • unitDir θ + v • unitNormal θ‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right]
  simp only [real_inner_smul_left, real_inner_smul_right, inner_unitDir_self,
    inner_unitNormal_self, inner_unitDir_unitNormal, inner_unitNormal_unitDir]
  ring

/-- Parseval identity expressing `‖P - A‖ ^ 2` as
`localCoordS A θ P ^ 2 + localCoordT A θ P ^ 2`. -/
theorem norm_sub_sq_eq_localCoord_sq (A : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    (P : EuclideanSpace ℝ (Fin 2)) :
    ‖P - A‖ ^ 2 = localCoordS A θ P ^ 2 + localCoordT A θ P ^ 2 := by
  conv_lhs => rw [sub_eq_localCoord A θ P]
  exact norm_smul_unitDir_add_smul_unitNormal_sq θ (localCoordS A θ P) (localCoordT A θ P)

/-- Squared distance from `A` to `fromLocalCoords A θ u v`. -/
theorem norm_fromLocalCoords_sub_sq (A : EuclideanSpace ℝ (Fin 2)) (θ u v : ℝ) :
    ‖fromLocalCoords A θ u v - A‖ ^ 2 = u ^ 2 + v ^ 2 := by
  rw [norm_sub_sq_eq_localCoord_sq A θ, localCoordS_fromLocalCoords, localCoordT_fromLocalCoords]

/-- Squared Euclidean distance between two points given in the same local frame `(A, θ)`. -/
theorem norm_fromLocalCoords_sub_fromLocalCoords_sq (A : EuclideanSpace ℝ (Fin 2))
    (θ u₁ v₁ u₂ v₂ : ℝ) :
    ‖fromLocalCoords A θ u₁ v₁ - fromLocalCoords A θ u₂ v₂‖ ^ 2 =
      (u₁ - u₂) ^ 2 + (v₁ - v₂) ^ 2 := by
  have hsub : fromLocalCoords A θ u₁ v₁ - fromLocalCoords A θ u₂ v₂ =
      (u₁ - u₂) • unitDir θ + (v₁ - v₂) • unitNormal θ := by
    simp only [fromLocalCoords_def]
    rw [sub_smul, sub_smul]
    abel
  rw [hsub, norm_smul_unitDir_add_smul_unitNormal_sq]

/-- Continuity of the longitudinal coordinate functional `localCoordS A θ`. -/
theorem continuous_localCoordS (A : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    Continuous (localCoordS A θ) := by
  unfold localCoordS
  fun_prop

/-- Continuity of the lateral coordinate functional `localCoordT A θ`. -/
theorem continuous_localCoordT (A : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    Continuous (localCoordT A θ) := by
  unfold localCoordT
  fun_prop

/-! ### 3. Reception and bounded-error bearing model -/

/-- Sensor feedback returned by an observation attempt: close-range detection, a normal noisy
bearing angle, or absence of a received signal. -/
inductive ObsFeedback : Type
  /-- Close-range flag triggered when `‖G - A‖ ≤ rNear`, permitting terminal service at `A`. -/
  | closeRange : ObsFeedback
  /-- Normal noisy bearing angle received when `rNear < ‖G - A‖ ≤ R`. -/
  | normal : ℝ → ObsFeedback
  /-- No signal received when `R < ‖G - A‖` (and `rNear < ‖G - A‖`). -/
  | noSignal : ObsFeedback

/-- Whether an `ObsFeedback` value provides usable reception (either a close-range flag or a
normal bearing measurement). -/
def ObsFeedback.isUsable : ObsFeedback → Prop
  | .closeRange => True
  | .normal _ => True
  | .noSignal => False

/-- Unfolding equation for `ObsFeedback.isUsable`. -/
theorem ObsFeedback.isUsable_def (fb : ObsFeedback) :
    fb.isUsable =
      match fb with
      | .closeRange => True
      | .normal _ => True
      | .noSignal => False := by
  rfl

/-- Close-range feedback is usable. -/
@[simp, grind .]
theorem ObsFeedback.isUsable_closeRange : ObsFeedback.closeRange.isUsable := by
  trivial

/-- Normal bearing feedback is usable. -/
@[simp, grind .]
theorem ObsFeedback.isUsable_normal (θ : ℝ) : (ObsFeedback.normal θ).isUsable := by
  trivial

/-- No-signal feedback is not usable. -/
@[simp, grind .]
theorem ObsFeedback.not_isUsable_noSignal : ¬ ObsFeedback.noSignal.isUsable := by
  exact not_false

/-- Feedback is usable if and only if it is not `.noSignal`. -/
@[grind =]
theorem ObsFeedback.isUsable_iff {fb : ObsFeedback} :
    fb.isUsable ↔ fb ≠ .noSignal := by
  cases fb <;> simp

/-- Deterministic sensor feedback model at measurement position `A` for a source at `G`,
close-range threshold `rNear`, reception radius `R`, and additive bearing error `ε`. -/
noncomputable def observe (rNear R : ℝ) (G A : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) : ObsFeedback :=
  if ‖G - A‖ ≤ rNear then .closeRange
  else if ‖G - A‖ ≤ R then .normal (atan2 (G 1 - A 1) (G 0 - A 0) + ε)
  else .noSignal

/-- Unfolding equation for `observe`. -/
theorem observe_def (rNear R : ℝ) (G A : EuclideanSpace ℝ (Fin 2)) (ε : ℝ) :
    observe rNear R G A ε =
      if ‖G - A‖ ≤ rNear then .closeRange
      else if ‖G - A‖ ≤ R then .normal (atan2 (G 1 - A 1) (G 0 - A 0) + ε)
      else .noSignal := by
  rfl

/-- `observe` returns `.closeRange` if and only if `‖G - A‖ ≤ rNear`. -/
theorem observe_eq_closeRange_iff {rNear R : ℝ} {G A : EuclideanSpace ℝ (Fin 2)} {ε : ℝ} :
    observe rNear R G A ε = .closeRange ↔ ‖G - A‖ ≤ rNear := by
  rw [observe_def]
  split_ifs with h₁ h₂ <;> simp [h₁]

/-- `observe` returns `.normal θ` if and only if `rNear < ‖G - A‖ ≤ R` and the noisy bearing
equals `θ`. -/
theorem observe_eq_normal_iff {rNear R : ℝ} {G A : EuclideanSpace ℝ (Fin 2)} {ε θ : ℝ} :
    observe rNear R G A ε = .normal θ ↔
      rNear < ‖G - A‖ ∧ ‖G - A‖ ≤ R ∧ atan2 (G 1 - A 1) (G 0 - A 0) + ε = θ := by
  rw [observe_def]
  split_ifs with h₁ h₂
  · simp [not_lt_of_ge h₁]
  · simp [lt_of_not_ge h₁, h₂]
  · simp [h₂]

/-- `observe` returns `.noSignal` if and only if `max rNear R < ‖G - A‖`. -/
theorem observe_eq_noSignal_iff {rNear R : ℝ} {G A : EuclideanSpace ℝ (Fin 2)} {ε : ℝ} :
    observe rNear R G A ε = .noSignal ↔ max rNear R < ‖G - A‖ := by
  rw [observe_def, max_lt_iff]
  split_ifs with h₁ h₂
  · simp [not_lt_of_ge h₁]
  · simp [not_lt_of_ge h₂]
  · simp [lt_of_not_ge h₁, lt_of_not_ge h₂]

/-- Observation at `A` yields usable feedback if and only if `‖G - A‖ ≤ max rNear R`. -/
@[simp, grind =]
theorem isUsable_observe_iff {rNear R : ℝ} {G A : EuclideanSpace ℝ (Fin 2)} {ε : ℝ} :
    (observe rNear R G A ε).isUsable ↔ ‖G - A‖ ≤ max rNear R := by
  rw [observe_def, le_max_iff]
  split_ifs with h₁ h₂
  · simp [h₁]
  · simp [h₂]
  · simp [h₁, h₂]

/-- Modulo-`2π` bounded-error bearing consistency between source position `G`, sensor position
`A`, measured bearing `θ`, and angular error bound `α`. -/
def IsConsistentBearing (G A : EuclideanSpace ℝ (Fin 2)) (θ α : ℝ) : Prop :=
  ∃ ε ∈ Set.Icc (-α) α,
    (θ : Real.Angle) = ((atan2 (G 1 - A 1) (G 0 - A 0) + ε : ℝ) : Real.Angle)

/-- Unfolding equation for `IsConsistentBearing`. -/
theorem isConsistentBearing_def (G A : EuclideanSpace ℝ (Fin 2)) (θ α : ℝ) :
    IsConsistentBearing G A θ α ↔
      ∃ ε ∈ Set.Icc (-α) α,
        (θ : Real.Angle) = ((atan2 (G 1 - A 1) (G 0 - A 0) + ε : ℝ) : Real.Angle) := by
  rfl

/-! ### 4. Bearing wedge and exact angular/polar characterizations -/

/-- Closed planar bearing wedge `W = {P | 0 ≤ s(P) ∧ |t(P)| ≤ s(P) tan α}` associated with
sensor position `A`, measured bearing `θ`, and angular error bound `α`. -/
noncomputable def bearingWedge (A : EuclideanSpace ℝ (Fin 2)) (θ α : ℝ) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  {P | 0 ≤ localCoordS A θ P ∧ |localCoordT A θ P| ≤ localCoordS A θ P * Real.tan α}

/-- Unfolding equation for `bearingWedge`. -/
theorem bearingWedge_def (A : EuclideanSpace ℝ (Fin 2)) (θ α : ℝ) :
    bearingWedge A θ α =
      {P | 0 ≤ localCoordS A θ P ∧ |localCoordT A θ P| ≤ localCoordS A θ P * Real.tan α} := by
  rfl

/-- Membership characterization for `bearingWedge A θ α` in local coordinates. -/
@[simp, grind =]
theorem mem_bearingWedge_iff {A : EuclideanSpace ℝ (Fin 2)} {θ α : ℝ}
    {P : EuclideanSpace ℝ (Fin 2)} :
    P ∈ bearingWedge A θ α ↔
      0 ≤ localCoordS A θ P ∧ |localCoordT A θ P| ≤ localCoordS A θ P * Real.tan α := by
  rfl

/-- The apex `A` always belongs to `bearingWedge A θ α`. -/
@[grind .]
theorem self_mem_bearingWedge (A : EuclideanSpace ℝ (Fin 2)) (θ α : ℝ) :
    A ∈ bearingWedge A θ α := by
  simp

/-- The bearing wedge `bearingWedge A θ α` is closed in `ℝ²`. -/
theorem isClosed_bearingWedge (A : EuclideanSpace ℝ (Fin 2)) (θ α : ℝ) :
    IsClosed (bearingWedge A θ α) := by
  rw [bearingWedge_def]
  exact IsClosed.inter
    (isClosed_le continuous_const (continuous_localCoordS A θ))
    (isClosed_le (continuous_localCoordT A θ).abs
      ((continuous_localCoordS A θ).mul continuous_const))

private lemma localCoordS_combo (A : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    {P Q : EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a + b = 1) :
    localCoordS A θ (a • P + b • Q) = a * localCoordS A θ P + b * localCoordS A θ Q := by
  have hsub : a • P + b • Q - A = a • (P - A) + b • (Q - A) := by
    calc
      a • P + b • Q - A = a • P + b • Q - (a + b) • A := by rw [hab, one_smul]
      _ = a • (P - A) + b • (Q - A) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [localCoordS_def, localCoordS_def, localCoordS_def, hsub, inner_add_left,
    real_inner_smul_left, real_inner_smul_left]

private lemma localCoordT_combo (A : EuclideanSpace ℝ (Fin 2)) (θ : ℝ)
    {P Q : EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a + b = 1) :
    localCoordT A θ (a • P + b • Q) = a * localCoordT A θ P + b * localCoordT A θ Q := by
  have hsub : a • P + b • Q - A = a • (P - A) + b • (Q - A) := by
    calc
      a • P + b • Q - A = a • P + b • Q - (a + b) • A := by rw [hab, one_smul]
      _ = a • (P - A) + b • (Q - A) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [localCoordT_def, localCoordT_def, localCoordT_def, hsub, inner_add_left,
    real_inner_smul_left, real_inner_smul_left]

/-- The bearing wedge `bearingWedge A θ α` is convex in `ℝ²`. -/
theorem convex_bearingWedge (A : EuclideanSpace ℝ (Fin 2)) (θ α : ℝ) :
    Convex ℝ (bearingWedge A θ α) := by
  intro P hP Q hQ a b ha hb hab
  rw [mem_bearingWedge_iff] at hP hQ ⊢
  rw [localCoordS_combo A θ hab, localCoordT_combo A θ hab]
  refine ⟨add_nonneg (mul_nonneg ha hP.1) (mul_nonneg hb hQ.1), ?_⟩
  calc
    |a * localCoordT A θ P + b * localCoordT A θ Q|
        ≤ |a * localCoordT A θ P| + |b * localCoordT A θ Q| := abs_add_le _ _
    _ = a * |localCoordT A θ P| + b * |localCoordT A θ Q| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    _ ≤ a * (localCoordS A θ P * Real.tan α) + b * (localCoordS A θ Q * Real.tan α) :=
        add_le_add (mul_le_mul_of_nonneg_left hP.2 ha) (mul_le_mul_of_nonneg_left hQ.2 hb)
    _ = (a * localCoordS A θ P + b * localCoordS A θ Q) * Real.tan α := by ring

/-- When `0 < α < π / 2`, the lateral bound `|t(P)| ≤ s(P) tan α` automatically forces
`0 ≤ s(P)` because `0 < tan α`. -/
theorem localCoordS_nonneg_of_abs_localCoordT_le {A P : EuclideanSpace ℝ (Fin 2)} {θ α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2)
    (ht : |localCoordT A θ P| ≤ localCoordS A θ P * Real.tan α) :
    0 ≤ localCoordS A θ P := by
  have htan : 0 < Real.tan α := Real.tan_pos_of_pos_of_lt_pi_div_two hα₀ hα₁
  exact nonneg_of_mul_nonneg_left ((abs_nonneg _).trans ht) htan

/-- When `0 < α < π / 2`, the bearing wedge equals the intersection of its two lateral closed
half-planes without a separate `0 ≤ s(P)` inequality. -/
theorem bearingWedge_eq_inter_halfPlanes {A : EuclideanSpace ℝ (Fin 2)} {θ α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) :
    bearingWedge A θ α =
      {P | localCoordT A θ P ≤ localCoordS A θ P * Real.tan α} ∩
        {P | -localCoordT A θ P ≤ localCoordS A θ P * Real.tan α} := by
  ext P
  simp only [mem_bearingWedge_iff, Set.mem_inter_iff, Set.mem_ofPred_eq, ← abs_le']
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨localCoordS_nonneg_of_abs_localCoordT_le hα₀ hα₁ h, h⟩⟩

private lemma cos_alpha_le_cos_of_mem_Icc {α ω : ℝ} (hα₁ : α < Real.pi / 2)
    (hω : ω ∈ Set.Icc (-α) α) :
    Real.cos α ≤ Real.cos ω := by
  have habs : |ω| ≤ α := abs_le.mpr hω
  rw [← Real.cos_abs ω]
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨abs_nonneg ω, habs.trans (by linarith [Real.pi_pos])⟩
    ⟨(abs_nonneg ω).trans habs, by linarith [Real.pi_pos]⟩
    habs

/-- Every point `P ∈ bearingWedge A θ α` (with `0 < α < π / 2`) admits a polar representation
`P = A + ‖P - A‖ • unitDir (θ + ω)` with angular offset `ω ∈ [-α, α]`. -/
theorem exists_polar_eq_norm_of_mem_bearingWedge {A P : EuclideanSpace ℝ (Fin 2)} {θ α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) (hP : P ∈ bearingWedge A θ α) :
    ∃ ω ∈ Set.Icc (-α) α, P = A + ‖P - A‖ • unitDir (θ + ω) := by
  by_cases hPA : P = A
  · refine ⟨0, ⟨by linarith, by linarith⟩, ?_⟩
    simp [hPA]
  · rw [mem_bearingWedge_iff] at hP
    set s := localCoordS A θ P
    set t := localCoordT A θ P
    have hnorm_pos : 0 < ‖P - A‖ := norm_sub_pos_iff.mpr hPA
    have hs_pos : 0 < s := by
      rcases hP.1.eq_or_lt with hs0 | hs_pos
      · exfalso
        have ht0 : t = 0 := abs_nonpos_iff.mp (by simpa [← hs0] using hP.2)
        have hsq : ‖P - A‖ ^ 2 = 0 := by
          rw [norm_sub_sq_eq_localCoord_sq A θ P]
          change s ^ 2 + t ^ 2 = 0
          rw [← hs0, ht0]
          ring
        exact hnorm_pos.ne' (sq_eq_zero_iff.mp hsq)
      · exact hs_pos
    let ω := Real.arctan (t / s)
    have hdiv : -Real.tan α ≤ t / s ∧ t / s ≤ Real.tan α := by
      rw [← abs_le, abs_div, abs_of_pos hs_pos, div_le_iff₀ hs_pos, mul_comm]
      exact hP.2
    have hω_mem : ω ∈ Set.Icc (-α) α := by
      have htan_lo : -α = Real.arctan (-Real.tan α) := by
        rw [← Real.tan_neg, Real.arctan_tan (by linarith) (by linarith)]
      have htan_hi : α = Real.arctan (Real.tan α) :=
        (Real.arctan_tan (by linarith) hα₁).symm
      exact ⟨htan_lo ▸ Real.arctan_mono hdiv.1, htan_hi ▸ Real.arctan_mono hdiv.2⟩
    have hsqrt : √(1 + (t / s) ^ 2) = ‖P - A‖ / s := by
      have h1 : 1 + (t / s) ^ 2 = ‖P - A‖ ^ 2 / s ^ 2 := by
        rw [norm_sub_sq_eq_localCoord_sq A θ P]
        change 1 + (t / s) ^ 2 = (s ^ 2 + t ^ 2) / s ^ 2
        field_simp [hs_pos.ne']
      rw [h1, Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hs_pos.le]
    have hcos : ‖P - A‖ * Real.cos ω = s := by
      rw [Real.cos_arctan, hsqrt]
      field_simp [hs_pos.ne', hnorm_pos.ne']
    have hsin : ‖P - A‖ * Real.sin ω = t := by
      rw [Real.sin_arctan, hsqrt]
      field_simp [hs_pos.ne', hnorm_pos.ne']
    refine ⟨ω, hω_mem, ?_⟩
    rw [add_smul_unitDir_add_eq_fromLocalCoords, hcos, hsin, fromLocalCoords_localCoord]

/-- Polar-ray characterization of `bearingWedge A θ α` for `0 < α < π / 2`. -/
theorem mem_bearingWedge_iff_exists_polar {A P : EuclideanSpace ℝ (Fin 2)} {θ α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) :
    P ∈ bearingWedge A θ α ↔
      ∃ r ≥ (0 : ℝ), ∃ ω ∈ Set.Icc (-α) α, P = A + r • unitDir (θ + ω) := by
  constructor
  · intro hP
    obtain ⟨ω, hω, hEq⟩ := exists_polar_eq_norm_of_mem_bearingWedge hα₀ hα₁ hP
    exact ⟨‖P - A‖, norm_nonneg _, ω, hω, hEq⟩
  · rintro ⟨r, hr, ω, hω, rfl⟩
    have hcos_pos : 0 < Real.cos ω :=
      (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα₁⟩).trans_le
        (cos_alpha_le_cos_of_mem_Icc hα₁ hω)
    have htan_abs : |Real.sin ω| ≤ Real.cos ω * Real.tan α := by
      have habs : |ω| ≤ α := abs_le.mpr hω
      have hcos_abs : Real.cos |ω| = Real.cos ω := Real.cos_abs ω
      have hsin_abs : |Real.sin ω| = Real.sin |ω| := by
        rcases le_total 0 ω with h0 | h0
        · rw [abs_of_nonneg h0, abs_of_nonneg]
          exact Real.sin_nonneg_of_nonneg_of_le_pi h0 (by linarith [hω.2, Real.pi_pos])
        · have hsin_nonpos : Real.sin (-ω) ≥ 0 :=
            Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr h0)
              (by linarith [hω.1, Real.pi_pos])
          rw [abs_of_nonpos h0, ← abs_neg (Real.sin ω), ← Real.sin_neg, abs_of_nonneg hsin_nonpos]
      have htan_le : Real.tan |ω| ≤ Real.tan α :=
        Real.strictMonoOn_tan.monotoneOn
          ⟨by linarith [abs_nonneg ω, Real.pi_pos], lt_of_le_of_lt habs hα₁⟩
          ⟨by linarith [Real.pi_pos], hα₁⟩
          habs
      rw [hsin_abs, ← hcos_abs, ← div_le_iff₀' (hcos_abs.symm ▸ hcos_pos),
        ← Real.tan_eq_sin_div_cos]
      exact htan_le
    rw [mem_bearingWedge_iff, localCoordS_add_smul_unitDir_add, localCoordT_add_smul_unitDir_add]
    refine ⟨mul_nonneg hr hcos_pos.le, ?_⟩
    rw [abs_mul, abs_of_nonneg hr, mul_assoc]
    exact mul_le_mul_of_nonneg_left htan_abs hr

/-- For any `G ≠ A` and `0 < α < π / 2`, membership in the geometric wedge `bearingWedge A θ α`
is equivalent to modulo-`2π` bounded-error bearing consistency `IsConsistentBearing G A θ α`. -/
theorem mem_bearingWedge_iff_isConsistentBearing {G A : EuclideanSpace ℝ (Fin 2)} {θ α : ℝ}
    (hGA : G ≠ A) (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) :
    G ∈ bearingWedge A θ α ↔ IsConsistentBearing G A θ α := by
  set φ := atan2 (G 1 - A 1) (G 0 - A 0)
  have hsubφ : G - A = ‖G - A‖ • unitDir φ := sub_eq_norm_smul_unitDir_atan2 hGA
  have hnorm_ne : ‖G - A‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hGA)
  constructor
  · intro hG
    obtain ⟨ω, hω, hEq⟩ := exists_polar_eq_norm_of_mem_bearingWedge hα₀ hα₁ hG
    have hsubω : G - A = ‖G - A‖ • unitDir (θ + ω) := (eq_sub_of_add_eq' hEq.symm).symm
    have hdir : unitDir φ = unitDir (θ + ω) :=
      smul_right_inj hnorm_ne |>.mp (hsubφ.symm.trans hsubω)
    have hcos : Real.cos φ = Real.cos (θ + ω) := by
      simpa using congrArg (fun P : EuclideanSpace ℝ (Fin 2) ↦ P 0) hdir
    have hsin : Real.sin φ = Real.sin (θ + ω) := by
      simpa using congrArg (fun P : EuclideanSpace ℝ (Fin 2) ↦ P 1) hdir
    have hang : (φ : Real.Angle) = ((θ + ω : ℝ) : Real.Angle) :=
      Real.Angle.cos_sin_inj hcos hsin
    refine ⟨-ω, ⟨neg_le_neg hω.2, neg_le.mp hω.1⟩, ?_⟩
    rw [Real.Angle.coe_add, Real.Angle.coe_neg, hang, Real.Angle.coe_add]
    abel
  · rintro ⟨ε, hε, hang⟩
    have hω_mem : -ε ∈ Set.Icc (-α) α := ⟨neg_le_neg hε.2, neg_le.mp hε.1⟩
    have hang' : ((θ + -ε : ℝ) : Real.Angle) = (φ : Real.Angle) := by
      rw [Real.Angle.coe_add, Real.Angle.coe_neg, hang, Real.Angle.coe_add]
      abel
    have hcos : Real.cos (θ + -ε) = Real.cos φ := by
      simpa only [Real.Angle.cos_coe] using congrArg Real.Angle.cos hang'
    have hsin : Real.sin (θ + -ε) = Real.sin φ := by
      simpa only [Real.Angle.sin_coe] using congrArg Real.Angle.sin hang'
    have hdir : unitDir (θ + -ε) = unitDir φ := by
      rw [unitDir_def, unitDir_def, hcos, hsin]
    rw [mem_bearingWedge_iff_exists_polar hα₀ hα₁]
    refine ⟨‖G - A‖, norm_nonneg _, -ε, hω_mem, ?_⟩
    rw [hdir, ← hsubφ, add_sub_cancel]

/-- Any point `G` in `bearingWedge A θ α` (with `0 < α < π / 2`) outside the close-range ball
(`0 ≤ rNear < ‖G - A‖`) satisfies `rNear * cos α < localCoordS A θ G`. -/
theorem localCoordS_gt_mul_cos_of_mem_bearingWedge {A G : EuclideanSpace ℝ (Fin 2)}
    {θ α rNear : ℝ} (hG : G ∈ bearingWedge A θ α) (hr₀ : 0 ≤ rNear) (hr : rNear < ‖G - A‖)
    (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) :
    rNear * Real.cos α < localCoordS A θ G := by
  obtain ⟨ω, hω, hEq⟩ := exists_polar_eq_norm_of_mem_bearingWedge hα₀ hα₁ hG
  have hcos_le : Real.cos α ≤ Real.cos ω := cos_alpha_le_cos_of_mem_Icc hα₁ hω
  have hcos_pos : 0 < Real.cos ω :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hα₁⟩).trans_le hcos_le
  have hs : localCoordS A θ G = ‖G - A‖ * Real.cos ω := by
    conv_lhs => rw [hEq]
    exact localCoordS_add_smul_unitDir_add A θ ‖G - A‖ ω
  rw [hs]
  calc
    rNear * Real.cos α ≤ rNear * Real.cos ω := mul_le_mul_of_nonneg_left hcos_le hr₀
    _ < ‖G - A‖ * Real.cos ω := mul_lt_mul_of_pos_right hr hcos_pos

/-- Soundness specification of a normal bearing reading `observe rNear R G A ε = .normal θ`
under bounded error `|ε| ≤ α` (`0 < α < π / 2`) and `0 ≤ rNear`: the range bounds
`rNear < ‖G - A‖ ≤ R`, wedge membership `G ∈ bearingWedge A θ α`, and the longitudinal lower
bound `rNear * cos α < localCoordS A θ G` all hold. -/
theorem observe_normal_spec {rNear R : ℝ} {G A : EuclideanSpace ℝ (Fin 2)} {ε θ α : ℝ}
    (hobs : observe rNear R G A ε = .normal θ) (hr₀ : 0 ≤ rNear) (hε : |ε| ≤ α)
    (hα₀ : 0 < α) (hα₁ : α < Real.pi / 2) :
    rNear < ‖G - A‖ ∧ ‖G - A‖ ≤ R ∧ G ∈ bearingWedge A θ α ∧
      rNear * Real.cos α < localCoordS A θ G := by
  obtain ⟨hr, hR, hθ⟩ := observe_eq_normal_iff.mp hobs
  have hGA : G ≠ A := norm_sub_pos_iff.mp (hr₀.trans_lt hr)
  have hcons : IsConsistentBearing G A θ α :=
    ⟨ε, abs_le.mp hε, congrArg (fun x : ℝ ↦ (x : Real.Angle)) hθ.symm⟩
  have hG : G ∈ bearingWedge A θ α :=
    (mem_bearingWedge_iff_isConsistentBearing hGA hα₀ hα₁).mpr hcons
  exact ⟨hr, hR, hG, localCoordS_gt_mul_cos_of_mem_bearingWedge hG hr₀ hr hα₀ hα₁⟩

end BearingLocalization

end
