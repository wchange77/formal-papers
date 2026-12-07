module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Kenwright, "A Survey on
   Dual-Quaternions", arXiv:2303.14765, https://arxiv.org/abs/2303.14765v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14765.Algebra
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Plücker Line Coordinates, Screw Parameters, and Mozzi–Chasles Action

This module formalizes Plücker coordinates for oriented lines in `ℝ^3`, screw-parameter
representations of unit dual quaternions, mutual conversions between unit dual quaternions and
screw parameters, an unconditional canonical screw decomposition for all unit dual quaternions
(including pure translations and antipodal lifts `±1`), and the Mozzi–Chasles geometric screw-axis
action under standard Lean axioms.

## Main declarations

* `pluckerMoment`, `pluckerCoords`, `IsUnitPluckerLine`, `pluckerOriginFoot`: Plücker line
  coordinates `(l, m)` with `m = p × l`, shift invariance along the line
  (`pluckerMoment_add_smul`, `pluckerMoment_eq_iff`), and the canonical closest point to the
  origin (`pluckerMoment_pluckerOriginFoot`, `pluckerOriginFoot_unique`).
* `ScrewParams`, `ScrewParams.IsNormalized`, `ScrewParams.IsPrincipalRotational`: four-component
  screw parameter bundles `(θ, d, l, m)` and their normalized and principal rotational loci.
* `screwToDualQuat`, `screwToDualQuat_mem_unitary`, `screwToUnitaryDualQuat`: forward map from
  screw parameters to `ℍ[ℝ[ε]]` and proof that normalized screws land on Study's quadric
  `unitary ℍ[ℝ[ε]]`.
* `dualQuatToScrew`, `isPrincipalRotational_dualQuatToScrew`,
  `screwToDualQuat_dualQuatToScrew`, `dualQuatToScrew_screwToDualQuat`, `screwRotEquiv`: inverse
  extraction map and exact mutual bijection between principal rotational screw parameters and
  non-translational unit dual quaternions.
* `canonicalScrew`, `isNormalized_canonicalScrew`, `screwToDualQuat_canonicalScrew`,
  `canonicalScrew_eq_dualQuatToScrew`, `theta_canonicalScrew_mem_Icc`: unconditional total screw
  extraction for every `ζ : unitary ℍ[ℝ[ε]]`, including pure translations and `±1`.
* `translationVec_screwToUnitaryDualQuat`, `transformPoint_screwToUnitaryDualQuat`,
  `transformPoint_screw_axis_shift`, `screw_helical_benchmark`: Mozzi–Chasles rigid-screw axis
  action theorem and a concrete off-origin helical motion benchmark.

## Source correspondence

Formalized from `paper.tex` (`arXiv:2303.14765v1`):

* Section 2.2 ("Plücker Coordinates"): `pluckerMoment`, `pluckerCoords`, `IsUnitPluckerLine`,
  `inner_pluckerMoment`, `isUnitPluckerLine_pluckerMoment`, `pluckerMoment_add_smul`,
  `pluckerMoment_eq_iff`, `pluckerOriginFoot`, `inner_pluckerOriginFoot`,
  `pluckerMoment_pluckerOriginFoot`, `pluckerOriginFoot_unique`, `norm_pluckerOriginFoot`.
* Section 2.2 ("Convert dual-quaternion to screw-parameters", Equations 3–4): `ScrewParams`,
  `ScrewParams.IsNormalized`, `ScrewParams.IsPrincipalRotational`, `dualQuatToScrew`,
  `isPrincipalRotational_dualQuatToScrew`, `screwToDualQuat_dualQuatToScrew`, `screwRotEquiv`.
* Section 2.2 ("Convert screw-parameters to dual-quaternion", Equation 5): `screwToDualQuat`,
  `screwToDualQuat_mem_unitary`, `screwToUnitaryDualQuat`, `dualQuatToScrew_screwToDualQuat`,
  `canonicalScrew`, `translationVec_screwToUnitaryDualQuat`,
  `transformPoint_screwToUnitaryDualQuat`, `transformPoint_screw_axis_shift`,
  `screw_helical_benchmark`.

## Formalization Notes

None.
-/

public section

open TrivSqZeroExt DualNumber
open scoped InnerProductSpace Matrix Quaternion

namespace Papers.arxiv_2303_14765

/-! ### 1. Plücker Line Coordinates -/

section PluckerCoordinates

private lemma inner_fin3_coords (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial]
  ring

private lemma norm_sq_fin3_coords (u : EuclideanSpace ℝ (Fin 3)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin3_coords]
  ring

private lemma norm_std_basis_e0 :
    ‖(WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [norm_sq_fin3_coords]
    norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 ![1, 0, 0] : EuclideanSpace ℝ (Fin 3))]

private lemma norm_std_basis_e2 :
    ‖(WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ = 1 := by
  have hsq : ‖(WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3))‖ ^ 2 = 1 := by
    rw [norm_sq_fin3_coords]
    norm_num
  nlinarith [norm_nonneg (WithLp.toLp 2 ![0, 0, 1] : EuclideanSpace ℝ (Fin 3))]

/-- Plücker moment vector `p × l` for a point `p` on an oriented line with direction `l`. -/
noncomputable def pluckerMoment (p l : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  cross3 p l

/-- Explicit definition of `pluckerMoment`. -/
theorem pluckerMoment_def (p l : EuclideanSpace ℝ (Fin 3)) :
    pluckerMoment p l = cross3 p l := by
  rfl

/-- Plücker moment at the origin is zero. -/
@[simp, grind =]
theorem pluckerMoment_zero_left (l : EuclideanSpace ℝ (Fin 3)) : pluckerMoment 0 l = 0 := by
  rw [pluckerMoment_def, cross3_zero_left]

/-- Plücker moment along the zero direction vector is zero. -/
@[simp, grind =]
theorem pluckerMoment_zero_right (p : EuclideanSpace ℝ (Fin 3)) : pluckerMoment p 0 = 0 := by
  rw [pluckerMoment_def, cross3_zero_right]

/-- Plücker moment of `l` with itself is zero. -/
@[simp, grind =]
theorem pluckerMoment_self (l : EuclideanSpace ℝ (Fin 3)) : pluckerMoment l l = 0 := by
  rw [pluckerMoment_def, cross3_self]

/-- Left additivity of `pluckerMoment`. -/
theorem pluckerMoment_add_left (p q l : EuclideanSpace ℝ (Fin 3)) :
    pluckerMoment (p + q) l = pluckerMoment p l + pluckerMoment q l := by
  rw [pluckerMoment_def, pluckerMoment_def, pluckerMoment_def, cross3_add_left]

/-- Left scalar linearity of `pluckerMoment`. -/
theorem pluckerMoment_smul_left (s : ℝ) (p l : EuclideanSpace ℝ (Fin 3)) :
    pluckerMoment (s • p) l = s • pluckerMoment p l := by
  rw [pluckerMoment_def, pluckerMoment_def, cross3_smul_left]

/-- Six Plücker coordinates `(l, p × l)` of the oriented line through `p` with direction `l`. -/
noncomputable def pluckerCoords (p l : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) :=
  (l, pluckerMoment p l)

/-- Explicit definition of `pluckerCoords`. -/
theorem pluckerCoords_def (p l : EuclideanSpace ℝ (Fin 3)) :
    pluckerCoords p l = (l, pluckerMoment p l) := by
  rfl

/-- Direction component of `pluckerCoords p l` is `l`. -/
@[simp, grind =]
theorem fst_pluckerCoords (p l : EuclideanSpace ℝ (Fin 3)) : (pluckerCoords p l).1 = l := by
  rfl

/-- Moment component of `pluckerCoords p l` is `pluckerMoment p l`. -/
@[simp, grind =]
theorem snd_pluckerCoords (p l : EuclideanSpace ℝ (Fin 3)) :
    (pluckerCoords p l).2 = pluckerMoment p l := by
  rfl

/-- Predicate characterizing normalized Plücker line coordinates: `‖l‖ = 1` and `⟪l, m⟫_ℝ = 0`. -/
def IsUnitPluckerLine (l m : EuclideanSpace ℝ (Fin 3)) : Prop :=
  ‖l‖ = 1 ∧ ⟪l, m⟫_ℝ = 0

/-- Explicit definition of `IsUnitPluckerLine`. -/
theorem isUnitPluckerLine_def (l m : EuclideanSpace ℝ (Fin 3)) :
    IsUnitPluckerLine l m ↔ ‖l‖ = 1 ∧ ⟪l, m⟫_ℝ = 0 := by
  rfl

/-- Characterization of `IsUnitPluckerLine` by unit norm of `l` and orthogonality to `m`. -/
@[simp, grind =]
theorem isUnitPluckerLine_iff (l m : EuclideanSpace ℝ (Fin 3)) :
    IsUnitPluckerLine l m ↔ ‖l‖ = 1 ∧ ⟪l, m⟫_ℝ = 0 := by
  rfl

/-- Unit direction of a normalized Plücker line. -/
theorem IsUnitPluckerLine.norm_eq_one {l m : EuclideanSpace ℝ (Fin 3)}
    (h : IsUnitPluckerLine l m) : ‖l‖ = 1 :=
  h.1

/-- Orthogonality of direction and moment for a normalized Plücker line. -/
theorem IsUnitPluckerLine.inner_eq_zero {l m : EuclideanSpace ℝ (Fin 3)}
    (h : IsUnitPluckerLine l m) : ⟪l, m⟫_ℝ = 0 :=
  h.2

/-- The direction vector of a normalized Plücker line is nonzero. -/
theorem IsUnitPluckerLine.ne_zero {l m : EuclideanSpace ℝ (Fin 3)}
    (h : IsUnitPluckerLine l m) : l ≠ 0 := by
  intro h0
  have hn := h.1
  rw [h0, norm_zero] at hn
  norm_num at hn

/-- The Plücker moment `pluckerMoment p l` is always orthogonal to the direction `l`. -/
@[simp, grind =]
theorem inner_pluckerMoment (p l : EuclideanSpace ℝ (Fin 3)) :
    ⟪l, pluckerMoment p l⟫_ℝ = 0 := by
  rw [pluckerMoment_def, inner_cross3_right]

/-- The Plücker moment `pluckerMoment p l` is orthogonal to the base point `p`. -/
@[simp, grind =]
theorem inner_point_pluckerMoment (p l : EuclideanSpace ℝ (Fin 3)) :
    ⟪p, pluckerMoment p l⟫_ℝ = 0 := by
  rw [pluckerMoment_def, inner_cross3_left]

/-- Any point `p` paired with a unit direction `l` yields normalized Plücker line coordinates. -/
theorem isUnitPluckerLine_pluckerMoment {l : EuclideanSpace ℝ (Fin 3)} (hl : ‖l‖ = 1)
    (p : EuclideanSpace ℝ (Fin 3)) : IsUnitPluckerLine l (pluckerMoment p l) :=
  ⟨hl, inner_pluckerMoment p l⟩

/-- Shifting `p` along the line direction `l` leaves `pluckerMoment p l` invariant. -/
@[simp, grind =]
theorem pluckerMoment_add_smul (p l : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    pluckerMoment (p + s • l) l = pluckerMoment p l := by
  rw [pluckerMoment_def, cross3_add_left, cross3_smul_left, cross3_self, smul_zero, add_zero,
    ← pluckerMoment_def]

/-- Shifting `p` along `-l` leaves `pluckerMoment p l` invariant. -/
@[simp, grind =]
theorem pluckerMoment_sub_smul (p l : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    pluckerMoment (p - s • l) l = pluckerMoment p l := by
  rw [sub_eq_add_neg, ← neg_smul, pluckerMoment_add_smul]

/-- Shifting `p` along `l` leaves all six Plücker coordinates `pluckerCoords p l` invariant. -/
@[simp, grind =]
theorem pluckerCoords_add_smul (p l : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    pluckerCoords (p + s • l) l = pluckerCoords p l := by
  rw [pluckerCoords_def, pluckerCoords_def, pluckerMoment_add_smul]

/-- Two points `p, q` generate the same Plücker moment with nonzero direction `l` if and only if
`q` lies on the affine line `p + ℝ • l`. -/
theorem pluckerMoment_eq_iff {p q l : EuclideanSpace ℝ (Fin 3)} (hl : l ≠ 0) :
    pluckerMoment p l = pluckerMoment q l ↔ ∃ s : ℝ, q = p + s • l := by
  constructor
  · intro hpq
    have hsub : cross3 (q - p) l = 0 := by
      rw [sub_eq_add_neg, cross3_add_left, cross3_neg_left, ← pluckerMoment_def,
        ← pluckerMoment_def, ← hpq, add_neg_cancel]
    have hbac := cross3_cross3 l (q - p) l
    rw [hsub, cross3_zero_right] at hbac
    have hll : ⟪l, l⟫_ℝ ≠ 0 := by
      rw [real_inner_self_eq_norm_sq]
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hl)
    refine ⟨⟪l, q - p⟫_ℝ / ⟪l, l⟫_ℝ, ?_⟩
    have hsmul : ⟪l, l⟫_ℝ • (q - p) = ⟪l, q - p⟫_ℝ • l := by
      exact sub_eq_zero.mp hbac.symm
    have hqp : q - p = (⟪l, q - p⟫_ℝ / ⟪l, l⟫_ℝ) • l := by
      calc q - p = (⟪l, l⟫_ℝ)⁻¹ • (⟪l, l⟫_ℝ • (q - p)) := by
            rw [smul_smul, inv_mul_cancel₀ hll, one_smul]
        _ = (⟪l, l⟫_ℝ)⁻¹ • (⟪l, q - p⟫_ℝ • l) := by rw [hsmul]
        _ = (⟪l, q - p⟫_ℝ / ⟪l, l⟫_ℝ) • l := by rw [smul_smul, div_eq_inv_mul]
    exact sub_eq_iff_eq_add'.mp hqp
  · rintro ⟨s, rfl⟩
    exact (pluckerMoment_add_smul p l s).symm

/-- Canonical foot point `l × m` on a Plücker line `(l, m)`, equal to the point on the line
closest to the origin when `IsUnitPluckerLine l m`. -/
noncomputable def pluckerOriginFoot (l m : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  cross3 l m

/-- Explicit definition of `pluckerOriginFoot`. -/
theorem pluckerOriginFoot_def (l m : EuclideanSpace ℝ (Fin 3)) :
    pluckerOriginFoot l m = cross3 l m := by
  rfl

/-- The foot point `pluckerOriginFoot l m` is orthogonal to the direction `l`. -/
@[simp, grind =]
theorem inner_pluckerOriginFoot (l m : EuclideanSpace ℝ (Fin 3)) :
    ⟪l, pluckerOriginFoot l m⟫_ℝ = 0 := by
  rw [pluckerOriginFoot_def, inner_cross3_left]

/-- The foot point `pluckerOriginFoot l m` is orthogonal to the moment `m`. -/
@[simp, grind =]
theorem inner_moment_pluckerOriginFoot (l m : EuclideanSpace ℝ (Fin 3)) :
    ⟪m, pluckerOriginFoot l m⟫_ℝ = 0 := by
  rw [pluckerOriginFoot_def, inner_cross3_right]

/-- For any normalized Plücker line `(l, m)`, the foot point `pluckerOriginFoot l m` generates
moment `m`. -/
theorem pluckerMoment_pluckerOriginFoot {l m : EuclideanSpace ℝ (Fin 3)}
    (h : IsUnitPluckerLine l m) : pluckerMoment (pluckerOriginFoot l m) l = m := by
  rw [pluckerMoment_def, pluckerOriginFoot_def, cross3_cross3_left, real_inner_self_eq_norm_sq,
    h.1, one_pow, one_smul, real_inner_comm, h.2, zero_smul, sub_zero]

/-- For any point `p` and unit direction `l`, `pluckerOriginFoot l (pluckerMoment p l)` equals the
component `p - ⟪l, p⟫_ℝ • l` orthogonal to `l`. -/
theorem pluckerOriginFoot_pluckerMoment {p l : EuclideanSpace ℝ (Fin 3)} (hl : ‖l‖ = 1) :
    pluckerOriginFoot l (pluckerMoment p l) = p - ⟪l, p⟫_ℝ • l := by
  rw [pluckerOriginFoot_def, pluckerMoment_def, cross3_cross3, real_inner_self_eq_norm_sq, hl,
    one_pow, one_smul]

/-- Uniqueness of the origin foot point: the unique point `p` on the Plücker line `(l, m)`
orthogonal to the unit direction `l` is `pluckerOriginFoot l m`. -/
theorem pluckerOriginFoot_unique {p l m : EuclideanSpace ℝ (Fin 3)} (hl : ‖l‖ = 1)
    (hp : pluckerMoment p l = m) (ho : ⟪l, p⟫_ℝ = 0) : p = pluckerOriginFoot l m := by
  rw [← hp, pluckerOriginFoot_pluckerMoment hl, ho, zero_smul, sub_zero]

/-- Euclidean norm of the origin foot point `pluckerOriginFoot l m` equals `‖m‖` for any normalized
Plücker line `(l, m)`. -/
theorem norm_pluckerOriginFoot {l m : EuclideanSpace ℝ (Fin 3)} (h : IsUnitPluckerLine l m) :
    ‖pluckerOriginFoot l m‖ = ‖m‖ := by
  have hlag := norm_cross3_sq_add_inner_sq l m
  rw [h.1, one_pow, one_mul, h.2, zero_pow two_ne_zero, add_zero, ← pluckerOriginFoot_def] at hlag
  nlinarith [norm_nonneg (pluckerOriginFoot l m), norm_nonneg m]

/-- Minimum-norm property: `pluckerOriginFoot l m` has norm at most that of any point `p` on the
Plücker line `(l, m)`. -/
theorem norm_pluckerOriginFoot_le {p l m : EuclideanSpace ℝ (Fin 3)} (h : IsUnitPluckerLine l m)
    (hp : pluckerMoment p l = m) : ‖pluckerOriginFoot l m‖ ≤ ‖p‖ := by
  have hfoot : pluckerOriginFoot l m = p - ⟪l, p⟫_ℝ • l := by
    rw [← hp]
    exact pluckerOriginFoot_pluckerMoment h.1
  have hp_eq : p = pluckerOriginFoot l m + ⟪l, p⟫_ℝ • l := by
    rw [hfoot]
    abel
  have horth : ⟪pluckerOriginFoot l m, l⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact inner_pluckerOriginFoot l m
  have hsq : ‖p‖ ^ 2 = ‖pluckerOriginFoot l m‖ ^ 2 + ⟪l, p⟫_ℝ ^ 2 := by
    conv_lhs => rw [hp_eq]
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      real_inner_smul_left, real_inner_smul_left, real_inner_smul_right, real_inner_smul_right,
      horth, inner_pluckerOriginFoot, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      h.1, one_pow]
    ring
  have hle : ‖pluckerOriginFoot l m‖ ^ 2 ≤ ‖p‖ ^ 2 := by
    linarith [sq_nonneg ⟪l, p⟫_ℝ]
  nlinarith [norm_nonneg (pluckerOriginFoot l m), norm_nonneg p]

end PluckerCoordinates

/-! ### 2. Screw Parameters and Screw-to-Dual-Quaternion Conversion -/

section ScrewParamsAndForward

/-- Screw-parameter tuple `(θ, d, l, m)` consisting of rotation angle `theta`, axial pitch
`pitch`, line direction `dir`, and line moment `moment`. -/
@[ext]
structure ScrewParams where
  /-- Rotation angle `θ` around the screw axis. -/
  theta : ℝ
  /-- Translation distance (pitch) `d` along the screw axis. -/
  pitch : ℝ
  /-- Direction vector `l` of the screw axis. -/
  dir : EuclideanSpace ℝ (Fin 3)
  /-- Moment vector `m` of the screw axis. -/
  moment : EuclideanSpace ℝ (Fin 3)

/-- A screw-parameter tuple is normalized when `(s.dir, s.moment)` forms normalized Plücker line
coordinates (`‖s.dir‖ = 1` and `⟪s.dir, s.moment⟫_ℝ = 0`). -/
def ScrewParams.IsNormalized (s : ScrewParams) : Prop :=
  IsUnitPluckerLine s.dir s.moment

/-- Explicit definition of `ScrewParams.IsNormalized`. -/
theorem ScrewParams.isNormalized_def (s : ScrewParams) :
    s.IsNormalized ↔ IsUnitPluckerLine s.dir s.moment := by
  rfl

/-- Characterization of `ScrewParams.IsNormalized` in terms of `s.dir` and `s.moment`. -/
@[grind =]
theorem ScrewParams.isNormalized_iff (s : ScrewParams) :
    s.IsNormalized ↔ IsUnitPluckerLine s.dir s.moment := by
  rfl

/-- Principal rotational screw locus: normalized screw parameters with angle `θ ∈ (0, 2π)`. -/
def ScrewParams.IsPrincipalRotational (s : ScrewParams) : Prop :=
  s.IsNormalized ∧ s.theta ∈ Set.Ioo 0 (2 * Real.pi)

/-- Explicit definition of `ScrewParams.IsPrincipalRotational`. -/
theorem ScrewParams.isPrincipalRotational_def (s : ScrewParams) :
    s.IsPrincipalRotational ↔ s.IsNormalized ∧ s.theta ∈ Set.Ioo 0 (2 * Real.pi) := by
  rfl

/-- Characterization of `ScrewParams.IsPrincipalRotational`. -/
@[grind =]
theorem ScrewParams.isPrincipalRotational_iff (s : ScrewParams) :
    s.IsPrincipalRotational ↔ s.IsNormalized ∧ s.theta ∈ Set.Ioo 0 (2 * Real.pi) := by
  rfl

/-- Normalized Plücker property of a principal rotational screw. -/
theorem ScrewParams.IsPrincipalRotational.isNormalized {s : ScrewParams}
    (h : s.IsPrincipalRotational) : s.IsNormalized :=
  h.1

/-- Rotation angle bounds `(0, 2π)` of a principal rotational screw. -/
theorem ScrewParams.IsPrincipalRotational.theta_mem {s : ScrewParams}
    (h : s.IsPrincipalRotational) : s.theta ∈ Set.Ioo 0 (2 * Real.pi) :=
  h.2

/-- Convert screw parameters `s = (θ, d, l, m)` into a dual quaternion in `ℍ[ℝ[ε]]`:
`w_r = cos(θ/2)`, `v_r = sin(θ/2) • l`, `w_d = -(d/2) sin(θ/2)`, and
`v_d = sin(θ/2) • m + ((d/2) cos(θ/2)) • l`. -/
noncomputable def screwToDualQuat (s : ScrewParams) : ℍ[ℝ[ε]] :=
  dualQuatMk
    (Quaternion.mkVec (Real.cos (s.theta / 2)) (Real.sin (s.theta / 2) • s.dir))
    (Quaternion.mkVec (-(s.pitch / 2) * Real.sin (s.theta / 2))
      (Real.sin (s.theta / 2) • s.moment + ((s.pitch / 2) * Real.cos (s.theta / 2)) • s.dir))

/-- Explicit definition of `screwToDualQuat`. -/
theorem screwToDualQuat_def (s : ScrewParams) :
    screwToDualQuat s =
      dualQuatMk
        (Quaternion.mkVec (Real.cos (s.theta / 2)) (Real.sin (s.theta / 2) • s.dir))
        (Quaternion.mkVec (-(s.pitch / 2) * Real.sin (s.theta / 2))
          (Real.sin (s.theta / 2) • s.moment +
            ((s.pitch / 2) * Real.cos (s.theta / 2)) • s.dir)) := by
  rfl

/-- Primal quaternion part of `screwToDualQuat s`. -/
@[grind =]
theorem primalPart_screwToDualQuat (s : ScrewParams) :
    primalPart (screwToDualQuat s) =
      Quaternion.mkVec (Real.cos (s.theta / 2)) (Real.sin (s.theta / 2) • s.dir) := by
  rw [screwToDualQuat_def, primalPart_dualQuatMk]

/-- Dual quaternion part of `screwToDualQuat s`. -/
@[grind =]
theorem dualPart_screwToDualQuat (s : ScrewParams) :
    dualPart (screwToDualQuat s) =
      Quaternion.mkVec (-(s.pitch / 2) * Real.sin (s.theta / 2))
        (Real.sin (s.theta / 2) • s.moment + ((s.pitch / 2) * Real.cos (s.theta / 2)) • s.dir) := by
  rw [screwToDualQuat_def, dualPart_dualQuatMk]

/-- Scalar primal part of `screwToDualQuat s` is `Real.cos (s.theta / 2)`. -/
@[simp, grind =]
theorem re_primalPart_screwToDualQuat (s : ScrewParams) :
    (primalPart (screwToDualQuat s)).re = Real.cos (s.theta / 2) := by
  rw [primalPart_screwToDualQuat, Quaternion.re_mkVec]

/-- Vector primal part of `screwToDualQuat s` is `Real.sin (s.theta / 2) • s.dir`. -/
@[simp, grind =]
theorem vecPart_primalPart_screwToDualQuat (s : ScrewParams) :
    (primalPart (screwToDualQuat s)).vecPart = Real.sin (s.theta / 2) • s.dir := by
  rw [primalPart_screwToDualQuat, Quaternion.vecPart_mkVec]

/-- Scalar dual part of `screwToDualQuat s` is `-(s.pitch / 2 * Real.sin (s.theta / 2))`. -/
@[simp, grind =]
theorem re_dualPart_screwToDualQuat (s : ScrewParams) :
    (dualPart (screwToDualQuat s)).re = -(s.pitch / 2 * Real.sin (s.theta / 2)) := by
  rw [dualPart_screwToDualQuat, Quaternion.re_mkVec, neg_mul]

/-- Vector dual part of `screwToDualQuat s`. -/
@[simp, grind =]
theorem vecPart_dualPart_screwToDualQuat (s : ScrewParams) :
    (dualPart (screwToDualQuat s)).vecPart =
      Real.sin (s.theta / 2) • s.moment + ((s.pitch / 2) * Real.cos (s.theta / 2)) • s.dir := by
  rw [dualPart_screwToDualQuat, Quaternion.vecPart_mkVec]

/-- The primal quaternion of `screwToDualQuat s` equals
`Quaternion.axisAngleQuat s.dir (s.theta / 2)`. -/
theorem primalPart_screwToDualQuat_eq_axisAngleQuat (s : ScrewParams) :
    primalPart (screwToDualQuat s) = Quaternion.axisAngleQuat s.dir (s.theta / 2) := by
  rw [primalPart_screwToDualQuat, Quaternion.axisAngleQuat_def]

/-- Study's quadric validity: every normalized screw parameter tuple maps under `screwToDualQuat`
into `unitary ℍ[ℝ[ε]]`. -/
theorem screwToDualQuat_mem_unitary {s : ScrewParams} (hs : s.IsNormalized) :
    screwToDualQuat s ∈ unitary ℍ[ℝ[ε]] := by
  rw [mem_unitary_dualQuat_iff, norm_primalPart_eq_one_iff,
    inner_primalPart_dualPart_eq_zero_iff]
  simp only [re_primalPart_screwToDualQuat, vecPart_primalPart_screwToDualQuat,
    re_dualPart_screwToDualQuat, vecPart_dualPart_screwToDualQuat]
  refine ⟨?_, ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, hs.1, mul_one, sq_abs, Real.cos_sq_add_sin_sq]
  · rw [inner_add_right, real_inner_smul_left, real_inner_smul_right,
      real_inner_smul_left, real_inner_smul_right, hs.2, real_inner_self_eq_norm_sq, hs.1,
      one_pow]
    ring

/-- Unitary dual quaternion constructed from normalized screw parameters `s`. -/
noncomputable def screwToUnitaryDualQuat (s : ScrewParams) (hs : s.IsNormalized) :
    unitary ℍ[ℝ[ε]] :=
  ⟨screwToDualQuat s, screwToDualQuat_mem_unitary hs⟩

/-- Explicit definition of `screwToUnitaryDualQuat`. -/
theorem screwToUnitaryDualQuat_def (s : ScrewParams) (hs : s.IsNormalized) :
    screwToUnitaryDualQuat s hs = ⟨screwToDualQuat s, screwToDualQuat_mem_unitary hs⟩ := by
  rfl

/-- Underlying dual quaternion of `screwToUnitaryDualQuat s hs` is `screwToDualQuat s`. -/
@[simp, grind =]
theorem val_screwToUnitaryDualQuat (s : ScrewParams) (hs : s.IsNormalized) :
    (screwToUnitaryDualQuat s hs).val = screwToDualQuat s := by
  rfl

end ScrewParamsAndForward

/-! ### 3. Dual-Quaternion-to-Screw Conversion and Mutual Bijection -/

section DualQuatToScrewAndEquiv

private lemma sqrt_inner_self_eq_norm (v : EuclideanSpace ℝ (Fin 3)) :
    Real.sqrt ⟪v, v⟫_ℝ = ‖v‖ := by
  rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg v)]

/-- Convert a dual quaternion `ζ : ℍ[ℝ[ε]]` into screw parameters `(θ, d, l, m)`. -/
noncomputable def dualQuatToScrew (ζ : ℍ[ℝ[ε]]) : ScrewParams where
  theta := 2 * Real.arccos (primalPart ζ).re
  pitch := -2 * (dualPart ζ).re *
    (Real.sqrt ⟪(primalPart ζ).vecPart, (primalPart ζ).vecPart⟫_ℝ)⁻¹
  dir := (Real.sqrt ⟪(primalPart ζ).vecPart, (primalPart ζ).vecPart⟫_ℝ)⁻¹ •
    (primalPart ζ).vecPart
  moment := (Real.sqrt ⟪(primalPart ζ).vecPart, (primalPart ζ).vecPart⟫_ℝ)⁻¹ •
    ((dualPart ζ).vecPart -
      (((-2 * (dualPart ζ).re *
        (Real.sqrt ⟪(primalPart ζ).vecPart, (primalPart ζ).vecPart⟫_ℝ)⁻¹) *
          (primalPart ζ).re) / 2) •
        ((Real.sqrt ⟪(primalPart ζ).vecPart, (primalPart ζ).vecPart⟫_ℝ)⁻¹ •
          (primalPart ζ).vecPart))

/-- Explicit definition of `dualQuatToScrew`. -/
theorem dualQuatToScrew_def (ζ : ℍ[ℝ[ε]]) :
    dualQuatToScrew ζ =
      { theta := 2 * Real.arccos (primalPart ζ).re
        pitch := -2 * (dualPart ζ).re *
          (Real.sqrt ⟪(primalPart ζ).vecPart, (primalPart ζ).vecPart⟫_ℝ)⁻¹
        dir := (Real.sqrt ⟪(primalPart ζ).vecPart, (primalPart ζ).vecPart⟫_ℝ)⁻¹ •
          (primalPart ζ).vecPart
        moment := (Real.sqrt ⟪(primalPart ζ).vecPart, (primalPart ζ).vecPart⟫_ℝ)⁻¹ •
          ((dualPart ζ).vecPart -
            (((-2 * (dualPart ζ).re *
              (Real.sqrt ⟪(primalPart ζ).vecPart, (primalPart ζ).vecPart⟫_ℝ)⁻¹) *
                (primalPart ζ).re) / 2) •
              ((Real.sqrt ⟪(primalPart ζ).vecPart, (primalPart ζ).vecPart⟫_ℝ)⁻¹ •
                (primalPart ζ).vecPart)) } := by
  rfl

/-- Rotation angle component of `dualQuatToScrew ζ`. -/
theorem theta_dualQuatToScrew (ζ : ℍ[ℝ[ε]]) :
    (dualQuatToScrew ζ).theta = 2 * Real.arccos (primalPart ζ).re := by
  rfl

/-- Axial pitch component of `dualQuatToScrew ζ`. -/
theorem pitch_dualQuatToScrew (ζ : ℍ[ℝ[ε]]) :
    (dualQuatToScrew ζ).pitch =
      -2 * (dualPart ζ).re * ‖(primalPart ζ).vecPart‖⁻¹ := by
  rw [dualQuatToScrew_def, sqrt_inner_self_eq_norm]

/-- Axis direction component of `dualQuatToScrew ζ`. -/
theorem dir_dualQuatToScrew (ζ : ℍ[ℝ[ε]]) :
    (dualQuatToScrew ζ).dir = ‖(primalPart ζ).vecPart‖⁻¹ • (primalPart ζ).vecPart := by
  rw [dualQuatToScrew_def, sqrt_inner_self_eq_norm]

/-- Axis moment component of `dualQuatToScrew ζ`. -/
theorem moment_dualQuatToScrew (ζ : ℍ[ℝ[ε]]) :
    (dualQuatToScrew ζ).moment =
      ‖(primalPart ζ).vecPart‖⁻¹ •
        ((dualPart ζ).vecPart -
          (((dualQuatToScrew ζ).pitch * (primalPart ζ).re) / 2) • (dualQuatToScrew ζ).dir) := by
  rw [pitch_dualQuatToScrew, dir_dualQuatToScrew, dualQuatToScrew_def, sqrt_inner_self_eq_norm]

/-- For a unit dual quaternion `ζ`, the primal vector part vanishes if and only if
`primalPart ζ.val = 1` or `primalPart ζ.val = -1`. -/
theorem vecPart_primalPart_eq_zero_iff (ζ : unitary ℍ[ℝ[ε]]) :
    (primalPart ζ.val).vecPart = 0 ↔ primalPart ζ.val = 1 ∨ primalPart ζ.val = -1 := by
  constructor
  · intro hvr
    have hnorm := norm_primalPart_unitary ζ
    rw [norm_primalPart_eq_one_iff, hvr, norm_zero, zero_pow two_ne_zero, add_zero,
      sq_eq_one_iff] at hnorm
    rcases hnorm with hre | hre
    · left
      rw [← Quaternion.mkVec_re_vecPart (primalPart ζ.val), hre, hvr, quat_one_eq_mkVec]
    · right
      rw [← Quaternion.mkVec_re_vecPart (primalPart ζ.val), hre, hvr, quat_one_eq_mkVec]
      ext <;> simp [Quaternion.mkVec_def]
  · rintro (h | h) <;> simp [h]

/-- For a unit dual quaternion `ζ`, the primal vector part is nonzero if and only if
`primalPart ζ.val ≠ 1` and `primalPart ζ.val ≠ -1`. -/
theorem vecPart_primalPart_ne_zero_iff (ζ : unitary ℍ[ℝ[ε]]) :
    (primalPart ζ.val).vecPart ≠ 0 ↔ primalPart ζ.val ≠ 1 ∧ primalPart ζ.val ≠ -1 := by
  rw [ne_eq, vecPart_primalPart_eq_zero_iff, not_or]

private lemma re_primalPart_mem_Ioo {ζ : unitary ℍ[ℝ[ε]]}
    (hvr : (primalPart ζ.val).vecPart ≠ 0) :
    (primalPart ζ.val).re ∈ Set.Ioo (-1 : ℝ) 1 := by
  have hnorm := norm_primalPart_unitary ζ
  rw [norm_primalPart_eq_one_iff] at hnorm
  have hpos : 0 < ‖(primalPart ζ.val).vecPart‖ := norm_pos_iff.mpr hvr
  have hlt : (primalPart ζ.val).re * (primalPart ζ.val).re < 1 := by
    nlinarith [sq_pos_of_pos hpos]
  exact ⟨by nlinarith, by nlinarith⟩

/-- For any non-translational unit dual quaternion `ζ`, `dualQuatToScrew ζ.val` is a principal
rotational screw parameter tuple. -/
theorem isPrincipalRotational_dualQuatToScrew {ζ : unitary ℍ[ℝ[ε]]}
    (hvr : (primalPart ζ.val).vecPart ≠ 0) :
    (dualQuatToScrew ζ.val).IsPrincipalRotational := by
  have hnorm_vr_pos : 0 < ‖(primalPart ζ.val).vecPart‖ := norm_pos_iff.mpr hvr
  have hnorm_vr_ne : ‖(primalPart ζ.val).vecPart‖ ≠ 0 := hnorm_vr_pos.ne'
  have hdir_norm : ‖(dualQuatToScrew ζ.val).dir‖ = 1 := by
    rw [dir_dualQuatToScrew, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr
      (norm_nonneg _)), inv_mul_cancel₀ hnorm_vr_ne]
  have hdir_inner_dir : ⟪(dualQuatToScrew ζ.val).dir, (dualQuatToScrew ζ.val).dir⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, hdir_norm, one_pow]
  have hperp_study := inner_primalPart_dualPart_unitary ζ
  rw [inner_primalPart_dualPart_eq_zero_iff] at hperp_study
  have hvd :
      ⟪(primalPart ζ.val).vecPart, (dualPart ζ.val).vecPart⟫_ℝ =
        -((primalPart ζ.val).re * (dualPart ζ.val).re) := by
    linarith
  have hdir_inner_vd :
      ⟪(dualQuatToScrew ζ.val).dir, (dualPart ζ.val).vecPart⟫_ℝ =
        -(‖(primalPart ζ.val).vecPart‖⁻¹ * (primalPart ζ.val).re * (dualPart ζ.val).re) := by
    rw [dir_dualQuatToScrew, real_inner_smul_left, hvd]
    ring
  have hinner_zero : ⟪(dualQuatToScrew ζ.val).dir, (dualQuatToScrew ζ.val).moment⟫_ℝ = 0 := by
    rw [moment_dualQuatToScrew, real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      hdir_inner_dir, hdir_inner_vd, pitch_dualQuatToScrew]
    ring
  have hre : (primalPart ζ.val).re ∈ Set.Ioo (-1 : ℝ) 1 := re_primalPart_mem_Ioo hvr
  have htheta_pos : 0 < (dualQuatToScrew ζ.val).theta := by
    rw [theta_dualQuatToScrew]
    have hac : 0 < Real.arccos (primalPart ζ.val).re := Real.arccos_pos.mpr hre.2
    linarith
  have htheta_lt : (dualQuatToScrew ζ.val).theta < 2 * Real.pi := by
    rw [theta_dualQuatToScrew]
    have hac : Real.arccos (primalPart ζ.val).re < Real.pi := Real.arccos_lt_pi.mpr hre.1
    linarith
  exact ⟨⟨hdir_norm, hinner_zero⟩, htheta_pos, htheta_lt⟩

/-- Right-inverse round-trip: for every non-translational unit dual quaternion `ζ`,
`screwToDualQuat (dualQuatToScrew ζ.val) = ζ.val`. -/
theorem screwToDualQuat_dualQuatToScrew {ζ : unitary ℍ[ℝ[ε]]}
    (hvr : (primalPart ζ.val).vecPart ≠ 0) :
    screwToDualQuat (dualQuatToScrew ζ.val) = ζ.val := by
  have hnorm := norm_primalPart_unitary ζ
  rw [norm_primalPart_eq_one_iff] at hnorm
  have hre : (primalPart ζ.val).re ∈ Set.Ioo (-1 : ℝ) 1 := re_primalPart_mem_Ioo hvr
  have htheta_half : (dualQuatToScrew ζ.val).theta / 2 = Real.arccos (primalPart ζ.val).re := by
    rw [theta_dualQuatToScrew]
    ring
  have hcos : Real.cos ((dualQuatToScrew ζ.val).theta / 2) = (primalPart ζ.val).re := by
    rw [htheta_half]
    exact Real.cos_arccos hre.1.le hre.2.le
  have hsin : Real.sin ((dualQuatToScrew ζ.val).theta / 2) = ‖(primalPart ζ.val).vecPart‖ := by
    rw [htheta_half, Real.sin_arccos]
    have hsub : 1 - (primalPart ζ.val).re ^ 2 = ‖(primalPart ζ.val).vecPart‖ ^ 2 := by
      linarith
    rw [hsub, Real.sqrt_sq (norm_nonneg _)]
  have hnorm_vr_ne : ‖(primalPart ζ.val).vecPart‖ ≠ 0 := norm_ne_zero_iff.mpr hvr
  apply dualQuatMk_ext
  · rw [primalPart_screwToDualQuat, ← Quaternion.mkVec_re_vecPart (primalPart ζ.val)]
    apply Quaternion.mkVec_inj.mpr
    refine ⟨hcos, ?_⟩
    rw [hsin, dir_dualQuatToScrew, smul_smul, mul_inv_cancel₀ hnorm_vr_ne, one_smul]
  · rw [dualPart_screwToDualQuat, ← Quaternion.mkVec_re_vecPart (dualPart ζ.val)]
    apply Quaternion.mkVec_inj.mpr
    refine ⟨?_, ?_⟩
    · rw [hsin, pitch_dualQuatToScrew]
      field_simp [hnorm_vr_ne]
    · rw [hcos, hsin, moment_dualQuatToScrew, smul_smul, mul_inv_cancel₀ hnorm_vr_ne, one_smul]
      have hdiv : (dualQuatToScrew ζ.val).pitch / 2 * (primalPart ζ.val).re =
          (dualQuatToScrew ζ.val).pitch * (primalPart ζ.val).re / 2 := by
        ring
      rw [hdiv, sub_add_cancel]

/-- Unitary version of the right-inverse round-trip on non-translational unit dual quaternions. -/
theorem screwToUnitaryDualQuat_dualQuatToScrew {ζ : unitary ℍ[ℝ[ε]]}
    (hvr : (primalPart ζ.val).vecPart ≠ 0) :
    screwToUnitaryDualQuat (dualQuatToScrew ζ.val)
      (isPrincipalRotational_dualQuatToScrew hvr).isNormalized = ζ :=
  Subtype.ext (screwToDualQuat_dualQuatToScrew hvr)

/-- Any principal rotational screw parameter tuple maps under `screwToDualQuat` to a dual
quaternion with nonzero primal vector part. -/
theorem vecPart_primalPart_screwToDualQuat_ne_zero {s : ScrewParams}
    (hs : s.IsPrincipalRotational) :
    (primalPart (screwToDualQuat s)).vecPart ≠ 0 := by
  have hhalf_pos : 0 < s.theta / 2 := by linarith [hs.theta_mem.1]
  have hhalf_lt : s.theta / 2 < Real.pi := by linarith [hs.theta_mem.2]
  have hsin_pos : 0 < Real.sin (s.theta / 2) := Real.sin_pos_of_pos_of_lt_pi hhalf_pos hhalf_lt
  rw [vecPart_primalPart_screwToDualQuat]
  exact smul_ne_zero hsin_pos.ne' hs.isNormalized.ne_zero

/-- Left-inverse round-trip: for every principal rotational screw parameter tuple `s`,
`dualQuatToScrew (screwToDualQuat s) = s`. -/
theorem dualQuatToScrew_screwToDualQuat {s : ScrewParams} (hs : s.IsPrincipalRotational) :
    dualQuatToScrew (screwToDualQuat s) = s := by
  have hhalf_pos : 0 < s.theta / 2 := by linarith [hs.theta_mem.1]
  have hhalf_lt : s.theta / 2 < Real.pi := by linarith [hs.theta_mem.2]
  have hsin_pos : 0 < Real.sin (s.theta / 2) := Real.sin_pos_of_pos_of_lt_pi hhalf_pos hhalf_lt
  have hnorm_vr : ‖(primalPart (screwToDualQuat s)).vecPart‖ = Real.sin (s.theta / 2) := by
    rw [vecPart_primalPart_screwToDualQuat, norm_smul, Real.norm_eq_abs,
      abs_of_pos hsin_pos, hs.isNormalized.norm_eq_one, mul_one]
  have htheta : (dualQuatToScrew (screwToDualQuat s)).theta = s.theta := by
    rw [theta_dualQuatToScrew, re_primalPart_screwToDualQuat,
      Real.arccos_cos hhalf_pos.le hhalf_lt.le]
    ring
  have hpitch : (dualQuatToScrew (screwToDualQuat s)).pitch = s.pitch := by
    rw [pitch_dualQuatToScrew, re_dualPart_screwToDualQuat, hnorm_vr]
    field_simp [hsin_pos.ne']
  have hdir : (dualQuatToScrew (screwToDualQuat s)).dir = s.dir := by
    rw [dir_dualQuatToScrew, hnorm_vr, vecPart_primalPart_screwToDualQuat, smul_smul,
      inv_mul_cancel₀ hsin_pos.ne', one_smul]
  have hmoment : (dualQuatToScrew (screwToDualQuat s)).moment = s.moment := by
    rw [moment_dualQuatToScrew, vecPart_dualPart_screwToDualQuat, re_primalPart_screwToDualQuat,
      hnorm_vr, hpitch, hdir]
    have hcoeff : (s.pitch * Real.cos (s.theta / 2)) / 2 =
        (s.pitch / 2) * Real.cos (s.theta / 2) := by
      ring
    rw [hcoeff, add_sub_cancel_right, smul_smul, inv_mul_cancel₀ hsin_pos.ne', one_smul]
  exact ScrewParams.ext htheta hpitch hdir hmoment

/-- Unitary version of `vecPart_primalPart_screwToDualQuat_ne_zero`. -/
theorem vecPart_primalPart_screwToUnitaryDualQuat_ne_zero {s : ScrewParams}
    (hs : s.IsPrincipalRotational) :
    (primalPart (screwToUnitaryDualQuat s hs.isNormalized).val).vecPart ≠ 0 := by
  rw [val_screwToUnitaryDualQuat]
  exact vecPart_primalPart_screwToDualQuat_ne_zero hs

/-- Exact mutual bijection between principal rotational screw parameters and unit dual quaternions
with nonzero primal vector part. -/
noncomputable def screwRotEquiv :
    {s : ScrewParams // s.IsPrincipalRotational} ≃
      {ζ : unitary ℍ[ℝ[ε]] // (primalPart ζ.val).vecPart ≠ 0} where
  toFun s :=
    ⟨screwToUnitaryDualQuat s.1 s.2.isNormalized,
      vecPart_primalPart_screwToUnitaryDualQuat_ne_zero s.2⟩
  invFun ζ := ⟨dualQuatToScrew ζ.1.val, isPrincipalRotational_dualQuatToScrew ζ.2⟩
  left_inv s := Subtype.ext (dualQuatToScrew_screwToDualQuat s.2)
  right_inv ζ := Subtype.ext (Subtype.ext (screwToDualQuat_dualQuatToScrew ζ.2))

/-- Forward evaluation formula for `screwRotEquiv`. -/
@[simp, grind =]
theorem screwRotEquiv_apply (s : {s : ScrewParams // s.IsPrincipalRotational}) :
    screwRotEquiv s =
      ⟨screwToUnitaryDualQuat s.1 s.2.isNormalized,
        vecPart_primalPart_screwToUnitaryDualQuat_ne_zero s.2⟩ := by
  rfl

/-- Inverse evaluation formula for `screwRotEquiv`. -/
@[simp, grind =]
theorem screwRotEquiv_symm_apply
    (ζ : {ζ : unitary ℍ[ℝ[ε]] // (primalPart ζ.val).vecPart ≠ 0}) :
    screwRotEquiv.symm ζ =
      ⟨dualQuatToScrew ζ.1.val, isPrincipalRotational_dualQuatToScrew ζ.2⟩ := by
  rfl

end DualQuatToScrewAndEquiv

/-! ### 4. Unconditional Canonical Screw Decomposition -/

section CanonicalScrew

/-- Canonical screw parameters extracted for every unit dual quaternion `ζ : unitary ℍ[ℝ[ε]]`:
returns `dualQuatToScrew ζ.val` when `(primalPart ζ.val).vecPart ≠ 0`, and handles the pure
translation / `±1` boundary cases (`θ = 0` when `primalPart ζ.val = 1`, `θ = 2π` when
`primalPart ζ.val = -1`) with `pitch = ‖translationVec ζ‖`, unit axis along `translationVec ζ`
(or `e₀ = (1, 0, 0)` when `translationVec ζ = 0`), and `moment = 0`. -/
noncomputable def canonicalScrew (ζ : unitary ℍ[ℝ[ε]]) : ScrewParams :=
  if (primalPart ζ.val).vecPart ≠ 0 then dualQuatToScrew ζ.val
  else
    { theta := if (primalPart ζ.val).re = 1 then 0 else 2 * Real.pi
      pitch := ‖translationVec ζ‖
      dir := if translationVec ζ = 0 then WithLp.toLp 2 ![1, 0, 0]
        else ‖translationVec ζ‖⁻¹ • translationVec ζ
      moment := 0 }

/-- Explicit definition of `canonicalScrew`. -/
theorem canonicalScrew_def (ζ : unitary ℍ[ℝ[ε]]) :
    canonicalScrew ζ =
      if (primalPart ζ.val).vecPart ≠ 0 then dualQuatToScrew ζ.val
      else
        { theta := if (primalPart ζ.val).re = 1 then 0 else 2 * Real.pi
          pitch := ‖translationVec ζ‖
          dir := if translationVec ζ = 0 then WithLp.toLp 2 ![1, 0, 0]
            else ‖translationVec ζ‖⁻¹ • translationVec ζ
          moment := 0 } := by
  rfl

/-- On non-translational unit dual quaternions, `canonicalScrew ζ` coincides with
`dualQuatToScrew ζ.val`. -/
theorem canonicalScrew_eq_dualQuatToScrew {ζ : unitary ℍ[ℝ[ε]]}
    (hvr : (primalPart ζ.val).vecPart ≠ 0) :
    canonicalScrew ζ = dualQuatToScrew ζ.val := by
  rw [canonicalScrew_def]
  exact ite_eq_left_iff.mpr fun h ↦ absurd hvr h

/-- For every unit dual quaternion `ζ`, `canonicalScrew ζ` is normalized. -/
theorem isNormalized_canonicalScrew (ζ : unitary ℍ[ℝ[ε]]) :
    (canonicalScrew ζ).IsNormalized := by
  by_cases hvr : (primalPart ζ.val).vecPart ≠ 0
  · rw [canonicalScrew_eq_dualQuatToScrew hvr]
    exact (isPrincipalRotational_dualQuatToScrew hvr).isNormalized
  · rw [canonicalScrew_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hvr),
      ScrewParams.isNormalized_iff, isUnitPluckerLine_iff]
    refine ⟨?_, inner_zero_right _⟩
    dsimp only
    split_ifs with ht
    · exact norm_std_basis_e0
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr ht)]

/-- Every unit dual quaternion `ζ` is recovered unconditionally by
`screwToDualQuat (canonicalScrew ζ) = ζ.val`. -/
theorem screwToDualQuat_canonicalScrew (ζ : unitary ℍ[ℝ[ε]]) :
    screwToDualQuat (canonicalScrew ζ) = ζ.val := by
  by_cases hvr : (primalPart ζ.val).vecPart ≠ 0
  · rw [canonicalScrew_eq_dualQuatToScrew hvr]
    exact screwToDualQuat_dualQuatToScrew hvr
  · push Not at hvr
    have hnorm := norm_primalPart_unitary ζ
    rw [norm_primalPart_eq_one_iff, hvr, norm_zero, zero_pow two_ne_zero, add_zero,
      sq_eq_one_iff] at hnorm
    have ht_dir : ‖translationVec ζ‖ •
        (if translationVec ζ = 0 then WithLp.toLp 2 ![1, 0, 0]
          else ‖translationVec ζ‖⁻¹ • translationVec ζ) = translationVec ζ := by
      split_ifs with ht
      · rw [ht, norm_zero, zero_smul]
      · rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr ht), one_smul]
    rw [canonicalScrew_def, ite_eq_right_iff.mpr (fun h ↦ absurd hvr h)]
    have hdual := dualPart_eq_half_translationVec_mul_primalPart ζ
    apply dualQuatMk_ext
    · rw [primalPart_screwToDualQuat]
      conv_rhs => rw [← Quaternion.mkVec_re_vecPart (primalPart ζ.val), hvr]
      apply Quaternion.mkVec_inj.mpr
      dsimp only
      rcases hnorm with hre | hre
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hre h), zero_div, Real.cos_zero,
          Real.sin_zero, zero_smul, hre]
        exact ⟨rfl, rfl⟩
      · have hne : (primalPart ζ.val).re ≠ 1 := by linarith
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), mul_div_cancel_left₀ _ two_ne_zero,
          Real.cos_pi, Real.sin_pi, zero_smul, hre]
        exact ⟨rfl, rfl⟩
    · rw [dualPart_screwToDualQuat]
      conv_rhs => rw [← Quaternion.mkVec_re_vecPart (dualPart ζ.val)]
      apply Quaternion.mkVec_inj.mpr
      dsimp only
      rcases hnorm with hre | hre
      · have hp1 : primalPart ζ.val = 1 := by
          rw [← Quaternion.mkVec_re_vecPart (primalPart ζ.val), hre, hvr, quat_one_eq_mkVec]
        rw [hp1, mul_one, Quaternion.ofVec_def, Quaternion.mkVec_smul, mul_zero] at hdual
        rw [hdual, Quaternion.re_mkVec, Quaternion.vecPart_mkVec,
          ite_eq_left_iff.mpr (fun h ↦ absurd hre h), zero_div, Real.sin_zero, Real.cos_zero,
          mul_zero, zero_smul, zero_add, mul_one,
          show ‖translationVec ζ‖ / 2 = (1 / 2 : ℝ) * ‖translationVec ζ‖ by ring,
          ← smul_smul, ht_dir]
        exact ⟨rfl, rfl⟩
      · have hp_neg1 : primalPart ζ.val = -1 := by
          rw [← Quaternion.mkVec_re_vecPart (primalPart ζ.val), hre, hvr, quat_one_eq_mkVec]
          ext <;> simp [Quaternion.mkVec_def]
        rw [hp_neg1, mul_neg_one, smul_neg, Quaternion.ofVec_def, Quaternion.mkVec_smul,
          mul_zero] at hdual
        have hne : (primalPart ζ.val).re ≠ 1 := by linarith
        rw [hdual, QuaternionAlgebra.re_neg, Quaternion.vecPart_neg, Quaternion.re_mkVec,
          Quaternion.vecPart_mkVec, neg_zero, ite_eq_right_iff.mpr (fun h ↦ absurd h hne),
          mul_div_cancel_left₀ _ two_ne_zero, Real.sin_pi, Real.cos_pi, mul_zero, zero_smul,
          zero_add,
          show ‖translationVec ζ‖ / 2 * (-1) = (-(1 / 2 : ℝ)) * ‖translationVec ζ‖ by ring,
          ← smul_smul, ht_dir, neg_smul]
        exact ⟨rfl, rfl⟩

/-- Unitary version of `screwToDualQuat_canonicalScrew`. -/
theorem screwToUnitaryDualQuat_canonicalScrew (ζ : unitary ℍ[ℝ[ε]]) :
    screwToUnitaryDualQuat (canonicalScrew ζ) (isNormalized_canonicalScrew ζ) = ζ :=
  Subtype.ext (screwToDualQuat_canonicalScrew ζ)

/-- For every unit dual quaternion `ζ`, `(canonicalScrew ζ).theta` lies in `[0, 2π]`. -/
theorem theta_canonicalScrew_mem_Icc (ζ : unitary ℍ[ℝ[ε]]) :
    (canonicalScrew ζ).theta ∈ Set.Icc 0 (2 * Real.pi) := by
  by_cases hvr : (primalPart ζ.val).vecPart ≠ 0
  · rw [canonicalScrew_eq_dualQuatToScrew hvr]
    have hmem := (isPrincipalRotational_dualQuatToScrew hvr).theta_mem
    exact ⟨hmem.1.le, hmem.2.le⟩
  · rw [canonicalScrew_def, ite_eq_right_iff.mpr (fun h ↦ absurd h hvr)]
    dsimp only
    split_ifs
    · exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
    · exact ⟨by linarith [Real.pi_pos], le_rfl⟩

/-- Canonical screw parameters of the identity `1 : unitary ℍ[ℝ[ε]]`. -/
@[grind =]
theorem canonicalScrew_one :
    canonicalScrew 1 = ⟨0, 0, WithLp.toLp 2 ![1, 0, 0], 0⟩ := by
  rw [canonicalScrew_def]
  have hvr : (primalPart (1 : unitary ℍ[ℝ[ε]]).val).vecPart = 0 := by simp
  have hre : (primalPart (1 : unitary ℍ[ℝ[ε]]).val).re = 1 := by simp
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd hvr h)]
  dsimp only
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hre h)]
  simp

/-- Canonical screw parameters of a pure translation `rigidDualQuat 1 t`. -/
theorem canonicalScrew_rigidDualQuat_one (t : EuclideanSpace ℝ (Fin 3)) :
    (canonicalScrew (rigidDualQuat 1 t)).theta = 0 ∧
      (canonicalScrew (rigidDualQuat 1 t)).pitch = ‖t‖ ∧
      (canonicalScrew (rigidDualQuat 1 t)).moment = 0 := by
  rw [canonicalScrew_def]
  have hvr : (primalPart (rigidDualQuat 1 t).val).vecPart = 0 := by
    rw [primalPart_rigidDualQuat, OneMemClass.coe_one, Quaternion.vecPart_one]
  have hre : (primalPart (rigidDualQuat 1 t).val).re = 1 := by
    rw [primalPart_rigidDualQuat, OneMemClass.coe_one, QuaternionAlgebra.re_one]
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd hvr h)]
  dsimp only
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hre h)]
  simp [translationVec_rigidDualQuat]

/-- Canonical screw parameters of an antipodally lifted pure translation `rigidDualQuat (-1) t`. -/
theorem canonicalScrew_rigidDualQuat_neg_one (t : EuclideanSpace ℝ (Fin 3)) :
    (canonicalScrew (rigidDualQuat (-1) t)).theta = 2 * Real.pi ∧
      (canonicalScrew (rigidDualQuat (-1) t)).pitch = ‖t‖ ∧
      (canonicalScrew (rigidDualQuat (-1) t)).moment = 0 := by
  rw [canonicalScrew_def]
  have hvr : (primalPart (rigidDualQuat (-1) t).val).vecPart = 0 := by
    rw [primalPart_rigidDualQuat, Unitary.coe_neg, OneMemClass.coe_one, Quaternion.vecPart_neg,
      Quaternion.vecPart_one, neg_zero]
  have hre : (primalPart (rigidDualQuat (-1) t).val).re = -1 := by
    rw [primalPart_rigidDualQuat, Unitary.coe_neg, OneMemClass.coe_one, QuaternionAlgebra.re_neg,
      QuaternionAlgebra.re_one]
  have hne : (primalPart (rigidDualQuat (-1) t).val).re ≠ 1 := by linarith
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd hvr h)]
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne)]
  simp [translationVec_rigidDualQuat]

/-- On principal rotational screw parameters, `canonicalScrew` recovers `s`. -/
theorem canonicalScrew_screwToUnitaryDualQuat {s : ScrewParams}
    (hs : s.IsPrincipalRotational) :
    canonicalScrew (screwToUnitaryDualQuat s hs.isNormalized) = s := by
  rw [canonicalScrew_eq_dualQuatToScrew]
  · exact dualQuatToScrew_screwToDualQuat hs
  · rw [val_screwToUnitaryDualQuat]
    exact vecPart_primalPart_screwToDualQuat_ne_zero hs

end CanonicalScrew

/-! ### 5. Mozzi–Chasles Screw-Axis Action and Concrete Helical Benchmark -/

section MozziChasles

/-- Translation vector of `screwToUnitaryDualQuat s hs` decomposed along `s.dir`,
`pluckerOriginFoot s.dir s.moment`, and `s.moment`:
`t = d • l + (1 - cos θ) • (l × m) + sin θ • m`. -/
theorem translationVec_screwToUnitaryDualQuat (s : ScrewParams) (hs : s.IsNormalized) :
    translationVec (screwToUnitaryDualQuat s hs) =
      s.pitch • s.dir + (1 - Real.cos s.theta) • pluckerOriginFoot s.dir s.moment +
        Real.sin s.theta • s.moment := by
  rw [translationVec_def, val_screwToUnitaryDualQuat, screwToDualQuat_def, primalPart_dualQuatMk,
    dualPart_dualQuatMk, Quaternion.star_mkVec, mkVec_mul_mkVec_cross3, Quaternion.vecPart_smul,
    Quaternion.vecPart_mkVec]
  have hcross_l : cross3 s.dir (-s.dir) = 0 := by
    rw [cross3_neg_right, cross3_self, neg_zero]
  have hcross_term :
      cross3 (Real.sin (s.theta / 2) • s.moment +
          ((s.pitch / 2) * Real.cos (s.theta / 2)) • s.dir)
        (-(Real.sin (s.theta / 2) • s.dir)) =
      (Real.sin (s.theta / 2) ^ 2) • pluckerOriginFoot s.dir s.moment := by
    rw [cross3_add_left, cross3_neg_right, cross3_neg_right, cross3_smul_left,
      cross3_smul_right, cross3_smul_left, cross3_smul_right, cross3_self, smul_zero,
      smul_zero, neg_zero, add_zero, cross3_anticomm s.moment s.dir, smul_neg, smul_neg,
      neg_neg, smul_smul, ← sq, pluckerOriginFoot_def]
  have hsin_theta : Real.sin s.theta = 2 * Real.sin (s.theta / 2) * Real.cos (s.theta / 2) := by
    have h := Real.sin_two_mul (s.theta / 2)
    rwa [show 2 * (s.theta / 2) = s.theta by ring] at h
  have hcos_theta : 1 - Real.cos s.theta = 2 * Real.sin (s.theta / 2) ^ 2 := by
    have h := Real.cos_two_mul' (s.theta / 2)
    have hsq := Real.cos_sq_add_sin_sq (s.theta / 2)
    rw [show 2 * (s.theta / 2) = s.theta by ring] at h
    linarith
  have hcs := Real.cos_sq_add_sin_sq (s.theta / 2)
  rw [hcross_term, hsin_theta, hcos_theta]
  calc (2 : ℝ) • ((-(s.pitch / 2) * Real.sin (s.theta / 2)) • (-(Real.sin (s.theta / 2) • s.dir)) +
        Real.cos (s.theta / 2) •
          (Real.sin (s.theta / 2) • s.moment + ((s.pitch / 2) * Real.cos (s.theta / 2)) • s.dir) +
        (Real.sin (s.theta / 2) ^ 2) • pluckerOriginFoot s.dir s.moment)
      = (s.pitch * (Real.cos (s.theta / 2) ^ 2 + Real.sin (s.theta / 2) ^ 2)) • s.dir +
          (2 * Real.sin (s.theta / 2) ^ 2) • pluckerOriginFoot s.dir s.moment +
          (2 * Real.sin (s.theta / 2) * Real.cos (s.theta / 2)) • s.moment := by
        module
    _ = s.pitch • s.dir + (2 * Real.sin (s.theta / 2) ^ 2) • pluckerOriginFoot s.dir s.moment +
          (2 * Real.sin (s.theta / 2) * Real.cos (s.theta / 2)) • s.moment := by
        rw [hcs, mul_one]

/-- Mozzi–Chasles screw-axis geometric action theorem: for any point `p₀` on the Plücker axis
`pluckerMoment p₀ s.dir = s.moment` and any offset `u`, `screwToUnitaryDualQuat s hs` acts on
`p₀ + u` by translating `p₀` along the axis by `s.pitch • s.dir` and rotating `u` about `s.dir`
by angle `s.theta` (half-angle `s.theta / 2`). -/
theorem transformPoint_screwToUnitaryDualQuat (s : ScrewParams) (hs : s.IsNormalized)
    {p₀ : EuclideanSpace ℝ (Fin 3)} (hp₀ : pluckerMoment p₀ s.dir = s.moment)
    (u : EuclideanSpace ℝ (Fin 3)) :
    transformPoint (screwToUnitaryDualQuat s hs) (p₀ + u) =
      p₀ + s.pitch • s.dir +
        Quaternion.rotateVec (Quaternion.axisAngleQuat s.dir (s.theta / 2)) u := by
  rw [transformPoint_def, val_screwToUnitaryDualQuat, primalPart_screwToDualQuat_eq_axisAngleQuat,
    Quaternion.rotateVec_add, translationVec_screwToUnitaryDualQuat]
  have hrot_p0 :
      Quaternion.rotateVec (Quaternion.axisAngleQuat s.dir (s.theta / 2)) p₀ =
        Real.cos s.theta • p₀ + Real.sin s.theta • cross3 s.dir p₀ +
          (1 - Real.cos s.theta) • (⟪s.dir, p₀⟫_ℝ • s.dir) := by
    rw [Quaternion.rotateVec_axisAngleQuat hs.1 (s.theta / 2) p₀,
      show 2 * (s.theta / 2) = s.theta by ring, cross3_def]
  have hfoot : pluckerOriginFoot s.dir s.moment = p₀ - ⟪s.dir, p₀⟫_ℝ • s.dir := by
    rw [← hp₀]
    exact pluckerOriginFoot_pluckerMoment hs.1
  have hmom : s.moment = -cross3 s.dir p₀ := by
    rw [← hp₀, pluckerMoment_def, cross3_anticomm]
  rw [hrot_p0, hfoot, hmom]
  module

/-- Any point `p₀ + r • s.dir` on the screw axis translates along the axis by `s.pitch`:
`transformPoint (screwToUnitaryDualQuat s hs) (p₀ + r • s.dir) = p₀ + (r + s.pitch) • s.dir`. -/
theorem transformPoint_screw_axis_shift (s : ScrewParams) (hs : s.IsNormalized)
    {p₀ : EuclideanSpace ℝ (Fin 3)} (hp₀ : pluckerMoment p₀ s.dir = s.moment) (r : ℝ) :
    transformPoint (screwToUnitaryDualQuat s hs) (p₀ + r • s.dir) =
      p₀ + (r + s.pitch) • s.dir := by
  rw [transformPoint_screwToUnitaryDualQuat s hs hp₀ (r • s.dir), Quaternion.rotateVec_smul,
    Quaternion.rotateVec_axisAngleQuat_self hs.1 (s.theta / 2)]
  module

/-- Every point `p₀` on the screw axis (`pluckerMoment p₀ s.dir = s.moment`) is translated along
the axis by `s.pitch • s.dir`. -/
theorem transformPoint_screw_axis_point (s : ScrewParams) (hs : s.IsNormalized)
    {p₀ : EuclideanSpace ℝ (Fin 3)} (hp₀ : pluckerMoment p₀ s.dir = s.moment) :
    transformPoint (screwToUnitaryDualQuat s hs) p₀ = p₀ + s.pitch • s.dir := by
  have h := transformPoint_screw_axis_shift s hs hp₀ 0
  rwa [zero_smul, add_zero, zero_add] at h

/-- Mozzi–Chasles action centered at the canonical origin foot point
`pluckerOriginFoot s.dir s.moment`. -/
theorem transformPoint_screwToUnitaryDualQuat_originFoot (s : ScrewParams) (hs : s.IsNormalized)
    (u : EuclideanSpace ℝ (Fin 3)) :
    transformPoint (screwToUnitaryDualQuat s hs) (pluckerOriginFoot s.dir s.moment + u) =
      pluckerOriginFoot s.dir s.moment + s.pitch • s.dir +
        Quaternion.rotateVec (Quaternion.axisAngleQuat s.dir (s.theta / 2)) u :=
  transformPoint_screwToUnitaryDualQuat s hs (pluckerMoment_pluckerOriginFoot hs) u

/-- Concrete non-degenerate helical motion benchmark: a `90°` screw rotation (`θ = π / 2`) with
pitch `3` around the vertical axis through `p₀ = (1, 0, 0)` has nonzero moment `(0, -1, 0)`,
lies on Study's quadric, round-trips identically through `dualQuatToScrew`, translates `p₀` to
`(1, 0, 3)`, and maps `(2, 0, 0)` to `(1, 1, 3)`. -/
theorem screw_helical_benchmark :
    let p0 : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
    let l : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
    let m : EuclideanSpace ℝ (Fin 3) := pluckerMoment p0 l
    let s : ScrewParams := ⟨Real.pi / 2, 3, l, m⟩
    ∃ hs : s.IsPrincipalRotational,
      m = WithLp.toLp 2 ![0, -1, 0] ∧
      m ≠ 0 ∧
      screwToDualQuat s ∈ unitary ℍ[ℝ[ε]] ∧
      dualQuatToScrew (screwToDualQuat s) = s ∧
      transformPoint (screwToUnitaryDualQuat s hs.isNormalized) p0 = WithLp.toLp 2 ![1, 0, 3] ∧
      transformPoint (screwToUnitaryDualQuat s hs.isNormalized) (WithLp.toLp 2 ![2, 0, 0]) =
        WithLp.toLp 2 ![1, 1, 3] := by
  intro p0 l m s
  have hm : m = WithLp.toLp 2 ![0, -1, 0] := by
    ext i
    fin_cases i <;> simp [m, p0, l, pluckerMoment_def]
  have hm_ne : m ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h0
    rw [hm] at h1
    norm_num at h1
  have hs : s.IsPrincipalRotational := by
    refine ⟨isUnitPluckerLine_pluckerMoment norm_std_basis_e2 p0, ?_, ?_⟩
    · change 0 < Real.pi / 2
      positivity
    · change Real.pi / 2 < 2 * Real.pi
      linarith [Real.pi_pos]
  have hmem : screwToDualQuat s ∈ unitary ℍ[ℝ[ε]] :=
    screwToDualQuat_mem_unitary hs.isNormalized
  have hrt : dualQuatToScrew (screwToDualQuat s) = s := dualQuatToScrew_screwToDualQuat hs
  have hp0_mom : pluckerMoment p0 s.dir = s.moment := rfl
  have hp0_img : transformPoint (screwToUnitaryDualQuat s hs.isNormalized) p0 =
      WithLp.toLp 2 ![1, 0, 3] := by
    rw [transformPoint_screw_axis_point s hs.isNormalized hp0_mom]
    ext i
    fin_cases i <;> simp [s, p0, l]
  have hp1_eq : (WithLp.toLp 2 ![2, 0, 0] : EuclideanSpace ℝ (Fin 3)) = p0 + p0 := by
    ext i
    fin_cases i <;> simp [p0]; norm_num
  have hp1_img :
      transformPoint (screwToUnitaryDualQuat s hs.isNormalized) (WithLp.toLp 2 ![2, 0, 0]) =
        WithLp.toLp 2 ![1, 1, 3] := by
    rw [hp1_eq, transformPoint_screwToUnitaryDualQuat s hs.isNormalized hp0_mom p0]
    have hrot : Quaternion.rotateVec (Quaternion.axisAngleQuat s.dir (s.theta / 2)) p0 =
        WithLp.toLp 2 ![0, 1, 0] := by
      change Quaternion.rotateVec
          (Quaternion.axisAngleQuat (WithLp.toLp 2 ![0, 0, 1]) ((Real.pi / 2) / 2))
          (WithLp.toLp 2 ![1, 0, 0]) = WithLp.toLp 2 ![0, 1, 0]
      rw [show (Real.pi / 2) / 2 = Real.pi / 4 by ring]
      exact Quaternion.rotateVec_axisAngleQuat_e2_quarter_pi
    rw [hrot]
    ext i
    fin_cases i <;> simp [s, p0, l]
  exact ⟨hs, hm, hm_ne, hmem, hrt, hp0_img, hp1_img⟩

end MozziChasles

end Papers.arxiv_2303_14765
